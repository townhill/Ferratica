package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Helpers for the scriptable command-line operations (cmd/algebra_cli.go): they work on the parsed
// expression directly, without building a differential field, so they stay linear in the size of
// the input and never rewrite it into the field's generators (tan(x/2) for sin(x), and so on).

// CheckExpressionString reports whether the parser reads expr and expr has a value somewhere.
func CheckExpressionString(expr string) error {
	if strings.TrimSpace(expr) == "" {
		return fmt.Errorf("empty expression")
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return err
	}
	// 0/0 reads, and has no value anywhere (undefined_input.go).
	return checkExprDefinedSomewhere(parsed)
}

// IsIdentifierString reports whether s can name a symbol.
func IsIdentifierString(s string) bool {
	return isStandaloneIdentifier(strings.TrimSpace(s))
}

// ExprSymbolsString returns the symbols of expr, sorted, without the constants e and pi. The
// second list holds the symbols that occur inside a function argument or an exponent.
func ExprSymbolsString(expr string) (all, transcendental []string, err error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	seen, inside := map[string]bool{}, map[string]bool{}
	var walk func(e ast.Expr, in bool)
	walk = func(e ast.Expr, in bool) {
		switch n := e.(type) {
		case *ast.Symbol:
			if n.Name == "e" || n.Name == "pi" {
				return
			}
			seen[n.Name] = true
			if in {
				inside[n.Name] = true
			}
		case *ast.UnaryExpr:
			walk(n.Expr, in)
		case *ast.BinaryExpr:
			walk(n.Left, in)
			walk(n.Right, in || n.Op == ast.BinaryPow)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a, true)
			}
		}
	}
	walk(parsed, false)
	for s := range seen {
		all = append(all, s)
	}
	for s := range inside {
		transcendental = append(transcendental, s)
	}
	sort.Strings(all)
	sort.Strings(transcendental)
	return all, transcendental, nil
}

// mapExprAST rebuilds e bottom-up, replacing each node by f(node) after its children.
func mapExprAST(e ast.Expr, f func(ast.Expr) ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return f(&ast.UnaryExpr{Op: n.Op, Expr: mapExprAST(n.Expr, f)})
	case *ast.BinaryExpr:
		return f(&ast.BinaryExpr{Op: n.Op, Left: mapExprAST(n.Left, f), Right: mapExprAST(n.Right, f)})
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = mapExprAST(a, f)
		}
		return f(&ast.CallExpr{Callee: n.Callee, Args: args})
	}
	return f(e)
}

// DiffExprString differentiates expr with respect to variable by the chain rule on the parsed
// expression and removes the neutral elements of rewriteNeutralElements (0 + u, 1*u, 0*u, u/1),
// not u^1: dsolve and the Z-transform read this text back, and the diff command tidies it for
// display with TidyDisplayString (Ferratica-3s89r). A power with a non-constant
// exponent is differentiated by the general rule d(f^g) = f^g*(g'*log(f) + g*f'/f), with its
// special cases (standaloneRealDiff).
func DiffExprString(expr, variable string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	return diffExprText(parsed, variable)
}

// diffExprText is DiffExprString for a parsed expression.
func diffExprText(parsed ast.Expr, variable string) (string, error) {
	d, err := standaloneRealDiff{generalPower: true, complexAbs: true}.diff(diffRadicalForm(parsed), variable)
	if err != nil {
		return "", err
	}
	return ast.Format(rewriteNeutralElements(d)), nil
}

// diffRadicalForm writes the radicals of e in the form the derivative rules are right for: cbrt as a
// power, and |v^q| as |v|^q.
func diffRadicalForm(e ast.Expr) ast.Expr {
	return absOfRadicalsAsRadicalsOfAbs(rewriteCbrtCallsToPowers(e))
}

// SubsExprString replaces symbols by expressions, all at once, and prints the result unchanged
// otherwise. bindings maps a symbol to its replacement.
func SubsExprString(expr string, bindings map[string]string) (string, error) {
	out, err := substituteBindings(expr, bindings)
	if err != nil {
		return "", err
	}
	return ast.Format(out), nil
}

// substituteBindings is SubsExprString before printing.
func substituteBindings(expr string, bindings map[string]string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	repl := make(map[string]ast.Expr, len(bindings))
	for name, value := range bindings {
		v, err := parseStandaloneExpr(value)
		if err != nil {
			return nil, fmt.Errorf("replacement for %s: %w", name, err)
		}
		repl[name] = v
	}
	return mapExprAST(parsed, func(e ast.Expr) ast.Expr {
		if s, ok := e.(*ast.Symbol); ok {
			if v, ok := repl[s.Name]; ok {
				return v
			}
		}
		return e
	}), nil
}

// ListEntriesString returns the entries of a list literal [a, b, ...], each as an expression text; ok
// is false when expr is not one. A matrix is a list of lists.
func ListEntriesString(expr string) (entries []string, ok bool) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, false
	}
	list, isCall := parsed.(*ast.CallExpr)
	if !isCall || !ast.IsListCall(list) {
		return nil, false
	}
	entries = make([]string, len(list.Args))
	for i, a := range list.Args {
		entries[i] = ast.Format(a)
	}
	return entries, true
}

// hyperbolicAsExponentials rewrites sinh, cosh, tanh, coth, sech and csch by their definitions
// in exp, and reports whether it rewrote anything.
func hyperbolicAsExponentials(e ast.Expr) (ast.Expr, bool) {
	changed := false
	half := func(x ast.Expr) ast.Expr { return ast.NewDiv(x, ast.NewNumberLiteral(big.NewRat(2, 1))) }
	out := mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return n
		}
		u := call.Args[0]
		pos := ast.NewCall("exp", u)
		neg := ast.NewCall("exp", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: u})
		sinh, cosh := half(ast.NewSub(pos, neg)), half(ast.NewAdd(pos, neg))
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		var r ast.Expr
		switch call.Callee.Name {
		case "sinh":
			r = sinh
		case "cosh":
			r = cosh
		case "tanh":
			r = ast.NewDiv(ast.NewSub(pos, neg), ast.NewAdd(pos, neg))
		case "coth":
			r = ast.NewDiv(ast.NewAdd(pos, neg), ast.NewSub(pos, neg))
		case "sech":
			r = ast.NewDiv(one, cosh)
		case "csch":
			r = ast.NewDiv(one, sinh)
		default:
			return n
		}
		changed = true
		return r
	})
	return out, changed
}

// SimplifyAutoString simplifies an expression without being told a base variable. The variable is
// chosen from the symbols under a function or radical (x if it is among them), then from all the
// symbols. Hyperbolic functions are also tried in exponential form, and the expression is also
// simplified with every symbol as a parameter.
//
// SimplifyString works in a differential field, where sqrt(x^2) and x are the same element; as
// functions on principal branches they differ for x < 0 (Corless-Jeffrey 1996, Sec 5.2). So a
// candidate is returned only with a certificate that it is the same function as the input
// (simplifyCertified, which uses no branch-dependent identity), and the shortest certified
// candidate wins. With no certified candidate the input is returned as it was read: not
// simplifying is always right.
//
// With assumptions in force (assume / --assume) the input is first rewritten by rules that hold at
// every point the assumptions allow, and the certificate compares with the rewritten input
// (assumption_rewrite.go).
func SimplifyAutoString(expr string) (string, error) {
	text, _, err := simplifyAuto(expr, nil)
	return text, err
}

// simplifyAuto is SimplifyAutoString; replaced reports that the simplifier answered in half angles
// that expr does not have, and that a form without them was given instead (simplify_half_angle.go).
// found, which may be nil, is called with each certified form that is the shortest so far.
func simplifyAuto(expr string, found func(string)) (text string, replaced bool, err error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", false, err
	}
	// Constants of Q(i) are evaluated exactly before anything else: (1+i)^2 = 2*i, abs(i) = 1
	// (gaussian_constants_3cyz1.go, Ferratica-3cyz1).
	if folded := foldGaussianConstants(parsed); !sameExprAST(folded, parsed) {
		parsed, expr = folded, ast.Format(folded)
	}
	if folded, changed := besselFoldAll(parsed); changed {
		parsed, expr = folded, ast.Format(folded)
	}
	if anyAssumptionInForce() {
		fieldAnswer, err := SimplifyString(expr, simplifyVariable(parsed))
		if err != nil {
			fieldAnswer = ""
		}
		best := simplifyWithAssumptions(parsed, fieldAnswer)
		if valued := substituteAssumedValues(parsed); !sameExprAST(valued, parsed) {
			// An equation x = y + 1 is used where it leaves fewer symbols or a shorter answer.
			if text := simplifyWithAssumptions(valued, ""); simplerUnderEquations(text, best) {
				best = text
			}
		}
		return complexLiteralPublicNotation(best), false, nil
	}
	best, replaced, err := simplifyCertifiedForm(expr, parsed, found)
	if err != nil {
		return "", false, err
	}
	return complexLiteralPublicNotation(best), replaced, nil
}

// simplifyCertifiedText is the shortest certified simplification of parsed, with no assumption in
// force, or parsed as it was read. expr is the text of parsed.
func simplifyCertifiedText(expr string, parsed ast.Expr) (string, error) {
	text, _, err := simplifyCertifiedForm(expr, parsed, nil)
	return text, err
}

// simplifyCertifiedForm is simplifyCertifiedText; replaced and report are those of simplifyAuto.
func simplifyCertifiedForm(expr string, parsed ast.Expr, report func(string)) (text string, replaced bool, err error) {
	all, inside, err := ExprSymbolsString(expr)
	if err != nil {
		return "", false, err
	}
	variable := simplifyVariableOf(all, inside)
	var candidates []string
	// sin(20*t)*cos(19*t) takes the field seconds and sin(60*t)*cos(59*t) minutes; the ring of
	// exponential polynomials has the same normal form at once (simplify_half_angle.go).
	multiple := circularMultiple(parsed, variable)
	ring, inRing := "", false
	if multiple >= halfAngleRingMultiple {
		ring, inRing = dsolveLinearNormalForm(expr, variable)
	}
	switch {
	case inRing:
		if len(ring) < len(ast.Format(parsed)) {
			candidates = append(candidates, ring)
		}
	case multiple < halfAngleFieldMultiple:
		if primary, err := SimplifyString(expr, variable); err == nil {
			candidates = append(candidates, primary)
		}
	}
	if rewritten, changed := hyperbolicAsExponentials(parsed); changed {
		if alt, altErr := SimplifyString(ast.Format(rewritten), variable); altErr == nil {
			candidates = append(candidates, alt)
		}
	}
	taken := map[string]bool{}
	for _, name := range all {
		taken[name] = true
	}
	parameterOnly := "simplifyBase"
	for taken[parameterOnly] {
		parameterOnly += "_"
	}
	if alt, altErr := SimplifyString(expr, parameterOnly); altErr == nil {
		candidates = append(candidates, alt)
	}
	input := ast.Format(parsed)
	best := input
	found := false
	longHalf := "" // the shortest candidate in half angles that is longer than the input
	for _, c := range candidates {
		if found && len(c) >= len(best) {
			continue
		}
		candidate, err := parseStandaloneExpr(c)
		if err != nil {
			continue
		}
		// Such a candidate is not the answer, and its certificate can take minutes: it expands
		// sin(x+t)-sin(x)*cos(t)+sin(3*x) in half angles into fractions of ten thousand terms. The
		// forms without half angles that are tried in its place are certified one by one.
		if len(c) > len(input) && introducesHalfAngles(parsed, candidate) {
			if longHalf == "" || len(c) < len(longHalf) {
				longHalf = c
			}
			continue
		}
		if !simplifyCertified(parsed, candidate) {
			continue
		}
		best, found = c, true
		if report != nil && !introducesHalfAngles(parsed, candidate) {
			report(best)
		}
	}
	if !found && longHalf == "" {
		return best, false, nil
	}
	certified := func(candidate ast.Expr) bool { return simplifyCertified(parsed, candidate) }
	if found {
		plain := preferPlainAngles(parsed, best, certified)
		best, replaced = plain, plain != best
	}
	if longHalf != "" && (!found || len(longHalf) < len(best)) {
		if plain := preferPlainAngles(parsed, longHalf, certified); plain != longHalf && (!found || len(plain) < len(best)) {
			best, replaced = plain, true
		}
	}
	return best, replaced, nil
}

// simplerUnderEquations reports whether text holds fewer symbols than best, or as many and is shorter.
func simplerUnderEquations(text, best string) bool {
	a, _, errA := ExprSymbolsString(text)
	b, _, errB := ExprSymbolsString(best)
	if errA != nil || errB != nil || len(a) == len(b) {
		return len(text) < len(best)
	}
	return len(a) < len(b)
}

func anyAssumptionInForce() bool {
	assumptionRegistry.RLock()
	defer assumptionRegistry.RUnlock()
	return len(assumptionRegistry.bySymbol)+len(assumptionRegistry.relations) > 0
}

// declinedError is the answer of a command of the shell that its input can be read and the engine has no
// result for it. The call command reports it as "unsupported", and any other error of a command as "error".
type declinedError struct{ why string }

func (e *declinedError) Error() string { return e.why }

func declineCommand(format string, args ...any) error {
	return &declinedError{fmt.Sprintf(format, args...)}
}

// IsDeclined reports whether a command of the shell declined its input.
func IsDeclined(err error) bool {
	var declined *declinedError
	return errors.As(err, &declined)
}
