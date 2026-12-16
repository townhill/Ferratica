package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Square roots of c*Q^2 with numeric radicals in the coefficients, such as sqrt((x+sqrt(2))^2) or sqrt(x^2+2*sqrt(2)*x+2)
// (Ferratica-g9bqr).
//
// sqrt(c*Q^2)/Q is locally constant and takes both signs, so the integrand lives in a function algebra with two components
// (Schultz Sec 7, Lemma 7.4). integrateOverRadicalComponents splits it when the radicands lie in Q(params)(x), and declines
// these. The routes behind it then read sqrt(c*Q^2) as sqrt(c)*Q, which is right on one component only:
// 1/(x+sqrt((x+sqrt(2))^2)) came back as atanh(x/sqrt((x+sqrt(2))^2)), which is wrong for x < -sqrt(2).
//
// Here the numeric radicals become fresh parameters and the radicand is written as c*Q^2, for the split only
// (integrateRadicalComponentsOf): the answer of every component has the radicals written back, or the component is
// integrated with them. The parameters stand for particular numbers, so only a success is taken over, never a verdict.

// integrateOverComponentsWithNumericRadicals is integrateOverRadicalComponents for such an integrand. Declining is never a
// verdict.
func integrateOverComponentsWithNumericRadicals(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil {
		opts = DefaultIntegrateOptions()
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || opts.integrationDeadlineExpired() {
		return nil, false
	}
	image, radicals, ok := parametrizeNumericRadicals(parsed, variable, opts.Params)
	if !ok {
		return nil, false
	}
	outcome, handled := integrateRadicalComponentsOf(expr, image, variable, radicals, opts, tracers...)
	if !handled || outcome == nil || outcome.Status != IntegrationStatusSuccess || outcome.Certificate == nil {
		return nil, false
	}
	if textDividesByZeroConstant(outcome.Formatted) != "" || signBlindOnTheRealLine(outcome.Formatted, expr, parsed, variable, opts.Params) != "" {
		return nil, false
	}
	outcome.Certificate.Method = "function-algebra-components-numeric-radicals"
	outcome.Certificate.Reason += "; the components were found with the numeric radicals of the integrand as free parameters and integrated with the radicals themselves"
	return outcome, true
}

// componentAnswerForFreeConstants integrates one component with the parameters of values still free and writes the constants
// back into the answer: sqrt(x^2+1)/(x+a) takes the core milliseconds and sqrt(x^2+1)/(x+sqrt(2)) half a minute. Only an
// elementary antiderivative counts. It is an identity in the parameters wherever it is defined, so it must not divide by a
// constant that is 0 at values, and it must pass the complex AD check against component, the integrand with the constants.
func componentAnswerForFreeConstants(free ast.Expr, component, variable string, values map[string]ast.Expr, params []string, opts *IntegrateOptions, tracers []Tracer) (string, *IntegrationOutcome, bool) {
	if len(values) == 0 {
		return "", nil, false
	}
	freeOpts := *opts
	freeOpts.Params = append([]string(nil), opts.Params...)
	for name := range values {
		freeOpts.Params = append(freeOpts.Params, name)
	}
	sort.Strings(freeOpts.Params)
	sub, err := IntegrateExpr(strings.TrimSpace(formatExpr(free)), variable, &freeOpts, tracers...)
	if err != nil || sub == nil || sub.Status != IntegrationStatusSuccess || sub.Semantics != IntegrationSemanticProvedElementary {
		return "", nil, false
	}
	answer, errs := parser.Parse(sub.Formatted)
	if len(errs) > 0 || answer == nil {
		return "", nil, false
	}
	for name, value := range values {
		answer = substituteSymbolAST(answer, name, value)
	}
	got := strings.TrimSpace(formatExpr(answer))
	if _, degenerate := radicalRelationDefect(got, variable, params); got == "" || degenerate || textDividesByZeroConstant(got) != "" ||
		!radicalTransportVerifies(got, component, variable, radicalTransportBindings(params)) {
		return "", nil, false
	}
	return got, sub, true
}

// parametrizeNumericRadicals writes every square root of c*Q^2 in e as sqrt(c*Q^2) and replaces the numeric radicals of e
// by fresh parameters. It reports false when no such Q has a numeric radical: then there is nothing integrateOverRadicalComponents
// has not seen.
func parametrizeNumericRadicals(e ast.Expr, variable string, params []string) (ast.Expr, map[string]ast.Expr, bool) {
	if !containsNumericRadical(e) {
		return nil, nil, false
	}
	found := false
	squares := mapRadicands(e, variable, func(radicand ast.Expr, q int64) ast.Expr {
		if q != 2 || !containsNumericRadical(radicand) || containsRadicalOfVariable(radicand, variable) {
			return radicand
		}
		if _, ok := constantTimesPerfectPower(radicand, variable, q); ok {
			found = true
			return radicand
		}
		scale, root, ok := perfectPowerWithScale(radicand, variable, params, q)
		if !ok {
			return radicand
		}
		found = true
		square := ast.Expr(ast.NewPower(root, ast.NewNumberLiteral(big.NewRat(q, 1))))
		if r, isRat := evalNumericRationalConstant(scale); isRat && r.Cmp(big.NewRat(1, 1)) == 0 {
			return square
		}
		return ast.NewMul(scale, square)
	})
	if !found {
		return nil, nil, false
	}
	taken := map[string]bool{variable: true}
	for _, p := range params {
		taken[p] = true
	}
	collectSymbolNames(e, taken)
	image, radicals := replaceNumericRadicals(squares, taken)
	return image, radicals, true
}

// replaceNumericRadicals replaces every numeric radical of e by a parameter with a name that is not taken, equal spellings
// by the same one, and returns the radicals by parameter.
func replaceNumericRadicals(e ast.Expr, taken map[string]bool) (ast.Expr, map[string]ast.Expr) {
	nameOf := map[string]string{}
	radicals := map[string]ast.Expr{}
	var replace func(ast.Expr) ast.Expr
	replace = func(n ast.Expr) ast.Expr {
		if !isNumericRadical(n) {
			return mapChildren(n, replace)
		}
		text := formatExpr(n)
		if nameOf[text] == "" {
			nameOf[text] = freshParameterName(taken)
			radicals[nameOf[text]] = n
		}
		return ast.NewVariable(nameOf[text])
	}
	return replace(e), radicals
}

// isNumericRadical reports sqrt(r), cbrt(r) or a fractional power of r, r without symbols.
func isNumericRadical(e ast.Expr) bool {
	var radicand ast.Expr
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || !(strings.EqualFold(n.Callee.Name, "sqrt") || strings.EqualFold(n.Callee.Name, "cbrt")) {
			return false
		}
		radicand = n.Args[0]
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow || !isFractionalPowerExponent(n.Right) {
			return false
		}
		radicand = n.Left
	default:
		return false
	}
	names := map[string]bool{}
	collectSymbolNames(radicand, names)
	return len(names) == 0
}

// containsNumericRadical reports a numeric radical in e.
func containsNumericRadical(e ast.Expr) bool {
	if isNumericRadical(e) {
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return containsNumericRadical(n.Expr)
	case *ast.BinaryExpr:
		return containsNumericRadical(n.Left) || containsNumericRadical(n.Right)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if containsNumericRadical(a) {
				return true
			}
		}
	}
	return false
}

// mapChildren rebuilds e with f applied to its children.
func mapChildren(e ast.Expr, f func(ast.Expr) ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: f(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: f(n.Left), Right: f(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = f(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// mapRadicands applies f to the radicand, with its root index, of every radical of the variable in e.
func mapRadicands(e ast.Expr, variable string, f func(radicand ast.Expr, q int64) ast.Expr) ast.Expr {
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		radicand, _, q, _, isRadical := radicalOfVariable(n, variable)
		if !isRadical {
			return mapChildren(n, walk)
		}
		inner := f(walk(radicand), q)
		if power, ok := n.(*ast.BinaryExpr); ok {
			return &ast.BinaryExpr{Op: power.Op, Left: inner, Right: power.Right}
		}
		call := n.(*ast.CallExpr)
		return &ast.CallExpr{Callee: call.Callee, Args: []ast.Expr{inner}}
	}
	return walk(e)
}
