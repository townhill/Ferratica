package polynomial

// Reserved symbol names (Ferratica-nrent).
//
// THE DEFECT. The integrator introduces variables of its own and recognizes some of them BY NAME:
//
//   - z, z1, z2, ...: the bound variable of a root sum Σ_{z: P(z) = 0} c(z)*log(v). The rational
//     base case picks it with generateUniqueVarName(num, den, "z"), the algebraic core uses a fixed
//     "z" in several places, and the verifier and the formatter find it again with isZVariable /
//     findZVariable, i.e. by the spelling z or z<digits>.
//   - t1, y1, u1, c1, s1, w1, a1, i1, C1, ...: FieldBuilder.NextVarName(prefix) is prefix + counter,
//     with no look at the symbols of the expression being built.
//
// A symbol of the REQUEST with one of these names is therefore captured. Measured on the base:
// 1/(x^3+z) dx (a rational integrand with a parameter called z) returned no answer, because the
// check of its own correct result read the parameter as a root variable; 1/(x*(z+b*x)^(1/3)) dx
// printed Σ_{z: -z*z^3 + 1 = 0} z*log(cbrt(x*b + z) - 1 / z), a sum over z^4 = 1 instead of over
// z0*w^3 = 1; 1/(x*(y1+b*x)^(1/3)) dx failed in the integral basis; and 1/(z*(a+b*z)^(1/3)) dz
// failed its own exact log-part check.
//
// THE FIX IS ALPHA-RENAMING AT THE BOUNDARY, in IntegrateExpr, not a hunt through every site that
// spells a name. A symbol of the request (the variable, a declared parameter, a free symbol of the
// integrand) whose name has a reserved shape is replaced by a fresh ALIAS before anything else
// runs, and the outcome is renamed back. Renaming a symbol consistently is an isomorphism of
// differential fields, so the integral of the renamed integrand, renamed back, is the integral.
//
// Inside the renamed request no symbol of the user has a reserved-shaped name, so every
// reserved-shaped name in the ANSWER is the integrator's own (a bound root variable). On the way
// back, such a name that coincides with one of the user's ORIGINAL names is first renamed away
// (to w when that is free, as rootSumBoundVariable does), and only then are the aliases restored.
// That is what turns the base's Σ_{z: -z*z^3 + 1 = 0} into Σ_{w: -z*w^3 + 1 = 0} z... rather than
// printing the capture again.
//
// WHAT IS NOT RESERVED. The bare letters t, y, u, c, s, w, a, i, C are ordinary names (the builder
// always appends a counter), and the genus-0 charts of the algebraic core choose their parameter
// fresh against the integrand (algebraic.parameterizationUsedNames). Only bare z is reserved
// without digits.
//
// WHAT IS RENAMED BACK. Formatted, Expr, Variable, the certificate's texts, the trace texts and
// the assumption texts. ExactResult keeps the aliased internal objects: it is the integrator's
// own representation of the renamed problem and has no user-facing spelling.
//
// A DECLARED PARAMETER NAMED e (Ferratica-uzrxh). The builder reads the bare symbol e as
// Euler's number (builder.go buildSymbol: "const:e"), and the numeric evaluators pin it to math.E.
// RUBI's parametric suites declare e as an ordinary parameter ((d+e*x)^m), and the harness passes
// it in the parameter list. Routes that build the field from opts.Params treat it as a free
// constant, but every helper that recomputes the parameters from the expression text
// (radicalTransportParams, collectFreeParams, the complex-AD refuter) drops e as a constant, so
// the radicand d+e*x is "not a rational function of x and the parameters" to the square-class
// solver, the function-algebra component route (8p61) and the radical branch transport (d0i8,
// mx1l) decline, and the row reads Undecided while the same request with e renamed to f integrates
// in a fraction of a second (RUBI 1.2.1.2: sqrt(d+e*x)*sqrt(a^2+2*a*b*x+b^2*x^2),
// 1/(sqrt(d+e*x)*sqrt(d^2-e^2*x^2)), 1/((d+e*x)^2*(a^2+2*a*b*x+b^2*x^2)^(3/2)); the earlier
// instances are Ferratica-wdpi and -422jc). A DECLARED parameter is by definition a free
// constant, D(e) = 0 with no relation to exp, so renaming it is the same alpha-renaming as above
// (an isomorphism of differential fields): when the caller's parameter list names e, the request
// is integrated under the alias ee and renamed back. A request that does not declare e keeps the
// builder's reading of e as Euler's number, so e^x and log(e) are untouched.
//
// The RUBI corpus spells BOTH meanings with the same letter and declares every symbol: 2337 rows
// write Euler's number as e^(...) (e^(x^3)*x^2, e^(1/t), e^t*log(1+t), Apostol's and the
// exponential sections), the parametric sections use e as a free constant ((d+e*x)^m), and 54
// rows use both, e^(e*(c+d*x)^3)*(a+b*x) for one. RUBI's own files keep them apart: %e and e in
// Maxima syntax, E and e in Mathematica's; rubi_convert.py writes both as e. A declared e is therefore aliased only when the request never uses it as the
// base of a power whose exponent depends on the integration variable
// (symbolIsVariableExponentBase): e^(f(x)) is a hyperexponential carrier and keeps the builder's
// reading of e as Euler's number, e^2*x^2 and d+e*x are the parameter. A request that uses both
// spellings keeps Euler's number, the reading every route had before.
//
// E, Pi AND PI (Ferratica-mfkxx). The builder reads only e and pi as the numbers (buildSymbol compares the
// case), so these spellings are free symbols. The numeric evaluators and limitPiMultiple compare names without the case
// and read the numbers. One request then held two meanings of one symbol: exp(x^2)*(2*x+sin(PI)) was answered exp(x^2),
// with sin(PI) = 0, and "verified" by an evaluator that made the same mistake. They are free symbols throughout the
// request once an alias stands for them (needsAlias), whether they are declared or not.

import (
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"

	"ferratica/ast"
	"ferratica/parser"
)

// reservedNamePrefixes are the first letters of the names the integrator generates, in lower
// case: the root-sum variable (z) and every prefix FieldBuilder.NextVarName is called with
// (a, c and C, i, s, t, u, w, y).
const reservedNamePrefixes = "aciustwyz"

// isReservedSymbolName reports whether name has the shape of a name the integrator generates:
// the bare root variable z, or one reserved prefix letter followed by digits only. The letter is
// compared without regard to case, because the integrator's own symbol tables compare names that
// way in places (rootSumBoundVariable) and the builder generates both c1 and C1.
func isReservedSymbolName(name string) bool {
	if name == "z" || name == "Z" {
		return true
	}
	if len(name) < 2 || !strings.ContainsRune(reservedNamePrefixes, unicode.ToLower(rune(name[0]))) {
		return false
	}
	for i := 1; i < len(name); i++ {
		if name[i] < '0' || name[i] > '9' {
			return false
		}
	}
	return true
}

// isEulerSymbolName reports the spelling the builder reads as Euler's number (buildSymbol's
// "const:e" case matches the bare lower-case e exactly; E is an ordinary symbol).
func isEulerSymbolName(name string) bool {
	return name == "e"
}

// needsAlias reports a name that something in the integrator would read as more than a symbol of the request: a name with
// a reserved shape, or a spelling of e or pi that only the evaluators read as the number.
func needsAlias(name string) bool {
	if isReservedSymbolName(name) {
		return true
	}
	_, freeForBuilder := builderFreeSymbolName(name)
	return freeForBuilder
}

// symbolIsVariableExponentBase reports whether the symbol name occurs in expr as the base of a
// power whose exponent depends on variable: e^(x^3), e^(1/t), e^(a*x). Such a use is Euler's
// number spelled as RUBI spells it (see the header); e^2 or e*x is not.
func symbolIsVariableExponentBase(expr ast.Expr, name, variable string) bool {
	found := false
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == name && containsVariable(n.Right, variable) {
					found = true
					return
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	return found
}

// reservedSymbolAliasing is one request's renaming: the aliased request and the maps to undo it.
type reservedSymbolAliasing struct {
	expr, variable string
	params         []string
	// toAlias maps a user's reserved-shaped name to its alias; toOriginal is the inverse.
	toAlias, toOriginal map[string]string
	// userNames are all symbol names of the original request (reserved-shaped or not).
	userNames map[string]bool
}

// newReservedSymbolAliasing returns the aliased request, or ok = false when the request has no
// reserved-shaped symbol (the overwhelming majority: nothing is renamed and nothing is copied) or
// cannot be parsed (the pipeline reports that itself).
func newReservedSymbolAliasing(expr, variable string, params []string) (*reservedSymbolAliasing, bool) {
	needs := needsAlias(variable)
	declaredEuler := map[string]bool{}
	for _, p := range params {
		needs = needs || needsAlias(p)
		if isEulerSymbolName(p) {
			// A declared parameter spelled like Euler's constant (see the header): aliased so
			// that no helper reads it as the constant.
			declaredEuler[p] = true
			needs = true
		}
	}
	if !needs && !exprTextMayHoldReservedName(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	for name := range declaredEuler {
		if symbolIsVariableExponentBase(parsed, name, variable) {
			// e^(f(x)): Euler's number spelled the corpus way (see the header); not aliased.
			delete(declaredEuler, name)
		}
	}
	if len(declaredEuler) == 0 {
		needs = needsAlias(variable)
		for _, p := range params {
			needs = needs || needsAlias(p)
		}
		if !needs && !exprTextMayHoldReservedName(expr) {
			return nil, false
		}
	}
	userNames := map[string]bool{}
	collectSymbolNames(parsed, userNames)
	if variable != "" {
		userNames[variable] = true
	}
	for _, p := range params {
		if p != "" {
			userNames[p] = true
		}
	}
	a := &reservedSymbolAliasing{
		toAlias:    map[string]string{},
		toOriginal: map[string]string{},
		userNames:  userNames,
	}
	// Function names are not symbols, but an alias must not shadow one either.
	taken := map[string]bool{}
	for name := range userNames {
		taken[name] = true
	}
	collectCallNames(parsed, taken)
	for _, name := range sortedStringKeys(userNames) {
		if !needsAlias(name) && !declaredEuler[name] {
			continue
		}
		// Double the prefix letter until the name is new: z -> zz, y1 -> yy1. The alias has no
		// reserved shape (its second character is a letter), and it sorts where the original
		// did relative to every name that does not share its first letter.
		alias := name
		for {
			alias = alias[:1] + alias
			if !taken[alias] {
				break
			}
		}
		taken[alias] = true
		a.toAlias[name] = alias
		a.toOriginal[alias] = name
	}
	if len(a.toAlias) == 0 {
		return nil, false
	}
	// Rename in the TEXT, so that the request reaches the pipeline spelled as the user wrote it
	// apart from the names, and check the result against the parse tree: the renamed text must
	// have exactly the renamed symbols. If the text scan and the parser disagree about what an
	// identifier is, rename the parse tree instead; if that does not check either, do not alias.
	want := map[string]bool{}
	collectSymbolNames(parsed, want)
	for name, alias := range a.toAlias {
		if want[name] {
			delete(want, name)
			want[alias] = true
		}
	}
	a.expr = renameSymbolIdentifiers(expr, a.toAlias)
	if !exprHasExactlySymbols(a.expr, want) {
		renamed := parsed
		for name, alias := range a.toAlias {
			renamed = substituteSymbolAST(renamed, name, &ast.Symbol{Name: alias})
		}
		a.expr = formatExpr(renamed)
		if !exprHasExactlySymbols(a.expr, want) {
			return nil, false
		}
	}
	a.variable = variable
	if alias, ok := a.toAlias[variable]; ok {
		a.variable = alias
	}
	a.params = make([]string, len(params))
	for i, p := range params {
		a.params[i] = p
		if alias, ok := a.toAlias[p]; ok {
			a.params[i] = alias
		}
	}
	return a, true
}

// exprTextMayHoldReservedName is a cheap pre-filter: it reports whether some identifier of the
// text needs an alias, so that the ordinary request is not parsed a second time.
func exprTextMayHoldReservedName(s string) bool {
	found := false
	scanIdentifiers(s, func(ident string, _ bool) string {
		if needsAlias(ident) {
			found = true
		}
		return ident
	})
	return found
}

// restoreOutcome renames an outcome of the aliased request back into the user's names.
func (a *reservedSymbolAliasing) restoreOutcome(outcome *IntegrationOutcome, expr, variable string) *IntegrationOutcome {
	if outcome == nil {
		return nil
	}
	texts := []*string{&outcome.Formatted}
	if c := outcome.Certificate; c != nil {
		texts = append(texts, &c.Reason)
		if v := c.Verification; v != nil {
			texts = append(texts, &v.Details)
		}
	}
	for i := range outcome.Trace {
		e := &outcome.Trace[i]
		texts = append(texts, &e.Title, &e.Description, &e.Formula, &e.Message)
	}
	for i := range outcome.Assumptions {
		texts = append(texts, &outcome.Assumptions[i].Text)
	}

	// Every reserved-shaped identifier of the aliased answer is the integrator's own. One that
	// coincides with a user's ORIGINAL name would be captured by the restoration below, so it is
	// renamed away first: to w when that is free, else <name>1, <name>2, ...
	present := map[string]bool{}
	for _, t := range texts {
		scanIdentifiers(*t, func(ident string, _ bool) string {
			present[ident] = true
			return ident
		})
	}
	taken := map[string]bool{}
	for name := range a.userNames {
		taken[strings.ToLower(name)] = true
	}
	for name := range present {
		taken[strings.ToLower(name)] = true
	}
	for alias := range a.toOriginal {
		taken[strings.ToLower(alias)] = true
	}
	away := map[string]string{}
	for _, name := range sortedStringKeys(present) {
		if !isReservedSymbolName(name) || !a.userNames[name] {
			continue
		}
		fresh := pickRootSumName(taken, name)
		taken[strings.ToLower(fresh)] = true
		away[name] = fresh
	}
	for _, t := range texts {
		s := *t
		if len(away) > 0 {
			s = renameAllIdentifiers(s, away)
		}
		*t = renameAllIdentifiers(s, a.toOriginal)
	}
	outcome.Expr = expr
	outcome.Variable = variable
	return a.recertifyRenamedSpecialFunction(outcome, expr, variable)
}

// restoredError is an error of the aliased request with the user's names in its text.
type restoredError struct {
	text  string
	cause error
}

func (e restoredError) Error() string { return e.text }
func (e restoredError) Unwrap() error { return e.cause }

func (a *reservedSymbolAliasing) restoreError(err error) error {
	if err == nil {
		return nil
	}
	return restoredError{renameAllIdentifiers(err.Error(), a.toOriginal), err}
}

// eulerAlias returns the alias of a declared parameter named like Euler's constant, or "".
func (a *reservedSymbolAliasing) eulerAlias() string {
	for original, alias := range a.toAlias {
		if isEulerSymbolName(original) {
			return alias
		}
	}
	return ""
}

// certifiesWithEulerRestored reports whether a candidate certifies on the text the caller of an aliased request
// receives: the alias of e renamed back to e, which the numeric evaluators read as Euler's number (see
// recertifyRenamedSpecialFunction). Without an alias, or when the candidate does not mention it, it is true.
func certifiesWithEulerRestored(expr, candidate, variable, alias string) bool {
	if alias == "" || !strings.Contains(expr+candidate, alias) {
		return true
	}
	back := map[string]string{alias: "e"}
	return verifyHypergeometricAnswerByComplexAD(renameAllIdentifiers(expr, back), renameAllIdentifiers(candidate, back), variable).Certifies()
}

// recertifyRenamedSpecialFunction re-runs the complex-AD certificate of a special-function answer on the text
// the caller receives, against the integrand as the caller wrote it. A route certifies inside the aliased
// request, where a declared parameter e is the free parameter ee (sampled from the parameter table, and
// varied); the caller's text has e again, which every numeric evaluator reads as Euler's number, so it is a
// DIFFERENT function of the remaining parameters, with a different parameter table. An answer that the
// certificate no longer confirms there is withheld (Undecided), never returned unconfirmed.
func (a *reservedSymbolAliasing) recertifyRenamedSpecialFunction(outcome *IntegrationOutcome, expr, variable string) *IntegrationOutcome {
	renamedEuler := false
	for _, original := range a.toOriginal {
		if isEulerSymbolName(original) {
			renamedEuler = true
		}
	}
	if !renamedEuler || outcome.Status != IntegrationStatusSuccess {
		return outcome
	}
	if !strings.Contains(outcome.Formatted, "AppellF1(") && !strings.Contains(outcome.Formatted, "Hypergeometric2F1(") &&
		!strings.Contains(outcome.Formatted, "elliptic_") {
		return outcome
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, outcome.Formatted, variable)
	if ver.Certifies() {
		if outcome.Certificate != nil {
			outcome.Certificate.Verification = ver
			outcome.Certificate.Verified = ver.Certifies()
		}
		return outcome
	}
	withheld := &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Status:    IntegrationStatusUnsupported,
		Formatted: UndecidedIntegralText,
	}
	withheld.Semantics = classifyIntegrationOutcomeSemantics(withheld)
	return withheld
}

// renameSymbolIdentifiers renames identifiers of s that are SYMBOLS (not followed by an opening
// parenthesis, which would make them function names) according to m. It works on the text, not on
// a re-printed parse tree, so the request reaches the pipeline spelled exactly as the user wrote
// it apart from the names.
func renameSymbolIdentifiers(s string, m map[string]string) string {
	return scanIdentifiers(s, func(ident string, isCall bool) string {
		if isCall {
			return ident
		}
		if to, ok := m[ident]; ok {
			return to
		}
		return ident
	})
}

// renameAllIdentifiers renames every identifier of s that is a key of m, function names included
// (m holds only names that are not function names).
func renameAllIdentifiers(s string, m map[string]string) string {
	if len(m) == 0 || s == "" {
		return s
	}
	return scanIdentifiers(s, func(ident string, _ bool) string {
		if to, ok := m[ident]; ok {
			return to
		}
		return ident
	})
}

// scanIdentifiers copies s, passing every maximal identifier (a letter or underscore followed by
// letters, digits and underscores) through f. isCall reports whether the identifier is followed,
// after optional spaces, by an opening parenthesis. A run that starts with a digit is a number
// (2e5, 3x is not produced by the printer) and is copied as it is.
func scanIdentifiers(s string, f func(ident string, isCall bool) string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); {
		r, size := utf8.DecodeRuneInString(s[i:])
		if !(r == '_' || unicode.IsLetter(r)) {
			if unicode.IsDigit(r) || r == '.' {
				// Copy the whole numeric literal, including an exponent's letter.
				j := i
				for j < len(s) {
					q, qs := utf8.DecodeRuneInString(s[j:])
					if !(unicode.IsDigit(q) || q == '.' || q == '_' || unicode.IsLetter(q)) {
						break
					}
					j += qs
				}
				b.WriteString(s[i:j])
				i = j
				continue
			}
			b.WriteString(s[i : i+size])
			i += size
			continue
		}
		j := i
		for j < len(s) {
			q, qs := utf8.DecodeRuneInString(s[j:])
			if !(q == '_' || unicode.IsLetter(q) || unicode.IsDigit(q)) {
				break
			}
			j += qs
		}
		k := j
		for k < len(s) && s[k] == ' ' {
			k++
		}
		b.WriteString(f(s[i:j], k < len(s) && s[k] == '('))
		i = j
	}
	return b.String()
}

// collectCallNames adds the names of the functions called in expr.
func collectCallNames(expr ast.Expr, out map[string]bool) {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && e.Callee.Name != "" {
			out[e.Callee.Name] = true
		}
		for _, a := range e.Args {
			collectCallNames(a, out)
		}
	case *ast.BinaryExpr:
		collectCallNames(e.Left, out)
		collectCallNames(e.Right, out)
	case *ast.UnaryExpr:
		collectCallNames(e.Expr, out)
	}
}

// exprHasExactlySymbols reports whether text parses and its symbols are exactly want.
func exprHasExactlySymbols(text string, want map[string]bool) bool {
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	got := map[string]bool{}
	collectSymbolNames(parsed, got)
	if len(got) != len(want) {
		return false
	}
	for name := range got {
		if !want[name] {
			return false
		}
	}
	return true
}

func sortedStringKeys(m map[string]bool) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}
