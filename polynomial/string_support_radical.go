package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// NOTE: This file contains the legacy integrate-string implementation and helper
// routines that are still used by some legacy matchers. The current, supported
// entrypoints live in `polynomial/integrate_string.go`.

// IntegrateString parses an expression string and integrates it with respect to the given variable.
// Returns the result as a formatted string suitable for display.
//
// This function automatically handles function calls like sqrt(), exp(), and log()
// by dynamically constructing the appropriate field extensions.
//
// An optional Tracer can be passed to capture the integration steps for educational purposes.
//
// Example:
//
//	result, err := IntegrateString("x^7/(x^4+1)", "x")
//	// result: "(1/4)*x^4 + (-1/4)*log(x^4 + 1)"
//
//	result, err := IntegrateString("1/(x*log(x))", "x")
//	// result: "log(log(x))"
//
//	// With tracing:
//	tracer := NewConsoleTracer()
//	result, err := IntegrateString("x^2", "x", tracer)

func lcmInt(a, b int) int {
	if a == 0 || b == 0 {
		return 0
	}
	g := gcdInt(a, b)
	return (a / g) * b
}

func tryIntegrateLCMRadicalBaseVar(parsed ast.Expr, baseVar string) (string, bool) {
	if parsed == nil || baseVar == "" {
		return "", false
	}

	denoms := map[int]bool{}
	if !collectBaseVarRadicalDenominators(parsed, baseVar, denoms) {
		return "", false
	}
	if len(denoms) == 0 {
		return "", false
	}
	if len(denoms) == 1 {
		// The general LCM substitution is also exact for a single radical index. A lone
		// SQUARE root stays excluded to avoid perturbing the many existing sqrt-only output
		// shapes; any single higher index (cube roots, sixth roots from x^(7/6) or
		// (x^5)^(1/6), ...) takes this route — without it those integrands fall into the
		// algebraic integrator over y^q = x^k, whose degree-q*k Rothstein-Trager residue
		// polynomials exceed the van Hoeij recombination budget (e.g. x^(7/6)/(x^5-1):
		// degree-30 residue polynomial, 30 modular factors) and the integral was wrongly
		// reported non-elementary after the bounded-LLL guard tripped.
		for d := range denoms {
			if d == 2 {
				return "", false
			}
		}
	}

	n := 1
	for d := range denoms {
		n = lcmInt(n, d)
	}
	if n <= 1 {
		return "", false
	}

	// Trager Appendix A.1 (page 287): a compositum of simple radical extensions
	// can be reduced termwise to a simple radical extension of degree at most the
	// least common multiple of the radical indices. For base-variable radicals
	// x^(p/q), the concrete reduction is x = u^n with n = lcm(q_i), which turns
	// the mixed-radical family into an exact rational integrand in u.
	//
	// Build the substituted integrand in a fresh base variable.
	uVar := chooseFreshAuxVar(parsed, "u")
	repl := rewriteBaseVarRadicalsToLCM(parsed, baseVar, uVar, n)
	if repl == nil {
		return "", false
	}

	// dx = n*u^(n-1) du
	nLit := ast.NewNumberLiteral(big.NewRat(int64(n), 1))
	uPow := ast.NewPower(ast.NewVariable(uVar), ast.NewNumberLiteral(big.NewRat(int64(n-1), 1)))
	jac := ast.NewMul(nLit, uPow)
	integrandU := ast.NewMul(jac, repl)
	integrandUStr := formatExpr(integrandU)
	if integrandUStr == "" {
		return "", false
	}

	builder := NewFieldBuilder(uVar)
	fNum, fDen, err := builder.BuildFraction(integrandU)
	if err != nil {
		return "", false
	}
	if out, ok := tryIntegrateSquarefreeRationalSymbolicSumHighDegree(fNum, fDen, uVar, baseVar); ok {
		out = backSubstituteLCMAuxVarString(out, uVar, baseVar, n)
		if strings.TrimSpace(out) == "" {
			return "", false
		}
		return normalizeKeptPatternResult(out), true
	}
	result, err := Integrate(fNum, fDen, builder.Field)
	if err != nil {
		return "", false
	}
	if result == nil {
		return "", false
	}
	// Inner evidence (Ferratica-23vv): the u-space answer is accepted only if the in-field
	// differentiation check ran and passed; an inconclusive inner result declines the route.
	if result.IsElementary {
		if ok, _ := innerCoreResultEvidence(result, fNum, fDen, builder.Field); !ok {
			return "", false
		}
	}
	if !result.IsElementary {
		// The non-elementary verdict is a COMPLETE decision only when the substituted
		// integrand is a genuine rational function of u (the substitution is an exact change
		// of variables, and rational integration is a decision procedure). When transcendental
		// or residual-radical constructs survive the substitution (log(u^n), exp(-u^n), ...),
		// claiming the verdict here would preempt later layers — e.g. the incomplete-gamma
		// special-function fallback for x^(p/q)*exp(-x) — so decline instead and let the
		// pipeline decide.
		if exprIsRationalInVar(repl, uVar) {
			return "Non-elementary integral", true
		}
		return "", false
	}
	antiU := FormatIntegrationResult(result, uVar)
	if antiU == "" {
		return "", false
	}
	// The result is printed over the builder's tower: log(x)^3/x^(7/3) arrives as a polynomial in the
	// log generator t1 = log(u^3). Render every generator as what it denotes before the u -> x^(1/n)
	// back-substitution, and decline if any generator name survives (Ferratica-3se7n: the
	// answer used to ship with a bare t1).
	antiU, ok := restoreTowerGeneratorsInResult(antiU, builder)
	if !ok {
		return "", false
	}

	antiAst, errs := parser.Parse(antiU)
	if len(errs) > 0 || antiAst == nil {
		// Exact rational integration can legitimately format logarithmic parts in the
		// symbolic root-sum Σ_{z:P(z)=0} form, which the parser does not round-trip.
		// Preserve those exact outputs by doing a token-safe u -> x^(1/n)
		// back-substitution at the string layer instead of falling through to the
		// full coupled-radical path.
		out := backSubstituteLCMAuxVarString(antiU, uVar, baseVar, n)
		if strings.TrimSpace(out) == "" {
			return "", false
		}
		return normalizeKeptPatternResult(out), true
	}

	// Substitute u -> x^(1/n)
	uSub := ast.NewPower(ast.NewVariable(baseVar), ast.NewNumberLiteral(big.NewRat(1, int64(n))))
	antiX := substituteSymbolAST(antiAst, uVar, uSub)
	antiX = rewriteNestedRationalPowers(antiX)
	antiX = rewriteSameBaseRationalPowerProducts(antiX)
	antiX = rewriteHalfPowersToSqrtAST(antiX)
	antiX = rewriteThirdPowersToCbrtAST(antiX)
	out := formatExpr(antiX)
	if out == "" {
		return "", false
	}
	return normalizeKeptPatternResult(out), true
}

// restoreTowerGeneratorsInResult renders raw, a FormatIntegrationResult string over builder's tower,
// with every tower generator replaced by the expression it stands for (t1 -> log(u^3), y1 -> u^(1/2), ...)
// through FieldBuilder.FormatWithSubstitution, the same step FinalizeOutput applies on the main pipeline.
// ok is false when a generator name of the tower is still present afterwards (a generator with no
// recorded meaning, or one the substitution cannot reach): the caller must DECLINE rather than ship an
// answer that mentions a symbol the user never wrote (Ferratica-3se7n). Declining is not a
// verdict about the integrand.
func restoreTowerGeneratorsInResult(raw string, builder *FieldBuilder) (string, bool) {
	if builder == nil {
		return raw, true
	}
	out := builder.FormatWithSubstitution(raw)
	names := map[string]bool{}
	for name := range builder.VarToExpr {
		names[name] = true
	}
	if builder.Field != nil {
		for _, ext := range builder.Field.Extensions {
			if ext != nil && ext.Var != "" {
				names[ext.Var] = true
			}
		}
	}
	baseVar := ""
	if builder.Field != nil {
		baseVar = builder.Field.BaseVar
	}
	for name := range names {
		if name == "" || name == baseVar {
			continue
		}
		for i := 0; i+len(name) <= len(out); i++ {
			if strings.HasPrefix(out[i:], name) && isTokenBoundary(out, i-1) && isTokenBoundary(out, i+len(name)) {
				return raw, false
			}
		}
	}
	return out, true
}

type affineRadicalLinearForm struct {
	a *big.Rat // constant term
	b *big.Rat // coefficient of the integration variable
}

func tryIntegrateAffineRadicalQuotientLCM(parsed ast.Expr, baseVar string) (string, bool) {
	if parsed == nil || baseVar == "" {
		return "", false
	}

	forms, denoms, ok := collectAffineRadicalQuotientData(parsed, baseVar)
	if !ok || len(forms) != 2 || len(denoms) == 0 {
		return "", false
	}
	n := 1
	for d := range denoms {
		n = lcmInt(n, d)
	}
	if n <= 1 {
		return "", false
	}

	// Try both orientations t=(B/A)^(1/n) and t=(A/B)^(1/n). Either is exact;
	// one may produce a simpler rational function after cancellation.
	if out, ok := integrateAffineRadicalQuotientLCMWithOrientation(parsed, baseVar, forms[0], forms[1], n); ok {
		return out, true
	}
	return integrateAffineRadicalQuotientLCMWithOrientation(parsed, baseVar, forms[1], forms[0], n)
}

func integrateAffineRadicalQuotientLCMWithOrientation(parsed ast.Expr, baseVar string, aForm, bForm affineRadicalLinearForm, n int) (string, bool) {
	det := new(big.Rat).Sub(new(big.Rat).Mul(aForm.a, bForm.b), new(big.Rat).Mul(aForm.b, bForm.a))
	if det.Sign() == 0 {
		return "", false
	}

	tVar := chooseFreshAuxVar(parsed, "t")
	yVar := chooseFreshAuxVar(ast.NewMul(parsed, ast.NewVariable(tVar)), "y")
	xSub := affineRadicalQuotientXSubstitution(tVar, n, aForm, bForm)
	rewritten, ok := rewriteAffineRadicalsToQuotientLCM(parsed, baseVar, tVar, yVar, n, aForm, bForm, xSub)
	if !ok || rewritten == nil {
		return "", false
	}

	jac := affineRadicalQuotientJacobian(tVar, n, aForm, bForm)
	transformed := rewriteNeutralElements(ast.NewMul(jac, rewritten))

	builder := NewFieldBuilder(tVar)
	fNum, fDen, err := builder.BuildFraction(transformed)
	if err != nil || fNum == nil || fDen == nil || fDen.IsZero() {
		return "", false
	}
	rf, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || rf == nil || rf.IsZero() {
		return "", false
	}
	if rationalFuncDependsOnVar(rf, yVar) {
		return "", false
	}

	numT, err := polyMVToPolyOverFieldByVar(rf.Num, tVar)
	if err != nil {
		return "", false
	}
	denT, err := polyMVToPolyOverFieldByVar(rf.Den, tVar)
	if err != nil || denT == nil || denT.IsZero() {
		return "", false
	}

	if out, ok := tryIntegrateSquarefreeRationalSymbolicSumHighDegree(numT, denT, tVar, baseVar); ok {
		out = backSubstituteAffineQuotientAuxVarString(out, tVar, baseVar, n, aForm, bForm)
		if strings.TrimSpace(out) == "" {
			return "", false
		}
		return normalizeKeptPatternResult(out), true
	}

	result, err := Integrate(numT, denT, builder.Field)
	if err != nil || result == nil || !result.IsElementary {
		return "", false
	}
	antiT := FormatIntegrationResult(result, tVar)
	if strings.TrimSpace(antiT) == "" {
		return "", false
	}
	antiT, okGen := restoreTowerGeneratorsInResult(antiT, builder)
	if !okGen {
		return "", false
	}
	antiAst, errs := parser.Parse(antiT)
	if len(errs) > 0 || antiAst == nil {
		out := backSubstituteAffineQuotientAuxVarString(antiT, tVar, baseVar, n, aForm, bForm)
		if strings.TrimSpace(out) == "" {
			return "", false
		}
		return normalizeKeptPatternResult(out), true
	}

	antiX := substituteRadicalQuotientPowers(antiAst, tVar, n, affineLinearFormAST(aForm, baseVar), affineLinearFormAST(bForm, baseVar))
	antiX = rewriteNestedRationalPowers(antiX)
	antiX = rewriteSameBaseRationalPowerProducts(antiX)
	antiX = rewriteHalfPowersToSqrtAST(antiX)
	antiX = rewriteThirdPowersToCbrtAST(antiX)
	out := formatExpr(rewriteNeutralElements(antiX))
	if strings.TrimSpace(out) == "" {
		return "", false
	}
	return normalizeKeptPatternResult(out), true
}

func collectAffineRadicalQuotientData(expr ast.Expr, variable string) ([]affineRadicalLinearForm, map[int]bool, bool) {
	denoms := map[int]bool{}
	forms := make([]affineRadicalLinearForm, 0, 2)
	addForm := func(f affineRadicalLinearForm) {
		for _, existing := range forms {
			if affineLinearFormsEqual(existing, f) {
				return
			}
		}
		forms = append(forms, f)
	}

	var walk func(ast.Expr) bool
	walk = func(e ast.Expr) bool {
		switch t := e.(type) {
		case nil, *ast.NumberLiteral, *ast.Symbol:
			return true
		case *ast.UnaryExpr:
			return walk(t.Expr)
		case *ast.CallExpr:
			name := ""
			if t.Callee != nil {
				name = strings.ToLower(t.Callee.Name)
			}
			if name == "sqrt" && len(t.Args) == 1 {
				if containsVariable(t.Args[0], variable) {
					f, ok := matchAffineRadicalLinearForm(t.Args[0], variable)
					if !ok {
						return false
					}
					addForm(f)
					denoms[2] = true
				}
				return true
			}
			for _, arg := range t.Args {
				if containsVariable(arg, variable) {
					return false
				}
			}
			return true
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				p, q, okExp := extractRationalLiteralExponent(t.Right)
				if okExp && q > 1 && p%q != 0 && containsVariable(t.Left, variable) {
					f, ok := matchAffineRadicalLinearForm(t.Left, variable)
					if !ok {
						return false
					}
					addForm(f)
					denoms[q] = true
					return true
				}
			}
			return walk(t.Left) && walk(t.Right)
		default:
			return !containsVariable(e, variable)
		}
	}
	if !walk(expr) || len(forms) != 2 {
		return nil, nil, false
	}
	det := new(big.Rat).Sub(new(big.Rat).Mul(forms[0].a, forms[1].b), new(big.Rat).Mul(forms[0].b, forms[1].a))
	if det.Sign() == 0 {
		return nil, nil, false
	}
	return forms, denoms, true
}

func matchAffineRadicalLinearForm(expr ast.Expr, variable string) (affineRadicalLinearForm, bool) {
	a, b, ok := affineLinearCoefficients(expr, variable)
	if !ok || b.Sign() == 0 {
		return affineRadicalLinearForm{}, false
	}
	return affineRadicalLinearForm{a: a, b: b}, true
}

func affineLinearCoefficients(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e == nil || e.Value == nil {
			return big.NewRat(0, 1), big.NewRat(0, 1), true
		}
		return new(big.Rat).Set(e.Value), big.NewRat(0, 1), true
	case *ast.Symbol:
		if e != nil && e.Name == variable {
			return big.NewRat(0, 1), big.NewRat(1, 1), true
		}
		return nil, nil, false
	case *ast.UnaryExpr:
		a, b, ok := affineLinearCoefficients(e.Expr, variable)
		if !ok {
			return nil, nil, false
		}
		if e.Op == ast.UnaryMinus {
			return new(big.Rat).Neg(a), new(big.Rat).Neg(b), true
		}
		return a, b, true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			la, lb, okL := affineLinearCoefficients(e.Left, variable)
			ra, rb, okR := affineLinearCoefficients(e.Right, variable)
			if !okL || !okR {
				return nil, nil, false
			}
			if e.Op == ast.BinarySub {
				ra = new(big.Rat).Neg(ra)
				rb = new(big.Rat).Neg(rb)
			}
			return new(big.Rat).Add(la, ra), new(big.Rat).Add(lb, rb), true
		case ast.BinaryMul:
			if c, ok := evalNumericRationalConstant(e.Left); ok && c != nil {
				a, b, ok := affineLinearCoefficients(e.Right, variable)
				if !ok {
					return nil, nil, false
				}
				return new(big.Rat).Mul(c, a), new(big.Rat).Mul(c, b), true
			}
			if c, ok := evalNumericRationalConstant(e.Right); ok && c != nil {
				a, b, ok := affineLinearCoefficients(e.Left, variable)
				if !ok {
					return nil, nil, false
				}
				return new(big.Rat).Mul(c, a), new(big.Rat).Mul(c, b), true
			}
		case ast.BinaryDiv:
			if c, ok := evalNumericRationalConstant(e.Right); ok && c != nil && c.Sign() != 0 {
				a, b, ok := affineLinearCoefficients(e.Left, variable)
				if !ok {
					return nil, nil, false
				}
				return new(big.Rat).Quo(a, c), new(big.Rat).Quo(b, c), true
			}
		}
	}
	return nil, nil, false
}

func affineLinearFormsEqual(a, b affineRadicalLinearForm) bool {
	return a.a.Cmp(b.a) == 0 && a.b.Cmp(b.b) == 0
}

func rewriteAffineRadicalsToQuotientLCM(expr ast.Expr, variable, tVar, yVar string, n int, aForm, bForm affineRadicalLinearForm, xSub ast.Expr) (ast.Expr, bool) {
	switch e := expr.(type) {
	case nil:
		return nil, false
	case *ast.Symbol:
		if e.Name == variable {
			return xSub, true
		}
		return expr, true
	case *ast.NumberLiteral:
		return expr, true
	case *ast.UnaryExpr:
		inner, ok := rewriteAffineRadicalsToQuotientLCM(e.Expr, variable, tVar, yVar, n, aForm, bForm, xSub)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	case *ast.CallExpr:
		name := ""
		if e.Callee != nil {
			name = strings.ToLower(e.Callee.Name)
		}
		if name == "sqrt" && len(e.Args) == 1 && containsVariable(e.Args[0], variable) {
			f, ok := matchAffineRadicalLinearForm(e.Args[0], variable)
			if !ok || n%2 != 0 {
				return nil, false
			}
			switch {
			case affineLinearFormsEqual(f, aForm):
				return affineRadicalQuotientPowerReplacement(tVar, yVar, n/2, false), true
			case affineLinearFormsEqual(f, bForm):
				return affineRadicalQuotientPowerReplacement(tVar, yVar, n/2, true), true
			default:
				return nil, false
			}
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			rewritten, ok := rewriteAffineRadicalsToQuotientLCM(arg, variable, tVar, yVar, n, aForm, bForm, xSub)
			if !ok {
				return nil, false
			}
			args[i] = rewritten
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}, true
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			if p, q, okExp := extractRationalLiteralExponent(e.Right); okExp && q > 0 && containsVariable(e.Left, variable) {
				f, ok := matchAffineRadicalLinearForm(e.Left, variable)
				if ok && n%q == 0 {
					k := p * (n / q)
					switch {
					case affineLinearFormsEqual(f, aForm):
						return affineRadicalQuotientPowerReplacement(tVar, yVar, k, false), true
					case affineLinearFormsEqual(f, bForm):
						return affineRadicalQuotientPowerReplacement(tVar, yVar, k, true), true
					}
				}
				if q > 1 && p%q != 0 {
					return nil, false
				}
			}
		}
		left, ok := rewriteAffineRadicalsToQuotientLCM(e.Left, variable, tVar, yVar, n, aForm, bForm, xSub)
		if !ok {
			return nil, false
		}
		right, ok := rewriteAffineRadicalsToQuotientLCM(e.Right, variable, tVar, yVar, n, aForm, bForm, xSub)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, true
	default:
		return expr, !containsVariable(expr, variable)
	}
}

func affineRadicalQuotientPowerReplacement(tVar, yVar string, power int, includeT bool) ast.Expr {
	yPow := intPowerExpr(ast.NewVariable(yVar), power)
	if !includeT {
		return yPow
	}
	tPow := intPowerExpr(ast.NewVariable(tVar), power)
	if yPow.IsOne() {
		return tPow
	}
	if tPow.IsOne() {
		return yPow
	}
	return ast.NewMul(tPow, yPow)
}

func intPowerExpr(base ast.Expr, power int) ast.Expr {
	if power == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if power == 1 {
		return base
	}
	return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(power), 1)))
}

func affineRadicalQuotientXSubstitution(tVar string, n int, aForm, bForm affineRadicalLinearForm) ast.Expr {
	z := intPowerExpr(ast.NewVariable(tVar), n)
	num := ast.NewSub(ratAST(bForm.a), ast.NewMul(ratAST(aForm.a), z))
	den := ast.NewSub(ast.NewMul(ratAST(aForm.b), z), ratAST(bForm.b))
	return ast.NewDiv(num, den)
}

func affineRadicalQuotientJacobian(tVar string, n int, aForm, bForm affineRadicalLinearForm) ast.Expr {
	z := intPowerExpr(ast.NewVariable(tVar), n)
	den := ast.NewSub(ast.NewMul(ratAST(aForm.b), z), ratAST(bForm.b))
	det := new(big.Rat).Sub(new(big.Rat).Mul(aForm.a, bForm.b), new(big.Rat).Mul(aForm.b, bForm.a))
	num := ast.NewMul(
		ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(n), 1)), intPowerExpr(ast.NewVariable(tVar), n-1)),
		ratAST(det),
	)
	return ast.NewDiv(num, ast.NewPower(den, ast.NewNumberLiteral(big.NewRat(2, 1))))
}

func affineLinearFormAST(f affineRadicalLinearForm, variable string) ast.Expr {
	a := ratAST(f.a)
	bx := ast.NewMul(ratAST(f.b), ast.NewVariable(variable))
	return ast.NewAdd(a, bx)
}

func ratAST(r *big.Rat) ast.Expr {
	if r == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	return ast.NewNumberLiteral(new(big.Rat).Set(r))
}

// substituteRadicalQuotientPowers puts t = B^(1/n)/A^(1/n) back into an answer in t, each power t^k as B^(k/n)/A^(k/n).
// The integrand is a rational function of these two radicals, so the answer holds for the principal values at every x.
// The single radical (B/A)^(1/n) differs from t by a locally constant root of unity (Corless-Jeffrey, The Unwinding Number,
// Thm 3 p.30), which is not 1 for A < 0, and the integrand need not be invariant under the change (Ferratica-uvrv3).
func substituteRadicalQuotientPowers(e ast.Expr, tVar string, n int, aBase, bBase ast.Expr) ast.Expr {
	raise := func(base ast.Expr, k int64) ast.Expr {
		if k == int64(n) {
			return base
		}
		return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(k, int64(n))))
	}
	power := func(k int64) ast.Expr {
		if k < 0 {
			return ast.NewDiv(raise(aBase, -k), raise(bBase, -k))
		}
		return ast.NewDiv(raise(bBase, k), raise(aBase, k))
	}
	isT := func(e ast.Expr) bool {
		s, ok := e.(*ast.Symbol)
		return ok && s.Name == tVar
	}
	var walk func(ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		if isT(e) {
			return power(1)
		}
		switch t := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: walk(t.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && isT(t.Left) {
				if k, ok := ratOfExpr(t.Right); ok && k.IsInt() && k.Num().IsInt64() && k.Sign() != 0 {
					return power(k.Num().Int64())
				}
			}
			return &ast.BinaryExpr{Op: t.Op, Left: walk(t.Left), Right: walk(t.Right)}
		}
		return e
	}
	return walk(e)
}

func backSubstituteAffineQuotientAuxVarString(raw, auxVar, baseVar string, n int, aForm, bForm affineRadicalLinearForm) string {
	if strings.TrimSpace(raw) == "" || auxVar == "" || baseVar == "" || n <= 0 {
		return strings.TrimSpace(raw)
	}
	aText := stripOuterParens(formatExpr(affineLinearFormAST(aForm, baseVar)))
	bText := stripOuterParens(formatExpr(affineLinearFormAST(bForm, baseVar)))
	repl := fmt.Sprintf("((%s)^(1/%d)/(%s)^(1/%d))", bText, n, aText, n)
	return ApplyVarSubstitutions(raw, map[string]string{auxVar: repl})
}

// tryIntegrateSquarefreeRationalSymbolicSumHighDegree applies the exact simple-root
// partial-fraction formula to high-degree squarefree rational functions in a single
// base variable:
//
//	P(u)/Q(u) = S(u) + R(u)/Q(u),  deg(R) < deg(Q),
//	∫R(u)/Q(u) du = Σ_{Q(z)=0} (R(z)/Q'(z)) log(u-z)
//
// in characteristic 0 when Q is squarefree.
//
// This is mathematically exact; the degree threshold only controls when we prefer
// symbolic root-sum output over the heavier explicit Rothstein-Trager path.
//
// The bound root is a NEW name (pickRootSumName): neither variable, nor any name in avoid (the
// callers back-substitute variable -> baseVar^(1/n) afterwards, so baseVar must not be the root
// either: for baseVar == z the display read log((z^(1/3)) - z)), nor a parameter of the
// coefficients (Ferratica-salv review, the same defect as in the sibling emitters).
func tryIntegrateSquarefreeRationalSymbolicSumHighDegree(fNum, fDen *PolyOverField, variable string, avoid ...string) (string, bool) {
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)
	if fNum == nil || fDen == nil || fDen.IsZero() || variable == "" {
		return "", false
	}
	if fDen.Degree() < 12 {
		return "", false
	}

	quotient, remainder, err := PolyDivide(fNum, fDen)
	if err != nil {
		return "", false
	}

	derivDen, err := formalDerivativePolyOverFieldInVar(fDen, variable)
	if err != nil || derivDen == nil || derivDen.IsZero() {
		return "", false
	}
	gcd, err := PolyGCD(fDen, derivDen)
	if err != nil {
		return "", false
	}
	if gcd != nil && gcd.Degree() > 0 {
		return "", false
	}

	terms := make([]string, 0, 2)
	if polyPart := integratePolynomialOverFieldInVar(quotient, variable); polyPart != nil && !polyPart.IsZero() {
		terms = append(terms, polyPart.String())
	}
	if remainder != nil && !remainder.IsZero() {
		taken := map[string]bool{variable: true}
		for _, name := range avoid {
			taken[name] = true
		}
		params := map[string]struct{}{}
		for _, poly := range []*PolyOverField{fNum, fDen, remainder, derivDen} {
			collectPolyOverFieldCoefficientVars(poly, params)
		}
		for name := range params {
			taken[name] = true
		}
		zVar := pickRootSumName(taken, "z")
		denRootStr, ok := formatPolyOverFieldWithVariable(fDen, zVar)
		if !ok || strings.TrimSpace(denRootStr) == "" {
			return "", false
		}
		remZStr, ok := formatPolyOverFieldWithVariable(remainder, zVar)
		if !ok || strings.TrimSpace(remZStr) == "" {
			return "", false
		}
		derivZStr, ok := formatPolyOverFieldWithVariable(derivDen, zVar)
		if !ok || strings.TrimSpace(derivZStr) == "" {
			return "", false
		}
		sumTerm := fmt.Sprintf("Σ_{%[1]s:%[2]s=0} ((%[3]s)/(%[4]s))*log(%[5]s - %[1]s)", zVar, denRootStr, remZStr, derivZStr, variable)
		terms = append(terms, sumTerm)
	}
	if len(terms) == 0 {
		return "", false
	}
	return joinSignedTerms(terms), true
}

func integratePolynomialOverFieldInVar(p *PolyOverField, variable string) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}
	if variable == "" {
		variable = p.Var
	}
	out := NewPolyOverFieldZero()
	for exp := 0; exp <= p.Degree(); exp++ {
		coeff := getCoeffAtDegree(p, exp)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		scale := NewRationalConst(big.NewRat(int64(exp+1), 1))
		intCoeff := coeff.Div(scale).Simplify()
		out = out.Add(NewPolyOverFieldMonomial(variable, intCoeff, exp+1))
	}
	return out
}

func formatPolyOverFieldWithVariable(p *PolyOverField, variable string) (string, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return "0", true
	}
	raw := p.String()
	if p.Var == "" || p.Var == variable {
		return raw, true
	}
	parsed, errs := parser.Parse(raw)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	relabeled := substituteSymbolAST(parsed, p.Var, ast.NewVariable(variable))
	return formatExpr(relabeled), true
}

func backSubstituteLCMAuxVarString(raw, auxVar, baseVar string, n int) string {
	if strings.TrimSpace(raw) == "" || auxVar == "" || baseVar == "" || n <= 0 {
		return strings.TrimSpace(raw)
	}
	repl := fmt.Sprintf("(%s^(1/%d))", baseVar, n)
	out := ApplyVarSubstitutions(raw, map[string]string{auxVar: repl})
	return simplifyLCMBackSubstitutedPowers(out, baseVar, n)
}

func simplifyLCMBackSubstitutedPowers(s, baseVar string, n int) string {
	if s == "" || baseVar == "" || n <= 0 {
		return s
	}
	pattern := fmt.Sprintf("(%s^(1/%d))^", baseVar, n)
	if !strings.Contains(s, pattern) {
		return s
	}

	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); {
		if strings.HasPrefix(s[i:], pattern) {
			j := i + len(pattern)
			k := j
			for k < len(s) && s[k] >= '0' && s[k] <= '9' {
				k++
			}
			if k > j {
				expInt, err := strconv.Atoi(s[j:k])
				if err == nil && expInt >= 0 {
					p := expInt
					q := n
					if p == 0 {
						b.WriteString("1")
					} else {
						g := gcdInt(p, q)
						p /= g
						q /= g
						if q == 1 {
							if p == 1 {
								b.WriteString(baseVar)
							} else {
								b.WriteString(fmt.Sprintf("%s^%d", baseVar, p))
							}
						} else {
							b.WriteString(fmt.Sprintf("%s^(%d/%d)", baseVar, p, q))
						}
					}
					i = k
					continue
				}
			}
		}
		b.WriteByte(s[i])
		i++
	}
	return b.String()
}

func collectBaseVarRadicalDenominators(expr ast.Expr, baseVar string, denoms map[int]bool) bool {
	// Return false if we encounter a fractional-power construct we don't know how to normalize safely.
	switch e := expr.(type) {
	case *ast.CallExpr:
		name := ""
		if e.Callee != nil {
			name = strings.ToLower(e.Callee.Name)
		}
		if name == "sqrt" && len(e.Args) == 1 {
			// Only normalize sqrt(baseVar).
			if sym, ok := e.Args[0].(*ast.Symbol); ok && sym.Name == baseVar {
				denoms[2] = true
				return true
			}
			return false
		}
		for _, a := range e.Args {
			if !collectBaseVarRadicalDenominators(a, baseVar, denoms) {
				return false
			}
		}
		return true
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			if _, q, ok := baseVarPurePowerExponent(e, baseVar); ok {
				if q > 1 {
					denoms[q] = true
				}
				return true
			}
			if sym, ok := e.Left.(*ast.Symbol); ok && sym.Name == baseVar {
				// Bare-variable base with a non-literal exponent (e.g. x^y): not safely
				// normalizable by the LCM substitution.
				return false
			}
			// A FRACTIONAL literal power of a variable-dependent base that is not a pure
			// power of the bare variable (e.g. (1-x)^(1/20)) survives the u = x^(1/n)
			// substitution as a residual radical, so the u-integrand would not be rational
			// and the downstream exact integration could return an unsound verdict for this
			// route. Decline; integer literal exponents like (1+x)^2 stay rational and are
			// handled by the generic recursion.
			if p, q, okExp := extractRationalLiteralExponent(e.Right); okExp && q > 1 && p%q != 0 && containsVariable(e.Left, baseVar) {
				return false
			}
		}
		if !collectBaseVarRadicalDenominators(e.Left, baseVar, denoms) {
			return false
		}
		return collectBaseVarRadicalDenominators(e.Right, baseVar, denoms)
	case *ast.UnaryExpr:
		return collectBaseVarRadicalDenominators(e.Expr, baseVar, denoms)
	default:
		return true
	}
}

func rewriteBaseVarRadicalsToLCM(expr ast.Expr, baseVar, uVar string, n int) ast.Expr {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == baseVar {
			return ast.NewPower(ast.NewVariable(uVar), ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
		}
		return expr
	case *ast.CallExpr:
		name := ""
		if e.Callee != nil {
			name = strings.ToLower(e.Callee.Name)
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteBaseVarRadicalsToLCM(a, baseVar, uVar, n)
		}
		if name == "sqrt" && len(e.Args) == 1 {
			if sym, ok := e.Args[0].(*ast.Symbol); ok && sym.Name == baseVar {
				return ast.NewPower(ast.NewVariable(uVar), ast.NewNumberLiteral(big.NewRat(int64(n/2), 1)))
			}
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			if p, q, ok := baseVarPurePowerExponent(e, baseVar); ok && q != 0 && n%q == 0 {
				exp := p * (n / q)
				return ast.NewPower(ast.NewVariable(uVar), ast.NewNumberLiteral(big.NewRat(int64(exp), 1)))
			}
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteBaseVarRadicalsToLCM(e.Left, baseVar, uVar, n),
			Right: rewriteBaseVarRadicalsToLCM(e.Right, baseVar, uVar, n),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteBaseVarRadicalsToLCM(e.Expr, baseVar, uVar, n)}
	default:
		return expr
	}
}

// exprIsRationalInVar reports whether expr is built from the variable using only field
// operations and literal INTEGER powers — i.e. it is a rational function of the variable, for
// which exact integration is a complete decision procedure. Calls (exp, log, sin, ...) whose
// arguments involve the variable, fractional powers, and symbolic exponents all return false.
func exprIsRationalInVar(expr ast.Expr, varName string) bool {
	switch e := expr.(type) {
	case nil:
		return false
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return true // the variable itself, or a symbolic constant
	case *ast.UnaryExpr:
		return exprIsRationalInVar(e.Expr, varName)
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			if containsVariable(e.Right, varName) {
				return false
			}
			if p, q, ok := extractRationalLiteralExponent(e.Right); !ok || q == 0 || p%q != 0 {
				return containsVariable(e.Left, varName) == false
			}
			return exprIsRationalInVar(e.Left, varName)
		}
		return exprIsRationalInVar(e.Left, varName) && exprIsRationalInVar(e.Right, varName)
	case *ast.CallExpr:
		for _, a := range e.Args {
			if containsVariable(a, varName) {
				return false
			}
		}
		return true
	default:
		return !containsVariable(expr, varName)
	}
}

// baseVarPurePowerExponent recognizes expr as a pure power of the bare base variable and
// returns its total exponent p/q in lowest terms: x -> 1/1, x^(a/b) -> a/b,
// (x^(c/d))^(a/b) -> (c*a)/(d*b), sqrt(x^(a/b)) -> a/(2b). The exponents must be literal
// rationals; any other shape (shifted base, symbolic exponent) returns ok=false.
//
// BRANCH EXACTNESS (Ferratica-23vv, the lcm-radical-basevar review). Flattening a NESTED
// power (x^v)^w to x^(v*w) is an identity of principal branches only when it is exact:
// Corless-Jeffrey 1996 Thm 1 (p.30), (z^v)^w = z^(v*w) * exp(2*pi*i*w*K(v*ln z)) with the
// unwinding number K(v*ln z) = floor((pi - Im(v*ln z))/(2*pi)). For z off the origin
// Im(v*ln z) = v*arg z with -pi < arg z <= pi, so K = 0 on the whole plane iff -1 < v <= 1; and
// exp(2*pi*i*w*K) = 1 for every z whenever w is an INTEGER. So the flattening is exact iff the outer
// exponent is an integer or the inner total exponent v lies in (-1, 1]. (x^2)^(1/4) is NOT
// x^(1/2): they differ by a sign for Re x < 0 (K = -1). A shape that fails the test returns
// ok=false, i.e. the whole LCM route declines it.
func baseVarPurePowerExponent(expr ast.Expr, baseVar string) (p int, q int, ok bool) {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e != nil && e.Name == baseVar {
			return 1, 1, true
		}
	case *ast.BinaryExpr:
		if e != nil && e.Op == ast.BinaryPow {
			bp, bq, okBase := baseVarPurePowerExponent(e.Left, baseVar)
			if !okBase {
				return 0, 0, false
			}
			ep, eq, okExp := extractRationalLiteralExponent(e.Right)
			if !okExp || eq == 0 {
				return 0, 0, false
			}
			if eq != 1 && !nestedPowerFlatteningIsBranchExact(bp, bq) {
				return 0, 0, false
			}
			num := bp * ep
			den := bq * eq
			if den < 0 {
				num, den = -num, -den
			}
			if den == 0 {
				return 0, 0, false
			}
			g := gcdInt(num, den)
			if g < 0 {
				g = -g
			}
			if g > 1 {
				num /= g
				den /= g
			}
			return num, den, true
		}
	case *ast.CallExpr:
		if e != nil && e.Callee != nil && strings.ToLower(e.Callee.Name) == "sqrt" && len(e.Args) == 1 {
			bp, bq, okBase := baseVarPurePowerExponent(e.Args[0], baseVar)
			if !okBase {
				return 0, 0, false
			}
			if !nestedPowerFlatteningIsBranchExact(bp, bq) {
				return 0, 0, false // sqrt(x^v) = x^(v/2) needs -1 < v <= 1
			}
			den := 2 * bq
			g := gcdInt(bp, den)
			if g < 0 {
				g = -g
			}
			if g > 1 {
				bp /= g
				den /= g
			}
			return bp, den, true
		}
	}
	return 0, 0, false
}

// nestedPowerFlatteningIsBranchExact reports whether (z^v)^w = z^(v*w) for every complex z and every
// non-integer w, where v = vp/vq is the inner total exponent: exactly when -1 < v <= 1
// (see baseVarPurePowerExponent). vq must be positive.
func nestedPowerFlatteningIsBranchExact(vp, vq int) bool {
	if vq <= 0 {
		return false
	}
	return -vq < vp && vp <= vq
}

func extractRationalLiteralExponent(expr ast.Expr) (p int, q int, ok bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value == nil {
			return 0, 1, true
		}
		num := e.Value.Num()
		den := e.Value.Denom()
		if den.Sign() == 0 {
			return 0, 0, false
		}
		pp, err := bigIntToIntChecked(num, "rational literal exponent numerator")
		if err != nil {
			return 0, 0, false
		}
		qq, err := bigIntToIntChecked(den, "rational literal exponent denominator")
		if err != nil {
			return 0, 0, false
		}
		if qq < 0 {
			pp = -pp
			qq = -qq
		}
		return pp, qq, true
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			pp, qq, ok := extractRationalLiteralExponent(e.Expr)
			if !ok {
				return 0, 0, false
			}
			return -pp, qq, true
		}
		return extractRationalLiteralExponent(e.Expr)
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryDiv {
			return 0, 0, false
		}
		ln, ok := literalPossiblyNegated(e.Left)
		rn, ok2 := literalPossiblyNegated(e.Right)
		if !ok || !ok2 || ln.Value == nil || rn.Value == nil {
			return 0, 0, false
		}
		if !ln.Value.IsInt() || !rn.Value.IsInt() {
			return 0, 0, false
		}
		num, err := bigIntToIntChecked(ln.Value.Num(), "rational literal exponent numerator")
		if err != nil {
			return 0, 0, false
		}
		den, err := bigIntToIntChecked(rn.Value.Num(), "rational literal exponent denominator")
		if err != nil {
			return 0, 0, false
		}
		if den == 0 {
			return 0, 0, false
		}
		if den < 0 {
			num = -num
			den = -den
		}
		g := gcdInt(absInt(num), den)
		return num / g, den / g, true
	default:
		return 0, 0, false
	}
}

// literalPossiblyNegated unwraps a NumberLiteral that may sit under a unary minus, returning an
// equivalent literal (negated when applicable). x^(-1/3) parses as Div(UnaryMinus(1), 3), so the
// rational-exponent extraction must see through the sign.
func literalPossiblyNegated(expr ast.Expr) (*ast.NumberLiteral, bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return e, e != nil
	case *ast.UnaryExpr:
		if e != nil && e.Op == ast.UnaryMinus {
			if inner, ok := e.Expr.(*ast.NumberLiteral); ok && inner != nil && inner.Value != nil {
				neg := new(big.Rat).Neg(inner.Value)
				return ast.NewNumberLiteral(neg), true
			}
		}
	}
	return nil, false
}

func isPolynomialRadicand(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value == nil {
			return false
		}
		return e.Value.IsInt() && e.Value.Sign() >= 0
	case *ast.Symbol:
		return e.Name != ""
	case *ast.UnaryExpr:
		if e.Op != ast.UnaryMinus {
			return false
		}
		return isPolynomialRadicand(e.Expr)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return isPolynomialRadicand(e.Left) && isPolynomialRadicand(e.Right)
		case ast.BinaryPow:
			return isNonNegativeIntLiteral(e.Right) && isPolynomialRadicand(e.Left)
		default:
			return false
		}
	default:
		return false
	}
}

// isSqrtCall checks if an expression is a sqrt() call and returns it.
func isSqrtCall(expr ast.Expr) (*ast.CallExpr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(call.Callee.Name) != "sqrt" {
		return nil, false
	}
	return call, true
}

func tryRationalizeReciprocalSqrtBinomial(expr ast.Expr, variable string) (string, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", false
	}
	scale, ok := extractNumericConstant(div.Left)
	if !ok || scale == nil || scale.Sign() == 0 {
		return "", false
	}

	terms := collectAddTerms(div.Right)
	if len(terms) != 2 {
		return "", false
	}
	signA, radA, ok := matchSignedSqrtLikeTerm(terms[0])
	if !ok {
		return "", false
	}
	signB, radB, ok := matchSignedSqrtLikeTerm(terms[1])
	if !ok {
		return "", false
	}

	denom := ast.NewSub(radA, radB)
	denomStr := strings.TrimSpace(formatExpr(denom))
	if simplified, err := SimplifyString(denomStr, variable); err == nil && strings.TrimSpace(simplified) != "" {
		denomStr = strings.TrimSpace(simplified)
	}
	if denomStr == "" || denomStr == "0" {
		return "", false
	}

	conjugate := joinSignedTerms([]string{
		signedSqrtTermString(signA, radA),
		signedSqrtTermString(-signB, radB),
	})
	if strings.TrimSpace(conjugate) == "" {
		return "", false
	}
	rationalized := conjugate
	if denomStr != "1" {
		if denomStr == "-1" {
			rationalized = "-(" + rationalized + ")"
		} else {
			rationalized = "(" + rationalized + ")/(" + denomStr + ")"
		}
	}
	return normalizeKeptPatternResult(applyOuterScale(scale, rationalized)), true
}

func matchSignedSqrtLikeTerm(expr ast.Expr) (int, ast.Expr, bool) {
	if expr == nil {
		return 0, nil, false
	}
	sign := 1
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil {
		switch u.Op {
		case ast.UnaryMinus:
			sign = -1
			expr = u.Expr
		case ast.UnaryPlus:
			expr = u.Expr
		}
	}
	if call, ok := isSqrtCall(expr); ok && call != nil && len(call.Args) == 1 {
		return sign, call.Args[0], true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if exp, ok := evalNumericRationalConstant(pow.Right); ok && exp != nil && exp.Cmp(big.NewRat(1, 2)) == 0 {
			return sign, pow.Left, true
		}
	}
	return 0, nil, false
}

func signedSqrtTermString(sign int, radicand ast.Expr) string {
	rad := stripOuterParens(formatExpr(radicand))
	if strings.TrimSpace(rad) == "" {
		return ""
	}
	term := "sqrt(" + rad + ")"
	if sign < 0 {
		return "-" + term
	}
	return term
}

// tryIntegrateArcsinOfSqrt returns closed forms for:
//   - ∫ arcsin(sqrt(x)) dx
//   - ∫ arcsin(sqrt(1-x)) dx
//
// These are used as fast paths to avoid triggering heavy algebraic reductions.
func tryIntegrateArcsinOfSqrt(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	if strings.ToLower(call.Callee.Name) != "arcsin" {
		return "", false
	}

	sqrtCall, ok := isSqrtCall(call.Args[0])
	if !ok || sqrtCall == nil || len(sqrtCall.Args) != 1 {
		return "", false
	}
	inner := sqrtCall.Args[0]

	if isSymbolNamed(inner, variable) {
		// Use only dependent radicals of u := sqrt(x):
		// g(x) = ((u^2)-(1/2))*arcsin(u) + (1/2)*u*sqrt(1-u^2).
		//
		// Writing the second sqrt as sqrt(1-(sqrt(x))^2) ensures the verifier
		// reuses the same algebraic extension created by arcsin(sqrt(x)).
		u := fmt.Sprintf("sqrt(%s)", variable)
		return fmt.Sprintf("((%s)^2-(1/2))*arcsin(%s)+(1/2)*(%s)*sqrt(1-(%s)^2)", u, u, u, u), true
	}
	if isOneMinusVar(inner, variable) {
		// Let u := sqrt(1-x). Then x = 1-u^2 and the dependent radical is sqrt(1-u^2).
		u := fmt.Sprintf("sqrt(1-%s)", variable)
		// g(x) = ((1/2)-u^2)*arcsin(u) - (1/2)*u*sqrt(1-u^2).
		return fmt.Sprintf("((1/2)-(%s)^2)*arcsin(%s)-(1/2)*(%s)*sqrt(1-(%s)^2)", u, u, u, u), true
	}
	return "", false
}

// tryIntegrateSqrtOneMinusVarSquaredTimesArcsinVar handles
//
//	∫ c*sqrt(1-x^2)*arcsin(x) dx
//
// via x = sin(theta), so the integral becomes c*∫ theta*cos(theta)^2 dtheta.
func tryIntegrateSqrtOneMinusVarSquaredTimesArcsinVar(expr ast.Expr, variable string) (string, bool) {
	coeff := big.NewRat(1, 1)
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}
	sawSqrt := false
	sawArcsin := false
	for _, factor := range factors {
		if rat, ok := evalNumericRationalConstant(factor); ok && rat != nil {
			coeff = new(big.Rat).Mul(coeff, rat)
			continue
		}
		if call, ok := isSqrtCall(factor); ok && call != nil && len(call.Args) == 1 {
			if cRat, ok := matchPositiveRationalMinusVarSquared(call.Args[0], variable); ok && cRat.Cmp(big.NewRat(1, 1)) == 0 {
				if sawSqrt {
					return "", false
				}
				sawSqrt = true
				continue
			}
		}
		call, ok := factor.(*ast.CallExpr)
		if ok && call != nil && call.Callee != nil && strings.EqualFold(call.Callee.Name, "arcsin") && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
			if sawArcsin {
				return "", false
			}
			sawArcsin = true
			continue
		}
		return "", false
	}
	if !sawSqrt || !sawArcsin || coeff.Sign() == 0 {
		return "", false
	}
	x := variable
	base := "(1/4)*arcsin(" + x + ")^2+(1/2)*" + x + "*sqrt(1-" + x + "^2)*arcsin(" + x + ")-(1/4)*" + x + "^2"
	return normalizeKeptPatternResult(applyOuterScale(coeff, base)), true
}

// tryIntegrateArctanSqrtConstMinusVarSquared handles
//
//	∫ arctan(sqrt(c-x^2)) dx
//
// for positive rational c by integration by parts and the substitution x = sqrt(c) sin(theta):
//
//	= x*arctan(sqrt(c-x^2))
//	  + sqrt(1+c)*arctan(x/(sqrt(1+c)*sqrt(c-x^2)))
//	  - arcsin(x/sqrt(c))
func tryIntegrateArctanSqrtConstMinusVarSquared(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	if strings.ToLower(call.Callee.Name) != "arctan" {
		return "", false
	}
	sqrtCall, ok := isSqrtCall(call.Args[0])
	if !ok || sqrtCall == nil || len(sqrtCall.Args) != 1 {
		return "", false
	}

	cRat, ok := matchPositiveRationalMinusVarSquared(sqrtCall.Args[0], variable)
	if !ok {
		return "", false
	}

	cStr := formatRational(cRat)
	sqrtCStr := formatSqrtRat(cRat)
	sqrtOnePlusCStr := formatSqrtRat(new(big.Rat).Add(new(big.Rat).Set(cRat), big.NewRat(1, 1)))
	radStr := "sqrt(" + cStr + "-" + variable + "^2)"

	arcsinTerm := "arcsin(" + variable + "/" + sqrtCStr + ")"
	if cRat.Cmp(big.NewRat(1, 1)) == 0 {
		arcsinTerm = "arcsin(" + variable + ")"
	}
	atanArg := variable + "/(" + sqrtOnePlusCStr + "*" + radStr + ")"
	base := variable + "*arctan(" + radStr + ")+" + sqrtOnePlusCStr + "*arctan(" + atanArg + ")-" + arcsinTerm
	return base, true
}

// tryIntegrateSqrtVarTimesArctanVar handles ∫ c*sqrt(x)*arctan(x) dx.
//
// Integration by parts with u = arctan(x), dv = sqrt(x) dx gives
//
//	∫ sqrt(x) arctan(x) dx
//	  = (2/3)x^(3/2) arctan(x) - (2/3)∫ x^(3/2)/(1+x^2) dx.
//
// Setting x = t^2 reduces the remainder to 2∫ t^4/(1+t^4) dt, and the exact
// quartic decomposition through ∫ dt/(1+t^4) yields the elementary form below.
func tryIntegrateSqrtVarTimesArctanVar(expr ast.Expr, variable string) (string, bool) {
	coeff := big.NewRat(1, 1)
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}
	sawSqrt := false
	sawAtan := false
	for _, factor := range factors {
		if rat, ok := evalNumericRationalConstant(factor); ok && rat != nil {
			coeff = new(big.Rat).Mul(coeff, rat)
			continue
		}
		if call, ok := isSqrtCall(factor); ok && call != nil && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
			if sawSqrt {
				return "", false
			}
			sawSqrt = true
			continue
		}
		call, ok := factor.(*ast.CallExpr)
		if ok && call != nil && call.Callee != nil && strings.EqualFold(call.Callee.Name, "arctan") && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
			if sawAtan {
				return "", false
			}
			sawAtan = true
			continue
		}
		return "", false
	}
	if !sawSqrt || !sawAtan || coeff.Sign() == 0 {
		return "", false
	}
	x := variable
	base := "(2/3)*" + x + "*sqrt(" + x + ")*arctan(" + x + ")" +
		"-(4/3)*sqrt(" + x + ")" +
		"+(2/(3*sqrt(2)))*arctan((" + x + "-1)/(sqrt(2)*sqrt(" + x + ")))" +
		"+(1/(3*sqrt(2)))*log((" + x + "+sqrt(2)*sqrt(" + x + ")+1)/(" + x + "-sqrt(2)*sqrt(" + x + ")+1))"
	return normalizeKeptPatternResult(applyOuterScale(coeff, base)), true
}

func matchPositiveRationalMinusVarSquared(expr ast.Expr, variable string) (*big.Rat, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, false
	}
	switch bin.Op {
	case ast.BinarySub:
		if cRat, ok := evalNumericRationalConstant(bin.Left); ok && cRat != nil && cRat.Sign() > 0 && isVarSquared(bin.Right, variable) {
			return cRat, true
		}
	case ast.BinaryAdd:
		if cRat, ok := evalNumericRationalConstant(bin.Left); ok && cRat != nil && cRat.Sign() > 0 {
			if isNegativeVarSquared(bin.Right, variable) {
				return cRat, true
			}
		}
		if cRat, ok := evalNumericRationalConstant(bin.Right); ok && cRat != nil && cRat.Sign() > 0 {
			if isNegativeVarSquared(bin.Left, variable) {
				return cRat, true
			}
		}
	}
	return nil, false
}

func isVarSquared(expr ast.Expr, variable string) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSymbolNamed(pow.Left, variable) {
		return false
	}
	exp, ok := evalNumericRationalConstant(pow.Right)
	return ok && exp != nil && exp.Cmp(big.NewRat(2, 1)) == 0
}

func isNegativeVarSquared(expr ast.Expr, variable string) bool {
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		return isVarSquared(u.Expr, variable)
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return false
	}
	if cRat, ok := evalNumericRationalConstant(bin.Left); ok && cRat != nil && cRat.Cmp(big.NewRat(-1, 1)) == 0 {
		return isVarSquared(bin.Right, variable)
	}
	if cRat, ok := evalNumericRationalConstant(bin.Right); ok && cRat != nil && cRat.Cmp(big.NewRat(-1, 1)) == 0 {
		return isVarSquared(bin.Left, variable)
	}
	return false
}

// tryIntegrateInvSqrtVarSquaredPlusSqrtQuarticPlusOne handles
//
//	∫ c / sqrt(x^2 + sqrt(x^4+1)) dx.
//
// With x^2 = tan(theta) and u = sqrt(tan(theta/2)) = x/sqrt(1+sqrt(x^4+1)),
// the integral becomes the rational u-integral
//
//	sqrt(2) * (1+u^4)/((1-u^2)*(1+u^2)^2) du,
//
// whose exact partial-fraction antiderivative is
//
//	(1/sqrt(2)) * (arctanh(u) + u/(1+u^2)).
func tryIntegrateInvSqrtVarSquaredPlusSqrtQuarticPlusOne(expr ast.Expr, variable string) (string, bool) {
	coeff, ok := matchConstantOverSqrtVarSquaredPlusSqrtQuarticPlusOne(expr, variable)
	if !ok || coeff == nil || coeff.Sign() == 0 {
		return "", false
	}
	u := variable + "/sqrt(1+sqrt(" + variable + "^4+1))"
	base := "(1/sqrt(2))*(arctanh(" + u + ")+(" + u + ")/(1+(" + u + ")^2))"
	return normalizeKeptPatternResult(applyOuterScale(coeff, base)), true
}

func matchConstantOverSqrtVarSquaredPlusSqrtQuarticPlusOne(expr ast.Expr, variable string) (*big.Rat, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return nil, false
	}
	coeff, ok := evalNumericRationalConstant(div.Left)
	if !ok || coeff == nil {
		return nil, false
	}
	outer, ok := isSqrtCall(div.Right)
	if !ok || outer == nil || len(outer.Args) != 1 {
		return nil, false
	}
	sum, ok := outer.Args[0].(*ast.BinaryExpr)
	if !ok || sum == nil || sum.Op != ast.BinaryAdd {
		return nil, false
	}
	if isVarSquared(sum.Left, variable) && isSqrtVarFourthPlusOne(sum.Right, variable) {
		return coeff, true
	}
	if isVarSquared(sum.Right, variable) && isSqrtVarFourthPlusOne(sum.Left, variable) {
		return coeff, true
	}
	return nil, false
}

func isSqrtVarFourthPlusOne(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	sum, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || sum == nil || sum.Op != ast.BinaryAdd {
		return false
	}
	if isOneLiteral(sum.Left) && isVarToPositiveInt(sum.Right, variable, 4) {
		return true
	}
	if isOneLiteral(sum.Right) && isVarToPositiveInt(sum.Left, variable, 4) {
		return true
	}
	return false
}

func isVarToPositiveInt(expr ast.Expr, variable string, n int) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSymbolNamed(pow.Left, variable) {
		return false
	}
	exp, ok := evalNumericRationalConstant(pow.Right)
	return ok && exp != nil && exp.Cmp(big.NewRat(int64(n), 1)) == 0
}

func matchSqrtOnePlusSqrtArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || strings.ToLower(call.Callee.Name) != "sqrt" || len(call.Args) != 1 {
		return nil, false
	}
	bin, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return nil, false
	}

	tryExtract := func(left, right ast.Expr) (ast.Expr, bool) {
		if !isOneLiteral(left) {
			return nil, false
		}
		inner, ok := isSqrtCall(right)
		if !ok || inner == nil || len(inner.Args) != 1 {
			return nil, false
		}
		return inner.Args[0], true
	}

	if inner, ok := tryExtract(bin.Left, bin.Right); ok {
		return inner, true
	}
	return tryExtract(bin.Right, bin.Left)
}

func isSqrtOnePlusSqrtVar(expr ast.Expr, variable string) bool {
	inner, ok := matchSqrtOnePlusSqrtArg(expr)
	return ok && isSymbolNamed(inner, variable)
}

func matchNumeratorOverSqrtOnePlusSqrtVar(expr ast.Expr, variable string) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil, false
	}
	if !isSqrtOnePlusSqrtVar(bin.Right, variable) {
		return nil, false
	}
	return bin.Left, true
}

// tryIntegrateChainInvSqrtOnePlusSqrt handles
//
//	∫ c*u'(x) / sqrt(1 + sqrt(u(x))) dx
//
// by the successive substitutions
//
//	u = u(x),   du = u'(x) dx
//	t = sqrt(u), dt = du/(2*sqrt(u))
//
// which give the primitive
//
//	c*((4/3)*(1+sqrt(u))^(3/2) - 4*sqrt(1+sqrt(u))).
//
// This is the same radical reduction family as ∫dx/sqrt(1+sqrt(x)), but
// lifted through an outer chain rule before the algebraic Hermite path.
func tryIntegrateChainInvSqrtOnePlusSqrt(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	u, ok := matchSqrtOnePlusSqrtArg(bin.Right)
	if !ok || u == nil {
		return "", false
	}

	derivExpr, ok := parseDerivativeExpr(u, variable)
	if !ok || derivExpr == nil {
		return "", false
	}

	var coeffRat *big.Rat
	if coeff, ok := matchDerivativeCoeffExpr(bin.Left, derivExpr); ok && coeff != nil && coeff.Sign() != 0 {
		coeffRat = coeff
	} else {
		derivStr := computeDerivative(u, variable)
		if derivStr == "" || derivStr == "0" {
			return "", false
		}
		coeffStr := matchDerivativeWithCoeff(astToString(bin.Left), derivStr, variable)
		if coeffStr == "" {
			return "", false
		}
		var ok bool
		coeffRat, ok = numericConstantFromString(coeffStr)
		if !ok || coeffRat == nil || coeffRat.Sign() == 0 {
			return "", false
		}
	}

	uStr := stripOuterParens(formatExpr(u))
	if uStr == "" {
		return "", false
	}
	base := "(4/3)*(1+sqrt(" + uStr + "))^(3/2)-4*sqrt(1+sqrt(" + uStr + "))"
	return normalizeKeptPatternResult(applyOuterScale(coeffRat, base)), true
}

// tryIntegrateChainInvArgSqrtOnePlusSqrt handles
//
//	∫ c*u'(x) / (u(x)*sqrt(1 + sqrt(u(x)))) dx
//
// by the substitutions u=u(x), s=sqrt(1+sqrt(u)). Since
//
//	D log((s-1)/(s+1)) = u'/(2*u*s),
//
// the primitive is 2*c*log((s-1)/(s+1)).
func tryIntegrateChainInvArgSqrtOnePlusSqrt(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	denCoeff := big.NewRat(1, 1)
	var denFactors []ast.Expr
	collectMulFactorsSimple(bin.Right, &denFactors)
	nonConstDenFactors := make([]ast.Expr, 0, len(denFactors))
	for _, factor := range denFactors {
		if rat, ok := evalNumericRationalConstant(factor); ok && rat != nil {
			denCoeff.Mul(denCoeff, rat)
			continue
		}
		nonConstDenFactors = append(nonConstDenFactors, factor)
	}
	if denCoeff.Sign() == 0 || len(nonConstDenFactors) != 2 {
		return "", false
	}

	var u ast.Expr
	var sawRadical bool
	for i, factor := range nonConstDenFactors {
		candidate, ok := matchSqrtOnePlusSqrtArg(factor)
		if !ok || candidate == nil {
			continue
		}
		other := nonConstDenFactors[1-i]
		if !sameExprKey(other, candidate) {
			return "", false
		}
		u = candidate
		sawRadical = true
		break
	}
	if !sawRadical || u == nil {
		return "", false
	}

	derivExpr, ok := parseDerivativeExpr(u, variable)
	if !ok || derivExpr == nil {
		return "", false
	}

	var coeffRat *big.Rat
	if coeff, ok := matchDerivativeCoeffExpr(bin.Left, derivExpr); ok && coeff != nil && coeff.Sign() != 0 {
		coeffRat = coeff
	} else {
		derivStr := computeDerivative(u, variable)
		if derivStr == "" || derivStr == "0" {
			return "", false
		}
		coeffStr := matchDerivativeWithCoeff(astToString(bin.Left), derivStr, variable)
		if coeffStr == "" {
			return "", false
		}
		var ok bool
		coeffRat, ok = numericConstantFromString(coeffStr)
		if !ok || coeffRat == nil || coeffRat.Sign() == 0 {
			return "", false
		}
	}
	coeffRat = new(big.Rat).Quo(coeffRat, denCoeff)

	uStr := stripOuterParens(formatExpr(u))
	if uStr == "" {
		return "", false
	}
	s := "sqrt(1+sqrt(" + uStr + "))"
	base := "2*log((" + s + "-1)/(" + s + "+1))"
	return normalizeKeptPatternResult(applyOuterScale(coeffRat, base)), true
}

// tryIntegrateSqrtArgOverArgPlusSqrtArgLogDerivative handles
//
//	∫ c*g'(x)/(g(x)+sqrt(g(x))) dx.
//
// With u=sqrt(g), du=g'/(2u) dx and g+sqrt(g)=u²+u, so
//
//	c*g' dx/(g+sqrt(g)) = 2*c du/(u+1),
//
// giving 2*c*log(1+sqrt(g)). This catches simple algebraic logarithmic
// derivatives before the algebraic Hermite/Risch path can obscure the
// one-step substitution.
func tryIntegrateSqrtArgOverArgPlusSqrtArgLogDerivative(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	g, denCoeff, ok := matchArgPlusSqrtArgDenominator(bin.Right)
	if !ok || g == nil || denCoeff == nil || denCoeff.Sign() == 0 {
		return "", false
	}

	derivExpr, ok := parseDerivativeExpr(g, variable)
	if !ok || derivExpr == nil {
		return "", false
	}

	coeffRat, ok := matchDerivativeCoeffExpr(bin.Left, derivExpr)
	if !ok || coeffRat == nil || coeffRat.Sign() == 0 {
		derivStr := computeDerivative(g, variable)
		if derivStr == "" || derivStr == "0" {
			return "", false
		}
		coeffStr := matchDerivativeWithCoeff(astToString(bin.Left), derivStr, variable)
		if coeffStr == "" {
			return "", false
		}
		coeffRat, ok = numericConstantFromString(coeffStr)
		if !ok || coeffRat == nil || coeffRat.Sign() == 0 {
			return "", false
		}
	}

	scale := new(big.Rat).Quo(coeffRat, denCoeff)
	scale.Mul(scale, big.NewRat(2, 1))
	gStr := stripOuterParens(formatExpr(g))
	if gStr == "" {
		return "", false
	}
	candidate := normalizeKeptPatternResult(applyOuterScale(scale, "log(1+sqrt("+gStr+"))"))
	if candidate == "" {
		return "", false
	}
	ver := VerifyByDifferentiation(formatExpr(expr), candidate, variable)
	if !ver.AcceptsUnskipped() {
		return "", false
	}
	return candidate, true
}

func matchArgPlusSqrtArgDenominator(den ast.Expr) (ast.Expr, *big.Rat, bool) {
	denCoeff := big.NewRat(1, 1)
	var factors []ast.Expr
	collectMulFactorsSimple(den, &factors)
	nonConst := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if rat, ok := evalNumericRationalConstant(factor); ok && rat != nil {
			denCoeff.Mul(denCoeff, rat)
			continue
		}
		nonConst = append(nonConst, factor)
	}
	if denCoeff.Sign() == 0 || len(nonConst) != 1 {
		return nil, nil, false
	}

	terms := collectAddTerms(nonConst[0])
	if len(terms) < 2 {
		return nil, nil, false
	}

	var sqrtArg ast.Expr
	nonSqrtTerms := make([]ast.Expr, 0, len(terms)-1)
	for _, term := range terms {
		call, ok := isSqrtCall(term)
		if ok && call != nil && len(call.Args) == 1 {
			if sqrtArg != nil {
				return nil, nil, false
			}
			sqrtArg = call.Args[0]
			continue
		}
		nonSqrtTerms = append(nonSqrtTerms, term)
	}
	if sqrtArg == nil || len(nonSqrtTerms) == 0 {
		return nil, nil, false
	}

	nonSqrt := buildAddExprFromTerms(nonSqrtTerms)
	if nonSqrt == nil || !sameExprKey(nonSqrt, sqrtArg) {
		return nil, nil, false
	}
	return sqrtArg, denCoeff, true
}

func buildAddExprFromTerms(terms []ast.Expr) ast.Expr {
	if len(terms) == 0 {
		return nil
	}
	out := cloneExprAST(terms[0])
	for _, term := range terms[1:] {
		out = ast.NewAdd(out, cloneExprAST(term))
	}
	return out
}

// tryIntegrateMonomialOverSqrtOnePlusSqrtVar handles
//
//	∫ c*x^n / sqrt(1+sqrt(x)) dx,  n ∈ Z_{\ge 1},
//
// by u = sqrt(x), t = sqrt(1+u), which reduce the family to
//
//	4*c*∫ (t^2-1)^(2n+1) dt,
//
// an exact polynomial antiderivative in t.
func tryIntegrateMonomialOverSqrtOnePlusSqrtVar(expr ast.Expr, variable string) (string, bool) {
	num, ok := matchNumeratorOverSqrtOnePlusSqrtVar(expr, variable)
	if !ok {
		return "", false
	}
	coeff, power, ok := matchNestedRadicalMonomialNumerator(num, variable)
	if !ok || coeff == nil || coeff.Sign() == 0 || power < 1 {
		return "", false
	}
	return buildMonomialOverSqrtOnePlusSqrtVarPrimitive(coeff, power, variable)
}

func buildMonomialOverSqrtOnePlusSqrtVarPrimitive(coeff *big.Rat, power int, variable string) (string, bool) {
	if coeff == nil || coeff.Sign() == 0 || power < 0 {
		return "", false
	}
	poly := ratPolyPow([]*big.Rat{big.NewRat(-1, 1), big.NewRat(0, 1), big.NewRat(1, 1)}, 2*power+1)
	scale := new(big.Rat).Mul(new(big.Rat).Set(coeff), big.NewRat(4, 1))
	intPoly := ratPolyScale(integrateRatPolynomial(poly), scale)
	t := "sqrt(1+sqrt(" + variable + "))"
	formatted := formatSimpleBasePowerPolynomial(intPoly, t)
	if strings.TrimSpace(formatted) == "" {
		return "", false
	}
	return normalizeKeptPatternResult(formatted), true
}

func matchShiftedNestedRadicalArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return nil, false
	}
	bin, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return nil, false
	}

	tryExtract := func(left, right ast.Expr) (ast.Expr, bool) {
		innerSqrt, ok := isSqrtCall(right)
		if !ok || innerSqrt == nil || len(innerSqrt.Args) != 1 {
			return nil, false
		}
		shift, ok := innerSqrt.Args[0].(*ast.BinaryExpr)
		if !ok || shift == nil || shift.Op != ast.BinaryAdd {
			return nil, false
		}
		if isOneLiteral(shift.Left) && sameExprKey(shift.Right, left) {
			return left, true
		}
		if isOneLiteral(shift.Right) && sameExprKey(shift.Left, left) {
			return left, true
		}
		return nil, false
	}

	if inner, ok := tryExtract(bin.Left, bin.Right); ok {
		return inner, true
	}
	return tryExtract(bin.Right, bin.Left)
}

func shiftedNestedRadicalPieces(innerStr string) (rad, shiftedRoot, logArg string) {
	innerAtom := innerStr
	if needsParens(innerAtom) {
		innerAtom = "(" + innerAtom + ")"
	}
	shiftedRoot = "sqrt(" + innerAtom + "+1)"
	rad = "sqrt(" + innerAtom + "+" + shiftedRoot + ")"
	logArg = "2*" + rad + "+2*" + shiftedRoot + "+1"
	return rad, shiftedRoot, logArg
}

func shiftedNestedRadicalReciprocalPrimitive(innerStr string) string {
	rad, _, logArg := shiftedNestedRadicalPieces(innerStr)
	return "2*" + rad + "-log(" + logArg + ")"
}

func shiftedNestedRadicalLinearPrimitive(variable string) string {
	rad, shiftedRoot, logArg := shiftedNestedRadicalPieces(variable)
	return "((8*" + variable + "-10*" + shiftedRoot + "+15)/12)*" + rad + "-(9/8)*log(" + logArg + ")"
}

func shiftedNestedRadicalSqrtPrimitive(variable string) string {
	rad, shiftedRoot, logArg := shiftedNestedRadicalPieces(variable)
	return "((8*" + variable + "+2*" + shiftedRoot + "-3)/12)*" + rad + "+(5/8)*log(" + logArg + ")"
}

func shiftedNestedRadicalPolePrimitive(variable string) string {
	s := "sqrt(1+" + variable + ")"
	r := "sqrt(" + variable + "+" + s + ")"
	return "-1/4*arctan(1/2*(3+" + s + ")/" + r + ")" +
		"+3/4*atanh(1/2*(1-3*" + s + ")/" + r + ")" +
		"-" + r + "/" + variable
}

func reciprocalShiftedNestedRadicalPolePrimitive(variable string) string {
	u := "1/" + variable
	s := "sqrt(1+" + u + ")"
	r := "sqrt(" + u + "+" + s + ")"
	return "1/4*arctan(1/2*(3+" + s + ")/" + r + ")" +
		"-3/4*atanh(1/2*(1-3*" + s + ")/" + r + ")" +
		"+" + variable + "*" + r
}

// tryIntegrateChainInvSqrtShiftedNestedRadical handles
//
//	∫ c*u'(x) / sqrt(u(x) + sqrt(u(x)+1)) dx
//
// using the substitution v = sqrt(u+1), which reduces the base primitive to
//
//	2*sqrt(u+sqrt(u+1)) - log(2*sqrt(u+sqrt(u+1)) + 2*sqrt(u+1) + 1).
func tryIntegrateChainInvSqrtShiftedNestedRadical(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	u, ok := matchShiftedNestedRadicalArg(bin.Right)
	if !ok || u == nil {
		return "", false
	}

	derivExpr, ok := parseDerivativeExpr(u, variable)
	if !ok || derivExpr == nil {
		return "", false
	}

	var coeffRat *big.Rat
	if coeff, ok := matchDerivativeCoeffExpr(bin.Left, derivExpr); ok && coeff != nil && coeff.Sign() != 0 {
		coeffRat = coeff
	} else {
		derivStr := computeDerivative(u, variable)
		if derivStr == "" || derivStr == "0" {
			return "", false
		}
		coeffStr := matchDerivativeWithCoeff(astToString(bin.Left), derivStr, variable)
		if coeffStr == "" {
			return "", false
		}
		var ok bool
		coeffRat, ok = numericConstantFromString(coeffStr)
		if !ok || coeffRat == nil || coeffRat.Sign() == 0 {
			return "", false
		}
	}

	uStr := stripOuterParens(formatExpr(u))
	if uStr == "" {
		return "", false
	}
	return normalizeKeptPatternResult(applyOuterScale(coeffRat, shiftedNestedRadicalReciprocalPrimitive(uStr))), true
}

// tryIntegrateAffineOverShiftedNestedRadical handles
//
//	∫ (a*x+b) / sqrt(x + sqrt(x+1)) dx
//
// by combining the exact primitives for the `1/…` and `x/…` subfamilies.
func tryIntegrateAffineOverShiftedNestedRadical(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	inner, ok := matchShiftedNestedRadicalArg(bin.Right)
	if !ok || inner == nil || !isSymbolNamed(inner, variable) {
		return "", false
	}
	a, b, ok := affineCoeff(bin.Left, variable)
	if !ok {
		return "", false
	}
	terms := make([]string, 0, 2)
	if a != nil && a.Sign() != 0 {
		terms = append(terms, applyOuterScale(a, shiftedNestedRadicalLinearPrimitive(variable)))
	}
	if b != nil && b.Sign() != 0 {
		terms = append(terms, applyOuterScale(b, shiftedNestedRadicalReciprocalPrimitive(variable)))
	}
	if len(terms) == 0 {
		return "", false
	}
	return normalizeKeptPatternResult(joinSignedTerms(terms)), true
}

// tryIntegrateSqrtShiftedNestedRadical handles
//
//	∫ c*sqrt(x + sqrt(x+1)) dx
//
// through the substitution u = sqrt(x+1), which turns the integral into
// 2*c*∫u*sqrt(u^2+u-1) du.
func tryIntegrateSqrtShiftedNestedRadical(expr ast.Expr, variable string) (string, bool) {
	coeff := big.NewRat(1, 1)
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}
	sawRadical := false
	for _, factor := range factors {
		if rat, ok := evalNumericRationalConstant(factor); ok && rat != nil {
			coeff = new(big.Rat).Mul(coeff, rat)
			continue
		}
		inner, ok := matchShiftedNestedRadicalArg(factor)
		if !ok || inner == nil || !isSymbolNamed(inner, variable) || sawRadical {
			return "", false
		}
		sawRadical = true
	}
	if !sawRadical || coeff.Sign() == 0 {
		return "", false
	}
	return normalizeKeptPatternResult(applyOuterScale(coeff, shiftedNestedRadicalSqrtPrimitive(variable))), true
}

// tryIntegrateSqrtShiftedNestedRadicalOverVarSquared handles
//
//	∫ sqrt(x + sqrt(1+x)) / x² dx.
//
// With s=sqrt(1+x) and r=sqrt(x+s),
//
//	D(r/x) = (2*s+1)/(4*x*s*r) - r/x².
//
// Thus the double pole is removed exactly and the remaining simple-pole
// primitive is the standard conic-rationalized nested-radical entry
// ∫(1+2*s)/(x*s*r)dx = -atan((3+s)/(2r))+3*atanh((1-3s)/(2r)).
func tryIntegrateSqrtShiftedNestedRadicalOverVarSquared(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	if !isSqrtVarPlusSqrtOnePlusBaseVariable(bin.Left, variable) || !isVarSquared(bin.Right, variable) {
		return "", false
	}
	return normalizeKeptPatternResult(shiftedNestedRadicalPolePrimitive(variable)), true
}

// tryIntegrateReciprocalSubstitutionSqrtShiftedNestedRadical handles
//
//	∫ sqrt(1/x + sqrt(1+1/x)) dx.
//
// This is the exact reciprocal substitution u=1/x applied to
// tryIntegrateSqrtShiftedNestedRadicalOverVarSquared:
//
//	dx = -du/u², so ∫sqrt(1/x+sqrt(1+1/x))dx = -F(1/x).
func tryIntegrateReciprocalSubstitutionSqrtShiftedNestedRadical(expr ast.Expr, variable string) (string, bool) {
	if !isSqrtReciprocalVarPlusSqrtOnePlusReciprocalVar(expr, variable) {
		return "", false
	}
	return normalizeKeptPatternResult(reciprocalShiftedNestedRadicalPolePrimitive(variable)), true
}

func isOnePlusBaseVariable(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return false
	}
	return (isOneLiteral(bin.Left) && isSymbolNamed(bin.Right, variable)) ||
		(isOneLiteral(bin.Right) && isSymbolNamed(bin.Left, variable))
}

// tryIntegrateSqrtOnePlusVarOverVarPlusSqrtOnePlusSqrtOnePlusVar handles
//
//	∫ sqrt(1+x)/(x + sqrt(1+sqrt(1+x))) dx
//
// using the exact nested radical substitutions
//
//	u = sqrt(1+x),  v = sqrt(1+u).
//
// Since x = (v^2-1)^2-1 and dx = 4v(v^2-1)dv, the integrand reduces to
//
//	4*(v-1)*(v+1)^2/(v^2+v-1) = 4v - 4/(v^2+v-1),
//
// whose antiderivative is elementary.
func tryIntegrateSqrtOnePlusVarOverVarPlusSqrtOnePlusSqrtOnePlusVar(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	numSqrt, ok := isSqrtCall(bin.Left)
	if !ok || numSqrt == nil || len(numSqrt.Args) != 1 || !isOnePlusBaseVariable(numSqrt.Args[0], variable) {
		return "", false
	}

	den, ok := bin.Right.(*ast.BinaryExpr)
	if !ok || den == nil || den.Op != ast.BinaryAdd {
		return "", false
	}
	matchesDen := func(left, right ast.Expr) bool {
		if !isSymbolNamed(left, variable) {
			return false
		}
		inner, ok := matchSqrtOnePlusSqrtArg(right)
		return ok && isOnePlusBaseVariable(inner, variable)
	}
	if !matchesDen(den.Left, den.Right) && !matchesDen(den.Right, den.Left) {
		return "", false
	}

	u := "sqrt(1+" + variable + ")"
	v := "sqrt(1+" + u + ")"
	base := "2*(1+" + u + ")-(4/sqrt(5))*log((2*" + v + "+1-sqrt(5))/(2*" + v + "+1+sqrt(5)))"
	return normalizeKeptPatternResult(base), true
}

// tryIntegrateReciprocalVarPlusMinusSqrtOnePlusSqrtOnePlusVar handles
//
//	∫ dx / (x ± sqrt(1+sqrt(1+x))).
//
// With v = sqrt(1+sqrt(1+x)), we have sqrt(1+x)=v²-1,
// x=v⁴-2v², and dx=4v(v²-1)dv.  The denominator becomes
// v(v³-2v±1), and the removable factor v∓1 cancels exactly, leaving
//
//	plus:  4(v+1)/(v²+v-1),
//	minus: 4(v-1)/(v²-v-1).
//
// The quadratic factors have discriminant 5, so the primitive is a sum of
// two logarithms with the golden-ratio linear factors.
func tryIntegrateReciprocalVarPlusMinusSqrtOnePlusSqrtOnePlusVar(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv || !isOneLiteral(bin.Left) {
		return "", false
	}

	sign := 0
	var rad ast.Expr
	if den, ok := bin.Right.(*ast.BinaryExpr); ok && den != nil {
		switch den.Op {
		case ast.BinaryAdd:
			if isSymbolNamed(den.Left, variable) {
				rad = den.Right
				sign = 1
			} else if isSymbolNamed(den.Right, variable) {
				rad = den.Left
				sign = 1
			}
		case ast.BinarySub:
			if isSymbolNamed(den.Left, variable) {
				rad = den.Right
				sign = -1
			}
		}
	}
	if sign == 0 || rad == nil {
		return "", false
	}
	inner, ok := matchSqrtOnePlusSqrtArg(rad)
	if !ok || !isOnePlusBaseVariable(inner, variable) {
		return "", false
	}

	v := "sqrt(1+sqrt(1+" + variable + "))"
	if sign > 0 {
		base := "2/5*log(1-sqrt(5)+2*" + v + ")*(5+sqrt(5))+" +
			"2/5*log(1+sqrt(5)+2*" + v + ")*(5-sqrt(5))"
		return base, true
	}
	base := "2/5*log(1+sqrt(5)-2*" + v + ")*(5-sqrt(5))+" +
		"2/5*log(1-sqrt(5)-2*" + v + ")*(5+sqrt(5))"
	return base, true
}

// tryIntegrateReciprocalOnePlusSqrtVarPlusSqrtOnePlusVarSquared handles
//
//	∫ dx / (1 + sqrt(x + sqrt(1+x²))).
//
// The curve s²=1+x² is genus zero.  Set
//
//	u = x+s,  v = sqrt(u).
//
// Then x=(u-1/u)/2, dx=(1+u⁻²)du/2, and du=2v dv.  The
// integral becomes the rational integral
//
//	∫ (v+v⁻³)/(1+v) dv,
//
// whose partial fraction antiderivative is
//
//	v + 1/v - 1/(2v²) + log(v) - 2log(1+v).
//
// Since log(v)=1/2 log(u), substituting back gives the closed form below.
func tryIntegrateReciprocalOnePlusSqrtVarPlusSqrtOnePlusVarSquared(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	scale, ok := extractNumericConstant(bin.Left)
	if !ok || scale == nil || scale.Sign() == 0 {
		return "", false
	}

	den, ok := bin.Right.(*ast.BinaryExpr)
	if !ok || den == nil || den.Op != ast.BinaryAdd {
		return "", false
	}
	matchesDen := func(left, right ast.Expr) bool {
		return isOneLiteral(left) && isSqrtVarPlusSqrtOnePlusVarSquared(right, variable)
	}
	if !matchesDen(den.Left, den.Right) && !matchesDen(den.Right, den.Left) {
		return "", false
	}

	u := variable + "+sqrt(1+" + variable + "^2)"
	v := "sqrt(" + u + ")"
	base := "(1/2)*log(" + u + ")-2*log(1+" + v + ")+(-1/2)/(" + u + ")+1/" + v + "+" + v
	return normalizeKeptPatternResult(applyOuterScale(scale, base)), true
}

// tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadraticSqrtOnePlusVar handles
//
//	∫ sqrt(x + sqrt(1+x)) / ((1+x²)*sqrt(1+x)) dx.
//
// First set s=sqrt(1+x), so dx=2s ds and the integral becomes
//
//	∫ 2*sqrt(s²+s-1)/(s⁴-2s²+2) ds.
//
// The conic r²=s²+s-1 is rationalized by u=r-s. Then
//
//	s=(u²+1)/(1-2u),  r=(1+u-u²)/(1-2u),
//
// and the integral reduces exactly to the rational integral
//
//	∫ (-8u⁵+20u⁴-20u²+4)/(u⁸-4u⁶+8u⁵+20u⁴-48u³+40u²-8u+1) du.
//
// The denominator is squarefree over characteristic zero, so the final display
// uses the standard simple-root partial-fraction sum
// ∫P/Q = Σ_{Q(a)=0} P(a)/Q'(a) log(u-a).
func tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadraticSqrtOnePlusVar(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	if !isSqrtVarPlusSqrtOnePlusBaseVariable(bin.Left, variable) {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(bin.Right, &factors)
	if len(factors) != 2 {
		return "", false
	}
	sawSqrtOnePlus := false
	sawQuadraticDen := false
	for _, factor := range factors {
		if isSqrtOnePlusBaseVariable(factor, variable) {
			sawSqrtOnePlus = true
			continue
		}
		if isOnePlusVarSquared(factor, variable) {
			sawQuadraticDen = true
			continue
		}
		return "", false
	}
	if !sawSqrtOnePlus || !sawQuadraticDen {
		return "", false
	}

	// The exact Trager root-sum for the rationalized octic can be paired into
	// conjugate quadratic factors over Q(i,sqrt(1-i),sqrt(1+i)).  Emit that
	// paired real/complex arctan-atanh form directly instead of the raw Σ form.
	return nestedRadicalQuadraticSqrtOnePlusDisplay(variable), true
}

// tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadratic handles the sibling
//
//	∫ sqrt(x + sqrt(1+x)) / (1+x²) dx.
//
// The same substitutions as
// tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadraticSqrtOnePlusVar apply:
// s=sqrt(1+x), r=sqrt(s²+s-1), u=r-s. The only difference is the extra factor
// s in dx=2s ds, giving the rational numerator
//
//	4u⁶ - 8u⁵ + 8u + 4
//
// over the same squarefree denominator.
func tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadratic(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	if !isSqrtVarPlusSqrtOnePlusBaseVariable(bin.Left, variable) || !isOnePlusVarSquared(bin.Right, variable) {
		return "", false
	}

	// The bound root is a NEW name (rootSumBoundVariable): for the integration variable r the
	// summand would read log((sqrt(r+sqrt(1+r))-sqrt(1+r))-r), the root merged with the variable.
	z := rootSumBoundVariable(expr, variable, "r")
	u := "sqrt(" + variable + "+sqrt(1+" + variable + "))-sqrt(1+" + variable + ")"
	q := fmt.Sprintf("%[1]s^8-4*%[1]s^6+8*%[1]s^5+20*%[1]s^4-48*%[1]s^3+40*%[1]s^2-8*%[1]s+1", z)
	p := fmt.Sprintf("4*%[1]s^6-8*%[1]s^5+8*%[1]s+4", z)
	qPrime := fmt.Sprintf("8*%[1]s^7-24*%[1]s^5+40*%[1]s^4+80*%[1]s^3-144*%[1]s^2+80*%[1]s-8", z)
	base := "Σ_{" + z + ":" + q + "=0} ((" + p + ")/(" + qPrime + "))*log((" + u + ")-" + z + ")"
	return normalizeKeptPatternResult(base), true
}

func nestedRadicalQuadraticSqrtOnePlusDisplay(variable string) string {
	s := "sqrt(1+" + variable + ")"
	r := "sqrt(" + variable + "+sqrt(1+" + variable + "))"

	return "1/2*i*atanh(1/2*(2-sqrt(1-i)-(1+2*sqrt(1-i))*" + s + ")/(sqrt(-i+sqrt(1-i))*" + r + "))/sqrt((-1+i)/(i-sqrt(1-i)))" +
		"-1/2*i*arctan(1/2*(2+sqrt(1-i)-(1-2*sqrt(1-i))*" + s + ")/(sqrt(i+sqrt(1-i))*" + r + "))/sqrt((1-i)/(i+sqrt(1-i)))" +
		"+1/2*i*arctan(1/2*(2+sqrt(1+i)-(1-2*sqrt(1+i))*" + s + ")/(sqrt(-i+sqrt(1+i))*" + r + "))/sqrt((-1-i)/(i-sqrt(1+i)))" +
		"-1/2*i*atanh(1/2*(2-sqrt(1+i)-(1+2*sqrt(1+i))*" + s + ")/(sqrt(i+sqrt(1+i))*" + r + "))/sqrt((1+i)/(i+sqrt(1+i)))"
}

// tryIntegrateNestedSqrt2SqrtBase handles
//
//	∫ sqrt(sqrt(2)+sqrt(x)+sqrt(2+2*x+sqrt(8)*sqrt(x))) dx.
//
// With t=sqrt(x), write A=t+sqrt(2) and
// B=2+2*t²+sqrt(8)*t. Since A²-B=-t², the quadratic radical identity gives
//
//	sqrt(A+sqrt(B))
//	  = sqrt((A+i*t)/2) + sqrt((A-i*t)/2).
//
// The transformed integral is therefore a sum of two linear-radical power
// integrals in t because dx=2*t dt.
func tryIntegrateNestedSqrt2SqrtBase(expr ast.Expr, variable string) (string, bool) {
	split, ok := detectConstPlusSqrtBaseQuadraticRadicalSplit(expr, variable)
	if ok && isSqrtConst(split.constExpr, 2) {
		return buildConstPlusSqrtBaseQuadraticRadicalSplitPrimitive(split, variable), true
	}

	outer, ok := isSqrtCall(expr)
	if !ok || outer == nil || len(outer.Args) != 1 || !isSqrt2PlusSqrtBasePlusNestedQuadraticRadical(outer.Args[0], variable) {
		return "", false
	}
	s := "sqrt(" + variable + ")"
	r := "sqrt(2+2*" + variable + "+sqrt(8)*" + s + ")"
	y := "sqrt(sqrt(2)+" + s + "+" + r + ")"
	base := "(2/15)*(4*sqrt(2)+6*" + variable + "^(3/2)+2*" + s + "-sqrt(2)*(2*sqrt(2)-" + s + ")*" + r + ")*" + y + "/" + s
	return normalizeKeptPatternResult(base), true
}

// tryIntegrateConstPlusSqrtBaseNestedQuadraticRadical handles the family
//
//	∫ sqrt(c+sqrt(x)+sqrt((c+sqrt(x))²+x)) dx
//
// and the expanded equivalent
//
//	∫ sqrt(c+sqrt(x)+sqrt(c²+2*c*sqrt(x)+2*x)) dx.
//
// With t=sqrt(x), write A=c+t and B=A²+t². Since
// sqrt(A+sqrt(B)) = sqrt((A+i*t)/2) + sqrt((A-i*t)/2), the transformed
// integral is the sum of two linear-radical power integrals:
//
//	∫2*t*sqrt(a*t+b)dt = 4/a² * ((a*t+b)^(5/2)/5 - b*(a*t+b)^(3/2)/3).
func tryIntegrateConstPlusSqrtBaseNestedQuadraticRadical(expr ast.Expr, variable string) (string, bool) {
	split, ok := detectConstPlusSqrtBaseQuadraticRadicalSplit(expr, variable)
	if !ok {
		return "", false
	}
	return buildConstPlusSqrtBaseQuadraticRadicalSplitPrimitive(split, variable), true
}

// tryIntegrateOnePlusSqrtBaseNestedQuadraticRadical handles the c=1 member of
// the general constant-plus-sqrt-base split family:
//
//	∫ sqrt(1+sqrt(x)+sqrt(1+2*x+2*sqrt(x))) dx.
//
// With t=sqrt(x), write A=1+t and B=1+2*t+2*t². Since A²-B=-t²,
// the same quadratic-radical identity used in the sqrt(2) sibling applies:
//
//	sqrt(A+sqrt(B)) = sqrt((A+i*t)/2) + sqrt((A-i*t)/2).
//
// Integrating 2*t times those two linear radicals and simplifying the
// conjugate pair gives the compact real primitive emitted below.
func tryIntegrateOnePlusSqrtBaseNestedQuadraticRadical(expr ast.Expr, variable string) (string, bool) {
	split, ok := detectConstPlusSqrtBaseQuadraticRadicalSplit(expr, variable)
	if !ok || !isOneLiteral(split.constExpr) {
		return "", false
	}

	return buildConstPlusSqrtBaseQuadraticRadicalSplitPrimitive(split, variable), true
}

// tryIntegrateArcsinXOverSqrtOneMinusXSquared handles
//
//	∫ arcsin(x/sqrt(1-x²)) dx.
//
// Integration by parts with u=arcsin(x/sqrt(1-x²)) gives the remaining
// rationalized radical integral
//
//	∫ x/((1-x²)*sqrt(1-2x²)) dx = -arctan(sqrt(1-2x²)).
func tryIntegrateArcsinXOverSqrtOneMinusXSquared(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "arcsin" && name != "asin" {
		return "", false
	}
	if !isVarOverSqrtOneMinusVarSquared(call.Args[0], variable) {
		return "", false
	}
	arg := variable + "/sqrt(1-" + variable + "^2)"
	return normalizeKeptPatternResult(variable + "*arcsin(" + arg + ") + arctan(sqrt(1-2*" + variable + "^2))"), true
}

func isVarOverSqrtOneMinusVarSquared(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	return ok && bin != nil && bin.Op == ast.BinaryDiv &&
		isSymbolNamed(bin.Left, variable) &&
		isMatchingSqrtOneMinusXSquared(bin.Right, variable)
}

// tryIntegrateSecNestedRadicalCharlwood handles
//
//	∫ sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x))) dx
//
// and returns F = eps * (G(u) - G(1)) written out below (Ferratica-d523).
//
// DERIVATION. Put R1 = sqrt(-1+sec x), R2 = sqrt(1+sec x), f = sqrt(R2-R1) (the integrand),
// t = tan(x/2). Exactly (no branch choice): R2^2 - R1^2 = 2. Put
//
//	u := f/2^(1/4),   s := R1/R2,   eps := s/t = R1/(R2*t).
//
// Then
//
//	u^4 = f^4/2 = (R2-R1)^2/(R2^2-R1^2) = (R2-R1)/(R2+R1) = (1-s)/(1+s)   IDENTICALLY,
//	s^2 = (sec x - 1)/(sec x + 1) = t^2,   so   eps^2 = 1.
//
// eps is therefore a locally constant sign: 2*eps*D(eps) = D(eps^2) = 0 and eps is invertible, so
// D(eps) = 0 off the cuts and poles (the same one-line argument as for an idempotent in a
// characteristic-0 differential ring: e^2 = 1 gives 2*e*De = 0), and s = eps*t. On the real line
// eps = sign(x) for -pi/2 < x < pi/2. With s = eps*t,
//
//	dx = 2 dt/(1+t^2) = 2*eps ds/(1+s^2),
//	ds = -8 u^3/(1+u^4)^2 du,   1+s^2 = 2(1+u^8)/(1+u^4)^2,
//	f dx = 2^(1/4) u dx = -8*eps*2^(1/4) u^4/(1+u^8) du.
//
// The earlier version of this route substituted u = ((1-t)/(1+t))^(1/4) as if eps = +1, i.e. it
// used sqrt(z^2) = z for z = tan(x/2). That is right only where tan(x/2) > 0: at x = -0.4 its
// derivative was 1.3179 against the integrand 1.0731 (the integrand is even, so f(-0.4) =
// f(0.4) = 1.0731). It is the failure mode of the unwinding number (Corless-Jeffrey, The Unwinding
// Number, SIGSAM Bulletin 30(2) 1996): on principal branches (p.28, -pi < arg z <= pi)
// sqrt(z^2) = z*exp(pi*i*K(2 ln z)) (Thm 5(c), p.31, with v = 2, w = 1/2; the Aslaksen test
// sqrt(z^2), section 5.2 test 2, p.32), which is z exactly when K(2 ln z) = 0, i.e. arg z in
// (-pi/2, pi/2]. Here R1/R2 > 0 on the real line while tan(x/2) < 0 for x < 0, so eps = sign(x),
// not +1, and across a cut eps changes by a locally constant sign; no branch choice is made above
// (R2^2 - R1^2 = 2 and u^4 = (1-s)/(1+s) are identities), eps absorbs all of it.
//
// RATIONAL PART. -8*2^(1/4) u^4/(1+u^8) is proper (deg 4 < 8) with squarefree monic denominator,
// so by Bronstein, Symbolic Integration I, Thm 2.7.1 (printed pp.54-55)
//
//	G(u) := Σ_{r: r^8+1=0} (-8*2^(1/4)*r^4/(8*r^7)) * log(u - r)
//
// has G'(u) = -8*2^(1/4) u^4/(1+u^8). Then F := eps*G(u) has D(F) = eps*G'(u)*u' = f (eps is
// locally constant, and u' = -eps*(1+t^2)/(4 u^3 (1+s)^2) turns eps*G'(u)*u' into 2^(1/4) u = f).
//
// CONTINUITY ACROSS x = 0. eps jumps from -1 to +1 there, and G(u) does not vanish at u = 1, so
// eps*G(u) is discontinuous at 0 and is not an antiderivative on (-pi/2, pi/2), where f is
// continuous. G is determined only up to an additive constant on each side, so F := eps*(G(u) -
// G(1)) is the same antiderivative on each side separately. At x = 0, u -> 1 and eps*s = t, so
// F ~ -G'(1)*t/2 = 2^(1/4)*x: the shift makes the real antiderivative continuous with F(0) = 0 (F
// is odd, the integrand even), and F' = f is continuous. F is NOT analytic at 0, because f is not:
// R1 = sqrt(sec x - 1) ~ |x|/sqrt(2), so f = 2^(1/4)*(1 - |x|/4 + ...) and
// F = 2^(1/4)*(x - x|x|/8 + ...). The shift is written inside the logarithm,
// log((u-r)/(1-r)); 1-r != 0 because r^8 = -1, and for real x in (-pi/2, pi/2) the point
// (u-r)/(1-r) = 1 - (1-u)/(1-r), u in (0, 1], moves on a segment from 1 toward a point of real part
// 1/2 (Re 1/(1-r) = 1/2 on |r| = 1), so it never meets the cut of the principal log and no
// constant jump is introduced inside the interval. The ratio R1/(R2*tan(x/2)) is a removable 0/0
// at x = 0, like sin(x)/x.
//
// SPELLING. Everything is written with the integration variable and the compact Σ form this
// emitter has always used (the spaced display form "Σ_{r: P = 0}" is tracked by
// Ferratica-7ijn and is not produced here); the bound root variable is renamed when the
// integration variable is r.
// The emitted form is the same for every spelling the recognizer accepts, because all of them
// denote the same function: sec(x) may be spelled 1/cos(x), the radicand sec(x) - 1 may be written
// sec(x) - 1 or -1 + sec(x), and the minus may be a unary minus or a factor -1. It is NOT accepted
// for (-1) - sec(x) = -(1 + sec x), which is a different radicand (review finding, d523;
// TestSecNestedRadicalD523_Variations pins the declines). This is a theorem-only route: its output is not verified by
// differentiation here, so tests check it at real and complex points on both sides of 0.
func tryIntegrateSecNestedRadicalCharlwood(expr ast.Expr, variable string) (string, bool) {
	outer, ok := isSqrtCall(expr)
	if !ok || outer == nil || len(outer.Args) != 1 {
		return "", false
	}
	if !isSqrtOnePlusSecMinusSqrtSecMinusOne(outer.Args[0], variable) {
		return "", false
	}
	z := "r"
	if strings.EqualFold(variable, z) {
		z = "w"
	}
	t := "tan((1/2)*" + variable + ")"
	r1 := "sqrt(-1+sec(" + variable + "))"
	r2 := "sqrt(1+sec(" + variable + "))"
	// u = f/2^(1/4) with f the integrand itself; eps = R1/(R2*t) = sign(x) on the real line.
	u := "sqrt(-" + r1 + "+" + r2 + ")/sqrt(sqrt(2))"
	eps := r1 + "/(" + r2 + "*" + t + ")"
	c := "sqrt(sqrt(2))"
	q := z + "^8+1"
	p := "(-8*" + c + "*" + z + "^4)"
	qPrime := "8*" + z + "^7"
	base := "(" + eps + ")*Σ_{" + z + ":" + q + "=0} ((" + p + ")/(" + qPrime + "))*log((" + u + "-" + z + ")/(1-" + z + "))"
	return normalizeKeptPatternResult(base), true
}

// tryIntegrateSinOverSqrtOneMinusSinSixCharlwood handles
//
//	∫ sin(x)/sqrt(1-sin(x)^6) dx.
//
// This is the Charlwood/RUBI elementary reduction
//
//	(1/(2*sqrt(3))) atanh(sqrt(3)*cos(x)*(1+sin(x)^2)/(2*sqrt(1-sin(x)^6))).
func tryIntegrateSinOverSqrtOneMinusSinSixCharlwood(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	if !isSinOfVariable(bin.Left, variable) || !isSqrtOneMinusSinPower(bin.Right, variable, 6) {
		return "", false
	}
	arg := "(1/2)*cos(" + variable + ")*(1+sin(" + variable + ")^2)*sqrt(3)/sqrt(1-sin(" + variable + ")^6)"
	return normalizeKeptPatternResult("(1/2)*atanh(" + arg + ")/sqrt(3)"), true
}

func isSinOfVariable(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	return ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
		strings.EqualFold(strings.TrimSpace(call.Callee.Name), "sin") &&
		isSymbolNamed(call.Args[0], variable)
}

func isSqrtOneMinusSinPower(expr ast.Expr, variable string, power int64) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	bin, ok := call.Args[0].(*ast.BinaryExpr)
	return ok && bin != nil && bin.Op == ast.BinarySub &&
		isOneLiteral(bin.Left) &&
		isSinPowerOfVariable(bin.Right, variable, power)
}

func isSinPowerOfVariable(expr ast.Expr, variable string, power int64) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSinOfVariable(pow.Left, variable) {
		return false
	}
	return isRationalLiteralValue(pow.Right, power)
}

func isSqrtOnePlusSecMinusSqrtSecMinusOne(expr ast.Expr, variable string) bool {
	terms := collectAddTerms(expr)
	if len(terms) != 2 {
		return false
	}
	sawPlus := false
	sawMinus := false
	for _, term := range terms {
		if isSqrtOnePlusSec(term, variable) {
			sawPlus = true
			continue
		}
		if isNegativeSqrtSecMinusOne(term, variable) {
			sawMinus = true
			continue
		}
		return false
	}
	return sawPlus && sawMinus
}

func isNegativeSqrtSecMinusOne(expr ast.Expr, variable string) bool {
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		return isSqrtSecMinusOne(u.Expr, variable)
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		if isRationalLiteralValue(bin.Left, -1) {
			return isSqrtSecMinusOne(bin.Right, variable)
		}
		if isRationalLiteralValue(bin.Right, -1) {
			return isSqrtSecMinusOne(bin.Left, variable)
		}
	}
	return false
}

func isSqrtOnePlusSec(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	bin, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return false
	}
	return (isOneLiteral(bin.Left) && isSecOfVariable(bin.Right, variable)) ||
		(isOneLiteral(bin.Right) && isSecOfVariable(bin.Left, variable))
}

func isSqrtSecMinusOne(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	bin, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || bin == nil {
		return false
	}
	if bin.Op == ast.BinarySub {
		// ONLY sec(x) - 1. The mirror spelling (-1) - sec(x) is -(1 + sec x), a different radicand
		// (on the real line, where 1 + sec x > 0, its principal root is i*sqrt(1 + sec x), not the
		// real sqrt(sec x - 1)), so accepting it made tryIntegrateSecNestedRadicalCharlwood claim
		// sqrt(sqrt(1+sec x) - sqrt(-1-sec x)) and stamp the Charlwood antiderivative on a different
		// integrand (review finding, Ferratica-d523; worst relative error 0.67).
		return isSecOfVariable(bin.Left, variable) && isOneLiteral(bin.Right)
	}
	if bin.Op == ast.BinaryAdd {
		return (isSecOfVariable(bin.Left, variable) && isRationalLiteralValue(bin.Right, -1)) ||
			(isSecOfVariable(bin.Right, variable) && isRationalLiteralValue(bin.Left, -1))
	}
	return false
}

func isSecOfVariable(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
		strings.EqualFold(strings.TrimSpace(call.Callee.Name), "sec") &&
		isSymbolNamed(call.Args[0], variable) {
		return true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	return ok && bin != nil && bin.Op == ast.BinaryDiv &&
		isOneLiteral(bin.Left) &&
		isCosOfVariable(bin.Right, variable)
}

func isCosOfVariable(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	return ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
		strings.EqualFold(strings.TrimSpace(call.Callee.Name), "cos") &&
		isSymbolNamed(call.Args[0], variable)
}

func isSqrt2PlusSqrtBasePlusNestedQuadraticRadical(expr ast.Expr, variable string) bool {
	terms := collectAddTerms(expr)
	if len(terms) != 3 {
		return false
	}
	sawSqrt2 := false
	sawSqrtBase := false
	sawNested := false
	for _, term := range terms {
		switch {
		case isSqrtConst(term, 2):
			sawSqrt2 = true
		case isSqrtBaseVariable(term, variable):
			sawSqrtBase = true
		case isSqrtOfSqrt2BaseQuadratic(term, variable):
			sawNested = true
		default:
			return false
		}
	}
	return sawSqrt2 && sawSqrtBase && sawNested
}

func isSqrtOfSqrt2BaseQuadratic(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	terms := collectAddTerms(call.Args[0])
	if len(terms) != 3 {
		return false
	}
	sawConst2 := false
	sawTwoX := false
	sawSqrt8SqrtX := false
	for _, term := range terms {
		switch {
		case isRationalLiteralValue(term, 2):
			sawConst2 = true
		case isTwoTimesBaseVariable(term, variable):
			sawTwoX = true
		case isSqrt8TimesSqrtBaseVariable(term, variable):
			sawSqrt8SqrtX = true
		default:
			return false
		}
	}
	return sawConst2 && sawTwoX && sawSqrt8SqrtX
}

type constPlusSqrtBaseQuadraticSplit struct {
	constExpr     ast.Expr
	constText     string
	innerRadicand ast.Expr
	outerRadicand ast.Expr
}

func detectConstPlusSqrtBaseQuadraticRadicalSplit(expr ast.Expr, variable string) (*constPlusSqrtBaseQuadraticSplit, bool) {
	outer, ok := isSqrtCall(expr)
	if !ok || outer == nil || len(outer.Args) != 1 {
		return nil, false
	}

	terms := collectAddTerms(outer.Args[0])
	if len(terms) < 2 {
		return nil, false
	}

	var nested *ast.CallExpr
	rest := make([]ast.Expr, 0, len(terms)-1)
	for _, term := range terms {
		if call, ok := isSqrtCall(term); ok && call != nil && len(call.Args) == 1 &&
			!isSqrtBaseVariable(term, variable) &&
			exprDependsOnVariable(call.Args[0], variable) {
			if nested != nil {
				return nil, false
			}
			nested = call
			continue
		}
		rest = append(rest, term)
	}
	if nested == nil {
		return nil, false
	}

	constExpr, ok := matchConstPlusSqrtBaseTerms(rest, variable)
	if !ok {
		return nil, false
	}
	if !isConstPlusSqrtBaseQuadraticRadicand(nested.Args[0], constExpr, variable) {
		return nil, false
	}

	return &constPlusSqrtBaseQuadraticSplit{
		constExpr:     constExpr,
		constText:     strings.TrimSpace(formatExpr(constExpr)),
		innerRadicand: nested.Args[0],
		outerRadicand: outer.Args[0],
	}, true
}

func buildConstPlusSqrtBaseQuadraticRadicalSplitPrimitive(split *constPlusSqrtBaseQuadraticSplit, variable string) string {
	if split == nil {
		return ""
	}
	s := "sqrt(" + variable + ")"
	r := "sqrt(" + formatExpr(split.innerRadicand) + ")"
	y := "sqrt(" + formatExpr(split.outerRadicand) + ")"
	if isOneLiteral(split.constExpr) {
		base := "(2/15)*(2+6*" + variable + "^(3/2)+" + s + "-(2-" + s + ")*" + r + ")*" + y + "/" + s
		return normalizeKeptPatternResult(base)
	}

	c := split.constText
	c2 := constSquareText(split.constExpr)
	c3 := constCubeText(split.constExpr)
	base := "(2/15)*(2*" + c3 + "+6*" + variable + "^(3/2)+" + c2 + "*" + s + "-" + c + "*(2*" + c + "-" + s + ")*" + r + ")*" + y + "/" + s
	return normalizeKeptPatternResult(base)
}

func matchConstPlusSqrtBaseTerms(terms []ast.Expr, variable string) (ast.Expr, bool) {
	if len(terms) != 2 {
		return nil, false
	}
	leftSqrt := isSqrtBaseVariable(terms[0], variable)
	rightSqrt := isSqrtBaseVariable(terms[1], variable)
	switch {
	case leftSqrt && !rightSqrt && !exprDependsOnVariable(terms[1], variable):
		return terms[1], true
	case rightSqrt && !leftSqrt && !exprDependsOnVariable(terms[0], variable):
		return terms[0], true
	default:
		return nil, false
	}
}

func isConstPlusSqrtBaseExpr(expr ast.Expr, constExpr ast.Expr, variable string) bool {
	got, ok := matchConstPlusSqrtBaseTerms(collectAddTerms(expr), variable)
	return ok && sameRadicalSplitConst(got, constExpr)
}

func isConstPlusSqrtBaseQuadraticRadicand(expr ast.Expr, constExpr ast.Expr, variable string) bool {
	return isConstPlusSqrtBaseSquaredPlusBase(expr, constExpr, variable) ||
		isExpandedConstPlusSqrtBaseSquaredPlusBase(expr, constExpr, variable)
}

func isConstPlusSqrtBaseSquaredPlusBase(expr ast.Expr, constExpr ast.Expr, variable string) bool {
	terms := collectAddTerms(expr)
	if len(terms) != 2 {
		return false
	}
	sawBase := false
	sawSquare := false
	for _, term := range terms {
		switch {
		case isSymbolNamed(term, variable):
			sawBase = true
		case isConstPlusSqrtBaseSquare(term, constExpr, variable):
			sawSquare = true
		default:
			return false
		}
	}
	return sawBase && sawSquare
}

func isConstPlusSqrtBaseSquare(expr ast.Expr, constExpr ast.Expr, variable string) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	return ok && pow != nil && pow.Op == ast.BinaryPow &&
		isRationalLiteralValue(pow.Right, 2) &&
		isConstPlusSqrtBaseExpr(pow.Left, constExpr, variable)
}

func isExpandedConstPlusSqrtBaseSquaredPlusBase(expr ast.Expr, constExpr ast.Expr, variable string) bool {
	terms := collectAddTerms(expr)
	if len(terms) != 3 {
		return false
	}
	sawConstSq := false
	sawMiddle := false
	sawTwoBase := false
	for _, term := range terms {
		switch {
		case isConstSquaredTerm(term, constExpr):
			sawConstSq = true
		case isTwoConstTimesSqrtBaseTerm(term, constExpr, variable):
			sawMiddle = true
		case isTwoTimesBaseVariable(term, variable):
			sawTwoBase = true
		default:
			return false
		}
	}
	return sawConstSq && sawMiddle && sawTwoBase
}

func sameRadicalSplitConst(a ast.Expr, b ast.Expr) bool {
	return compactExprText(a) == compactExprText(b)
}

func compactExprText(expr ast.Expr) string {
	return strings.ReplaceAll(strings.TrimSpace(formatExpr(expr)), " ", "")
}

func isConstSquaredTerm(term ast.Expr, constExpr ast.Expr) bool {
	if c, ok := evalNumericRationalConstant(constExpr); ok && c != nil {
		want := new(big.Rat).Mul(c, c)
		if got, ok := evalNumericRationalConstant(term); ok && got != nil {
			return got.Cmp(want) == 0
		}
	}
	if rad, ok := sqrtConstRadicand(constExpr); ok && rad != nil {
		if got, ok := evalNumericRationalConstant(term); ok && got != nil {
			return got.Cmp(rad) == 0
		}
	}
	pow, ok := term.(*ast.BinaryExpr)
	return ok && pow != nil && pow.Op == ast.BinaryPow &&
		isRationalLiteralValue(pow.Right, 2) &&
		sameRadicalSplitConst(pow.Left, constExpr)
}

func isTwoConstTimesSqrtBaseTerm(term ast.Expr, constExpr ast.Expr, variable string) bool {
	coeffFactors, ok := coefficientFactorsOfSqrtBase(term, variable)
	if !ok {
		if rad, ok := sqrtConstRadicand(constExpr); ok && rad != nil {
			return isSqrtOfConstTimesBase(term, new(big.Rat).Mul(big.NewRat(4, 1), rad), variable) ||
				isScaledSqrtOfConstTimesBase(term, big.NewRat(2, 1), rad, variable)
		}
		return false
	}

	if c, ok := evalNumericRationalConstant(constExpr); ok && c != nil {
		want := new(big.Rat).Mul(big.NewRat(2, 1), c)
		if got, ok := evalNumericProduct(coeffFactors); ok && got != nil {
			return got.Cmp(want) == 0
		}
		return false
	}

	if rad, ok := sqrtConstRadicand(constExpr); ok && rad != nil {
		if len(coeffFactors) == 1 {
			if gotRad, ok := sqrtConstRadicand(coeffFactors[0]); ok && gotRad != nil {
				return gotRad.Cmp(new(big.Rat).Mul(big.NewRat(4, 1), rad)) == 0
			}
		}

		numeric := big.NewRat(1, 1)
		sawConst := false
		for _, factor := range coeffFactors {
			if r, ok := evalNumericRationalConstant(factor); ok && r != nil {
				numeric.Mul(numeric, r)
				continue
			}
			if sameRadicalSplitConst(factor, constExpr) {
				sawConst = true
				continue
			}
			return false
		}
		return sawConst && numeric.Cmp(big.NewRat(2, 1)) == 0
	}

	if len(coeffFactors) != 2 {
		return false
	}
	return (isRationalLiteralValue(coeffFactors[0], 2) && sameRadicalSplitConst(coeffFactors[1], constExpr)) ||
		(isRationalLiteralValue(coeffFactors[1], 2) && sameRadicalSplitConst(coeffFactors[0], constExpr))
}

func coefficientFactorsOfSqrtBase(expr ast.Expr, variable string) ([]ast.Expr, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return nil, false
	}
	out := make([]ast.Expr, 0, len(factors)-1)
	sawSqrtBase := false
	for _, factor := range factors {
		if isSqrtBaseVariable(factor, variable) {
			if sawSqrtBase {
				return nil, false
			}
			sawSqrtBase = true
			continue
		}
		out = append(out, factor)
	}
	return out, sawSqrtBase
}

func evalNumericProduct(factors []ast.Expr) (*big.Rat, bool) {
	out := big.NewRat(1, 1)
	for _, factor := range factors {
		r, ok := evalNumericRationalConstant(factor)
		if !ok || r == nil {
			return nil, false
		}
		out.Mul(out, r)
	}
	return out, true
}

func sqrtConstRadicand(expr ast.Expr) (*big.Rat, bool) {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return nil, false
	}
	r, ok := evalNumericRationalConstant(call.Args[0])
	if !ok || r == nil || r.Sign() < 0 {
		return nil, false
	}
	return r, true
}

func isSqrtOfConstTimesBase(expr ast.Expr, coeff *big.Rat, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 || coeff == nil {
		return false
	}
	var factors []ast.Expr
	collectMulFactorsSimple(call.Args[0], &factors)
	if len(factors) != 2 {
		return false
	}
	return (isSymbolNamed(factors[0], variable) && isRationalExprEqual(factors[1], coeff)) ||
		(isSymbolNamed(factors[1], variable) && isRationalExprEqual(factors[0], coeff))
}

func isScaledSqrtOfConstTimesBase(expr ast.Expr, scale *big.Rat, coeff *big.Rat, variable string) bool {
	if scale == nil || coeff == nil {
		return false
	}
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return false
	}
	numeric := big.NewRat(1, 1)
	sawSqrt := false
	for _, factor := range factors {
		if r, ok := evalNumericRationalConstant(factor); ok && r != nil {
			numeric.Mul(numeric, r)
			continue
		}
		if isSqrtOfConstTimesBase(factor, coeff, variable) {
			if sawSqrt {
				return false
			}
			sawSqrt = true
			continue
		}
		return false
	}
	return sawSqrt && numeric.Cmp(scale) == 0
}

func isRationalExprEqual(expr ast.Expr, want *big.Rat) bool {
	got, ok := evalNumericRationalConstant(expr)
	return ok && got != nil && want != nil && got.Cmp(want) == 0
}

func constSquareText(expr ast.Expr) string {
	if r, ok := evalNumericRationalConstant(expr); ok && r != nil {
		out := new(big.Rat).Mul(r, r)
		return rationalDisplayText(out)
	}
	if rad, ok := sqrtConstRadicand(expr); ok && rad != nil {
		return rationalDisplayText(rad)
	}
	c := strings.TrimSpace(formatExpr(expr))
	return "(" + c + ")^2"
}

func constCubeText(expr ast.Expr) string {
	if r, ok := evalNumericRationalConstant(expr); ok && r != nil {
		out := new(big.Rat).Mul(new(big.Rat).Mul(r, r), r)
		return rationalDisplayText(out)
	}
	if rad, ok := sqrtConstRadicand(expr); ok && rad != nil {
		c := strings.TrimSpace(formatExpr(expr))
		return rationalDisplayText(rad) + "*" + c
	}
	c := strings.TrimSpace(formatExpr(expr))
	return "(" + c + ")^3"
}

func rationalDisplayText(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return "(" + r.RatString() + ")"
}

func isSqrtBaseVariable(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	return ok && call != nil && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable)
}

func isSqrtConst(expr ast.Expr, value int64) bool {
	call, ok := isSqrtCall(expr)
	return ok && call != nil && len(call.Args) == 1 && isRationalLiteralValue(call.Args[0], value)
}

func isRationalLiteralValue(expr ast.Expr, value int64) bool {
	rat, ok := evalNumericRationalConstant(expr)
	return ok && rat != nil && rat.Cmp(big.NewRat(value, 1)) == 0
}

func isTwoTimesBaseVariable(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return false
	}
	return (isRationalLiteralValue(bin.Left, 2) && isSymbolNamed(bin.Right, variable)) ||
		(isRationalLiteralValue(bin.Right, 2) && isSymbolNamed(bin.Left, variable))
}

func isSqrt8TimesSqrtBaseVariable(expr ast.Expr, variable string) bool {
	if call, ok := isSqrtCall(expr); ok && call != nil && len(call.Args) == 1 && isEightTimesBaseVariable(call.Args[0], variable) {
		return true
	}
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) != 2 {
		return false
	}
	return (isSqrtConst(factors[0], 8) && isSqrtBaseVariable(factors[1], variable)) ||
		(isSqrtConst(factors[1], 8) && isSqrtBaseVariable(factors[0], variable))
}

func isEightTimesBaseVariable(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return false
	}
	return (isRationalLiteralValue(bin.Left, 8) && isSymbolNamed(bin.Right, variable)) ||
		(isRationalLiteralValue(bin.Right, 8) && isSymbolNamed(bin.Left, variable))
}

func isSqrtVarPlusSqrtOnePlusBaseVariable(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	arg, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || arg == nil || arg.Op != ast.BinaryAdd {
		return false
	}
	return (isSymbolNamed(arg.Left, variable) && isSqrtOnePlusBaseVariable(arg.Right, variable)) ||
		(isSymbolNamed(arg.Right, variable) && isSqrtOnePlusBaseVariable(arg.Left, variable))
}

func isSqrtVarPlusSqrtOnePlusVarSquared(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	arg, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || arg == nil || arg.Op != ast.BinaryAdd {
		return false
	}
	return (isSymbolNamed(arg.Left, variable) && isSqrtOnePlusVarSquared(arg.Right, variable)) ||
		(isSymbolNamed(arg.Right, variable) && isSqrtOnePlusVarSquared(arg.Left, variable))
}

func isSqrtOnePlusVarSquared(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	return isOnePlusVarSquared(call.Args[0], variable)
}

func isSqrtReciprocalVarPlusSqrtOnePlusReciprocalVar(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	arg, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || arg == nil || arg.Op != ast.BinaryAdd {
		return false
	}
	return (isReciprocalBaseVariable(arg.Left, variable) && isSqrtOnePlusReciprocalBaseVariable(arg.Right, variable)) ||
		(isReciprocalBaseVariable(arg.Right, variable) && isSqrtOnePlusReciprocalBaseVariable(arg.Left, variable))
}

func isSqrtOnePlusBaseVariable(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	return ok && call != nil && len(call.Args) == 1 && isOnePlusBaseVariable(call.Args[0], variable)
}

func isSqrtOnePlusReciprocalBaseVariable(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if ok && call != nil && len(call.Args) == 1 && isOnePlusReciprocalBaseVariable(call.Args[0], variable) {
		return true
	}
	return isNormalizedSqrtOnePlusReciprocalBaseVariable(expr, variable)
}

func isOnePlusReciprocalBaseVariable(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return false
	}
	return (isOneLiteral(bin.Left) && isReciprocalBaseVariable(bin.Right, variable)) ||
		(isOneLiteral(bin.Right) && isReciprocalBaseVariable(bin.Left, variable))
}

func isReciprocalBaseVariable(expr ast.Expr, variable string) bool {
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil {
		switch bin.Op {
		case ast.BinaryDiv:
			return isOneLiteral(bin.Left) && isSymbolNamed(bin.Right, variable)
		case ast.BinaryPow:
			if !isSymbolNamed(bin.Left, variable) {
				return false
			}
			exp, ok := evalNumericRationalConstant(bin.Right)
			return ok && exp != nil && exp.Cmp(big.NewRat(-1, 1)) == 0
		}
	}
	return false
}

func isNormalizedSqrtOnePlusReciprocalBaseVariable(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return false
	}
	if !isOnePlusBaseVariable(bin.Left, variable) {
		return false
	}
	call, ok := isSqrtCall(bin.Right)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	return isVarTimesOnePlusVar(call.Args[0], variable)
}

func isVarTimesOnePlusVar(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return false
	}
	return (isSymbolNamed(bin.Left, variable) && isOnePlusBaseVariable(bin.Right, variable)) ||
		(isSymbolNamed(bin.Right, variable) && isOnePlusBaseVariable(bin.Left, variable))
}

func isOnePlusVarSquared(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return false
	}
	return (isOneLiteral(bin.Left) && isVarSquared(bin.Right, variable)) ||
		(isOneLiteral(bin.Right) && isVarSquared(bin.Left, variable))
}

// tryIntegrateVarOverVarPlusSqrtOneMinusSqrtOnePlusVar handles
//
//	∫ x/(x + sqrt(1-sqrt(1+x))) dx
//
// using the exact nested radical substitution
//
//	u = sqrt(1 - sqrt(1+x)).
//
// Then sqrt(1+x)=1-u², x=u⁴-2u², and dx=4u(u²-1)du, so the integrand becomes
//
//	4u²(u²-2)(u²-1)/(u³-2u+1)
//	  = 4u³ - 4u - 4 - 4/(u²+u-1).
//
// Integrating the rational function and substituting back gives the primitive below.
func tryIntegrateVarOverVarPlusSqrtOneMinusSqrtOnePlusVar(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv || !isSymbolNamed(bin.Left, variable) {
		return "", false
	}

	den, ok := bin.Right.(*ast.BinaryExpr)
	if !ok || den == nil || den.Op != ast.BinaryAdd {
		return "", false
	}
	matchesDen := func(left, right ast.Expr) bool {
		return isSymbolNamed(left, variable) && isSqrtOneMinusSqrtOnePlusBaseVariable(right, variable)
	}
	if !matchesDen(den.Left, den.Right) && !matchesDen(den.Right, den.Left) {
		return "", false
	}

	u := "sqrt(1-sqrt(1+" + variable + "))"
	base := "8*atanh((1+2*" + u + ")/sqrt(5))/sqrt(5)+(1-sqrt(1+" + variable + "))^2+2*sqrt(1+" + variable + ")-4*" + u
	return base, true
}

func isSqrtOneMinusSqrtOnePlusBaseVariable(expr ast.Expr, variable string) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	arg, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || arg == nil || arg.Op != ast.BinarySub || !isOneLiteral(arg.Left) {
		return false
	}
	inner, ok := isSqrtCall(arg.Right)
	return ok && inner != nil && len(inner.Args) == 1 && isOnePlusBaseVariable(inner.Args[0], variable)
}

// tryIntegrateInvSqrtVarPlusSqrtVar handles ∫ dx/sqrt(x+sqrt(x)).
//
// With u = sqrt(x), dx = 2u du and the integral becomes
//
//	∫ 2u / sqrt(u^2+u) du = ∫ 2*sqrt(u/(u+1)) du.
//
// Then u = sinh^2(t) yields
//
//	2*sqrt(u(u+1)) - 2*arcsinh(sqrt(u)) + C.
//
// Substituting back u = sqrt(x) gives the elementary closed form below.
func tryIntegrateInvSqrtVarPlusSqrtVar(expr ast.Expr, variable string) (string, bool) {
	num, ok := matchNumeratorOverSqrtVarPlusSqrtVar(expr, variable)
	if !ok || !isOneLiteral(num) {
		return "", false
	}
	return buildNestedRadicalMonomialOverSqrtVarPlusSqrtVarPrimitive(big.NewRat(1, 1), 0, variable)
}

// tryIntegrateMonomialOverSqrtVarPlusSqrtVar handles
//
//	∫ c*x^n / sqrt(x + sqrt(x)) dx,  n ∈ Z_{\ge 1},
//
// by the exact substitutions u = sqrt(x), s = sqrt(u), which reduce the family to
//
//	4*c*∫ s^(4n+2)/sqrt(1+s^2) ds.
//
// Writing J_m = ∫ s^(2m)/sqrt(1+s^2) ds, the elementary recurrence
//
//	J_m = (1/(2m)) s^(2m-1) sqrt(1+s^2) - ((2m-1)/(2m)) J_{m-1},   J_0 = arcsinh(s),
//
// gives a closed form for every nonnegative integer n.
func tryIntegrateMonomialOverSqrtVarPlusSqrtVar(expr ast.Expr, variable string) (string, bool) {
	num, ok := matchNumeratorOverSqrtVarPlusSqrtVar(expr, variable)
	if !ok {
		return "", false
	}
	coeff, power, ok := matchNestedRadicalMonomialNumerator(num, variable)
	if !ok || coeff == nil || coeff.Sign() == 0 || power < 1 {
		return "", false
	}
	return buildNestedRadicalMonomialOverSqrtVarPlusSqrtVarPrimitive(coeff, power, variable)
}

// tryIntegratePolynomialOverSqrtVarPlusSqrtVar extends the same exact family to
// polynomial numerators P(x) ∈ Q[x] by linearity over the monomial primitives.
func tryIntegratePolynomialOverSqrtVarPlusSqrtVar(expr ast.Expr, variable string) (string, bool) {
	num, ok := matchNumeratorOverSqrtVarPlusSqrtVar(expr, variable)
	if !ok {
		return "", false
	}
	coeffs, ok := astToRatPolynomial(num, variable)
	if !ok {
		return "", false
	}
	nonZero := 0
	combinedPoly := map[int]*big.Rat{}
	combinedArcsinh := big.NewRat(0, 1)
	for deg, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		nonZero++
		polyCoeffs, arcsinhCoeff := nestedRadicalMonomialFamilyData(deg)
		scale := new(big.Rat).Mul(new(big.Rat).Set(coeff), big.NewRat(4, 1))
		for exp, termCoeff := range polyCoeffs {
			accumulateRatCoeff(combinedPoly, exp, new(big.Rat).Mul(scale, termCoeff))
		}
		combinedArcsinh = new(big.Rat).Add(combinedArcsinh, new(big.Rat).Mul(scale, arcsinhCoeff))
	}
	if nonZero < 2 {
		return "", false
	}
	return formatNestedRadicalFamilyPrimitive(combinedPoly, combinedArcsinh, variable)
}

func buildNestedRadicalMonomialOverSqrtVarPlusSqrtVarPrimitive(coeff *big.Rat, power int, variable string) (string, bool) {
	if coeff == nil || coeff.Sign() == 0 || power < 0 {
		return "", false
	}
	polyCoeffs, arcsinhCoeff := nestedRadicalMonomialFamilyData(power)
	scale := new(big.Rat).Mul(new(big.Rat).Set(coeff), big.NewRat(4, 1))
	return formatNestedRadicalFamilyPrimitive(scaleRatCoeffMap(polyCoeffs, scale), new(big.Rat).Mul(arcsinhCoeff, scale), variable)
}

// tryIntegrateMonomialTimesSqrtVarPlusSqrtVar handles
//
//	∫ c*x^n*sqrt(x + sqrt(x)) dx,  n ∈ Z_{\ge 0},
//
// by x = s^4, dx = 4*s^3 ds, which reduces the family to
//
//	4*c*∫ s^(4n+4)*sqrt(1+s^2) ds.
//
// Writing K_m = ∫ s^(2m)*sqrt(1+s^2) ds with m = 2n+2, the recurrence
//
//	K_m = (1/(2m+2))*s^(2m-1)*(1+s^2)^(3/2) - ((2m-1)/(2m+2))*K_(m-1),
//	K_0 = (1/2)*s*sqrt(1+s^2) + (1/2)*arcsinh(s),
//
// yields an elementary closed form for every n >= 0.
func tryIntegrateMonomialTimesSqrtVarPlusSqrtVar(expr ast.Expr, variable string) (string, bool) {
	coeff, power, ok := matchNestedRadicalMonomialTimesSqrtVarPlusSqrtVar(expr, variable)
	if !ok || coeff == nil || coeff.Sign() == 0 {
		return "", false
	}
	polyCoeffs, arcsinhCoeff := nestedRadicalMonomialTimesSqrtFamilyData(power)
	scale := new(big.Rat).Mul(new(big.Rat).Set(coeff), big.NewRat(4, 1))
	return formatNestedRadicalFamilyPrimitive(scaleRatCoeffMap(polyCoeffs, scale), new(big.Rat).Mul(arcsinhCoeff, scale), variable)
}

func formatNestedRadicalFamilyPrimitive(polyCoeffs map[int]*big.Rat, arcsinhCoeff *big.Rat, variable string) (string, bool) {
	if len(polyCoeffs) == 0 && (arcsinhCoeff == nil || arcsinhCoeff.Sign() == 0) {
		return "", false
	}
	u := "sqrt(" + variable + ")"
	su := "sqrt(" + u + ")"
	sqrtFactor := su + "*sqrt(1+" + u + ")"

	terms := make([]string, 0, 2)
	if polyStr := formatPolynomialInSqrtVar(polyCoeffs, variable); polyStr != "" && polyStr != "0" {
		switch polyStr {
		case "1":
			terms = append(terms, sqrtFactor)
		case "-1":
			terms = append(terms, "-"+sqrtFactor)
		default:
			terms = append(terms, formatCoeff(polyStr)+"*"+sqrtFactor)
		}
	}
	if arcsinhTerm := formatCoeffTimesSimpleTerm(arcsinhCoeff, "arcsinh("+su+")"); arcsinhTerm != "" {
		terms = append(terms, arcsinhTerm)
	}
	if len(terms) == 0 {
		return "", false
	}
	return normalizeKeptPatternResult(joinSignedTerms(terms)), true
}

func scaleRatCoeffMap(coeffs map[int]*big.Rat, scale *big.Rat) map[int]*big.Rat {
	if len(coeffs) == 0 {
		return map[int]*big.Rat{}
	}
	if scale == nil {
		scale = big.NewRat(1, 1)
	}
	scaled := make(map[int]*big.Rat, len(coeffs))
	for deg, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		scaled[deg] = new(big.Rat).Mul(new(big.Rat).Set(coeff), scale)
	}
	return scaled
}

func accumulateRatCoeff(coeffs map[int]*big.Rat, deg int, value *big.Rat) {
	if coeffs == nil || value == nil || value.Sign() == 0 {
		return
	}
	if existing, ok := coeffs[deg]; ok && existing != nil {
		coeffs[deg] = new(big.Rat).Add(existing, value)
		return
	}
	coeffs[deg] = new(big.Rat).Set(value)
}

func matchNumeratorOverSqrtVarPlusSqrtVar(expr ast.Expr, variable string) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil, false
	}
	if !isSqrtVarPlusSqrtVar(bin.Right, variable) {
		return nil, false
	}
	return bin.Left, true
}

func isSqrtVarPlusSqrtVar(expr ast.Expr, variable string) bool {
	denSqrt, ok := isSqrtCall(expr)
	if !ok || denSqrt == nil || len(denSqrt.Args) != 1 {
		return false
	}
	inside, ok := denSqrt.Args[0].(*ast.BinaryExpr)
	if !ok || inside == nil || inside.Op != ast.BinaryAdd {
		return false
	}
	if !isSymbolNamed(inside.Left, variable) {
		return false
	}
	innerSqrt, ok := isSqrtCall(inside.Right)
	if !ok || innerSqrt == nil || len(innerSqrt.Args) != 1 {
		return false
	}
	return isSymbolNamed(innerSqrt.Args[0], variable)
}

func matchNestedRadicalMonomialNumerator(expr ast.Expr, variable string) (*big.Rat, int, bool) {
	if expr == nil || variable == "" {
		return nil, 0, false
	}
	if rat, ok := evalNumericRationalConstant(expr); ok && rat != nil {
		return rat, 0, true
	}
	if isSymbolNamed(expr, variable) {
		return big.NewRat(1, 1), 1, true
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil {
		switch bin.Op {
		case ast.BinaryPow:
			if !isSymbolNamed(bin.Left, variable) {
				return nil, 0, false
			}
			exp, ok := evalNumericRationalConstant(bin.Right)
			if !ok || exp == nil || !exp.IsInt() || exp.Sign() < 0 {
				return nil, 0, false
			}
			return big.NewRat(1, 1), int(exp.Num().Int64()), true
		case ast.BinaryMul:
			if rat, ok := evalNumericRationalConstant(bin.Left); ok && rat != nil {
				if _, isConst := evalNumericRationalConstant(bin.Right); isConst {
					return nil, 0, false
				}
				_, pow, ok := matchNestedRadicalMonomialNumerator(bin.Right, variable)
				if !ok {
					return nil, 0, false
				}
				return rat, pow, true
			}
			if rat, ok := evalNumericRationalConstant(bin.Right); ok && rat != nil {
				if _, isConst := evalNumericRationalConstant(bin.Left); isConst {
					return nil, 0, false
				}
				_, pow, ok := matchNestedRadicalMonomialNumerator(bin.Left, variable)
				if !ok {
					return nil, 0, false
				}
				return rat, pow, true
			}
		}
	}
	return nil, 0, false
}

func matchNestedRadicalMonomialTimesSqrtVarPlusSqrtVar(expr ast.Expr, variable string) (*big.Rat, int, bool) {
	coeff := big.NewRat(1, 1)
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return nil, 0, false
	}
	sawRadical := false
	power := 0
	for _, factor := range factors {
		if rat, ok := evalNumericRationalConstant(factor); ok && rat != nil {
			coeff = new(big.Rat).Mul(coeff, rat)
			continue
		}
		if isSqrtVarPlusSqrtVar(factor, variable) {
			if sawRadical {
				return nil, 0, false
			}
			sawRadical = true
			continue
		}
		innerCoeff, innerPower, ok := matchNestedRadicalMonomialNumerator(factor, variable)
		if !ok || innerCoeff == nil {
			return nil, 0, false
		}
		coeff = new(big.Rat).Mul(coeff, innerCoeff)
		power += innerPower
	}
	if !sawRadical || coeff.Sign() == 0 {
		return nil, 0, false
	}
	return coeff, power, true
}

func nestedRadicalMonomialFamilyData(power int) (map[int]*big.Rat, *big.Rat) {
	// J_m = ∫ s^(2m)/sqrt(1+s^2) ds with m = 2*power + 1.
	m := 2*power + 1
	polyCoeffs := map[int]*big.Rat{}
	arcsinhCoeff := big.NewRat(1, 1)
	for j := 1; j <= m; j++ {
		next := make(map[int]*big.Rat, len(polyCoeffs)+1)
		next[j-1] = big.NewRat(1, int64(2*j))
		scalePrev := big.NewRat(int64(-(2*j - 1)), int64(2*j))
		for deg, coeff := range polyCoeffs {
			acc := big.NewRat(0, 1)
			if existing, ok := next[deg]; ok && existing != nil {
				acc = new(big.Rat).Set(existing)
			}
			next[deg] = new(big.Rat).Add(acc, new(big.Rat).Mul(scalePrev, coeff))
		}
		polyCoeffs = next
		arcsinhCoeff = new(big.Rat).Mul(scalePrev, arcsinhCoeff)
	}
	return polyCoeffs, arcsinhCoeff
}

func nestedRadicalMonomialTimesSqrtFamilyData(power int) (map[int]*big.Rat, *big.Rat) {
	// K_m = ∫ s^(2m)*sqrt(1+s^2) ds with m = 2*power + 2.
	m := 2*power + 2
	polyCoeffs := map[int]*big.Rat{0: big.NewRat(1, 2)}
	arcsinhCoeff := big.NewRat(1, 2)
	for j := 1; j <= m; j++ {
		next := make(map[int]*big.Rat, len(polyCoeffs)+2)
		boundaryCoeff := big.NewRat(1, int64(2*j+2))
		next[j-1] = new(big.Rat).Set(boundaryCoeff)
		next[j] = new(big.Rat).Set(boundaryCoeff)
		scalePrev := big.NewRat(int64(-(2*j - 1)), int64(2*j+2))
		for deg, coeff := range polyCoeffs {
			acc := big.NewRat(0, 1)
			if existing, ok := next[deg]; ok && existing != nil {
				acc = new(big.Rat).Set(existing)
			}
			next[deg] = new(big.Rat).Add(acc, new(big.Rat).Mul(scalePrev, coeff))
		}
		polyCoeffs = next
		arcsinhCoeff = new(big.Rat).Mul(scalePrev, arcsinhCoeff)
	}
	return polyCoeffs, arcsinhCoeff
}

func formatPolynomialInSqrtVar(coeffs map[int]*big.Rat, variable string) string {
	if len(coeffs) == 0 {
		return ""
	}
	maxDeg := 0
	for deg, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		if deg > maxDeg {
			maxDeg = deg
		}
	}
	terms := make([]string, 0, maxDeg+1)
	for deg := maxDeg; deg >= 0; deg-- {
		coeff := coeffs[deg]
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		monomial := formatSqrtVarMonomial(deg, variable)
		terms = append(terms, formatCoeffTimesSimpleTerm(coeff, monomial))
	}
	return joinSignedTerms(terms)
}

func formatSqrtVarMonomial(deg int, variable string) string {
	if deg <= 0 {
		return ""
	}
	sqrtVar := "sqrt(" + variable + ")"
	if deg == 1 {
		return sqrtVar
	}
	if deg%2 == 0 {
		exp := deg / 2
		if exp == 1 {
			return variable
		}
		return variable + "^" + strconv.Itoa(exp)
	}
	exp := (deg - 1) / 2
	if exp == 0 {
		return sqrtVar
	}
	if exp == 1 {
		return variable + "*" + sqrtVar
	}
	return variable + "^" + strconv.Itoa(exp) + "*" + sqrtVar
}

func formatCoeffTimesSimpleTerm(coeff *big.Rat, term string) string {
	if coeff == nil || coeff.Sign() == 0 {
		return ""
	}
	if term == "" {
		return formatRational(coeff)
	}
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return term
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-" + term
	}
	return formatCoeff(formatRational(coeff)) + "*" + term
}

func formatSimpleBasePowerPolynomial(coeffs []*big.Rat, base string) string {
	terms := make([]string, 0, len(coeffs))
	for power := len(coeffs) - 1; power >= 0; power-- {
		coeff := coeffs[power]
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		term := ""
		switch power {
		case 0:
			term = ""
		case 1:
			term = base
		default:
			term = base + "^" + strconv.Itoa(power)
		}
		terms = append(terms, formatCoeffTimesSimpleTerm(coeff, term))
	}
	return joinSignedTerms(terms)
}

// tryIntegrateSqrtLog detects sqrt(x)*log(x) patterns and applies integration by parts.
// ∫ sqrt(x)*log(x) dx = (2/3)*x^(3/2)*log(x) - (4/9)*x^(3/2)
// Also handles sqrt(x)^n * log(x) for small n.
func tryIntegrateSqrtLog(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryMul {
		return "", false
	}

	// Try both orderings: sqrt(x)*log(x) or log(x)*sqrt(x)
	leftCall, leftOK := binExpr.Left.(*ast.CallExpr)
	rightCall, rightOK := binExpr.Right.(*ast.CallExpr)

	if !leftOK || !rightOK {
		return "", false
	}

	// Helper to check if call is sqrt(variable)
	isSqrtOfVar := func(c *ast.CallExpr) bool {
		if c.Callee == nil || strings.ToLower(c.Callee.Name) != "sqrt" || len(c.Args) != 1 {
			return false
		}
		sym, ok := c.Args[0].(*ast.Symbol)
		return ok && sym.Name == variable
	}

	// Helper to check if call is log(variable)
	isLogOfVar := func(c *ast.CallExpr) bool {
		if c.Callee == nil {
			return false
		}
		funcName := strings.ToLower(c.Callee.Name)
		if (funcName != "log" && funcName != "ln") || len(c.Args) != 1 {
			return false
		}
		sym, ok := c.Args[0].(*ast.Symbol)
		return ok && sym.Name == variable
	}

	// Pattern: sqrt(x) * log(x)
	if isSqrtOfVar(leftCall) && isLogOfVar(rightCall) {
		// ∫ sqrt(x)*log(x) dx = (2/3)*x^(3/2)*log(x) - (4/9)*x^(3/2)
		return "(2/3)*" + variable + "^(3/2)*log(" + variable + ") - (4/9)*" + variable + "^(3/2)", true
	}
	if isSqrtOfVar(rightCall) && isLogOfVar(leftCall) {
		return "(2/3)*" + variable + "^(3/2)*log(" + variable + ") - (4/9)*" + variable + "^(3/2)", true
	}

	return "", false
}

func matchSqrtArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(call.Callee.Name) != "sqrt" {
		return nil, false
	}
	return call.Args[0], true
}

func matchSqrtOneMinusSquareArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || strings.ToLower(call.Callee.Name) != "sqrt" || len(call.Args) != 1 {
		return nil, false
	}

	arg := call.Args[0]
	binArg, ok := arg.(*ast.BinaryExpr)
	if !ok || binArg.Op != ast.BinarySub {
		return nil, false
	}
	if !isExprOne(binArg.Left) {
		return nil, false
	}

	inner, ok := extractSquareBase(binArg.Right)
	if !ok {
		return nil, false
	}
	return inner, true
}

func matchSqrtSquareMinusOneArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || strings.ToLower(call.Callee.Name) != "sqrt" || len(call.Args) != 1 {
		return nil, false
	}

	arg := call.Args[0]
	binArg, ok := arg.(*ast.BinaryExpr)
	if !ok || binArg.Op != ast.BinarySub {
		return nil, false
	}
	if !isExprOne(binArg.Right) {
		return nil, false
	}

	inner, ok := extractSquareBase(binArg.Left)
	if !ok {
		return nil, false
	}
	return inner, true
}

func matchSqrtSquarePlusOneArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || strings.ToLower(call.Callee.Name) != "sqrt" || len(call.Args) != 1 {
		return nil, false
	}

	arg := call.Args[0]
	binArg, ok := arg.(*ast.BinaryExpr)
	if !ok || binArg.Op != ast.BinaryAdd {
		return nil, false
	}

	if isExprOne(binArg.Left) {
		return extractSquareBase(binArg.Right)
	}
	if isExprOne(binArg.Right) {
		return extractSquareBase(binArg.Left)
	}
	return nil, false
}

// tryIntegrateReciprocalSqrtNestedSelf handles
//
//	∫ c / sqrt(u + sqrt(u)) dx
//
// where u = a*x + b is affine in x and c is a rational constant.
//
// Substitutions:
//
//	u = a*x+b, du = a dx
//	t = sqrt(u), s = sqrt(t+1)
//
// give a closed form:
//
//	∫ du/sqrt(u+sqrt(u))
//	  = 2*sqrt(1+sqrt(u))*sqrt(sqrt(u))
//	    - 2*log(sqrt(1+sqrt(u)) + sqrt(sqrt(u))).
func tryIntegrateReciprocalSqrtNestedSelf(expr ast.Expr, variable string) (string, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", false
	}

	num, ok := extractNumericConstant(div.Left)
	if !ok || num == nil {
		return "", false
	}

	outerSqrt, ok := div.Right.(*ast.CallExpr)
	if !ok || outerSqrt == nil || outerSqrt.Callee == nil ||
		strings.ToLower(outerSqrt.Callee.Name) != "sqrt" || len(outerSqrt.Args) != 1 {
		return "", false
	}

	innerAdd, ok := outerSqrt.Args[0].(*ast.BinaryExpr)
	if !ok || innerAdd == nil || innerAdd.Op != ast.BinaryAdd {
		return "", false
	}

	extractUSqrtU := func(left, right ast.Expr) (ast.Expr, bool) {
		if sq, ok := left.(*ast.CallExpr); ok && sq != nil && sq.Callee != nil &&
			strings.ToLower(sq.Callee.Name) == "sqrt" && len(sq.Args) == 1 &&
			sameExprKey(sq.Args[0], right) {
			return right, true
		}
		return nil, false
	}

	var u ast.Expr
	if cand, ok := extractUSqrtU(innerAdd.Left, innerAdd.Right); ok {
		u = cand
	} else if cand, ok := extractUSqrtU(innerAdd.Right, innerAdd.Left); ok {
		u = cand
	} else {
		return "", false
	}

	a, _, ok := matchLinearInX(u, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}

	uStr := stripOuterParens(formatExpr(u))
	if uStr == "" {
		return "", false
	}
	sqrtUStr := "sqrt(" + uStr + ")"
	quartUStr := "sqrt(" + sqrtUStr + ")"
	sStr := "sqrt(1 + " + sqrtUStr + ")"
	base := "2*" + sStr + "*" + quartUStr + " - 2*log(" + sStr + " + " + quartUStr + ")"

	scale := new(big.Rat).Quo(num, a)
	return applyOuterScale(scale, base), true
}

// formatSqrtRat formats sqrt of a rational number
func formatSqrtRat(r *big.Rat) string {
	if r == nil || r.Sign() <= 0 {
		return ""
	}
	if sqrt, ok := ratSqrt(r); ok {
		return formatRational(sqrt)
	}
	return "sqrt(" + formatRational(r) + ")"
}

// isMatchingSqrtOneMinusXSquared checks if expr is sqrt(1-x^2) or (1-x^2)^(1/2)
func isMatchingSqrtOneMinusXSquared(expr ast.Expr, variable string) bool {
	// Check for sqrt(1-x^2)
	if call, ok := expr.(*ast.CallExpr); ok {
		if call.Callee != nil && strings.ToLower(call.Callee.Name) == "sqrt" && len(call.Args) == 1 {
			// Check argument is 1-x^2
			if binArg, ok := call.Args[0].(*ast.BinaryExpr); ok && binArg.Op == ast.BinarySub {
				// Left should be 1
				if lit, ok := binArg.Left.(*ast.NumberLiteral); ok && lit.Value != nil && lit.Value.RatString() == "1" {
					// Right should be x^2
					if pow, ok := binArg.Right.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
						if sym, ok := pow.Left.(*ast.Symbol); ok && sym.Name == variable {
							if exp, ok := pow.Right.(*ast.NumberLiteral); ok && exp.Value != nil && exp.Value.RatString() == "2" {
								return true
							}
						}
					}
				}
			}
		}
	}
	return false
}

// getRadicandFromMinPoly extracts the radicand from y^n - f = 0 form.
func getRadicandFromMinPoly(minPoly *PolyOverField) string {
	if minPoly == nil || minPoly.Const == nil {
		return "f"
	}
	// MinPoly is y^n + Const, so radicand is -Const
	radicand := minPoly.Const.Neg()
	if radicand == nil {
		return "f"
	}
	return radicand.String()
}

func getRadicandFromMinPolyForTrace(minPoly *PolyOverField) string {
	radicand := strings.TrimSpace(getRadicandFromMinPoly(minPoly))
	if radicand == "" {
		return "f"
	}
	if algebraicTraceNeedsParens(radicand) {
		return "(" + radicand + ")"
	}
	return radicand
}

func algebraicTraceNeedsParens(expr string) bool {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return false
	}
	if strings.HasPrefix(expr, "(") && strings.HasSuffix(expr, ")") {
		return false
	}
	if strings.Contains(expr, " + ") || strings.Contains(expr, " - ") {
		return true
	}
	if strings.HasPrefix(expr, "-") {
		return true
	}
	return strings.Contains(expr, "/")
}
