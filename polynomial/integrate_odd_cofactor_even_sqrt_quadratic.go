package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateOddCofactorEvenSqrtQuadratic integrates
//
//	∫ x · R(x²) / √(Q(x²)) dx
//
// where R is a rational function of x² and Q is a quadratic in x² (so √Q is the square
// root of a biquadratic, i.e. an EVEN quartic in x). The exact substitution u = x²,
// du = 2x dx turns the whole integrand into
//
//	(1/2) ∫ R(u) / √(q(u)) du,   q(u) = Q with x² ↦ u,
//
// a rational function of u and √(quadratic in u), which the existing sqrt-quadratic
// routes integrate — crucially INCLUDING the symbolic/parametric case via Euler's
// substitution over the parameter field. The exact algebraic core already handles this
// family for concrete rational coefficients (it integrates the genus-zero quartic curve
// directly), but with symbolic coefficients (α, k, …) the radicand factors over the
// parameter field and HermiteReduce fails, so those declined as "non-elementary".
//
// RUBI/Hearn parametric family (Ferratica): e.g.
// ∫ r/√(−α²+2e·r²−2k·r⁴) dr = −arctan((e−2k·r²)/(√2·√k·√(−α²+2e·r²−2k·r⁴)))/(2√2·√k).
//
// The reduction is exact; the assembled primitive is verified by differentiation (numeric
// with the free parameters bound, since symbolic coefficients defeat the in-field verifier
// on these radical forms) before it is returned.
func tryIntegrateOddCofactorEvenSqrtQuadratic(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}
	// A radical over an EVEN quartic is the whole point; a plain quadratic radicand is
	// the other handlers' scope and does not need this reduction.
	if !exprHasEvenQuarticSqrtRadicand(expr, variable) {
		return "", false
	}

	// g(x) = f(x)/x must be EVEN in x (all remaining powers of x are even), so that the
	// substitution x² ↦ u consumes every occurrence of the variable.
	gStr, gerr := SimplifyString("("+strings.TrimSpace(formatExpr(expr))+")/("+variable+")", variable)
	if gerr != nil || strings.TrimSpace(gStr) == "" {
		return "", false
	}
	gAST, gerrs := parser.Parse(gStr)
	if len(gerrs) > 0 || gAST == nil {
		return "", false
	}
	uVar := freshVariableName("uEvenSqrtQuad", expr)
	gU, ok := rewriteEvenPowersToU(gAST, variable, uVar)
	if !ok || gU == nil {
		return "", false
	}
	if containsVariable(gU, variable) {
		return "", false // a bare/odd power of x survived: not purely even
	}
	gUStr := strings.TrimSpace(formatExpr(gU))
	if gUStr == "" {
		return "", false
	}

	params := collectFreeParams(expr, variable)
	uIntegrand := "(1/2)*(" + gUStr + ")"
	uOutcome, aerr := IntegrateExpr(uIntegrand, uVar, &IntegrateOptions{
		Params:          append([]string(nil), params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if aerr != nil || uOutcome == nil {
		return "", false
	}
	uAnti := normalizeRedundantSymbolParens(normalizeKeptPatternResult(uOutcome.Formatted))
	if strings.TrimSpace(uAnti) == "" || strings.Contains(uAnti, "Non-elementary") {
		return "", false
	}
	// A CERTIFIED u-primitive (the inner outcome's own exact verification, e.g. the algebraic
	// core's in-field check of a parametric conic answer, Ferratica-xxwqk) carries over
	// to x through the exact substitution u = x^2 by the chain rule, so it needs no second check
	// of the back-substituted string, which the string verifiers cannot always perform (an
	// explicit sqrt(-2*k) log pair is complex for positive parameters and skipped by the symbolic
	// verifier).
	uCertified := uOutcome.Status == IntegrationStatusSuccess && uOutcome.Certificate != nil &&
		uOutcome.Certificate.Verification.Certifies()

	// Back-substitute u = x².
	uAntiAST, uerrs := parser.Parse(uAnti)
	if len(uerrs) > 0 || uAntiAST == nil {
		return "", false
	}
	xSquared := &ast.BinaryExpr{Op: ast.BinaryPow, Left: ast.NewVariable(variable), Right: ast.NewNumberLiteral(big.NewRat(2, 1))}
	// The exact u = x^n tidy of the other pullback routes (tidyExactDisplayText:
	// (x^2)^2 -> x^4, sqrt(1) -> 1, 1/c*a -> a/c; Ferratica-urqrw). It changes no value, and
	// the checks below run on the tidied text.
	out := tidyExactDisplayText(strings.TrimSpace(formatExpr(substituteSymbolAST(uAntiAST, uVar, xSquared))))
	if out == "" || containsVariable(mustParseOrNil(out), uVar) {
		return "", false
	}

	integrandStr := strings.TrimSpace(formatExpr(expr))
	// Verification: for these parameter signs the radicand −α²+2e·u−… is negative on part
	// of the real axis, so the integrand and the arctan/complex-log primitive are genuinely
	// complex-valued there and the real finite-difference verifier cannot sample them.
	// Symbolic differentiation certifies the identity over the algebraic function field
	// (and is sound here rather than a rubber-stamp: the u-integral is a COMPLETE symbolic
	// Euler primitive, and u=x² is an exact substitution, so d/dx F(x²)=2x·F'(x²) returns
	// the integrand by the chain rule). The real numeric check is kept as a fast accept for
	// the sub-family whose primitive is real.
	if uCertified {
		return out, true
	}
	if verifyAntiderivativeNumeric(integrandStr, out, variable, params) {
		return out, true
	}
	if ver := VerifyByDifferentiation(integrandStr, out, variable); ver.AcceptsUnskipped() {
		return out, true
	}
	return "", false
}

// mustParseOrNil parses s or returns nil (used only for a defensive residual-variable check).
func mustParseOrNil(s string) ast.Expr {
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 {
		return nil
	}
	return parsed
}

// exprHasEvenQuarticSqrtRadicand reports whether some sqrt(...) in expr has a radicand that
// is a polynomial in `variable` of degree in {3,4} whose ODD-degree coefficients all vanish
// — i.e. a genuine quadratic in x² that the u=x² reduction targets. (Degree ≤ 2 radicands
// are the plain sqrt-quadratic handlers' scope.)
func exprHasEvenQuarticSqrtRadicand(expr ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
				if radicandIsEvenQuartic(n.Args[0], variable) {
					found = true
					return
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(expr)
	return found
}

// radicandIsEvenQuartic reports whether radicand is a polynomial in variable whose only
// occurrences of the variable are EVEN powers with a maximum degree of exactly 4 — i.e. a
// genuine quadratic in x² (√ of a biquadratic). Coefficients may be symbolic; the check is
// purely structural on the (simplified) radicand, so it needs no coefficient field.
func radicandIsEvenQuartic(radicand ast.Expr, variable string) bool {
	simplified := radicand
	if s, err := SimplifyString(strings.TrimSpace(formatExpr(radicand)), variable); err == nil && strings.TrimSpace(s) != "" {
		if parsed, errs := parser.Parse(s); len(errs) == 0 && parsed != nil {
			simplified = parsed
		}
	}
	evenOnly, maxDeg, present := variablePowerProfile(simplified, variable)
	return present && evenOnly && maxDeg == 4
}

// variablePowerProfile walks e and reports whether every occurrence of variable is an even
// power (evenOnly), the maximum such power (maxDeg), and whether the variable occurs at all
// (present). A bare variable or an odd/ non-integer power sets evenOnly=false.
func variablePowerProfile(e ast.Expr, variable string) (evenOnly bool, maxDeg int, present bool) {
	evenOnly = true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.Symbol:
			if v.Name == variable {
				present = true
				evenOnly = false // bare x is an odd (first) power
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if s, isSym := v.Left.(*ast.Symbol); isSym && s.Name == variable {
					present = true
					exp, ok := extractSimpleRationalLiteral(v.Right)
					if !ok || exp == nil || !exp.IsInt() || exp.Sign() <= 0 {
						evenOnly = false
						return
					}
					k := int(exp.Num().Int64())
					if k%2 != 0 {
						evenOnly = false
						return
					}
					if k > maxDeg {
						maxDeg = k
					}
					return
				}
			}
			walk(v.Left)
			walk(v.Right)
		}
	}
	walk(e)
	return evenOnly, maxDeg, present
}

// rewriteEvenPowersToU clones e and rewrites every x^(2m) to u^m (and x^0 stays). A bare x
// (Symbol) or an odd power x^(2m+1) makes the form non-even; the caller detects that as a
// surviving `variable`. Powers with non-integer or non-literal exponents are left as-is
// (the surviving-variable check then rejects them).
func rewriteEvenPowersToU(e ast.Expr, variable, uVar string) (ast.Expr, bool) {
	switch n := e.(type) {
	case nil:
		return nil, true
	case *ast.NumberLiteral:
		return n, true
	case *ast.Symbol:
		return n, true // a bare `variable` here is caught by the surviving-variable check
	case *ast.UnaryExpr:
		inner, ok := rewriteEvenPowersToU(n.Expr, variable, uVar)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			ra, ok := rewriteEvenPowersToU(a, variable, uVar)
			if !ok {
				return nil, false
			}
			args[i] = ra
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if s, isSym := n.Left.(*ast.Symbol); isSym && s.Name == variable {
				if exp, ok := extractSimpleRationalLiteral(n.Right); ok && exp != nil && exp.IsInt() {
					k := exp.Num()
					if k.Sign() > 0 && new(big.Int).And(k, big.NewInt(1)).Sign() == 0 {
						half := new(big.Int).Rsh(k, 1)
						return &ast.BinaryExpr{
							Op:    ast.BinaryPow,
							Left:  ast.NewVariable(uVar),
							Right: ast.NewNumberLiteral(new(big.Rat).SetInt(half)),
						}, true
					}
				}
			}
		}
		left, ok := rewriteEvenPowersToU(n.Left, variable, uVar)
		if !ok {
			return nil, false
		}
		right, ok := rewriteEvenPowersToU(n.Right, variable, uVar)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	default:
		return e, true
	}
}
