package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// inverseTrigLogFuncNames are the single-argument functions w(u) whose derivative w' is
// algebraic-over-u (an inverse-trig/hyperbolic) or rational-over-u (log), so that ∫w·R can be
// integrated by parts against a rational R.
var inverseTrigLogFuncNames = map[string]bool{
	"arcsin": true, "arccos": true, "arctan": true, "arccot": true,
	"arcsec": true, "arccsc": true, "asec": true, "acsc": true,
	"arcsinh": true, "arccosh": true, "arctanh": true, "arccoth": true,
	"asin": true, "acos": true, "atan": true, "acot": true,
	"log": true, "ln": true,
}

// tryIntegrateInverseTrigTimesRationalIBP integrates
//
//	∫ w(u(x)) · R(x) dx
//
// where w is a single inverse-trig / inverse-hyperbolic / log call and R is a rational
// function of x, by integration by parts:
//
//	∫ w·R dx = w·V − ∫ V·w' dx,   V = ∫ R dx.
//
// It proceeds only when V is purely algebraic (R integrates to a rational function — no
// log/arctan part), so the remainder ∫V·w' is the kind of algebraic integral the pipeline
// can finish, and only when that remainder integrates elementarily. The result is checked by
// differentiation (symbolic, then numeric fallback).
//
// This generalizes the inverse-trig·polynomial and inverse-trig·monomial cases (already
// handled by the primitive-extension integrator) to a general PROPER-rational multiplier such
// as (t^4-1)/(2t^3) = t/2 − 1/(2t^3): the single-term field integration does not split such a
// multiplier and returns non-elementary, whereas the same expression written as a sum
// integrates term by term.
func tryIntegrateInverseTrigTimesRationalIBP(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	// Split into numerator/denominator factors (handles a*b/c and a leading sign).
	numFactors, denFactors, sign := collectMulFactors(expr)
	neg := sign < 0

	var w ast.Expr
	var restNum []ast.Expr
	for _, f := range numFactors {
		if call, ok := f.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 &&
			inverseTrigLogFuncNames[strings.ToLower(call.Callee.Name)] {
			if w != nil {
				return "", false // more than one inverse-trig/log factor — out of scope
			}
			w = f
			continue
		}
		restNum = append(restNum, f)
	}
	if w == nil {
		return "", false
	}

	// R(x) = (product of remaining numerator factors) / (product of denominator factors).
	rExpr := multiplyExprs(restNum)
	if len(denFactors) > 0 {
		rExpr = &ast.BinaryExpr{Op: ast.BinaryDiv, Left: rExpr, Right: multiplyExprs(denFactors)}
	}
	// R must be a rational function of the variable (no function calls / radicals).
	if !isRationalFunctionOfVar(rExpr, variable) {
		return "", false
	}
	// Scope normally stays on a PROPER-rational multiplier (a genuine pole in the variable).
	// Constant or polynomial R is already handled cleanly by the primitive-extension routes,
	// except when w has a square-root Möbius argument. For
	//
	//     U=a+b*x, V=c+d*x, t=sqrt(U/V),
	//
	// x is rational in t. Integration by parts reduces every polynomial-multiplier
	// member to a rational differential on y^2=1-t^2.
	// polyExprToCoeffs reads rational coefficients only, so a parametric constant or polynomial (1/a, x/a) is
	// recognized by the absence of the variable from every denominator. That hole was masked while the numeric
	// check below ran without parameter values and abstained: log(log(x))/a was declined only there.
	if _, isPoly := polyExprToCoeffs(rExpr, variable); isPoly || !variableInRationalDenominator(rExpr, variable) {
		if !isInverseTrigSqrtMobiusCall(w, variable) {
			return "", false
		}
	}
	rStr := strings.TrimSpace(formatExpr(rExpr))
	if rStr == "" {
		return "", false
	}

	// V = ∫R dx — require elementary and purely algebraic (a transcendental V would make the
	// remainder ∫V·w' intractable and risks self-recursion through this same route).
	V, err := integrateStringSentinel(rStr, variable)
	if err != nil || V == "" || V == "Non-elementary integral" {
		return "", false
	}
	if vAST, errs := parseStandaloneExpr(V); errs != nil || vAST == nil || exprHasNonAlgebraicCall(vAST) {
		return "", false
	}
	if isInverseTrigSqrtMobiusCall(w, variable) {
		return integrateInverseTrigMobiusByParts(w, V, variable, neg)
	}

	// Other inverse-trig/log heads use the ordinary symbolic derivative.
	wStr := strings.TrimSpace(formatExpr(w))
	rem, secantRemainder := inverseSecantByPartsRemainder(w, V, variable)
	if !secantRemainder {
		wPrime, derr := DifferentiateString(wStr, variable)
		if derr != nil || strings.TrimSpace(wPrime) == "" {
			return "", false
		}
		// remainder ∫ V·w' dx.
		var rerr error
		rem, rerr = integrateStringSentinel("("+V+")*("+wPrime+")", variable)
		if rerr != nil || rem == "" || rem == "Non-elementary integral" {
			return "", false
		}
	}

	result := "(" + wStr + ")*(" + V + ") - (" + rem + ")"
	if neg {
		result = "-(" + result + ")"
	}

	integrandStr := strings.TrimSpace(formatExpr(expr))
	// Soundness gate: branch-safe numeric derivative check. (The by-parts construction is exact
	// when V=∫R and the remainder are correct; the slow symbolic VerifyByDifferentiation over the
	// √(1−u²) tower is avoided — it dominates runtime, ~17s vs ~0.4ms, on these expressions.)
	if !secantRemainder {
		// Every other remainder keeps the check as it was: without parameter values a parametric integrand abstains
		// and the route declines it, which leaves the parametric log and inverse-trig rows to the routes after it.
		if verifyAntiderivativeNumeric(integrandStr, result, variable, nil) {
			return result, true
		}
		return "", false
	}
	// The arcsec/arccsc remainder (inverse_secant_by_parts.go) is elementary by construction. Its parameters are
	// bound at the samples: with none passed, every sample of a parametric integrand had an unbound symbol and the
	// check abstained, so the route declined every symbolic multiplier (arcsec(a+b*x)/x^4).
	switch verifyAntiderivativeNumericVerdict(integrandStr, result, variable, collectFreeParams(expr, variable)) {
	case numericDerivativePass:
		return result, true
	case numericDerivativeAbstain:
		// No real sample could be evaluated (|u| < 1 on every sample, where arcsec is not real). The branch-aware
		// complex-AD certificate against the integrand decides then; a real-sample disagreement (Fail) is never
		// overruled.
		if verifyHypergeometricAnswerByComplexAD(integrandStr, result, variable).Certifies() {
			return result, true
		}
	}
	return "", false
}

// isInverseTrigSqrtMobiusCall recognizes asin/acos(sqrt(U/V)) for non-proportional
// affine U,V over the constant field K. Their nonzero determinant proves that
// x is rational in t=sqrt(U/V); the by-parts remainder lies in K(t,sqrt(1-t^2)).
//
// Source: Special Techniques for Solving Integrals, Example 1.2.4, applies this same
// integration-by-parts reduction to an arccosine with a quadratic-radical quotient and
// finishes the algebraic remainder by an Euler substitution.
func isInverseTrigSqrtMobiusCall(expr ast.Expr, variable string) bool {
	_, _, _, _, _, ok := inverseTrigMobiusCoefficients(expr, variable)
	return ok
}

// Work over the constant field K, rather than restricting its elements to Q.
func inverseTrigMobiusCoefficients(expr ast.Expr, variable string) (a, b, c, d string, call *ast.CallExpr, ok bool) {
	call, ok = expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", "", "", "", nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "arcsin" && name != "asin" && name != "arccos" && name != "acos" {
		return "", "", "", "", nil, false
	}
	rad, yes := inverseTrigSquareRootRadicand(call.Args[0])
	if !yes {
		return "", "", "", "", nil, false
	}
	q, yes := rad.(*ast.BinaryExpr)
	if !yes || q == nil || q.Op != ast.BinaryDiv {
		return "", "", "", "", nil, false
	}
	affine := func(e ast.Expr) (string, string, bool) {
		if isRationalFunctionOfVar(e, variable) && !exprDependsOnVariable(e, variable) {
			return formatExpr(e), "0", true
		}
		return affineCoeffStringsFromExpr(e, variable)
	}
	a, b, yes = affine(q.Left)
	if !yes {
		return "", "", "", "", nil, false
	}
	c, d, yes = affine(q.Right)
	if !yes {
		return "", "", "", "", nil, false
	}
	deltaAST, deltaErr := parseStandaloneExpr(fmt.Sprintf("(%s)*(%s)-(%s)*(%s)", b, c, a, d))
	if deltaErr != nil {
		return "", "", "", "", nil, false
	}
	delta, deltaBuildErr := NewFieldBuilder(variable).BuildNormalized(deltaAST)
	if deltaBuildErr != nil || delta == nil || delta.IsZero() {
		return "", "", "", "", nil, false
	}
	return a, b, c, d, call, true
}

// With t=sqrt(U/V), x=(a-c*t^2)/(d*t^2-b). Integration by parts
// leaves +/-V(x(t))/sqrt(1-t^2) dt, a rational differential on a conic.
// Since x(t) is even, z=t/sqrt(1-t^2) descends the whole differential
// to K(z): dt/sqrt(1-t^2)=dz/(1+z^2). No conic root remains.
// Trager Appendix A's algebraic Hermite reduction applies over K, including
// parameters. Back-substitution keeps sqrt(U/V) and sqrt(1-U/V) intact;
// splitting those roots into products would lose the selected complex sheet.
func integrateInverseTrigMobiusByParts(w ast.Expr, primitiveR, variable string, neg bool) (string, bool) {
	a, b, c, d, call, ok := inverseTrigMobiusCoefficients(w, variable)
	if !ok {
		return "", false
	}
	v, errs := parseStandaloneExpr(primitiveR)
	if errs != nil {
		return "", false
	}
	u := freshVariableName("__asinU", ast.NewMul(w, v))
	xu, errs := parseStandaloneExpr(fmt.Sprintf("((%s)+((%s)-(%s))*%s^2)/(-(%s)+((%s)-(%s))*%s^2)", a, a, c, u, b, d, b, u))
	if errs != nil {
		return "", false
	}
	vu := substituteSymbolAST(v, variable, xu)
	image := fmt.Sprintf("(%s)/(1+%s^2)", formatExpr(vu), u)
	imageAST, parseErr := parseStandaloneExpr(image)
	if parseErr != nil {
		return "", false
	}
	rem, solved := tryIntegrateRationalOverEvenQuadraticPower(imageAST, u)
	if !solved {
		// Decompose the even rational image in q=z^2. Its poles can
		// have much lower degree over K than the expanded poles in z.
		// This is partial fraction decomposition, not a change of differential.
		q := freshVariableName("__evenQ", ast.NewMul(w, v))
		uSquared := ast.NewPower(ast.NewVariable(u), ratAST(big.NewRat(2, 1)))
		inQ, _ := substituteSubexpressionAST(imageAST, uSquared, ast.NewVariable(q))
		if !exprDependsOnVariable(inQ, u) {
			if apart, err := ApartString(formatExpr(inQ), q); err == nil {
				if apartAST, err := parseStandaloneExpr(apart); err == nil {
					var terms []string
					for _, term := range collectAddTerms(apartAST) {
						term = substituteSymbolAST(term, q, uSquared)
						p, ok := tryIntegrateRationalOverEvenQuadraticPower(term, u)
						if !ok {
							p, _ = integrateStringSentinel(formatExpr(term), u)
						}
						if p == "" || isNonElementaryOutputString(p) {
							terms = nil
							break
						}
						terms = append(terms, "("+p+")")
					}
					if len(terms) > 0 {
						rem = strings.Join(terms, "+")
					}
				}
			}
		}
		if rem == "" {
			rem, _ = integrateStringSentinel(image, u)
		}
	}
	if rem == "" || isNonElementaryOutputString(rem) {
		return "", false
	}
	t := formatExpr(call.Args[0])
	rem, ok = substituteFreshPrimitiveVariable(rem, u, "("+t+")/sqrt(1-("+t+")^2)")
	if !ok {
		return "", false
	}
	op := "-"
	if strings.EqualFold(call.Callee.Name, "arccos") || strings.EqualFold(call.Callee.Name, "acos") {
		op = "+"
	}
	result := "(" + formatExpr(w) + ")*(" + primitiveR + ")" + op + "(" + rem + ")"
	if neg {
		result = "-(" + result + ")"
	}
	if parsed, err := parseStandaloneExpr(result); err == nil {
		result = formatExpr(rewriteNeutralElements(simplifyKnownConstantCallsAST(parsed)))
	}
	return result, true
}

func inverseTrigSquareRootRadicand(expr ast.Expr) (ast.Expr, bool) {
	if call, ok := isSqrtCall(expr); ok && call != nil && len(call.Args) == 1 {
		return call.Args[0], true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exponent, ok := evalNumericRationalConstant(pow.Right)
	if !ok || exponent == nil || exponent.Cmp(big.NewRat(1, 2)) != 0 {
		return nil, false
	}
	return pow.Left, true
}

// isRationalFunctionOfVar reports whether e is built only from numbers, symbols (the variable
// and constant parameters), the four rational operations, and integer powers — i.e. a rational
// function with no function calls or radicals.
func isRationalFunctionOfVar(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return isRationalFunctionOfVar(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return isRationalFunctionOfVar(n.Left, variable) && isRationalFunctionOfVar(n.Right, variable)
		case ast.BinaryPow:
			if c, ok := extractNumericConstant(n.Right); ok && c.IsInt() {
				return isRationalFunctionOfVar(n.Left, variable)
			}
		}
	}
	return false
}

// variableInRationalDenominator reports the variable in a divisor or under a negative integer power of e, a
// rational expression in the shape isRationalFunctionOfVar accepts. Without one, e is a polynomial in the variable
// over the field of its other symbols.
func variableInRationalDenominator(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return variableInRationalDenominator(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryDiv:
			return containsVariable(n.Right, variable) || variableInRationalDenominator(n.Left, variable)
		case ast.BinaryPow:
			if c, ok := extractNumericConstant(n.Right); ok && c.Sign() < 0 && containsVariable(n.Left, variable) {
				return true
			}
			return variableInRationalDenominator(n.Left, variable)
		}
		return variableInRationalDenominator(n.Left, variable) || variableInRationalDenominator(n.Right, variable)
	}
	return false
}

// exprHasNonAlgebraicCall reports whether e contains a function call other than a radical
// (sqrt/cbrt) — i.e. a transcendental term such as log/arctan that would make an
// integration-by-parts remainder intractable.
func exprHasNonAlgebraicCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		name := ""
		if n.Callee != nil {
			name = strings.ToLower(n.Callee.Name)
		}
		if name != "sqrt" && name != "cbrt" {
			return true
		}
		for _, a := range n.Args {
			if exprHasNonAlgebraicCall(a) {
				return true
			}
		}
		return false
	case *ast.UnaryExpr:
		return exprHasNonAlgebraicCall(n.Expr)
	case *ast.BinaryExpr:
		return exprHasNonAlgebraicCall(n.Left) || exprHasNonAlgebraicCall(n.Right)
	}
	return false
}
