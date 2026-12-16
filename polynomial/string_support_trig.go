package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

func tryIntegrateTrigOfFractionalPower(parsed ast.Expr, baseVar string) (string, bool) {
	// Only handle sin(x^(1/n)) and cos(x^(1/n)) for integer n>=2.
	//
	// The closed form is obtained by substitution t = x^(1/n) so x=t^n and dx = n*t^(n-1) dt,
	// reducing the integral to n*∫ t^(n-1) * sin(t) dt (or cos(t)), which is elementary.
	fn, n, tStr, scale, ok := parseTrigFractionalPowerInput(parsed, baseVar)
	if !ok {
		return "", false
	}
	target := buildTrigFractionalPowerCoefficients(fn, n)
	if scale == nil || scale.Sign() == 0 {
		return "", false
	}
	if scale.Cmp(big.NewRat(1, 1)) != 0 {
		invScale := new(big.Rat).Inv(scale)
		scaleTrigFracPoly(target, invScale)
	}
	out := formatTrigFractionalPowerResult(target, tStr)
	if out == "" {
		return "", false
	}
	return out, true
}

// tryIntegrateHalfAngleSinCosHalfIntegerPower handles the half-angle perfect-square family
//
//	(1 ± sin(u))^(n/2), (1 ± cos(u))^(n/2),  n positive odd,
//
// for affine u=a*x+b.  The source identities are the standard half-angle formulas
// 1-cos(u)=2*sin(u/2)^2, 1+cos(u)=2*cos(u/2)^2, and the phase-shifted variants
// 1±sin(u)=2*sin(pi/4±u/2)^2.  Thus the integrand is locally
// 2^(n/2) times an integer trig power, and the existing odd-power substitution
// recurrence gives a finite elementary primitive before the generic hypertangent
// or algebraic routes can build a much larger tower.
//
// BRANCH (Ferratica-23vv; Corless-Jeffrey, The Unwinding Number, SIGSAM Bull. 30(2),
// 1996, p.28 and the sqrt(z^2) test p.32).  "Locally" is the whole point: with base = 2*h^2
// (h = the half-angle factor T(phase) below), the PRINCIPAL root is sqrt(base) = sqrt(2)*eps*h
// where eps := sqrt(base)/(sqrt(2)*h) satisfies eps^2 = 1 identically.  So D(eps) = 0 off the
// zeros of h and the cuts of sqrt (2*eps*D(eps) = D(eps^2) = 0 and eps is invertible: the same
// one-line argument CLAUDE.md gives for idempotents), i.e. eps is a locally constant +-1, and
// for odd n
//
//	base^(n/2) = sqrt(base)^n = 2^(n/2) * eps^n * h^n = 2^(n/2) * eps * h^n   exactly.
//
// The route builds G, an antiderivative of 2^(n/2)*h^n, which is correct only where eps = +1
// (cos(u/2) > 0 for 1+cos u, ...; it is off by the factor eps = -1, a relative error of 2,
// elsewhere, e.g. sqrt(1+cos x) for cos(x/2) < 0).  The antiderivative on EVERY region is
//
//	F = eps*G = (sqrt(base)/(sqrt(2)*h)) * G = sqrt(2)*h*G/sqrt(base)   (eps = 1/eps),
//
// written with the integrand's own radical, so the sign follows the radical on each branch
// component and no radical is merged.  With G = sqrt(2)*P (P the primitive of 2^((n-1)/2)*h^n
// built below) this is exactly 2*h*P/sqrt(base).  Example: sqrt(1+cos x) -> 2*sin(x)/sqrt(1+cos x)
// = 2*sqrt(1+cos x)*tan(x/2) (D = sqrt(2)*eps*cos(x/2) = sqrt(1+cos x)).  F is differentiable
// with D F = base^(n/2) on each connected region between zeros of h; it is NOT continuous
// across a zero of h (eps flips there), which a primitive on C minus the cuts does not require
// (piecewise constants are part of an antiderivative there).  Even n has no radical and is
// not handled here.  A negative odd n carries the same factor (see the m = -n branch).
func tryIntegrateHalfAngleSinCosHalfIntegerPower(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		// The sqrt-call spelling sqrt(1±trig(u)) is the same family at n=1.
		if call, okCall := expr.(*ast.CallExpr); okCall && call.Callee != nil &&
			strings.ToLower(call.Callee.Name) == "sqrt" && len(call.Args) == 1 {
			pow = &ast.BinaryExpr{Op: ast.BinaryPow, Left: call.Args[0], Right: ratToAST(big.NewRat(1, 2))}
			return tryIntegrateHalfAngleSinCosHalfIntegerPower(pow, variable)
		}
		// Reciprocal shapes c/sqrt(1±trig(u)) and c/(1±trig(u))^(m/2) are the same
		// family with negated exponent; re-dispatch them as c·(base)^(−q).
		div, isDiv := expr.(*ast.BinaryExpr)
		if !isDiv || div == nil || div.Op != ast.BinaryDiv {
			return "", false
		}
		c, okC := extractSimpleRationalLiteral(div.Left)
		if !okC || c == nil || c.Sign() == 0 {
			return "", false
		}
		var baseExpr ast.Expr
		var q *big.Rat
		if call, okCall := div.Right.(*ast.CallExpr); okCall && call.Callee != nil &&
			strings.ToLower(call.Callee.Name) == "sqrt" && len(call.Args) == 1 {
			baseExpr = call.Args[0]
			q = big.NewRat(1, 2)
		} else if p, okP := div.Right.(*ast.BinaryExpr); okP && p.Op == ast.BinaryPow {
			if e, okE := extractSimpleRationalLiteral(p.Right); okE && e != nil {
				baseExpr = p.Left
				q = e
			}
		}
		if baseExpr == nil || q == nil || q.Sign() == 0 {
			return "", false
		}
		negQ := new(big.Rat).Neg(q)
		recon := "(" + strings.TrimSpace(formatExpr(baseExpr)) + ")^(" + negQ.RatString() + ")"
		reParsed, errs := parser.Parse(recon)
		if len(errs) != 0 || reParsed == nil {
			return "", false
		}
		inner, okI := tryIntegrateHalfAngleSinCosHalfIntegerPower(reParsed, variable)
		if !okI || strings.TrimSpace(inner) == "" {
			return "", false
		}
		if c.Cmp(big.NewRat(1, 1)) == 0 {
			return inner, true
		}
		return normalizeKeptPatternResult("(" + c.RatString() + ")*(" + inner + ")"), true
	}
	expRat, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || expRat == nil || expRat.Sign() == 0 || expRat.Denom().Cmp(big.NewInt(2)) != 0 {
		return "", false
	}
	n, err := bigIntToIntChecked(expRat.Num(), "half-angle trig radical power")
	if err != nil || n == 0 || n%2 == 0 {
		return "", false
	}

	fn, argExpr, sign, ok := matchOnePlusMinusSinCos(pow.Left)
	if !ok || argExpr == nil || sign == 0 {
		return "", false
	}
	argStr := strings.TrimSpace(formatExpr(argExpr))
	if argStr == "" {
		return "", false
	}
	baseScale, ok := affineTrigRationalScale(argStr, variable)
	if !ok || baseScale == nil || baseScale.Sign() == 0 {
		return "", false
	}

	phaseTrig, phaseArg, phaseScale := halfAnglePowerTrigData(fn, argStr, sign, baseScale)
	if phaseTrig == "" || phaseArg == "" || phaseScale == nil || phaseScale.Sign() == 0 {
		return "", false
	}

	if n < 0 {
		// Negative odd n: (1±trig(u))^(n/2) = 2^(n/2)·T(phase)^n exactly (the same
		// half-angle perfect squares), i.e. a csc/sec power 1/T(phase)^m with m = −n,
		// scaled by 1/(2^((m−1)/2)·√2). The pipeline integrates those by the standard
		// reduction; the assembled result must pass the numeric derivative gate
		// (RUBI audit family 1/sqrt(1±cos 2x), 1/(1−cos 3x)^(3/2),
		// Ferratica-ts9y).
		m := -n
		sub := "1/(" + phaseTrig + "(" + phaseArg + "))^" + strconv.Itoa(m)
		if m == 1 {
			sub = "1/(" + phaseTrig + "(" + phaseArg + "))"
		}
		inner, ierr := integrateStringSentinel(sub, variable)
		if ierr != nil || strings.TrimSpace(inner) == "" || strings.Contains(inner, "Non-elementary") {
			return "", false
		}
		// Sign-carrying assembly: base = 2·T(phase)² exactly, so base^(−m/2) =
		// 2^(−m/2)·sgn(T)·T^(−m) for odd m, and sgn(T) = sqrt(2)·T/sqrt(base)
		// wherever T ≠ 0. Folding the signum into the ORIGINAL radical keeps one
		// expression valid on every branch component (sign flips only happen across
		// the integrand's own poles), so the numeric derivative gate certifies it
		// globally: F = (1/2^((m−1)/2))·T(phase)·(∫T^(−m))/sqrt(base).
		baseStr := strings.TrimSpace(formatExpr(pow.Left))
		if baseStr == "" {
			return "", false
		}
		out := "(" + phaseTrig + "(" + phaseArg + "))*(" + inner + ")/sqrt(" + baseStr + ")"
		if m > 1 {
			out = "(1/" + new(big.Int).Lsh(big.NewInt(1), uint((m-1)/2)).String() + ")*" + out
		}
		out = normalizeKeptPatternResult(out)
		exprStr := strings.TrimSpace(formatExpr(expr))
		if exprStr == "" || !verifyAntiderivativeNumeric(exprStr, out, variable, nil) {
			return "", false
		}
		return out, true
	}

	rationalCoeff := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint((n-1)/2)))
	var primitive string
	switch phaseTrig {
	case "sin":
		primitive = integrateTrigSinOddPowerProduct(phaseArg, phaseScale, rationalCoeff, n, 0)
	case "cos":
		primitive = integrateTrigCosOddPowerProduct(phaseArg, phaseScale, rationalCoeff, 0, n)
	default:
		return "", false
	}
	primitive = strings.TrimSpace(primitive)
	if primitive == "" {
		return "", false
	}
	exprStr := strings.TrimSpace(formatExpr(expr))
	baseStr := strings.TrimSpace(formatExpr(pow.Left))
	if exprStr == "" || baseStr == "" {
		return "", false
	}
	// F = eps*G with G = sqrt(2)*primitive the eps = +1 antiderivative (see the BRANCH note in the
	// doc comment): eps = sqrt(2)*T/sqrt(base) because eps = 1/eps, so
	// F = sqrt(2)*T/sqrt(base) * sqrt(2)*primitive = 2*T*primitive/sqrt(base). Before 23vv this
	// was returned only when the plain sqrt(2)*primitive failed a REAL-axis derivative check, so
	// whenever cos(x/2) etc. happened to be positive on the sampled points the eps = +1 form
	// shipped, and it is wrong (relative error 2) wherever the half-angle factor is negative.
	// The real-axis numeric derivative check below is only a transcription guard; a failure is a
	// decline ("not handled"), never a verdict about the integral.
	signed := normalizeKeptPatternResult(
		"2*(" + phaseTrig + "(" + phaseArg + "))*(" + primitive + ")/sqrt(" + baseStr + ")")
	if !verifyAntiderivativeNumeric(exprStr, signed, variable, nil) {
		return "", false
	}
	return signed, true
}

func halfAnglePowerTrigData(funcName, argStr string, sign int, baseScale *big.Rat) (trigName, phaseArg string, phaseScale *big.Rat) {
	if baseScale == nil || baseScale.Sign() == 0 || argStr == "" {
		return "", "", nil
	}
	halfScale := new(big.Rat).Quo(new(big.Rat).Set(baseScale), big.NewRat(2, 1))
	halfArg := "(" + argStr + ")/2"
	switch funcName {
	case "cos":
		if sign > 0 {
			return "cos", halfArg, halfScale
		}
		return "sin", halfArg, halfScale
	case "sin":
		if sign > 0 {
			return "sin", "pi/4+" + halfArg, halfScale
		}
		negHalfScale := new(big.Rat).Neg(halfScale)
		return "sin", "pi/4-" + halfArg, negHalfScale
	default:
		return "", "", nil
	}
}

type affineTrigSubstitutionCandidate struct {
	base    ast.Expr
	trig    string
	arg     ast.Expr
	offset  *big.Rat
	scale   *big.Rat
	baseStr string
}

// tryIntegrateAffineTrigDerivativeSubstitution handles exact chain-rule substitutions
//
//	cos(theta)*R(a+b*sin(theta), cos(theta)^2)  and
//	sin(theta)*R(a+b*cos(theta), sin(theta)^2),
//
// for affine theta with rational slope and rational a,b.  After removing the
// derivative trig factor, the complementary square is reduced by sin^2+cos^2=1
// and w=a+b*T(theta) turns the problem into a one-variable algebraic/rational
// power integral.  This is the simple trig-substitution case described before
// the general Weierstrass substitution, and it should run before the generic
// hypertangent/algebraic tower can construct a much larger field.
func tryIntegrateAffineTrigDerivativeSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	for _, cand := range collectAffineTrigSubstitutionCandidates(expr, variable) {
		argStr := strings.TrimSpace(formatExpr(cand.arg))
		argScale, ok := affineTrigRationalScale(argStr, variable)
		if !ok || argScale == nil || argScale.Sign() == 0 {
			continue
		}

		derivTrig := "cos"
		derivSign := big.NewRat(1, 1)
		if cand.trig == "cos" {
			derivTrig = "sin"
			derivSign.Neg(derivSign)
		}
		rest, ok := removeOneTrigFactor(expr, derivTrig, cand.arg)
		if !ok || rest == nil {
			continue
		}

		tmpVar := "__trigsub_w"
		transformed, ok := transformAffineTrigSubstitutionRest(rest, cand, ast.NewVariable(tmpVar))
		if !ok || transformed == nil {
			continue
		}
		transformed = normalizeAffineTrigChebyshevPowerBases(transformed, tmpVar)
		syms := map[string]bool{}
		collectFreeSymbols(transformed, syms)
		if syms[variable] {
			continue
		}
		if isPlainUnitAffineTrigCandidate(cand) && !plainAffineTrigSubstitutionNeedsChebyshev(transformed, tmpVar) {
			// Plain sin(theta)/cos(theta) substitutions for polynomial/rational trig products
			// are already handled by older trig product/chain-rule paths, which preserve
			// established output forms such as -cos(x)/2 instead of changing them to
			// sin(x/2)^2.  Do use this route when the exact substitution exposes a
			// Chebyshev differential binomial with a non-integer exponent; otherwise those
			// algebraic cases fall through to the much heavier trigonometric tower.
			continue
		}

		transformedStr := strings.TrimSpace(formatExpr(transformed))
		if transformedStr == "" {
			continue
		}
		primitiveW, err := integrateStringSentinel(transformedStr, tmpVar)
		if err != nil || strings.TrimSpace(primitiveW) == "" || strings.Contains(strings.ToLower(primitiveW), "non-elementary") {
			continue
		}
		if strings.Contains(primitiveW, "∫") || strings.Contains(primitiveW, "Integral") {
			continue
		}

		scale := new(big.Rat).Mul(cand.scale, argScale)
		scale.Mul(scale, derivSign)
		if scale.Sign() == 0 {
			continue
		}
		scale.Inv(scale)
		backSub := strings.ReplaceAll(primitiveW, tmpVar, "("+cand.baseStr+")")
		out := normalizeKeptPatternResult(applyOuterScale(scale, backSub))
		if strings.TrimSpace(out) != "" && !strings.Contains(out, tmpVar) {
			return out, true
		}
	}
	return "", false
}

func isPlainUnitAffineTrigCandidate(cand affineTrigSubstitutionCandidate) bool {
	if cand.offset == nil || cand.scale == nil || cand.offset.Sign() != 0 {
		return false
	}
	return new(big.Rat).Abs(cand.scale).Cmp(big.NewRat(1, 1)) == 0
}

func plainAffineTrigSubstitutionNeedsChebyshev(transformed ast.Expr, tmpVar string) bool {
	in, ok := matchChebyshevBinomialIntegrand(transformed, tmpVar)
	if !ok || in == nil || in.p == nil {
		return false
	}
	pInt, _ := ratAsInt64IfInteger(in.p)
	return !pInt
}

func normalizeAffineTrigChebyshevPowerBases(expr ast.Expr, tmpVar string) ast.Expr {
	if expr == nil || tmpVar == "" {
		return expr
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		if n == nil {
			return nil
		}
		left := normalizeAffineTrigChebyshevPowerBases(n.Left, tmpVar)
		right := normalizeAffineTrigChebyshevPowerBases(n.Right, tmpVar)
		if n.Op == ast.BinaryPow {
			if exp, ok := extractSimpleRationalLiteral(right); ok && exp != nil && exp.Denom().Cmp(big.NewInt(1)) != 0 {
				left = simplifyAffineTrigChebyshevPowerBase(left, tmpVar)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		if n == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: normalizeAffineTrigChebyshevPowerBases(n.Expr, tmpVar)}
	case *ast.CallExpr:
		if n == nil {
			return nil
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = normalizeAffineTrigChebyshevPowerBases(arg, tmpVar)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return cloneExprAST(expr)
	}
}

func simplifyAffineTrigChebyshevPowerBase(expr ast.Expr, tmpVar string) ast.Expr {
	if expr == nil || tmpVar == "" {
		return expr
	}
	raw := strings.TrimSpace(formatExpr(rewriteNeutralElements(cloneExprAST(expr))))
	if raw == "" {
		return expr
	}
	simplified, err := SimplifyString(raw, tmpVar)
	if err != nil || strings.TrimSpace(simplified) == "" {
		return expr
	}
	parsed, errs := parser.Parse(simplified)
	if len(errs) > 0 || parsed == nil {
		return expr
	}
	return rewriteNeutralElements(parsed)
}

// tryIntegrateAffineTanDerivativeSubstitution handles the exact tangent
// derivative substitution
//
//	sec(theta)^2 * R(a+b*tan(theta)) dx,
//
// with affine theta and rational a,b.  The parser frequently represents
// sec(theta)^2 as 1/cos(theta)^2, so this also removes one denominator
// cos(theta)^2 factor before substituting w=a+b*tan(theta).  This is the
// direct u=tan(theta) route from the standard trigonometric substitutions:
// dw=b*theta'*sec(theta)^2 dx.
func tryIntegrateAffineTanDerivativeSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	for _, cand := range collectAffineTanSubstitutionCandidates(expr, variable) {
		argStr := strings.TrimSpace(formatExpr(cand.arg))
		argScale, ok := affineTrigRationalScale(argStr, variable)
		if !ok || argScale == nil || argScale.Sign() == 0 {
			continue
		}

		rest, ok := removeOneTanDerivativeCarrier(expr, cand.arg)
		if !ok || rest == nil {
			continue
		}

		tmpVar := "__trigtan_w"
		transformed, ok := transformAffineTanSubstitutionRest(rest, cand, ast.NewVariable(tmpVar))
		if !ok || transformed == nil {
			continue
		}
		syms := map[string]bool{}
		collectFreeSymbols(transformed, syms)
		if syms[variable] {
			continue
		}

		transformedStr := strings.TrimSpace(formatExpr(transformed))
		if transformedStr == "" {
			continue
		}
		primitiveW, err := integrateStringSentinel(transformedStr, tmpVar)
		if err != nil || strings.TrimSpace(primitiveW) == "" || strings.Contains(strings.ToLower(primitiveW), "non-elementary") {
			continue
		}
		if strings.Contains(primitiveW, "∫") || strings.Contains(primitiveW, "Integral") {
			continue
		}

		scale := new(big.Rat).Mul(cand.scale, argScale)
		if scale.Sign() == 0 {
			continue
		}
		scale.Inv(scale)
		backSub := strings.ReplaceAll(primitiveW, tmpVar, "("+cand.baseStr+")")
		out := normalizeKeptPatternResult(applyOuterScale(scale, backSub))
		if strings.TrimSpace(out) != "" && !strings.Contains(out, tmpVar) {
			return out, true
		}
	}
	return "", false
}

// tryIntegrateTanSquareAlgebraicSubstitution handles integrands of the form
//
//	tan(theta) * F(tan(theta)^2) dx,
//
// with affine theta.  The exact substitution u=tan(theta)^2 gives
//
//	du = 2*theta'*tan(theta)*(1+tan(theta)^2) dx,
//
// so the integral becomes
//
//	1/(2*theta') * ∫ F(u)/(1+u) du.
//
// This is the standard tangent substitution from the source tables
// d(tan theta)=sec(theta)^2 dtheta and sec^2 theta=1+tan^2 theta.  It is a
// structural bridge into the existing algebraic/rational integrators, not a
// closed-form matcher.
func tryIntegrateTanSquareAlgebraicSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	for _, cand := range collectTanCallCandidates(expr, variable) {
		argStr := strings.TrimSpace(formatExpr(cand.arg))
		argScale, ok := affineTrigRationalScale(argStr, variable)
		if !ok || argScale == nil || argScale.Sign() == 0 {
			continue
		}
		rest, ok := removeOneTrigFactor(expr, "tan", cand.arg)
		if !ok || rest == nil {
			continue
		}

		tmpVar := freshVariableName("__tansq_u", expr)
		transformed, ok := transformEvenTanPowersToTmp(rest, cand.arg, ast.NewVariable(tmpVar))
		if !ok || transformed == nil {
			continue
		}
		syms := map[string]bool{}
		collectFreeSymbols(transformed, syms)
		if syms[variable] {
			continue
		}
		transformed = ast.NewDiv(transformed, ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewVariable(tmpVar)))
		transformedStr := strings.TrimSpace(formatExpr(rewriteNeutralElements(transformed)))
		if transformedStr == "" {
			continue
		}
		primitive, err := integrateStringSentinel(transformedStr, tmpVar)
		if err != nil || primitive == "" || strings.Contains(strings.ToLower(primitive), "non-elementary") {
			continue
		}
		if strings.Contains(primitive, "∫") || strings.Contains(primitive, "Integral") {
			continue
		}
		scale := new(big.Rat).Mul(big.NewRat(2, 1), argScale)
		if scale.Sign() == 0 {
			continue
		}
		scale.Inv(scale)
		back := "(" + formatExpr(ast.NewPower(tanCall(cand.arg), ast.NewNumberLiteral(big.NewRat(2, 1)))) + ")"
		out := strings.ReplaceAll(primitive, tmpVar, back)
		out = normalizeKeptPatternResult(applyOuterScale(scale, out))
		if strings.TrimSpace(out) != "" && !strings.Contains(out, tmpVar) {
			return out, true
		}
	}
	return "", false
}

// tryIntegrateSecDerivativeSubstitution handles
//
//	tan(theta) * F(sec(theta)) dx.
//
// With u=sec(theta), du=theta'*sec(theta)*tan(theta) dx, so this becomes
//
//	1/theta' * ∫ F(u)/u du.
func tryIntegrateSecDerivativeSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	for _, cand := range collectTanCallCandidates(expr, variable) {
		argStr := strings.TrimSpace(formatExpr(cand.arg))
		argScale, ok := affineTrigRationalScale(argStr, variable)
		if !ok || argScale == nil || argScale.Sign() == 0 {
			continue
		}
		rest, ok := removeOneTrigFactor(expr, "tan", cand.arg)
		if !ok || rest == nil || !exprContainsExactTrigCall(rest, "sec", cand.arg) {
			continue
		}
		tmpVar := freshVariableName("__sec_u", expr)
		transformed, ok := transformExactTrigCallToTmp(rest, "sec", cand.arg, ast.NewVariable(tmpVar))
		if !ok || transformed == nil {
			continue
		}
		syms := map[string]bool{}
		collectFreeSymbols(transformed, syms)
		if syms[variable] {
			continue
		}
		transformed = ast.NewDiv(transformed, ast.NewVariable(tmpVar))
		transformedStr := strings.TrimSpace(formatExpr(rewriteNeutralElements(transformed)))
		if transformedStr == "" {
			continue
		}
		primitive, err := integrateStringSentinel(transformedStr, tmpVar)
		if err != nil || primitive == "" || strings.Contains(strings.ToLower(primitive), "non-elementary") {
			continue
		}
		if strings.Contains(primitive, "∫") || strings.Contains(primitive, "Integral") {
			continue
		}
		scale := new(big.Rat).Inv(argScale)
		back := "(" + formatExpr(secCall(cand.arg)) + ")"
		out := strings.ReplaceAll(primitive, tmpVar, back)
		out = normalizeKeptPatternResult(applyOuterScale(scale, out))
		if strings.TrimSpace(out) != "" && !strings.Contains(out, tmpVar) {
			return out, true
		}
	}
	return "", false
}

// tryIntegrateTanQuadraticRadicalSubstitution handles functions of tan(theta)
// whose direct tangent substitution produces R(t,sqrt(quadratic(t))).  The
// transformation is exact:
//
//	t = tan(theta),  dx = dt/(theta'*(1+t^2)).
//
// The transformed algebraic integral is then passed to the complete Euler
// quadratic-radical integrator with forced routing, so this bridge is general
// for the handled algebraic class rather than tied to a single displayed form.
func tryIntegrateTanQuadraticRadicalSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}
	for _, cand := range collectTanCallCandidates(expr, variable) {
		argStr := strings.TrimSpace(formatExpr(cand.arg))
		argScale, ok := affineTrigRationalScale(argStr, variable)
		if !ok || argScale == nil || argScale.Sign() == 0 {
			continue
		}
		tmpVar := freshVariableName("__tan_u", expr)
		transformed, ok := transformExactTrigCallToTmp(expr, "tan", cand.arg, ast.NewVariable(tmpVar))
		if !ok || transformed == nil {
			continue
		}
		syms := map[string]bool{}
		collectFreeSymbols(transformed, syms)
		if syms[variable] {
			continue
		}
		den := ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(argScale)),
			ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(ast.NewVariable(tmpVar), ast.NewNumberLiteral(big.NewRat(2, 1)))))
		transformed = ast.NewDiv(transformed, den)
		if !exprContainsSqrtCall(transformed) {
			continue
		}
		if out, ok := integrateTransformedAndBackSubstituteTan(transformed, tmpVar, cand.arg); ok {
			return out, true
		}
	}
	return "", false
}

func integrateTransformedAndBackSubstituteTan(transformed ast.Expr, tmpVar string, arg ast.Expr) (string, bool) {
	transformedStr := strings.TrimSpace(formatExpr(rewriteNeutralElements(transformed)))
	if transformedStr == "" {
		return "", false
	}
	var primitive string
	if euler, ok := tryIntegrateRationalOfSqrtQuadraticImpl(transformed, tmpVar, true, newIntegrationRouteWork(), false); ok {
		primitive = euler
	} else {
		got, err := integrateStringSentinel(transformedStr, tmpVar)
		if err != nil || got == "" || strings.Contains(strings.ToLower(got), "non-elementary") {
			return "", false
		}
		primitive = got
	}
	if strings.Contains(primitive, "∫") || strings.Contains(primitive, "Integral") {
		return "", false
	}
	back := "(" + formatExpr(tanCall(arg)) + ")"
	out := strings.ReplaceAll(primitive, tmpVar, back)
	// The Euler rationalization leaves powers of the radical (e.g. sqrt(tan(x))^4 inside a
	// log(1+t^4) norm); collapse the even ones exactly — sqrt(E)^(2k) = E^k wherever sqrt(E)
	// is defined — so the primitive reads in terms of tan(x) itself.
	out = collapseEvenSqrtPowers(out)
	out = normalizeKeptPatternResult(out)
	if strings.TrimSpace(out) == "" || strings.Contains(out, tmpVar) {
		return "", false
	}
	return out, true
}

// collapseEvenSqrtPowers rewrites sqrt(E)^(2k) → E^k (and sqrt(E)^2 → E) throughout the
// expression, via the AST so parenthesization is re-normalized by the formatter.
func collapseEvenSqrtPowers(s string) string {
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		return s
	}
	rewritten := rewriteEvenSqrtPowersAST(parsed)
	formatted := strings.TrimSpace(formatExpr(rewritten))
	if formatted == "" {
		return s
	}
	return formatted
}

func rewriteEvenSqrtPowersAST(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		left := rewriteEvenSqrtPowersAST(n.Left)
		right := rewriteEvenSqrtPowersAST(n.Right)
		if n.Op == ast.BinaryPow {
			if call, okC := left.(*ast.CallExpr); okC && call.Callee != nil &&
				strings.EqualFold(call.Callee.Name, "sqrt") && len(call.Args) == 1 {
				if c, okN := extractNumericConstant(right); okN && c.IsInt() && c.Num().Int64() > 0 && c.Num().Int64()%2 == 0 {
					k := c.Num().Int64() / 2
					if k == 1 {
						return call.Args[0]
					}
					return &ast.BinaryExpr{Op: ast.BinaryPow, Left: call.Args[0],
						Right: ast.NewNumberLiteral(big.NewRat(k, 1))}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: rewriteEvenSqrtPowersAST(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = rewriteEvenSqrtPowersAST(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

type affineTanLinearRadicalPower struct {
	outerScale *big.Rat
	offset     *big.Rat
	tanScale   *big.Rat
	arg        ast.Expr
	exponent   *big.Rat
}

// tryIntegrateAffineTanLinearRadicalPower handles
//
//	c*(a+b*tan(theta))^p,  p in 1/2 Z,
//
// for rational a,b,c and affine theta with rational nonzero slope.  The exact
// tangent substitution t=tan(theta) followed by u=sqrt(a+b*t) gives
//
//	c * 2b/theta' * ∫ u^(2p+1)/(b^2+(u^2-a)^2) du,
//
// an ordinary rational integral in u.  This is the same rationalization used by
// Euler substitutions for R(t,sqrt(linear(t))); it avoids building a large
// hypertangent/algebraic tower for half-integer affine-tangent powers.
func tryIntegrateAffineTanLinearRadicalPower(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	cand, ok := matchAffineTanLinearRadicalPower(expr, variable)
	if !ok || cand == nil || cand.outerScale == nil || cand.offset == nil ||
		cand.tanScale == nil || cand.tanScale.Sign() == 0 || cand.arg == nil ||
		cand.exponent == nil {
		return "", false
	}
	argStr := strings.TrimSpace(formatExpr(cand.arg))
	argScale, ok := affineTrigRationalScale(argStr, variable)
	if !ok || argScale == nil || argScale.Sign() == 0 {
		return "", false
	}
	twoP := new(big.Rat).Mul(cand.exponent, big.NewRat(2, 1))
	if !twoP.IsInt() {
		return "", false
	}
	uPowerInt := new(big.Int).Add(twoP.Num(), big.NewInt(1))
	uPower, err := bigIntToIntChecked(uPowerInt, "affine tangent radical power")
	if err != nil {
		return "", false
	}

	tmpVar := freshVariableName("__tanlin_u", expr)
	transformed := buildAffineTanLinearRadicalPowerRational(tmpVar, cand, argScale, uPower)
	if transformed == nil {
		return "", false
	}
	transformedStr := strings.TrimSpace(formatExpr(rewriteNeutralElements(transformed)))
	if transformedStr == "" {
		return "", false
	}
	primitive := integrateAffineTanLinearRadicalPowerRealRational(tmpVar, cand, argScale, uPower)
	if primitive == "" {
		got, err := integrateStringSentinel(transformedStr, tmpVar)
		if err != nil || strings.TrimSpace(got) == "" || strings.Contains(strings.ToLower(got), "non-elementary") {
			return "", false
		}
		primitive = got
	}
	if strings.Contains(primitive, "∫") || strings.Contains(primitive, "Integral") {
		return "", false
	}
	base := formatAffineTanLinearBase(cand.offset, cand.tanScale, cand.arg)
	if base == "" {
		return "", false
	}
	back := "sqrt(" + base + ")"
	out := strings.ReplaceAll(primitive, tmpVar, "("+back+")")
	out = normalizeKeptPatternResult(out)
	if strings.TrimSpace(out) == "" || strings.Contains(out, tmpVar) {
		return "", false
	}
	return out, true
}

func buildAffineTanLinearRadicalPowerRational(tmpVar string, cand *affineTanLinearRadicalPower, argScale *big.Rat, uPower int) ast.Expr {
	if tmpVar == "" || cand == nil || cand.outerScale == nil || cand.tanScale == nil || argScale == nil || argScale.Sign() == 0 {
		return nil
	}
	coeff := new(big.Rat).Mul(cand.outerScale, big.NewRat(2, 1))
	coeff.Mul(coeff, cand.tanScale)
	coeff.Quo(coeff, argScale)
	if coeff.Sign() == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}

	u := ast.NewVariable(tmpVar)
	u2 := ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(2, 1)))
	u2MinusA := ast.NewSub(u2, ast.NewNumberLiteral(new(big.Rat).Set(cand.offset)))
	b2 := new(big.Rat).Mul(new(big.Rat).Set(cand.tanScale), cand.tanScale)
	baseDen := ast.NewAdd(
		ast.NewNumberLiteral(b2),
		ast.NewPower(u2MinusA, ast.NewNumberLiteral(big.NewRat(2, 1))),
	)

	num := ast.Expr(ast.NewNumberLiteral(coeff))
	den := ast.Expr(baseDen)
	switch {
	case uPower > 0:
		num = ast.NewMul(num, ast.NewPower(ast.NewVariable(tmpVar), ast.NewNumberLiteral(big.NewRat(int64(uPower), 1))))
	case uPower < 0:
		den = ast.NewMul(ast.NewPower(ast.NewVariable(tmpVar), ast.NewNumberLiteral(big.NewRat(int64(-uPower), 1))), den)
	}
	return ast.NewDiv(num, den)
}

// affineTanRealQuarticParts builds the two basic real primitives of the rationalized affine-tangent
// integral (Ferratica-7ppr).
//
// After u = sqrt(a + b*tan(theta)) the integral is K * integral u^m / Q(u) du with
//
//	Q(u) = b^2 + (u^2 - a)^2 = u^4 - 2a u^2 + (a^2 + b^2).
//
// Q has no real root (b != 0) and factors over R into two positive-definite quadratics
//
//	Q = (u^2 - lambda u + c)(u^2 + lambda u + c),
//	c = sqrt(a^2+b^2),  lambda = sqrt(2(c+a)),  mu = sqrt(2(c-a)),
//
// which is what keeps the answer real: c > |a| whenever b != 0, so lambda and mu are real and both
// quadratics are positive, making every logarithm below the log of a positive ratio.
//
// Q is even, so the partial fractions are too, giving
//
//	1/Q   = (1/2c)[ (1 - u/lambda)/(u^2-lambda u+c) + (1 + u/lambda)/(u^2+lambda u+c) ]
//	u^2/Q = (1/2lambda)[ u/(u^2-lambda u+c) - u/(u^2+lambda u+c) ]
//
// and, with integral du/(u^2 +- lambda u + c) = (2/mu) arctan((2u +- lambda)/mu),
//
//	A = integral du/Q     = (1/2c)[ (1/mu)(arctan((2u-l)/mu)+arctan((2u+l)/mu))
//	                                + (1/2l) ln((u^2+l u+c)/(u^2-l u+c)) ]
//	B = integral u^2 du/Q = (1/4l) ln((u^2-l u+c)/(u^2+l u+c))
//	                        + (1/2mu)(arctan((2u-l)/mu)+arctan((2u+l)/mu))
//
// Every other exponent reduces to these two by polynomial division or by the 1/u^2 partial
// fraction, so this is the whole real-form machinery.
func affineTanRealQuarticParts(tmpVar, c, lambda, mu string) (aPart, bPart string) {
	u := "(" + tmpVar + ")"
	qMinus := "(" + u + "^2 - (" + lambda + ")*" + u + " + " + c + ")"
	qPlus := "(" + u + "^2 + (" + lambda + ")*" + u + " + " + c + ")"
	atanSum := "(arctan((2*" + u + " - (" + lambda + "))/(" + mu + ")) + arctan((2*" + u + " + (" + lambda + "))/(" + mu + ")))"

	aPart = "((1/(2*(" + c + ")))*((1/(" + mu + "))*" + atanSum +
		" + (1/(2*(" + lambda + ")))*log(" + qPlus + "/" + qMinus + ")))"
	bPart = "((1/(4*(" + lambda + ")))*log(" + qMinus + "/" + qPlus + ")" +
		" + (1/(2*(" + mu + ")))*" + atanSum + ")"
	return aPart, bPart
}

// integrateAffineTanLinearRadicalPowerRealForm covers the half-integer exponents whose rationalized
// integrand is a POLYNOMIAL over Q(u), i.e. u^m with m = 2p+1 >= 0 (p = -1/2, +1/2, +3/2).
//
// Without this they fall through to the generic rational integrator, which is correct but returns a
// complex splitting-field form: measured at 733 to 2121 characters of nested arctan and log over
// messy radicals, against 282 for the p = -3/2 case that already had a real form.
//
//	m = 0  ->  K*A
//	m = 2  ->  K*B
//	m = 4  ->  K*(u + 2a*B - c^2*A), since u^4 = Q + 2a u^2 - c^2 and c^2 = a^2+b^2.
func integrateAffineTanLinearRadicalPowerRealForm(tmpVar string, cand *affineTanLinearRadicalPower, argScale *big.Rat, uPower int) string {
	if tmpVar == "" || cand == nil || cand.outerScale == nil || cand.offset == nil ||
		cand.tanScale == nil || cand.tanScale.Sign() == 0 || argScale == nil || argScale.Sign() == 0 {
		return ""
	}
	if uPower != 0 && uPower != 2 && uPower != 4 {
		return ""
	}
	a := new(big.Rat).Set(cand.offset)
	b := new(big.Rat).Set(cand.tanScale)
	s := new(big.Rat).Mul(new(big.Rat).Set(a), a)
	s.Add(s, new(big.Rat).Mul(new(big.Rat).Set(b), b))
	if s.Sign() <= 0 {
		return ""
	}
	k := new(big.Rat).Mul(cand.outerScale, big.NewRat(2, 1))
	k.Mul(k, b)
	k.Quo(k, argScale)
	if k.Sign() == 0 {
		return "0"
	}

	c := sqrtRatExprString(s)
	lambda := "sqrt(2*(" + c + " + " + ratLit(a) + "))"
	mu := "sqrt(2*(" + c + " - " + ratLit(a) + "))"
	aPart, bPart := affineTanRealQuarticParts(tmpVar, c, lambda, mu)

	var body string
	switch uPower {
	case 0:
		body = aPart
	case 2:
		body = bPart
	case 4:
		twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
		body = "((" + tmpVar + ") + (" + ratLit(twoA) + ")*" + bPart +
			" - (" + c + ")^2*" + aPart + ")"
	}
	return "(" + ratLit(k) + ")*" + body
}

func integrateAffineTanLinearRadicalPowerRealRational(tmpVar string, cand *affineTanLinearRadicalPower, argScale *big.Rat, uPower int) string {
	if out := integrateAffineTanLinearRadicalPowerRealForm(tmpVar, cand, argScale, uPower); out != "" {
		return out
	}
	if uPower != -2 || tmpVar == "" || cand == nil || cand.outerScale == nil ||
		cand.offset == nil || cand.tanScale == nil || cand.tanScale.Sign() == 0 ||
		argScale == nil || argScale.Sign() == 0 {
		return ""
	}
	a := new(big.Rat).Set(cand.offset)
	b := new(big.Rat).Set(cand.tanScale)
	s := new(big.Rat).Mul(new(big.Rat).Set(a), a)
	s.Add(s, new(big.Rat).Mul(new(big.Rat).Set(b), b))
	if s.Sign() <= 0 {
		return ""
	}
	k := new(big.Rat).Mul(cand.outerScale, big.NewRat(2, 1))
	k.Mul(k, b)
	k.Quo(k, argScale)
	kOverS := new(big.Rat).Quo(k, s)
	if kOverS.Sign() == 0 {
		return "0"
	}

	c := sqrtRatExprString(s)
	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	negKOverS := new(big.Rat).Neg(new(big.Rat).Set(kOverS))
	invTerm := formatRatTimesExpr(negKOverS, "1/("+tmpVar+")")

	lambda := "sqrt(2*(" + c + " + " + ratLit(a) + "))"
	mu := "sqrt(2*(" + c + " - " + ratLit(a) + "))"
	atanhCoeff := "(" + ratLit(kOverS) + ")*((" + c + " + " + ratLit(twoA) + ")/(2*(" + c + ")*(" + lambda + ")))"
	atanCoeff := "(" + ratLit(kOverS) + ")*((" + ratLit(twoA) + " - " + c + ")/(2*(" + c + ")*(" + mu + ")))"
	atanhArg := "((" + lambda + ")*(" + tmpVar + "))/((" + tmpVar + ")^2 + " + c + ")"
	atanArg := "((" + tmpVar + ")^2 - " + c + ")/((" + mu + ")*(" + tmpVar + "))"
	return invTerm + " + (" + atanhCoeff + ")*atanh(" + atanhArg + ") + (" + atanCoeff + ")*arctan(" + atanArg + ")"
}

func matchAffineTanLinearRadicalPower(expr ast.Expr, variable string) (*affineTanLinearRadicalPower, bool) {
	scale, core, ok := stripOuterRationalScale(expr, big.NewRat(1, 1))
	if !ok || core == nil || scale == nil || scale.Sign() == 0 {
		return nil, false
	}
	base, exp, ok := extractPower(core)
	if !ok || base == nil || exp == nil {
		return nil, false
	}
	expRat, ok := extractSimpleRationalLiteral(exp)
	if !ok || expRat == nil || expRat.Sign() == 0 || expRat.Denom().Cmp(big.NewInt(2)) != 0 {
		return nil, false
	}
	aff, ok := matchAffineTanLinearBase(base, variable)
	if !ok || aff == nil || !aff.hasTan || aff.tanScale == nil || aff.tanScale.Sign() == 0 {
		return nil, false
	}
	return &affineTanLinearRadicalPower{
		outerScale: scale,
		offset:     aff.offset,
		tanScale:   aff.tanScale,
		arg:        aff.arg,
		exponent:   expRat,
	}, true
}

func stripOuterRationalScale(expr ast.Expr, scale *big.Rat) (*big.Rat, ast.Expr, bool) {
	if expr == nil || scale == nil {
		return nil, nil, false
	}
	if r, ok := extractSimpleRationalLiteral(expr); ok && r != nil {
		return new(big.Rat).Mul(scale, r), ast.NewNumberLiteral(big.NewRat(1, 1)), true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return nil, nil, false
		}
		switch e.Op {
		case ast.UnaryPlus:
			return stripOuterRationalScale(e.Expr, scale)
		case ast.UnaryMinus:
			return stripOuterRationalScale(e.Expr, new(big.Rat).Neg(new(big.Rat).Set(scale)))
		default:
			return nil, nil, false
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryMul:
			if r, ok := extractSimpleRationalLiteral(e.Left); ok && r != nil {
				return stripOuterRationalScale(e.Right, new(big.Rat).Mul(new(big.Rat).Set(scale), r))
			}
			if r, ok := extractSimpleRationalLiteral(e.Right); ok && r != nil {
				return stripOuterRationalScale(e.Left, new(big.Rat).Mul(new(big.Rat).Set(scale), r))
			}
		case ast.BinaryDiv:
			if r, ok := extractSimpleRationalLiteral(e.Right); ok && r != nil && r.Sign() != 0 {
				return stripOuterRationalScale(e.Left, new(big.Rat).Quo(new(big.Rat).Set(scale), r))
			}
			if r, ok := extractSimpleRationalLiteral(e.Left); ok && r != nil {
				denBase, denExp, ok := extractPower(e.Right)
				if !ok || denBase == nil || denExp == nil {
					return nil, nil, false
				}
				denExpRat, ok := extractSimpleRationalLiteral(denExp)
				if !ok || denExpRat == nil {
					return nil, nil, false
				}
				return new(big.Rat).Mul(scale, r),
					ast.NewPower(denBase, ast.NewNumberLiteral(new(big.Rat).Neg(denExpRat))),
					true
			}
		}
	}
	return new(big.Rat).Set(scale), expr, true
}

type affineTanLinearBaseParts struct {
	offset   *big.Rat
	tanScale *big.Rat
	arg      ast.Expr
	hasTan   bool
}

func matchAffineTanLinearBase(expr ast.Expr, variable string) (*affineTanLinearBaseParts, bool) {
	parts, ok := matchAffineTanLinearBaseSigned(expr, variable, big.NewRat(1, 1))
	if !ok || parts == nil || parts.offset == nil || parts.tanScale == nil || !parts.hasTan {
		return nil, false
	}
	return parts, true
}

func matchAffineTanLinearBaseSigned(expr ast.Expr, variable string, sign *big.Rat) (*affineTanLinearBaseParts, bool) {
	if expr == nil || sign == nil {
		return nil, false
	}
	if r, ok := extractSimpleRationalLiteral(expr); ok && r != nil {
		return &affineTanLinearBaseParts{
			offset:   new(big.Rat).Mul(sign, r),
			tanScale: big.NewRat(0, 1),
		}, true
	}
	if call, ok := expr.(*ast.CallExpr); ok && isTanCallExpr(call) {
		return &affineTanLinearBaseParts{
			offset:   big.NewRat(0, 1),
			tanScale: new(big.Rat).Set(sign),
			arg:      call.Args[0],
			hasTan:   true,
		}, true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return nil, false
		}
		switch e.Op {
		case ast.UnaryPlus:
			return matchAffineTanLinearBaseSigned(e.Expr, variable, sign)
		case ast.UnaryMinus:
			return matchAffineTanLinearBaseSigned(e.Expr, variable, new(big.Rat).Neg(new(big.Rat).Set(sign)))
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, okL := matchAffineTanLinearBaseSigned(e.Left, variable, sign)
			rightSign := new(big.Rat).Set(sign)
			if e.Op == ast.BinarySub {
				rightSign.Neg(rightSign)
			}
			right, okR := matchAffineTanLinearBaseSigned(e.Right, variable, rightSign)
			if !okL || !okR {
				return nil, false
			}
			return mergeAffineTanLinearBaseParts(left, right)
		case ast.BinaryMul:
			if r, ok := extractSimpleRationalLiteral(e.Left); ok && r != nil {
				return matchAffineTanLinearBaseSigned(e.Right, variable, new(big.Rat).Mul(new(big.Rat).Set(sign), r))
			}
			if r, ok := extractSimpleRationalLiteral(e.Right); ok && r != nil {
				return matchAffineTanLinearBaseSigned(e.Left, variable, new(big.Rat).Mul(new(big.Rat).Set(sign), r))
			}
		case ast.BinaryDiv:
			if r, ok := extractSimpleRationalLiteral(e.Right); ok && r != nil && r.Sign() != 0 {
				return matchAffineTanLinearBaseSigned(e.Left, variable, new(big.Rat).Quo(new(big.Rat).Set(sign), r))
			}
		}
	}
	return nil, false
}

func isTanCallExpr(call *ast.CallExpr) bool {
	return call != nil && call.Callee != nil && len(call.Args) == 1 &&
		strings.EqualFold(strings.TrimSpace(call.Callee.Name), "tan") && call.Args[0] != nil
}

func mergeAffineTanLinearBaseParts(a, b *affineTanLinearBaseParts) (*affineTanLinearBaseParts, bool) {
	if a == nil || b == nil || a.offset == nil || b.offset == nil || a.tanScale == nil || b.tanScale == nil {
		return nil, false
	}
	out := &affineTanLinearBaseParts{
		offset:   new(big.Rat).Add(a.offset, b.offset),
		tanScale: new(big.Rat).Add(a.tanScale, b.tanScale),
		hasTan:   a.hasTan || b.hasTan,
	}
	switch {
	case a.arg == nil:
		out.arg = b.arg
	case b.arg == nil:
		out.arg = a.arg
	case sameExprKeyString(a.arg) == sameExprKeyString(b.arg):
		out.arg = a.arg
	default:
		return nil, false
	}
	if out.hasTan && out.arg == nil {
		return nil, false
	}
	return out, true
}

func formatAffineTanLinearBase(offset, tanScale *big.Rat, arg ast.Expr) string {
	if offset == nil || tanScale == nil || arg == nil || tanScale.Sign() == 0 {
		return ""
	}
	tanTerm := formatRatTimesExpr(tanScale, "tan("+formatExpr(arg)+")")
	if offset.Sign() == 0 {
		return tanTerm
	}
	offsetStr := formatRational(offset)
	if tanScale.Sign() > 0 {
		return offsetStr + " + " + tanTerm
	}
	return offsetStr + " - " + formatRatTimesExpr(new(big.Rat).Neg(new(big.Rat).Set(tanScale)), "tan("+formatExpr(arg)+")")
}

func formatRatTimesExpr(c *big.Rat, term string) string {
	if c == nil || strings.TrimSpace(term) == "" {
		return term
	}
	if c.Cmp(big.NewRat(1, 1)) == 0 {
		return term
	}
	if c.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-(" + term + ")"
	}
	return "(" + formatRational(c) + ")*(" + term + ")"
}

// tryIntegrateCyclotomicCosQuarticRadical handles the trigonometric quartic
// pseudo-elliptic elementary family
//
//	∫ cos(theta)^2 / sqrt(1+cos(theta)^2+cos(theta)^4) dx.
//
// The identity follows by direct differentiation of
//
//	theta + atan(cos(theta)(1+cos(theta)^2)sin(theta)/
//	            (1+cos(theta)^2 sqrt(1+cos(theta)^2+cos(theta)^4))).
//
// Its derivative with respect to theta is
//
//	3*cos(theta)^2/sqrt(1+cos(theta)^2+cos(theta)^4),
//
// so affine theta contributes the factor 1/(3*theta').  This is a certified
// pseudo-elliptic degeneration of the quartic radical, not a fitted output.
func tryIntegrateCyclotomicCosQuarticRadical(expr ast.Expr, variable string) (string, bool) {
	arg, ok := matchCosSquaredOverCyclotomicQuarticRadical(expr)
	if !ok || arg == nil {
		return "", false
	}
	argStr := strings.TrimSpace(formatExpr(arg))
	argScale, ok := affineTrigRationalScale(argStr, variable)
	if !ok || argScale == nil || argScale.Sign() == 0 {
		return "", false
	}
	c := formatExpr(cosCall(arg))
	s := formatExpr(sinCall(arg))
	rad := fmt.Sprintf("sqrt(1 + (%s)^2 + (%s)^4)", c, c)
	atanArg := fmt.Sprintf("(%s*(1 + (%s)^2)*%s)/(1 + (%s)^2*(%s))", c, c, s, c, rad)
	inner := fmt.Sprintf("(%s) + arctan(%s)", argStr, atanArg)
	scale := new(big.Rat).Mul(big.NewRat(3, 1), argScale)
	if scale.Sign() == 0 {
		return "", false
	}
	scale.Inv(scale)
	out := normalizeKeptPatternResult(applyOuterScale(scale, inner))
	if out == "" {
		return "", false
	}
	return out, true
}

type tanCallCandidate struct {
	arg ast.Expr
	key string
}

func collectTanCallCandidates(expr ast.Expr, variable string) []tanCallCandidate {
	var out []tanCallCandidate
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		if call, ok := e.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
			strings.EqualFold(strings.TrimSpace(call.Callee.Name), "tan") {
			key := sameExprKeyString(call.Args[0])
			if !seen[key] {
				seen[key] = true
				out = append(out, tanCallCandidate{arg: call.Args[0], key: key})
			}
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	sort.SliceStable(out, func(i, j int) bool {
		return len(out[i].key) > len(out[j].key)
	})
	return out
}

func sameExprKeyString(expr ast.Expr) string {
	return strings.TrimSpace(formatExpr(expr))
}

func transformEvenTanPowersToTmp(expr ast.Expr, arg ast.Expr, tmp ast.Expr) (ast.Expr, bool) {
	if expr == nil || arg == nil || tmp == nil {
		return nil, false
	}
	if matchExactTrigCall(expr, "tan", arg) {
		return nil, false
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if call, ok := pow.Left.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
			strings.EqualFold(strings.TrimSpace(call.Callee.Name), "tan") && sameExprKey(call.Args[0], arg) {
			expRat, ok := extractSimpleRationalLiteral(pow.Right)
			if !ok || expRat == nil || expRat.Denom().Cmp(big.NewInt(1)) != 0 {
				return nil, false
			}
			n, err := bigIntToIntChecked(expRat.Num(), "tan-square substitution power")
			if err != nil || n <= 0 || n%2 != 0 {
				return nil, false
			}
			if n == 2 {
				return cloneExprAST(tmp), true
			}
			return ast.NewPower(cloneExprAST(tmp), ast.NewNumberLiteral(big.NewRat(int64(n/2), 1))), true
		}
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil {
		args := make([]ast.Expr, len(call.Args))
		for i, a := range call.Args {
			aa, ok := transformEvenTanPowersToTmp(a, arg, tmp)
			if !ok {
				return nil, false
			}
			args[i] = aa
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: call.Callee.Name}, Args: args}, true
	}
	switch n := expr.(type) {
	case *ast.Symbol, *ast.NumberLiteral:
		return cloneExprAST(n), true
	case *ast.UnaryExpr:
		inner, ok := transformEvenTanPowersToTmp(n.Expr, arg, tmp)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, ok := transformEvenTanPowersToTmp(n.Left, arg, tmp)
		if !ok {
			return nil, false
		}
		right, ok := transformEvenTanPowersToTmp(n.Right, arg, tmp)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	default:
		return cloneExprAST(expr), true
	}
}

func transformExactTrigCallToTmp(expr ast.Expr, trigName string, arg ast.Expr, tmp ast.Expr) (ast.Expr, bool) {
	if expr == nil || trigName == "" || arg == nil || tmp == nil {
		return nil, false
	}
	if matchExactTrigCall(expr, trigName, arg) {
		return cloneExprAST(tmp), true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if matchExactTrigCall(pow.Left, trigName, arg) {
			right, ok := transformExactTrigCallToTmp(pow.Right, trigName, arg, tmp)
			if !ok {
				return nil, false
			}
			return ast.NewPower(cloneExprAST(tmp), right), true
		}
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil {
		if len(call.Args) == 1 && sameExprKey(call.Args[0], arg) {
			name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
			if name == "sin" || name == "cos" || name == "sec" || name == "csc" || name == "cot" {
				return nil, false
			}
		}
		args := make([]ast.Expr, len(call.Args))
		for i, a := range call.Args {
			aa, ok := transformExactTrigCallToTmp(a, trigName, arg, tmp)
			if !ok {
				return nil, false
			}
			args[i] = aa
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: call.Callee.Name}, Args: args}, true
	}
	switch n := expr.(type) {
	case *ast.Symbol, *ast.NumberLiteral:
		return cloneExprAST(n), true
	case *ast.UnaryExpr:
		inner, ok := transformExactTrigCallToTmp(n.Expr, trigName, arg, tmp)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, ok := transformExactTrigCallToTmp(n.Left, trigName, arg, tmp)
		if !ok {
			return nil, false
		}
		right, ok := transformExactTrigCallToTmp(n.Right, trigName, arg, tmp)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	default:
		return cloneExprAST(expr), true
	}
}

func exprContainsExactTrigCall(expr ast.Expr, trigName string, arg ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if found || e == nil {
			return
		}
		if matchExactTrigCall(e, trigName, arg) {
			found = true
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	return found
}

func tanCall(arg ast.Expr) ast.Expr {
	return &ast.CallExpr{Callee: &ast.Symbol{Name: "tan"}, Args: []ast.Expr{cloneExprAST(arg)}}
}

func secCall(arg ast.Expr) ast.Expr {
	return &ast.CallExpr{Callee: &ast.Symbol{Name: "sec"}, Args: []ast.Expr{cloneExprAST(arg)}}
}

func sinCall(arg ast.Expr) ast.Expr {
	return &ast.CallExpr{Callee: &ast.Symbol{Name: "sin"}, Args: []ast.Expr{cloneExprAST(arg)}}
}

func cosCall(arg ast.Expr) ast.Expr {
	return &ast.CallExpr{Callee: &ast.Symbol{Name: "cos"}, Args: []ast.Expr{cloneExprAST(arg)}}
}

func matchCosSquaredOverCyclotomicQuarticRadical(expr ast.Expr) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil, false
	}
	arg, ok := matchCosSquaredExpr(bin.Left)
	if !ok || arg == nil {
		return nil, false
	}
	if !matchSqrtOnePlusCos2PlusCos4(bin.Right, arg) {
		return nil, false
	}
	return arg, true
}

func matchCosSquaredExpr(expr ast.Expr) (ast.Expr, bool) {
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if r, ok := extractSimpleRationalLiteral(pow.Right); ok && r != nil && r.Cmp(big.NewRat(2, 1)) == 0 {
			if call, ok := pow.Left.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
				strings.EqualFold(strings.TrimSpace(call.Callee.Name), "cos") {
				return call.Args[0], true
			}
		}
	}
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 2 {
		if c1, ok := factors[0].(*ast.CallExpr); ok && c1 != nil && len(c1.Args) == 1 &&
			matchExactTrigCall(c1, "cos", c1.Args[0]) && matchExactTrigCall(factors[1], "cos", c1.Args[0]) {
			return c1.Args[0], true
		}
	}
	return nil, false
}

func matchSqrtOnePlusCos2PlusCos4(expr ast.Expr, arg ast.Expr) bool {
	radicand := sqrtArgumentExpr(expr)
	if radicand == nil {
		return false
	}
	terms := additiveTermsWithSigns(radicand)
	need := map[string]bool{
		"1":    false,
		"cos2": false,
		"cos4": false,
	}
	for _, term := range terms {
		if isASTOne(term) {
			need["1"] = true
			continue
		}
		if matchTrigPowerWithArg(term, "cos", arg, 2) {
			need["cos2"] = true
			continue
		}
		if matchTrigPowerWithArg(term, "cos", arg, 4) {
			need["cos4"] = true
			continue
		}
		return false
	}
	return need["1"] && need["cos2"] && need["cos4"]
}

func sqrtArgumentExpr(expr ast.Expr) ast.Expr {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
		strings.EqualFold(strings.TrimSpace(call.Callee.Name), "sqrt") {
		return call.Args[0]
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if r, ok := extractSimpleRationalLiteral(pow.Right); ok && r != nil && r.Cmp(big.NewRat(1, 2)) == 0 {
			return pow.Left
		}
	}
	return nil
}

func collectAffineTanSubstitutionCandidates(expr ast.Expr, variable string) []affineTrigSubstitutionCandidate {
	var out []affineTrigSubstitutionCandidate
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		if cand, ok := matchAffineTanSubstitutionCandidate(e, variable); ok && cand.scale != nil && cand.scale.Sign() != 0 {
			key := formatExpr(cand.arg) + "|" + cand.offset.RatString() + "|" + cand.scale.RatString() + "|" + cand.baseStr
			if !seen[key] {
				seen[key] = true
				out = append(out, cand)
			}
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	sort.SliceStable(out, func(i, j int) bool {
		return len(out[i].baseStr) > len(out[j].baseStr)
	})
	return out
}

func matchAffineTanSubstitutionCandidate(expr ast.Expr, variable string) (affineTrigSubstitutionCandidate, bool) {
	if expr == nil || variable == "" {
		return affineTrigSubstitutionCandidate{}, false
	}
	if coeff, arg, ok := matchScaledTanCall(expr); ok && coeff != nil && coeff.Sign() != 0 {
		return affineTrigSubstitutionCandidate{base: expr, trig: "tan", arg: arg, offset: big.NewRat(0, 1), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || (bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub) {
		return affineTrigSubstitutionCandidate{}, false
	}
	if offset, ok := evalNumericRationalConstant(bin.Left); ok && offset != nil {
		if coeff, arg, ok := matchScaledTanCall(bin.Right); ok && coeff != nil && coeff.Sign() != 0 {
			if bin.Op == ast.BinarySub {
				coeff = new(big.Rat).Neg(coeff)
			}
			return affineTrigSubstitutionCandidate{base: expr, trig: "tan", arg: arg, offset: new(big.Rat).Set(offset), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
		}
	}
	if bin.Op == ast.BinaryAdd {
		if offset, ok := evalNumericRationalConstant(bin.Right); ok && offset != nil {
			if coeff, arg, ok := matchScaledTanCall(bin.Left); ok && coeff != nil && coeff.Sign() != 0 {
				return affineTrigSubstitutionCandidate{base: expr, trig: "tan", arg: arg, offset: new(big.Rat).Set(offset), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
			}
		}
	}
	if bin.Op == ast.BinarySub {
		if offset, ok := evalNumericRationalConstant(bin.Right); ok && offset != nil {
			if coeff, arg, ok := matchScaledTanCall(bin.Left); ok && coeff != nil && coeff.Sign() != 0 {
				return affineTrigSubstitutionCandidate{base: expr, trig: "tan", arg: arg, offset: new(big.Rat).Neg(offset), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
			}
		}
	}
	return affineTrigSubstitutionCandidate{}, false
}

func matchScaledTanCall(expr ast.Expr) (*big.Rat, ast.Expr, bool) {
	if expr == nil {
		return nil, nil, false
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		coeff, arg, ok := matchScaledTanCall(u.Expr)
		if !ok || coeff == nil {
			return nil, nil, false
		}
		return new(big.Rat).Neg(coeff), arg, true
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		if strings.EqualFold(strings.TrimSpace(call.Callee.Name), "tan") {
			return big.NewRat(1, 1), call.Args[0], true
		}
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		if c, ok := evalNumericRationalConstant(bin.Left); ok && c != nil {
			if coeff, arg, ok := matchScaledTanCall(bin.Right); ok && coeff != nil {
				return new(big.Rat).Mul(c, coeff), arg, true
			}
		}
		if c, ok := evalNumericRationalConstant(bin.Right); ok && c != nil {
			if coeff, arg, ok := matchScaledTanCall(bin.Left); ok && coeff != nil {
				return new(big.Rat).Mul(c, coeff), arg, true
			}
		}
	}
	return nil, nil, false
}

func removeOneTanDerivativeCarrier(expr ast.Expr, arg ast.Expr) (ast.Expr, bool) {
	if expr == nil || arg == nil {
		return nil, false
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryDiv {
		if num, ok := removeOneSecSquaredFromProduct(bin.Left, arg); ok {
			return ast.NewDiv(num, cloneExprAST(bin.Right)), true
		}
		if den, ok := removeOneCosSquaredFromProduct(bin.Right, arg); ok {
			if isASTOne(den) {
				return cloneExprAST(bin.Left), true
			}
			return ast.NewDiv(cloneExprAST(bin.Left), den), true
		}
		return nil, false
	}
	return removeOneSecSquaredFromProduct(expr, arg)
}

func removeOneSecSquaredFromProduct(expr ast.Expr, arg ast.Expr) (ast.Expr, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	removed := false
	kept := make([]ast.Expr, 0, len(factors))
	for _, f := range factors {
		if !removed && matchTrigPowerWithArg(f, "sec", arg, 2) {
			removed = true
			continue
		}
		kept = append(kept, cloneExprAST(f))
	}
	if !removed {
		return nil, false
	}
	return buildMulFromFactors(kept), true
}

func removeOneCosSquaredFromProduct(expr ast.Expr, arg ast.Expr) (ast.Expr, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	kept := make([]ast.Expr, 0, len(factors))
	removedPower := false
	for _, f := range factors {
		if !removedPower && matchTrigPowerWithArg(f, "cos", arg, 2) {
			removedPower = true
			continue
		}
		kept = append(kept, cloneExprAST(f))
	}
	if removedPower {
		return buildMulFromFactors(kept), true
	}

	kept = kept[:0]
	removedCalls := 0
	for _, f := range factors {
		if removedCalls < 2 && matchExactTrigCall(f, "cos", arg) {
			removedCalls++
			continue
		}
		kept = append(kept, cloneExprAST(f))
	}
	if removedCalls == 2 {
		return buildMulFromFactors(kept), true
	}
	return nil, false
}

func matchTrigPowerWithArg(expr ast.Expr, trigName string, arg ast.Expr, power int) bool {
	if power == 1 {
		return matchExactTrigCall(expr, trigName, arg)
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return false
	}
	expRat, ok := extractSimpleRationalLiteral(bin.Right)
	if !ok || expRat == nil || expRat.Denom().Cmp(big.NewInt(1)) != 0 {
		return false
	}
	if expRat.Num().Cmp(big.NewInt(int64(power))) != 0 {
		return false
	}
	return matchExactTrigCall(bin.Left, trigName, arg)
}

func isASTOne(expr ast.Expr) bool {
	r, ok := evalNumericRationalConstant(expr)
	return ok && r != nil && r.Cmp(big.NewRat(1, 1)) == 0
}

func transformAffineTanSubstitutionRest(expr ast.Expr, cand affineTrigSubstitutionCandidate, tmp ast.Expr) (ast.Expr, bool) {
	if expr == nil || tmp == nil || cand.offset == nil || cand.scale == nil || cand.scale.Sign() == 0 {
		return nil, false
	}
	if sameExprKey(expr, cand.base) {
		return cloneExprAST(tmp), true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if call, ok := pow.Left.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 && sameExprKey(call.Args[0], cand.arg) {
			name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
			if name == "tan" {
				right, ok := transformAffineTanSubstitutionRest(pow.Right, cand, tmp)
				if !ok {
					return nil, false
				}
				return ast.NewPower(affineTrigPrimaryExpr(tmp, cand.offset, cand.scale), right), true
			}
			return nil, false
		}
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if sameExprKey(call.Args[0], cand.arg) {
			if name == "tan" {
				return affineTrigPrimaryExpr(tmp, cand.offset, cand.scale), true
			}
			if name == "sin" || name == "cos" || name == "sec" || name == "csc" || name == "cot" {
				return nil, false
			}
		}
		args := make([]ast.Expr, len(call.Args))
		for i, a := range call.Args {
			aa, ok := transformAffineTanSubstitutionRest(a, cand, tmp)
			if !ok {
				return nil, false
			}
			args[i] = aa
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: call.Callee.Name}, Args: args}, true
	}
	switch n := expr.(type) {
	case *ast.Symbol, *ast.NumberLiteral:
		return cloneExprAST(n), true
	case *ast.UnaryExpr:
		inner, ok := transformAffineTanSubstitutionRest(n.Expr, cand, tmp)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, ok := transformAffineTanSubstitutionRest(n.Left, cand, tmp)
		if !ok {
			return nil, false
		}
		right, ok := transformAffineTanSubstitutionRest(n.Right, cand, tmp)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	default:
		return cloneExprAST(expr), true
	}
}

func collectAffineTrigSubstitutionCandidates(expr ast.Expr, variable string) []affineTrigSubstitutionCandidate {
	var out []affineTrigSubstitutionCandidate
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		if cand, ok := matchAffineTrigSubstitutionCandidate(e, variable); ok && cand.scale != nil && cand.scale.Sign() != 0 {
			key := cand.trig + "|" + formatExpr(cand.arg) + "|" + cand.offset.RatString() + "|" + cand.scale.RatString() + "|" + cand.baseStr
			if !seen[key] {
				seen[key] = true
				out = append(out, cand)
			}
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	sort.SliceStable(out, func(i, j int) bool {
		return len(out[i].baseStr) > len(out[j].baseStr)
	})
	return out
}

func matchAffineTrigSubstitutionCandidate(expr ast.Expr, variable string) (affineTrigSubstitutionCandidate, bool) {
	if expr == nil || variable == "" {
		return affineTrigSubstitutionCandidate{}, false
	}
	if coeff, trig, arg, ok := matchScaledTrigCall(expr); ok && coeff != nil && coeff.Sign() != 0 {
		return affineTrigSubstitutionCandidate{base: expr, trig: trig, arg: arg, offset: big.NewRat(0, 1), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || (bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub) {
		return affineTrigSubstitutionCandidate{}, false
	}
	if offset, ok := evalNumericRationalConstant(bin.Left); ok && offset != nil {
		if coeff, trig, arg, ok := matchScaledTrigCall(bin.Right); ok && coeff != nil && coeff.Sign() != 0 {
			if bin.Op == ast.BinarySub {
				coeff = new(big.Rat).Neg(coeff)
			}
			return affineTrigSubstitutionCandidate{base: expr, trig: trig, arg: arg, offset: new(big.Rat).Set(offset), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
		}
	}
	if bin.Op == ast.BinaryAdd {
		if offset, ok := evalNumericRationalConstant(bin.Right); ok && offset != nil {
			if coeff, trig, arg, ok := matchScaledTrigCall(bin.Left); ok && coeff != nil && coeff.Sign() != 0 {
				return affineTrigSubstitutionCandidate{base: expr, trig: trig, arg: arg, offset: new(big.Rat).Set(offset), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
			}
		}
	}
	if bin.Op == ast.BinarySub {
		if offset, ok := evalNumericRationalConstant(bin.Right); ok && offset != nil {
			if coeff, trig, arg, ok := matchScaledTrigCall(bin.Left); ok && coeff != nil && coeff.Sign() != 0 {
				return affineTrigSubstitutionCandidate{base: expr, trig: trig, arg: arg, offset: new(big.Rat).Neg(offset), scale: coeff, baseStr: strings.TrimSpace(formatExpr(expr))}, true
			}
		}
	}
	return affineTrigSubstitutionCandidate{}, false
}

func matchScaledTrigCall(expr ast.Expr) (*big.Rat, string, ast.Expr, bool) {
	if expr == nil {
		return nil, "", nil, false
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		coeff, trig, arg, ok := matchScaledTrigCall(u.Expr)
		if !ok || coeff == nil {
			return nil, "", nil, false
		}
		return new(big.Rat).Neg(coeff), trig, arg, true
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if name == "sin" || name == "cos" {
			return big.NewRat(1, 1), name, call.Args[0], true
		}
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		if c, ok := evalNumericRationalConstant(bin.Left); ok && c != nil {
			if coeff, trig, arg, ok := matchScaledTrigCall(bin.Right); ok && coeff != nil {
				return new(big.Rat).Mul(c, coeff), trig, arg, true
			}
		}
		if c, ok := evalNumericRationalConstant(bin.Right); ok && c != nil {
			if coeff, trig, arg, ok := matchScaledTrigCall(bin.Left); ok && coeff != nil {
				return new(big.Rat).Mul(c, coeff), trig, arg, true
			}
		}
	}
	return nil, "", nil, false
}

func removeOneTrigFactor(expr ast.Expr, trigName string, arg ast.Expr) (ast.Expr, bool) {
	if expr == nil || trigName == "" || arg == nil {
		return nil, false
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryDiv {
		num, ok := removeOneTrigFactorFromProduct(bin.Left, trigName, arg)
		if !ok {
			return nil, false
		}
		return ast.NewDiv(num, cloneExprAST(bin.Right)), true
	}
	return removeOneTrigFactorFromProduct(expr, trigName, arg)
}

func removeOneTrigFactorFromProduct(expr ast.Expr, trigName string, arg ast.Expr) (ast.Expr, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	removed := false
	kept := make([]ast.Expr, 0, len(factors))
	for _, f := range factors {
		if !removed && matchExactTrigCall(f, trigName, arg) {
			removed = true
			continue
		}
		kept = append(kept, cloneExprAST(f))
	}
	if !removed {
		return nil, false
	}
	return buildMulFromFactors(kept), true
}

func matchExactTrigCall(expr ast.Expr, trigName string, arg ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	return strings.ToLower(strings.TrimSpace(call.Callee.Name)) == trigName && sameExprKey(call.Args[0], arg)
}

func transformAffineTrigSubstitutionRest(expr ast.Expr, cand affineTrigSubstitutionCandidate, tmp ast.Expr) (ast.Expr, bool) {
	if expr == nil || tmp == nil || cand.offset == nil || cand.scale == nil || cand.scale.Sign() == 0 {
		return nil, false
	}
	if sameExprKey(expr, cand.base) {
		return cloneExprAST(tmp), true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if call, ok := pow.Left.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 && sameExprKey(call.Args[0], cand.arg) {
			name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
			if name == cand.trig {
				right, ok := transformAffineTrigSubstitutionRest(pow.Right, cand, tmp)
				if !ok {
					return nil, false
				}
				return ast.NewPower(affineTrigPrimaryExpr(tmp, cand.offset, cand.scale), right), true
			}
			if name == complementaryTrigName(cand.trig) {
				expRat, ok := extractSimpleRationalLiteral(pow.Right)
				if !ok || expRat == nil || expRat.Denom().Cmp(big.NewInt(1)) != 0 {
					return nil, false
				}
				n, err := bigIntToIntChecked(expRat.Num(), "affine trig substitution complementary power")
				if err != nil || n <= 0 || n%2 != 0 {
					return nil, false
				}
				compSquare := affineTrigComplementSquareExpr(tmp, cand.offset, cand.scale)
				if n == 2 {
					return compSquare, true
				}
				return ast.NewPower(compSquare, ast.NewNumberLiteral(big.NewRat(int64(n/2), 1))), true
			}
		}
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if sameExprKey(call.Args[0], cand.arg) {
			if name == cand.trig {
				return affineTrigPrimaryExpr(tmp, cand.offset, cand.scale), true
			}
			if name == complementaryTrigName(cand.trig) {
				return nil, false
			}
		}
		args := make([]ast.Expr, len(call.Args))
		for i, a := range call.Args {
			aa, ok := transformAffineTrigSubstitutionRest(a, cand, tmp)
			if !ok {
				return nil, false
			}
			args[i] = aa
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: call.Callee.Name}, Args: args}, true
	}
	switch n := expr.(type) {
	case *ast.Symbol, *ast.NumberLiteral:
		return cloneExprAST(n), true
	case *ast.UnaryExpr:
		inner, ok := transformAffineTrigSubstitutionRest(n.Expr, cand, tmp)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, ok := transformAffineTrigSubstitutionRest(n.Left, cand, tmp)
		if !ok {
			return nil, false
		}
		right, ok := transformAffineTrigSubstitutionRest(n.Right, cand, tmp)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	default:
		return cloneExprAST(expr), true
	}
}

func affineTrigPrimaryExpr(tmp ast.Expr, offset, scale *big.Rat) ast.Expr {
	if offset != nil && offset.Sign() == 0 {
		if scale.Cmp(big.NewRat(1, 1)) == 0 {
			return cloneExprAST(tmp)
		}
		if scale.Cmp(big.NewRat(-1, 1)) == 0 {
			return ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), cloneExprAST(tmp))
		}
	}
	num := ast.NewSub(cloneExprAST(tmp), ast.NewNumberLiteral(new(big.Rat).Set(offset)))
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		return num
	}
	if scale.Cmp(big.NewRat(-1, 1)) == 0 {
		return ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), num)
	}
	return ast.NewDiv(num, ast.NewNumberLiteral(new(big.Rat).Set(scale)))
}

func affineTrigComplementSquareExpr(tmp ast.Expr, offset, scale *big.Rat) ast.Expr {
	primary := affineTrigPrimaryExpr(tmp, offset, scale)
	return ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(primary, ast.NewNumberLiteral(big.NewRat(2, 1))))
}

func complementaryTrigName(name string) string {
	if name == "sin" {
		return "cos"
	}
	if name == "cos" {
		return "sin"
	}
	return ""
}

// tryClassifyAffineTrigReciprocalNonconstantResidueNonElementary detects
// g(x)/sin(a*x+b) and g(x)/cos(a*x+b) when g is nonconstant in the base field
// and carries no circular/hyperbolic trig calls itself.
//
// With u=a*x+b and t=tan(u/2):
//
//	g(x)/sin(u) dx = (g(x)/(a*t)) dt
//
// so the differential has a simple pole at t=0 with residue g(x)/a.
// Likewise,
//
//	g(x)/cos(u) dx = 2*g(x)/(a*(1-t^2)) dt
//
// has simple poles at t=±1 with residues ±g(x)/a.
//
// By Trager Chapter 5 (pp. 271-272), logarithmic residues of an elementary
// antiderivative must lie in the constant field. A nonconstant residue in the
// coefficient field therefore obstructs elementary integrability.
func tryClassifyAffineTrigReciprocalNonconstantResidueNonElementary(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	call, trigName, ok := asSinOrCosCall(bin.Right)
	if !ok || call == nil || len(call.Args) != 1 {
		return "", false
	}
	if trigName != "sin" && trigName != "cos" {
		return "", false
	}
	argStr := formatExpr(call.Args[0])
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}
	if isConstantWrtVar(bin.Left, variable) {
		return "", false
	}
	if containsTrigCall(bin.Left) {
		return "", false
	}
	return "Non-elementary integral", true
}

type trigFracPoly struct {
	sin []*big.Rat
	cos []*big.Rat
}

func parseTrigFractionalPowerInput(parsed ast.Expr, baseVar string) (string, int, string, *big.Rat, bool) {
	if parsed == nil || baseVar == "" {
		return "", 0, "", nil, false
	}
	call, ok := parsed.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", 0, "", nil, false
	}
	fn := strings.ToLower(call.Callee.Name)
	if fn != "sin" && fn != "cos" {
		return "", 0, "", nil, false
	}
	pow, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return "", 0, "", nil, false
	}
	exp, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || exp == nil || exp.Sign() <= 0 || exp.Num().Cmp(big.NewInt(1)) != 0 {
		return "", 0, "", nil, false
	}
	den := exp.Denom()
	if den == nil || den.Sign() <= 0 {
		return "", 0, "", nil, false
	}
	n, err := bigIntToIntChecked(den, "radical denominator")
	if err != nil || n < 2 || n > 50 {
		return "", 0, "", nil, false
	}

	baseStr := stripOuterParens(formatExpr(pow.Left))
	if baseStr == "" {
		return "", 0, "", nil, false
	}
	scale := big.NewRat(1, 1)
	tStr := fmt.Sprintf("%s^(1/%d)", baseVar, n)
	if baseSym, ok := pow.Left.(*ast.Symbol); !ok || baseSym.Name != baseVar {
		affine, ok := detectAffineTrigArg(baseStr, baseVar)
		if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
			return "", 0, "", nil, false
		}
		scale = new(big.Rat).Set(affine.Scale)
		tStr = fmt.Sprintf("(%s)^(1/%d)", baseStr, n)
	}
	return fn, n, tStr, scale, true
}

func buildTrigFractionalPowerCoefficients(fn string, n int) trigFracPoly {
	zeroRat := func() *big.Rat { return big.NewRat(0, 1) }
	cloneRat := func(r *big.Rat) *big.Rat {
		if r == nil {
			return zeroRat()
		}
		return new(big.Rat).Set(r)
	}
	ensureLen := func(s []*big.Rat, l int) []*big.Rat {
		for len(s) < l {
			s = append(s, zeroRat())
		}
		return s
	}
	scaleSlice := func(s []*big.Rat, m int64) []*big.Rat {
		out := make([]*big.Rat, len(s))
		for i := range s {
			out[i] = new(big.Rat).Mul(s[i], big.NewRat(m, 1))
		}
		return out
	}
	negScaleSlice := func(s []*big.Rat, m int64) []*big.Rat {
		out := make([]*big.Rat, len(s))
		for i := range s {
			out[i] = new(big.Rat).Mul(s[i], big.NewRat(-m, 1))
		}
		return out
	}

	J := trigFracPoly{sin: []*big.Rat{zeroRat()}, cos: []*big.Rat{big.NewRat(-1, 1)}}
	K := trigFracPoly{sin: []*big.Rat{big.NewRat(1, 1)}, cos: []*big.Rat{zeroRat()}}
	for m := 1; m <= n-1; m++ {
		Jm := trigFracPoly{
			sin: scaleSlice(K.sin, int64(m)),
			cos: scaleSlice(K.cos, int64(m)),
		}
		Jm.sin = ensureLen(Jm.sin, m+1)
		Jm.cos = ensureLen(Jm.cos, m+1)
		Jm.cos[m] = new(big.Rat).Sub(cloneRat(Jm.cos[m]), big.NewRat(1, 1))

		Km := trigFracPoly{
			sin: negScaleSlice(J.sin, int64(m)),
			cos: negScaleSlice(J.cos, int64(m)),
		}
		Km.sin = ensureLen(Km.sin, m+1)
		Km.cos = ensureLen(Km.cos, m+1)
		Km.sin[m] = new(big.Rat).Add(cloneRat(Km.sin[m]), big.NewRat(1, 1))

		J = Jm
		K = Km
	}

	target := J
	if fn == "cos" {
		target = K
	}
	for i := range target.sin {
		target.sin[i] = new(big.Rat).Mul(target.sin[i], big.NewRat(int64(n), 1))
	}
	for i := range target.cos {
		target.cos[i] = new(big.Rat).Mul(target.cos[i], big.NewRat(int64(n), 1))
	}
	return target
}

func scaleTrigFracPoly(target trigFracPoly, scale *big.Rat) {
	if scale == nil {
		return
	}
	for i := range target.sin {
		if target.sin[i] != nil {
			target.sin[i] = new(big.Rat).Mul(target.sin[i], scale)
		}
	}
	for i := range target.cos {
		if target.cos[i] != nil {
			target.cos[i] = new(big.Rat).Mul(target.cos[i], scale)
		}
	}
}

func formatTrigFractionalPowerResult(target trigFracPoly, tStr string) string {
	sinStr := fmt.Sprintf("sin(%s)", tStr)
	cosStr := fmt.Sprintf("cos(%s)", tStr)
	powOfT := func(k int) string {
		switch k {
		case 0:
			return ""
		case 1:
			return tStr
		default:
			return fmt.Sprintf("(%s)^%d", tStr, k)
		}
	}
	mul := func(a, b string) string {
		if a == "" {
			return b
		}
		if b == "" {
			return a
		}
		return a + "*" + b
	}
	termWithCoeff := func(c *big.Rat, expr string) string {
		if c == nil || c.Sign() == 0 {
			return ""
		}
		neg := c.Sign() < 0
		abs := new(big.Rat).Abs(c)
		prefix := ""
		if abs.Cmp(big.NewRat(1, 1)) != 0 {
			prefix = "(" + formatRatSafe(abs) + ")*"
		}
		out := prefix + expr
		if neg {
			return "-" + out
		}
		return out
	}

	var terms []string
	for k := 0; k < len(target.sin); k++ {
		c := target.sin[k]
		if c == nil || c.Sign() == 0 {
			continue
		}
		expr := mul(powOfT(k), sinStr)
		if expr == "" {
			expr = sinStr
		}
		terms = append(terms, termWithCoeff(c, expr))
	}
	for k := 0; k < len(target.cos); k++ {
		c := target.cos[k]
		if c == nil || c.Sign() == 0 {
			continue
		}
		expr := mul(powOfT(k), cosStr)
		if expr == "" {
			expr = cosStr
		}
		terms = append(terms, termWithCoeff(c, expr))
	}
	terms = filterEmptyStrings(terms)
	if len(terms) == 0 {
		return ""
	}
	return joinSignedTerms(terms)
}

func tryIntegrateMixedCircularHyperbolicProduct(parsed ast.Expr, baseVar string) (string, bool) {
	// Source: Risch_Bronstein Algorithm Decision Process.pdf (Section 2.1, Leibniz product rule D(uv)=uDv+vDu).
	// The antiderivatives below follow by differentiating the candidate products and matching coefficients.
	if parsed == nil || baseVar == "" {
		return "", false
	}

	// Flatten top-level multiplication.
	var factors []ast.Expr
	var stack []ast.Expr
	stack = append(stack, parsed)
	for len(stack) > 0 {
		e := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
			stack = append(stack, b.Left, b.Right)
			continue
		}
		factors = append(factors, e)
	}

	type trigCall struct {
		name  string
		arg   ast.Expr
		scale *big.Rat
		argS  string
	}

	var circ *trigCall
	var hyp *trigCall
	others := 0

	for _, f := range factors {
		call, ok := f.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			others++
			continue
		}
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if name != "sin" && name != "cos" && name != "sinh" && name != "cosh" {
			others++
			continue
		}
		scale, ok := argScaleFromExpr(call.Args[0], baseVar)
		if !ok || scale == nil || scale.Sign() == 0 {
			others++
			continue
		}

		tc := &trigCall{
			name:  name,
			arg:   call.Args[0],
			scale: scale,
			argS:  formatExpr(call.Args[0]),
		}
		switch name {
		case "sin", "cos":
			if circ != nil {
				return "", false
			}
			circ = tc
		case "sinh", "cosh":
			if hyp != nil {
				return "", false
			}
			hyp = tc
		}
	}

	// Only handle pure products of exactly one circular trig call and one hyperbolic call.
	if others != 0 || circ == nil || hyp == nil {
		return "", false
	}
	// Require same argument scale (sin(kx) with sinh(kx), etc.).
	if circ.scale.Cmp(hyp.scale) != 0 {
		return "", false
	}

	arg := circ.argS
	k := circ.scale
	twoK := new(big.Rat).Mul(big.NewRat(2, 1), k)
	if twoK.Sign() == 0 {
		return "", false
	}
	coeff := new(big.Rat).Inv(twoK) // 1/(2k)

	// Build the closed form.
	// For brevity we emit strings directly (IntegrateString returns strings).
	switch circ.name {
	case "sin":
		switch hyp.name {
		case "sinh":
			return fmt.Sprintf("(%s)*(sin(%s)*cosh(%s) - cos(%s)*sinh(%s))", formatRat(coeff), arg, arg, arg, arg), true
		case "cosh":
			return fmt.Sprintf("(%s)*(sin(%s)*sinh(%s) - cos(%s)*cosh(%s))", formatRat(coeff), arg, arg, arg, arg), true
		}
	case "cos":
		switch hyp.name {
		case "sinh":
			return fmt.Sprintf("(%s)*(sin(%s)*sinh(%s) + cos(%s)*cosh(%s))", formatRat(coeff), arg, arg, arg, arg), true
		case "cosh":
			return fmt.Sprintf("(%s)*(sin(%s)*cosh(%s) + cos(%s)*sinh(%s))", formatRat(coeff), arg, arg, arg, arg), true
		}
	}

	return "", false
}

// IntegrateStringWithParams integrates an expression with declared parameters.
// Parameters are symbolic constants where D(param) = 0.
// This enables integration of expressions like x^n where n is a parameter.
//
// Example:
//
//	result, err := IntegrateStringWithParams("x^n", "x", []string{"n"})
//	// n is treated as a constant, not a variable requiring extension

// integrateStringInternal is the shared implementation for IntegrateString and IntegrateStringWithParams.

// tryIntegrateSinCosLog handles the special cases:
// ∫ sin(log(x)) dx = (x/2)(sin(log(x)) - cos(log(x)))
// ∫ cos(log(x)) dx = (x/2)(sin(log(x)) + cos(log(x)))
func tryIntegrateSinCosLog(expr ast.Expr, variable string) (string, bool) {
	// First try the chain rule pattern: sin(log(x))/x divided by derivative of log(x)
	if binExpr, ok := expr.(*ast.BinaryExpr); ok && binExpr.Op == ast.BinaryDiv {
		// Check numerator is sin(log(x)) or cos(log(x))
		call, ok := binExpr.Left.(*ast.CallExpr)
		if !ok || call.Callee == nil {
			goto noChainRule
		}

		funcName := strings.ToLower(call.Callee.Name)
		if funcName != "sin" && funcName != "cos" {
			goto noChainRule
		}
		if len(call.Args) != 1 {
			goto noChainRule
		}

		// Check the inner argument is log(variable)
		innerCall, ok := call.Args[0].(*ast.CallExpr)
		if !ok || innerCall.Callee == nil {
			goto noChainRule
		}
		innerFunc := strings.ToLower(innerCall.Callee.Name)
		if (innerFunc != "log" && innerFunc != "ln") || len(innerCall.Args) != 1 {
			goto noChainRule
		}
		sym, ok := innerCall.Args[0].(*ast.Symbol)
		if !ok || sym.Name != variable {
			goto noChainRule
		}

		// Check denominator is x (the derivative of log(x) is 1/x)
		denSym, ok := binExpr.Right.(*ast.Symbol)
		if !ok || denSym.Name != variable {
			goto noChainRule
		}

		// ∫ sin(log(x))/x dx = -cos(log(x))  [u-sub: u=log(x), du=dx/x]
		// ∫ cos(log(x))/x dx = sin(log(x))
		switch funcName {
		case "sin":
			return "-cos(log(" + variable + "))", true
		case "cos":
			return "sin(log(" + variable + "))", true
		}
	}

noChainRule:
	// Original code for standalone sin(log(x)) and cos(log(x))
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil {
		return "", false
	}

	funcName := strings.ToLower(call.Callee.Name)
	if funcName != "sin" && funcName != "cos" {
		return "", false
	}
	if len(call.Args) != 1 {
		return "", false
	}

	// Check the inner argument is log(variable)
	innerCall, ok := call.Args[0].(*ast.CallExpr)
	if !ok || innerCall.Callee == nil {
		return "", false
	}
	innerFunc := strings.ToLower(innerCall.Callee.Name)
	if (innerFunc != "log" && innerFunc != "ln") || len(innerCall.Args) != 1 {
		return "", false
	}
	sym, ok := innerCall.Args[0].(*ast.Symbol)
	if !ok || sym.Name != variable {
		return "", false
	}

	// Build the closed-form antiderivative
	switch funcName {
	case "sin":
		// (x/2)(sin(log(x)) - cos(log(x)))
		return "(1/2)*" + variable + "*(sin(log(" + variable + ")) - cos(log(" + variable + ")))", true
	case "cos":
		// (x/2)(sin(log(x)) + cos(log(x)))
		return "(1/2)*" + variable + "*(sin(log(" + variable + ")) + cos(log(" + variable + ")))", true
	default:
		return "", false
	}
}

func isTanCall(expr ast.Expr) (*ast.CallExpr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(call.Callee.Name) != "tan" {
		return nil, false
	}
	return call, true
}

// analyzeTanPolynomial determines if an expression is a "tan polynomial" -
// expressible purely as a polynomial/rational function in tan(f) and sec(f)^(2k)
// without requiring algebraic extensions.
// Returns (isTanPoly, trigArg) where trigArg is the common trig argument (e.g., "x").
// Examples of tan polynomials:
//   - tan(x), tan(x)^2, sec(x)^2*tan(x), sec(x)^4/tan(x)
//
// NOT tan polynomials (require algebraic extensions or Weierstrass):
//   - sin(x), cos(x), sec(x)^1, sec(x)^3
func analyzeTanPolynomial(expr ast.Expr, variable string) (bool, string) {
	if expr == nil {
		return false, ""
	}

	info := &tanPolyInfo{variable: variable}
	isTanPoly := info.analyze(expr)
	return isTanPoly, info.trigArg
}

// tanMixedWithOtherTrig reports whether an expression contains tan(...) together with
// other trigonometric functions that are represented via Weierstrass tan(arg/2) form
// (sin/cos/sec/csc/cot). When true, we force tan(...) into Weierstrass too so the
// field tower remains consistent.
func tanMixedWithOtherTrig(expr ast.Expr) bool {
	var hasTan bool
	var hasOther bool
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || (hasTan && hasOther) {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil {
				name := strings.ToLower(n.Callee.Name)
				switch name {
				case "tan":
					hasTan = true
				case "sin", "cos", "sec", "csc", "cot":
					hasOther = true
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(expr)
	return hasTan && hasOther
}

// rewriteAllSecCscToTanCot rewrites sec(f)^(2k) → (1+tan(f)^2)^k and csc(f)^(2k) → (1+cot(f)^2)^k
// throughout the AST. This converts sec/csc expressions to polynomial form in tan/cot.
func rewriteAllSecCscToTanCot(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}

	switch e := expr.(type) {
	case *ast.BinaryExpr:
		// First recursively process children
		left := rewriteAllSecCscToTanCot(e.Left)
		right := rewriteAllSecCscToTanCot(e.Right)

		// Check if this is sec(f)^n or csc(f)^n where n is even
		if e.Op == ast.BinaryPow {
			if callExpr, ok := left.(*ast.CallExpr); ok && callExpr.Callee != nil {
				name := strings.ToLower(callExpr.Callee.Name)
				if (name == "sec" || name == "csc") && len(callExpr.Args) == 1 {
					// Check if exponent is an even positive integer
					if numLit, ok := right.(*ast.NumberLiteral); ok && numLit.Value != nil {
						if numLit.Value.IsInt() {
							expInt, err := bigIntToIntChecked(numLit.Value.Num(), "sec/csc exponent")
							if err == nil && expInt > 0 && expInt%2 == 0 {
								f := callExpr.Args[0]
								k := int64(expInt / 2)

								// Determine which trig function to use
								var trigName string
								if name == "sec" {
									trigName = "tan"
								} else {
									trigName = "cot"
								}

								// Build tan(f) or cot(f)
								trigCall := &ast.CallExpr{
									Callee: &ast.Symbol{Name: trigName},
									Args:   []ast.Expr{f},
								}

								// Build trig(f)^2
								two := ast.NewNumberLiteral(big.NewRat(2, 1))
								trigSquared := ast.NewPower(trigCall, two)

								// Build 1 + trig(f)^2
								one := ast.NewNumberLiteral(big.NewRat(1, 1))
								onePlusTrigSq := ast.NewAdd(one, trigSquared)

								// Build (1 + trig(f)^2)^k
								if k == 1 {
									return onePlusTrigSq
								}
								kLit := ast.NewNumberLiteral(big.NewRat(k, 1))
								return ast.NewPower(onePlusTrigSq, kLit)
							}
						}
					}
				}
			}
		}

		// Return with processed children
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}

	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteAllSecCscToTanCot(e.Expr)}

	case *ast.CallExpr:
		// Recursively process arguments
		newArgs := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			newArgs[i] = rewriteAllSecCscToTanCot(arg)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: newArgs}

	default:
		return expr
	}
}

// tryIntegrateTanSqrt detects tan(sqrt(x))/sqrt(x) pattern.
// ∫ tan(sqrt(x))/sqrt(x) dx = -2*log(cos(sqrt(x))) [via u=sqrt(x), du=1/(2*sqrt(x))]
// Also handles: cot(sqrt(x))/sqrt(x), sec(sqrt(x))/sqrt(x), csc(sqrt(x))/sqrt(x)
func tryIntegrateTanSqrt(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}

	// Numerator should be trig(sqrt(x))
	numCall, ok := binExpr.Left.(*ast.CallExpr)
	if !ok || numCall.Callee == nil || len(numCall.Args) != 1 {
		return "", false
	}

	trigFunc := strings.ToLower(numCall.Callee.Name)

	// Check if trig argument is sqrt(variable)
	innerCall, ok := numCall.Args[0].(*ast.CallExpr)
	if !ok || innerCall.Callee == nil || strings.ToLower(innerCall.Callee.Name) != "sqrt" || len(innerCall.Args) != 1 {
		return "", false
	}
	innerSym, ok := innerCall.Args[0].(*ast.Symbol)
	if !ok || innerSym.Name != variable {
		return "", false
	}

	// Denominator should be sqrt(variable)
	denCall, ok := binExpr.Right.(*ast.CallExpr)
	if !ok || denCall.Callee == nil || strings.ToLower(denCall.Callee.Name) != "sqrt" || len(denCall.Args) != 1 {
		return "", false
	}
	denSym, ok := denCall.Args[0].(*ast.Symbol)
	if !ok || denSym.Name != variable {
		return "", false
	}

	sqrtVar := "sqrt(" + variable + ")"

	// Apply known integrals:
	// ∫ tan(u)/u * 2 = ∫ tan(u) * 2u du/u = 2∫tan(u)du = -2*log(cos(u))
	// Actually: du = 1/(2*sqrt(x))dx, so dx = 2*sqrt(x)*du
	// ∫ tan(sqrt(x))/sqrt(x) dx = ∫ tan(u)/(u) * 2u du = 2∫tan(u)du = -2*log(cos(u))
	switch trigFunc {
	case "tan":
		// ∫ tan(u) du = -log(cos(u))
		return "-2*log(cos(" + sqrtVar + "))", true
	case "cot":
		// ∫ cot(u) du = log(sin(u))
		return "2*log(sin(" + sqrtVar + "))", true
	case "sec":
		// ∫ sec(u) du = log(sec(u) + tan(u))
		return "2*log(sec(" + sqrtVar + ") + tan(" + sqrtVar + "))", true
	case "csc":
		// ∫ csc(u) du = -log(csc(u) + cot(u))
		return "-2*log(csc(" + sqrtVar + ") + cot(" + sqrtVar + "))", true
	}

	return "", false
}

// tryIntegrateArcUnitDenominatorChain detects
//
//	c*u'(x)/(u(x)+sqrt(1-u(x)^2))
//
// and applies the exact substitution u = sin(theta), du = cos(theta) dtheta:
//
//	∫ du/(u+sqrt(1-u^2)) = (1/2)arcsin(u) + (1/2)log(u+sqrt(1-u^2)).
func tryIntegrateArcUnitDenominatorChain(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	den, ok := bin.Right.(*ast.BinaryExpr)
	if !ok || den == nil || den.Op != ast.BinaryAdd {
		return "", false
	}

	match := func(left, right ast.Expr) (ast.Expr, bool) {
		call, ok := isSqrtCall(right)
		if !ok || call == nil || len(call.Args) != 1 {
			return nil, false
		}
		inner, ok := call.Args[0].(*ast.BinaryExpr)
		if !ok || inner == nil || inner.Op != ast.BinarySub || !isOneLiteral(inner.Left) {
			return nil, false
		}
		if !isSquareOfExpr(inner.Right, left) {
			return nil, false
		}
		return left, true
	}

	u, ok := match(den.Left, den.Right)
	if !ok {
		u, ok = match(den.Right, den.Left)
		if !ok {
			return "", false
		}
	}

	derivExpr, ok := parseDerivativeExpr(u, variable)
	if !ok || derivExpr == nil {
		return "", false
	}
	coeff, ok := matchDerivativeCoeffExpr(bin.Left, derivExpr)
	if !ok || coeff == nil || coeff.Sign() == 0 {
		return "", false
	}

	uStr := stripOuterParens(formatExpr(u))
	if uStr == "" {
		return "", false
	}
	base := "(1/2)*arcsin(" + uStr + ") + (1/2)*log(" + uStr + "+sqrt(1-(" + uStr + ")^2))"
	return normalizeKeptPatternResult(applyOuterScale(coeff, base)), true
}

func tryIntegrateArctanSqrtSecMinusOneTimesSin(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}

	scale := big.NewRat(1, 1)
	var trigArg ast.Expr
	sawSin := false
	sawArctan := false

	for _, factor := range factors {
		if factor == nil {
			return "", false
		}
		if unary, ok := factor.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
			scale.Neg(scale)
			factor = unary.Expr
		}
		if c, ok := evalNumericRationalConstant(factor); ok && c != nil {
			scale.Mul(scale, c)
			continue
		}
		if call, ok := factor.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
			if isCallNamed(call, "sin") {
				if sawSin {
					return "", false
				}
				if trigArg == nil {
					trigArg = call.Args[0]
				} else if !sameExprKey(trigArg, call.Args[0]) {
					return "", false
				}
				sawSin = true
				continue
			}
			if isCallNamed(call, "arctan", "atan") {
				arg, ok := matchSqrtSecMinusOneArgument(call.Args[0])
				if !ok || sawArctan {
					return "", false
				}
				if trigArg == nil {
					trigArg = arg
				} else if !sameExprKey(trigArg, arg) {
					return "", false
				}
				sawArctan = true
				continue
			}
		}
		return "", false
	}

	if !sawSin || !sawArctan || trigArg == nil || scale.Sign() == 0 {
		return "", false
	}
	argStr := stripOuterParens(formatExpr(trigArg))
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}
	scale.Quo(scale, affine.Scale)

	rad := "sqrt(sec(" + argStr + ")-1)"
	primitive := "(1/2-cos(" + argStr + "))*arctan(" + rad + ") + (1/2)*cos(" + argStr + ")*" + rad
	return normalizeKeptPatternResult(applyOuterScale(scale, primitive)), true
}

func matchSqrtSecMinusOneArgument(expr ast.Expr) (ast.Expr, bool) {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return nil, false
	}
	return matchSecMinusOneArgument(call.Args[0])
}

func matchSecMinusOneArgument(expr ast.Expr) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, false
	}
	switch bin.Op {
	case ast.BinarySub:
		if arg, ok := matchSecArgument(bin.Left); ok && isOneLiteral(bin.Right) {
			return arg, true
		}
		if isRationalLiteralValue(bin.Left, -1) {
			return matchSecArgument(bin.Right)
		}
	case ast.BinaryAdd:
		if arg, ok := matchSecArgument(bin.Left); ok && isRationalLiteralValue(bin.Right, -1) {
			return arg, true
		}
		if arg, ok := matchSecArgument(bin.Right); ok && isRationalLiteralValue(bin.Left, -1) {
			return arg, true
		}
	}
	return nil, false
}

func matchSecArgument(expr ast.Expr) (ast.Expr, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 && isCallNamed(call, "sec") {
		return call.Args[0], true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if ok && bin != nil && bin.Op == ast.BinaryDiv && isOneLiteral(bin.Left) {
		if call, ok := bin.Right.(*ast.CallExpr); ok && call != nil && len(call.Args) == 1 && isCallNamed(call, "cos") {
			return call.Args[0], true
		}
	}
	return nil, false
}

func tryIntegrateReciprocalSinCosPlusSqrt2(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	coeff, ok := evalNumericRationalConstant(bin.Left)
	if !ok || coeff == nil || coeff.Sign() == 0 {
		return "", false
	}

	var sinArg ast.Expr
	var cosArg ast.Expr
	sawSqrt2 := false
	for _, term := range collectAddTerms(bin.Right) {
		if isPositiveSqrt2Expr(term) {
			sawSqrt2 = true
			continue
		}
		if call, name, ok := asSinOrCosCall(term); ok && call != nil && len(call.Args) == 1 {
			switch name {
			case "sin":
				if sinArg != nil {
					return "", false
				}
				sinArg = call.Args[0]
			case "cos":
				if cosArg != nil {
					return "", false
				}
				cosArg = call.Args[0]
			}
			continue
		}
		return "", false
	}
	if !sawSqrt2 || sinArg == nil || cosArg == nil || !sameExprKey(sinArg, cosArg) {
		return "", false
	}

	argStr := stripOuterParens(formatExpr(sinArg))
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}

	scale := new(big.Rat).Quo(new(big.Rat).Set(coeff), affine.Scale)
	phase := argStr + "+pi/4"
	if needsParens(argStr) {
		phase = "(" + argStr + ")+pi/4"
	}
	base := "(tan(" + phase + ")-1/cos(" + phase + "))/sqrt(2)"
	return normalizeKeptPatternResult(applyOuterScale(scale, base)), true
}

func isPositiveSqrt2Expr(expr ast.Expr) bool {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return false
	}
	n, ok := call.Args[0].(*ast.NumberLiteral)
	return ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(2, 1)) == 0
}

func pureCircularTrigSameArgumentExpr(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}
	allowed := map[string]bool{
		"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true,
	}
	argKey := ""
	sawTrig := false
	var walk func(ast.Expr, bool) bool
	walk = func(e ast.Expr, insideTrigArg bool) bool {
		if e == nil {
			return true
		}
		switch n := e.(type) {
		case *ast.NumberLiteral:
			return true
		case *ast.Symbol:
			if n.Name == variable && !insideTrigArg {
				return false
			}
			return true
		case *ast.UnaryExpr:
			return walk(n.Expr, insideTrigArg)
		case *ast.BinaryExpr:
			return walk(n.Left, insideTrigArg) && walk(n.Right, insideTrigArg)
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 {
				return false
			}
			fn := strings.ToLower(n.Callee.Name)
			if !allowed[fn] {
				if !insideTrigArg {
					return isConstantWrtVar(n, variable)
				}
				return walk(n.Args[0], true)
			}
			if insideTrigArg {
				return walk(n.Args[0], true)
			}
			arg := stripOuterParens(formatExpr(n.Args[0]))
			if arg == "" {
				return false
			}
			if argKey == "" {
				argKey = arg
			} else if argKey != arg {
				return false
			}
			sawTrig = true
			return walk(n.Args[0], true)
		default:
			return false
		}
	}
	if !walk(expr, false) || !sawTrig {
		return "", false
	}
	if !trigArgHasNonzeroConstantDerivative(argKey, variable) {
		return "", false
	}
	return argKey, true
}

func isPureCircularTrigSameArgumentExpr(expr ast.Expr, variable string) bool {
	_, ok := pureCircularTrigSameArgumentExpr(expr, variable)
	return ok
}

func rewriteExplicitHalfAngleTanCotForWeierstrass(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil || variable == "" {
		return expr, false
	}
	fullArgs := collectWeierstrassFullAngleArgs(expr)
	if len(fullArgs) == 0 {
		return expr, false
	}
	return rewriteExplicitHalfAngleTanCotForArgs(expr, fullArgs, variable)
}

func collectWeierstrassFullAngleArgs(expr ast.Expr) []ast.Expr {
	seen := make(map[string]bool)
	var out []ast.Expr
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 {
				for _, arg := range n.Args {
					walk(arg)
				}
				return
			}
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			if name == "sin" || name == "cos" || name == "sec" || name == "csc" {
				key := strings.ReplaceAll(stripOuterParens(formatExpr(n.Args[0])), " ", "")
				if key != "" && !seen[key] {
					seen[key] = true
					out = append(out, cloneExprAST(n.Args[0]))
				}
			}
			for _, arg := range n.Args {
				walk(arg)
			}
		}
	}
	walk(expr)
	return out
}

func rewriteExplicitHalfAngleTanCotForArgs(expr ast.Expr, fullArgs []ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil {
		return expr, false
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr, false
	case *ast.UnaryExpr:
		inner, changed := rewriteExplicitHalfAngleTanCotForArgs(n.Expr, fullArgs, variable)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, leftChanged := rewriteExplicitHalfAngleTanCotForArgs(n.Left, fullArgs, variable)
		right, rightChanged := rewriteExplicitHalfAngleTanCotForArgs(n.Right, fullArgs, variable)
		if !leftChanged && !rightChanged {
			return expr, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	case *ast.CallExpr:
		if n.Callee == nil {
			return expr, false
		}
		args := make([]ast.Expr, len(n.Args))
		changed := false
		for i, arg := range n.Args {
			next, argChanged := rewriteExplicitHalfAngleTanCotForArgs(arg, fullArgs, variable)
			args[i] = next
			changed = changed || argChanged
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if len(args) == 1 && (name == "tan" || name == "cot") {
			if fullArg, ok := matchHalfAngleOfAny(args[0], fullArgs, variable); ok {
				if name == "tan" {
					return ast.NewDiv(sinCall(fullArg), ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), cosCall(fullArg))), true
				}
				return ast.NewDiv(ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), cosCall(fullArg)), sinCall(fullArg)), true
			}
		}
		if !changed {
			return expr, false
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	default:
		return expr, false
	}
}

func matchHalfAngleOfAny(arg ast.Expr, fullArgs []ast.Expr, variable string) (ast.Expr, bool) {
	for _, fullArg := range fullArgs {
		if isHalfAngleOf(arg, fullArg, variable) {
			return cloneExprAST(fullArg), true
		}
	}
	return nil, false
}

func isHalfAngleOf(halfArg, fullArg ast.Expr, variable string) bool {
	if halfArg == nil || fullArg == nil {
		return false
	}
	half1 := ast.NewDiv(cloneExprAST(fullArg), ast.NewNumberLiteral(big.NewRat(2, 1)))
	half2 := ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 2)), cloneExprAST(fullArg))
	half3 := ast.NewMul(cloneExprAST(fullArg), ast.NewNumberLiteral(big.NewRat(1, 2)))
	if sameExprAST(halfArg, half1) || sameExprAST(halfArg, half2) || sameExprAST(halfArg, half3) {
		return true
	}

	halfText := stripOuterParens(formatExpr(halfArg))
	fullText := stripOuterParens(formatExpr(fullArg))
	halfScale, halfOK := detectTrigArgScale(halfText, variable)
	fullScale, fullOK := detectTrigArgScale(fullText, variable)
	if halfOK && fullOK {
		doubleHalf := new(big.Rat).Mul(halfScale, big.NewRat(2, 1))
		return doubleHalf.Cmp(fullScale) == 0
	}
	halfAffine, halfAffineOK := detectAffineTrigArg(halfText, variable)
	fullAffine, fullAffineOK := detectAffineTrigArg(fullText, variable)
	if halfAffineOK && fullAffineOK && halfAffine != nil && fullAffine != nil {
		doubleHalfScale := new(big.Rat).Mul(halfAffine.Scale, big.NewRat(2, 1))
		if doubleHalfScale.Cmp(fullAffine.Scale) != 0 {
			return false
		}
		halfOffset := big.NewRat(0, 1)
		if halfAffine.Offset != nil {
			halfOffset = halfAffine.Offset
		}
		fullOffset := big.NewRat(0, 1)
		if fullAffine.Offset != nil {
			fullOffset = fullAffine.Offset
		}
		doubleHalfOffset := new(big.Rat).Mul(halfOffset, big.NewRat(2, 1))
		return doubleHalfOffset.Cmp(fullOffset) == 0
	}
	return false
}

func trigArgHasNonzeroConstantDerivative(arg, variable string) bool {
	if strings.TrimSpace(arg) == "" || variable == "" {
		return false
	}
	if _, ok := detectTrigArgScale(arg, variable); ok {
		return true
	}
	parsed, errs := parser.Parse(arg)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	deriv, ok := parseDerivativeExpr(parsed, variable)
	if !ok || deriv == nil {
		// parseDerivativeExpr uses a lightweight local differentiator that returns nothing for a
		// symbolic constant such as pi, so it fails on an affine argument with a symbolic phase
		// (e.g. pi/4 + 2*x), even though d/dx of that is the nonzero constant 2. Fall back to the
		// full symbolic differentiator, which differentiates the phase away correctly. Without this,
		// pureCircularTrigSameArgumentExpr rejected every phase-shifted circular-trig rational and
		// the integral fell through to the Weierstrass/hypertangent path, which mis-scaled the
		// affine argument (a wrong, hanging result).
		d, derr := DifferentiateString(arg, variable)
		if derr != nil || strings.TrimSpace(d) == "" || strings.TrimSpace(d) == "0" {
			return false
		}
		deriv, errs = parser.Parse(d)
		if len(errs) > 0 || deriv == nil {
			return false
		}
	}
	if !isConstantWrtVar(deriv, variable) {
		return false
	}
	// Reject an identically-zero constant derivative (a trig argument free of the variable).
	if r, okR := evalNumericRationalConstant(deriv); okR && r != nil && r.Sign() == 0 {
		return false
	}
	return true
}

func containsDivisionNode(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryDiv {
			return true
		}
		return containsDivisionNode(n.Left) || containsDivisionNode(n.Right)
	case *ast.UnaryExpr:
		return containsDivisionNode(n.Expr)
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if containsDivisionNode(arg) {
				return true
			}
		}
	}
	return false
}

// tryIntegratePureTrigWeierstrassDirect forces same-argument circular-trig
// rational expressions through the exact Weierstrass rational path before the
// heavier full integration pipeline.
func tryIntegratePureTrigWeierstrassDirect(parsed ast.Expr, variable string) (string, bool) {
	if parsed == nil || variable == "" {
		return "", false
	}
	if out, ok := tryIntegrateSinOverAffineSinSquare(parsed, variable); ok {
		return out, true
	}
	if normalized, changed := rewriteExplicitHalfAngleTanCotForWeierstrass(parsed, variable); changed {
		parsed = normalized
	}
	// Preserve established direct polynomial/recurrence owners for expressions
	// such as sec(x)^4. Rewriting sec to 1/cos would otherwise manufacture a
	// division node and make the Weierstrass route steal their canonical output.
	if !containsDivisionNode(parsed) {
		return "", false
	}
	trigArg, ok := pureCircularTrigSameArgumentExpr(parsed, variable)
	if !ok {
		// Keep a direct tan(theta) presentation when it already has one common
		// argument. Only mixed heads or integer harmonics need conversion to the
		// common Q(sin(theta),cos(theta)) field. Unconditional conversion turns a
		// rational tan problem into a half-angle problem and can introduce
		// unnecessary RootSum logarithms.
		normalized := rewriteTrigToSinCos(parsed)
		if harmonic, changed := rewriteIntegerHarmonicTrigCalls(normalized, variable); changed {
			normalized = harmonic
		}
		if normalizedArg, normalizedOK := pureCircularTrigSameArgumentExpr(normalized, variable); normalizedOK {
			parsed = normalized
			trigArg = normalizedArg
			ok = true
		}
		if !ok {
			return "", false
		}
	}
	builder := NewFieldBuilder(variable)
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil || builder.Field == nil {
		return "", false
	}
	rewNum, rewDen, rewField, err := RewriteTrigToRational(fNum, fDen, builder.Field)
	if err != nil || rewField == nil {
		return "", false
	}

	topVar := rewField.GetTopVariable()
	if topVar == "" || topVar == variable {
		return "", false
	}
	backSub, ok := tangentExtensionBackSubstitution(rewField, topVar, trigArg, variable)
	if !ok {
		return "", false
	}

	// Once a same-argument circular-trig expression has been rewritten, it is a
	// rational function of the tangent generator with constant coefficients.
	// Integrate that rational function directly after dividing by D(t). This is
	// exactly the change-of-variable theorem and, unlike the general nonlinear-
	// monomial route, cannot lose the polynomial/constant part of the primitive.
	// The builder registers a source constant such as the parameter e (Euler's symbol to the
	// builder) or pi as the constant-field variable c1, and the rational integrator prints c1:
	// (A+B*cos(d+e*x)+C*sin(d+e*x))/(a+b*cos(d+e*x))^2 shipped an answer in c1, a symbol the
	// integrand never had (Ferratica-mdz9k). Map the constants back to their source
	// spellings on every answer this route returns.
	constantSubs := builderConstantDisplaySubs(builder)
	if out, ok := integrateWeierstrassAsBaseRational(rewNum, rewDen, rewField, rewField.FreeParameters.declaring(parsed, variable), topVar, variable, trigArg); ok {
		return applyConstantDisplaySubs(out, constantSubs), true
	}

	res, err := Integrate(rewNum, rewDen, rewField)
	if err != nil || res == nil || !res.IsElementary {
		return "", false
	}

	raw := FormatIntegrationResult(res, variable)
	if strings.TrimSpace(raw) == "" || strings.TrimSpace(raw) == "Non-elementary integral" {
		return "", false
	}
	raw = addWeierstrassArctanBranchCorrectionForTargets(raw, weierstrassSymbolTargetKeys(topVar), variable, trigArg,
		backSub == "tan("+trigArg+")")

	out := FinalizeOutput(raw, OutputFinalizeOptions{
		Variable:                      variable,
		VarSubstitutions:              map[string]string{topVar: backSub},
		ApplyLegacyTrigSimplification: true,
	})
	out = addWeierstrassArctanBranchCorrection(out, variable, trigArg)
	if strings.TrimSpace(out) == "" || out == "Non-elementary integral" || containsExposedInternalVar(out, variable) {
		return "", false
	}
	// This candidate is already backed by an exact chain:
	//   same-argument circular trig expression
	//   -> exact Weierstrass substitution t = tan(theta/2)
	//   -> exact rational integration in t
	//   -> exact back-substitution
	//
	// Re-running string-level verification here is redundant and can be much
	// more expensive than the certified rational integration we already
	// performed, especially for higher-degree rationalized denominators such as
	// 1/(1+sin(x)^3). The service layer records the substitution theorem as the
	// verification certificate for this family.
	return applyConstantDisplaySubs(out, constantSubs), true
}

// rewriteIntegerHarmonicTrigCalls applies the exact multiple-angle identities
// sin(n*x), cos(n*x) ∈ Q[sin(x),cos(x)] before the Weierstrass rational path.
// This keeps commensurate trigonometric rational functions in a single
// tangent-half-angle variable instead of constructing separate tan(n*x/2)
// extensions that cause large dependent towers.
func rewriteIntegerHarmonicTrigCalls(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil || variable == "" {
		return expr, false
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr, false
	case *ast.UnaryExpr:
		inner, changed := rewriteIntegerHarmonicTrigCalls(n.Expr, variable)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, leftChanged := rewriteIntegerHarmonicTrigCalls(n.Left, variable)
		right, rightChanged := rewriteIntegerHarmonicTrigCalls(n.Right, variable)
		if !leftChanged && !rightChanged {
			return expr, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
	case *ast.CallExpr:
		if n.Callee == nil {
			return expr, false
		}
		args := make([]ast.Expr, len(n.Args))
		changed := false
		for i, arg := range n.Args {
			next, argChanged := rewriteIntegerHarmonicTrigCalls(arg, variable)
			args[i] = next
			changed = changed || argChanged
		}
		fn := strings.ToLower(n.Callee.Name)
		if len(args) == 1 && (fn == "sin" || fn == "cos") {
			if multiple, ok := integerMultipleOfVariable(args[0], variable); ok && multiple != 0 && multiple != 1 {
				return trigIntegerMultipleAngleExpr(fn, multiple, ast.NewVariable(variable)), true
			}
		}
		if !changed {
			return expr, false
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	default:
		return expr, false
	}
}

func integerMultipleOfVariable(expr ast.Expr, variable string) (int, bool) {
	switch n := expr.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return 1, true
		}
		return 0, false
	case *ast.UnaryExpr:
		m, ok := integerMultipleOfVariable(n.Expr, variable)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -m, true
		}
		return m, true
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			if c, ok := trigIntegerLiteralValue(n.Left); ok {
				if m, ok := integerMultipleOfVariable(n.Right, variable); ok {
					return c * m, true
				}
			}
			if c, ok := trigIntegerLiteralValue(n.Right); ok {
				if m, ok := integerMultipleOfVariable(n.Left, variable); ok {
					return c * m, true
				}
			}
		case ast.BinaryDiv:
			if d, ok := trigIntegerLiteralValue(n.Right); ok && d != 0 {
				if m, ok := integerMultipleOfVariable(n.Left, variable); ok && m%d == 0 {
					return m / d, true
				}
			}
		}
	}
	return 0, false
}

func trigIntegerLiteralValue(expr ast.Expr) (int, bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil || !n.Value.IsInt() || !n.Value.Num().IsInt64() {
			return 0, false
		}
		v := n.Value.Num().Int64()
		if int64(int(v)) != v {
			return 0, false
		}
		return int(v), true
	case *ast.UnaryExpr:
		v, ok := trigIntegerLiteralValue(n.Expr)
		if !ok {
			return 0, false
		}
		if n.Op == ast.UnaryMinus {
			return -v, true
		}
		return v, true
	default:
		return 0, false
	}
}

func trigIntegerMultipleAngleExpr(fn string, multiple int, base ast.Expr) ast.Expr {
	if multiple == 0 {
		if fn == "cos" {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	if multiple < 0 {
		out := trigIntegerMultipleAngleExpr(fn, -multiple, base)
		if fn == "sin" {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
		}
		return out
	}
	sinBase := ast.NewCall("sin", base)
	cosBase := ast.NewCall("cos", base)
	sinN := ast.Expr(sinBase)
	cosN := ast.Expr(cosBase)
	for k := 1; k < multiple; k++ {
		nextSin := ast.NewAdd(ast.NewMul(sinN, cosBase), ast.NewMul(cosN, sinBase))
		nextCos := ast.NewSub(ast.NewMul(cosN, cosBase), ast.NewMul(sinN, sinBase))
		sinN = nextSin
		cosN = nextCos
	}
	if fn == "sin" {
		return sinN
	}
	return cosN
}

func integrateWeierstrassAsBaseRational(rewNum, rewDen *PolyOverField, rewField *DifferentialField, params *ParameterRegistry, topVar, variable, trigArg string) (string, bool) {
	if rewNum == nil || rewDen == nil || rewField == nil || rewField.DerivOp == nil || topVar == "" {
		return "", false
	}
	dt := rewField.DerivOp.VarDeriv[topVar]
	if dt == nil || dt.IsZero() {
		return "", false
	}
	rf, err := polyOverFieldFracToRationalFuncMultivariate(rewNum, rewDen)
	if err != nil || rf == nil {
		return "", false
	}
	integrand, err := rf.DivSafe(dt)
	if err != nil || integrand == nil || integrand.Den == nil || integrand.Den.IsZero() {
		return "", false
	}
	integrand = cancelCommonWeierstrassQuadraticPowers(integrand, topVar, 8)
	integrand = integrand.Simplify()
	if !weierstrassRationalHasConstantCoefficients(integrand, rewField, topVar, variable) {
		return "", false
	}
	backSub, ok := tangentExtensionBackSubstitution(rewField, topVar, trigArg, variable)
	if !ok {
		return "", false
	}

	num, err := polyMVToPolyOverFieldInVar(integrand.Num, topVar)
	if err != nil || num == nil {
		return "", false
	}
	den, err := polyMVToPolyOverFieldInVar(integrand.Den, topVar)
	if err != nil || den == nil || den.IsZero() {
		return "", false
	}
	baseField := NewDifferentialField(topVar)
	baseField.FreeParameters = params
	res, err := Integrate(num, den, baseField)
	if err != nil || res == nil || !res.IsElementary {
		return "", false
	}
	raw := FormatIntegrationResult(res, topVar)
	if strings.TrimSpace(raw) == "" || strings.TrimSpace(raw) == "Non-elementary integral" {
		return "", false
	}
	raw = addWeierstrassArctanBranchCorrectionForTargets(raw, weierstrassSymbolTargetKeys(topVar), variable, trigArg,
		backSub == "tan("+trigArg+")")
	out := FinalizeOutput(raw, OutputFinalizeOptions{
		Variable:                      variable,
		VarSubstitutions:              map[string]string{topVar: backSub},
		ApplyLegacyTrigSimplification: true,
	})
	out = addWeierstrassArctanBranchCorrection(out, variable, trigArg)
	if strings.TrimSpace(out) == "" || out == "Non-elementary integral" || strings.Contains(out, topVar) || containsExposedInternalVar(out, variable) {
		return "", false
	}
	return out, true
}

// tangentExtensionBackSubstitution identifies whether the field generator is
// tan(theta) or tan(theta/2) by an exact derivative comparison, then renders it
// from the original source argument. Rendering ext.Operand directly is unsafe:
// symbolic constants such as pi are represented internally by c1 and must not
// leak into public output.
func tangentExtensionBackSubstitution(field *DifferentialField, tanVar, trigArg, variable string) (string, bool) {
	if field == nil || field.DerivOp == nil || tanVar == "" || trigArg == "" || variable == "" {
		return "", false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var != tanVar || ext.Type != ExtensionTan || ext.Operand == nil {
			continue
		}

		dOperand := field.DerivOp.DerivRationalFunc(ext.Operand)
		if dOperand == nil {
			return "", false
		}
		dArgText, err := DifferentiateString(trigArg, variable)
		if err != nil || strings.TrimSpace(dArgText) == "" {
			return "", false
		}
		dArgAST, errs := parser.Parse(dArgText)
		if len(errs) > 0 || dArgAST == nil {
			return "", false
		}
		params := extractSymbolicParams(dArgAST, variable)
		derivBuilder := NewFieldBuilderWithParams(variable, params)
		dArg, err := derivBuilder.BuildNormalized(dArgAST)
		if err != nil || dArg == nil {
			return "", false
		}

		dOperand = dOperand.Simplify()
		dArg = dArg.Simplify()
		if dOperand.Sub(dArg).Simplify().IsZero() {
			return "tan(" + trigArg + ")", true
		}
		twiceOperand := NewRationalConst(big.NewRat(2, 1)).Mul(dOperand).Simplify()
		if twiceOperand.Sub(dArg).Simplify().IsZero() {
			return "tan((1/2)*(" + trigArg + "))", true
		}
		return "", false
	}
	return "", false
}

// weierstrassRationalHasConstantCoefficients proves that changing the base
// variable to the tangent generator is valid: every remaining symbol other
// than t must have zero derivation. In particular, the original integration
// variable and any other nonconstant tower generator are rejected.
func weierstrassRationalHasConstantCoefficients(r *RationalFunc, field *DifferentialField, tanVar, variable string) bool {
	if r == nil || field == nil || field.DerivOp == nil {
		return false
	}
	vars := append(collectPolyVariables(r.Num), collectPolyVariables(r.Den)...)
	for _, name := range vars {
		if name == "" || name == tanVar {
			continue
		}
		if name == variable {
			return false
		}
		if deriv := field.DerivOp.VarDeriv[name]; deriv != nil && !deriv.IsZero() {
			return false
		}
	}
	return true
}

func cancelCommonWeierstrassQuadraticPowers(r *RationalFunc, topVar string, maxPow int) *RationalFunc {
	if r == nil || r.IsZero() || topVar == "" || maxPow <= 0 {
		return r
	}
	s := NewPolyVar(topVar).Mul(NewPolyVar(topVar)).Add(polyOne)
	num := r.Num
	den := r.Den
	for i := 0; i < maxPow; i++ {
		nextNum, errNum := PolyMVExactDiv(num, s)
		nextDen, errDen := PolyMVExactDiv(den, s)
		if errNum != nil || errDen != nil || nextNum == nil || nextDen == nil || nextDen.IsZero() {
			break
		}
		num = nextNum
		den = nextDen
	}
	return NewRationalFunc(num, den)
}

// addWeierstrassArctanBranchCorrection globalizes local primitives returned by
// the tangent-half-angle substitution. If t = tan(theta/2), then t jumps from
// +infinity to -infinity when theta crosses (2k+1)pi. Each term
//
//	c*arctan(a*t + b)
//
// therefore jumps by c*pi*sign(a). The floor term below adds exactly that
// missing jump on each subsequent branch interval while staying locally
// constant away from the tangent-half-angle cut.
func addWeierstrassArctanBranchCorrection(out, variable, trigArg string) string {
	return addWeierstrassArctanBranchCorrectionForTargets(out, weierstrassTanTargetKeys(trigArg), variable, trigArg, false)
}

// addWeierstrassArctanBranchCorrectionForTargets adds the branch correction for the arctan terms
// whose argument contains one of the targets. fullAngle says that the targeted tangent generator is
// tan(theta) itself (theta = trigArg) rather than the half-angle tan(theta/2): a generator tan(phi)
// jumps from +infinity to -infinity where phi crosses pi/2 + k*pi, so the correction counts those
// crossings, floor((phi + pi/2)/pi). For phi = theta/2 that is floor((theta + pi)/(2*pi)); for
// phi = theta it is floor((theta + pi/2)/pi). Using the half-angle count for a full-angle generator
// left a jump of pi at theta = pi/2 in the answer of 1/(b*tan(c+d*x)^4)^(3/2)
// (Ferratica-klwpd).
func addWeierstrassArctanBranchCorrectionForTargets(out string, targets map[string]bool, variable, trigArg string, fullAngle bool) string {
	out = strings.TrimSpace(out)
	if out == "" || strings.Contains(out, "floor(") {
		return out
	}
	parsed, err := parseStandaloneExpr(out)
	if err != nil || parsed == nil {
		return out
	}
	if len(targets) == 0 {
		return out
	}
	// arctan of the bare generator tan(phi) is phi itself up to a locally constant function:
	// D(arctan(tan(phi))) = (1+tan^2 phi)*D(phi)/(1+tan^2 phi) = D(phi), and on the reals
	// arctan(tan(phi)) + pi*floor((phi + pi/2)/pi) = phi. Writing phi removes that term's jump
	// exactly, so it needs no floor correction (Ferratica-klwpd).
	if rewritten, changed := replaceArctanOfTangentGenerator(parsed, targets, trigArg, fullAngle); changed {
		parsed = rewritten
		out = normalizeKeptPatternResult(formatExpr(parsed))
	}
	terms := collectWeierstrassArctanJumpTerms(parsed, targets, "1", 1)
	if len(terms) == 0 {
		return out
	}
	coeff := joinWeierstrassBranchCoeffTerms(terms)
	if coeff == "" || coeff == "0" {
		return out
	}
	branch := weierstrassBranchFloorTerm(variable, trigArg)
	if fullAngle {
		branch = tangentFullAngleBranchFloorTerm(variable, trigArg)
	}
	if branch == "" {
		return out
	}
	correction := "pi*" + branch
	if coeff != "1" {
		correction = "(" + coeff + ")*pi*" + branch
	}
	return normalizeKeptPatternResult(out + " + " + correction)
}

func weierstrassSymbolTargetKeys(symbol string) map[string]bool {
	symbol = strings.TrimSpace(symbol)
	if symbol == "" {
		return nil
	}
	parsed, err := parseStandaloneExpr(symbol)
	if err != nil || parsed == nil {
		return nil
	}
	return map[string]bool{weierstrassExprKey(parsed): true}
}

func weierstrassTanTargetKeys(trigArg string) map[string]bool {
	trigArg = strings.TrimSpace(trigArg)
	if trigArg == "" {
		return nil
	}
	keys := make(map[string]bool)
	for _, candidate := range []string{
		"tan((1/2)*(" + trigArg + "))",
		"tan((" + trigArg + ")/2)",
		"tan((1/2)*" + stripOuterParens(trigArg) + ")",
		"tan(" + stripOuterParens(trigArg) + "/2)",
	} {
		if parsed, err := parseStandaloneExpr(candidate); err == nil && parsed != nil {
			keys[weierstrassExprKey(parsed)] = true
		}
	}
	return keys
}

func weierstrassExprKey(expr ast.Expr) string {
	return strings.ReplaceAll(formatExpr(expr), " ", "")
}

func collectWeierstrassArctanJumpTerms(expr ast.Expr, targets map[string]bool, coeff string, sign int) []string {
	if expr == nil || sign == 0 {
		return nil
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return nil
		}
		switch e.Op {
		case ast.UnaryMinus:
			return collectWeierstrassArctanJumpTerms(e.Expr, targets, coeff, -sign)
		case ast.UnaryPlus:
			return collectWeierstrassArctanJumpTerms(e.Expr, targets, coeff, sign)
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		switch e.Op {
		case ast.BinaryAdd:
			left := collectWeierstrassArctanJumpTerms(e.Left, targets, coeff, sign)
			right := collectWeierstrassArctanJumpTerms(e.Right, targets, coeff, sign)
			return append(left, right...)
		case ast.BinarySub:
			left := collectWeierstrassArctanJumpTerms(e.Left, targets, coeff, sign)
			right := collectWeierstrassArctanJumpTerms(e.Right, targets, coeff, -sign)
			return append(left, right...)
		case ast.BinaryMul:
			leftHas := containsArctanCall(e.Left)
			rightHas := containsArctanCall(e.Right)
			switch {
			case leftHas && !rightHas:
				return collectWeierstrassArctanJumpTerms(e.Left, targets, multiplyWeierstrassCoeff(coeff, formatExpr(e.Right)), sign)
			case rightHas && !leftHas:
				return collectWeierstrassArctanJumpTerms(e.Right, targets, multiplyWeierstrassCoeff(coeff, formatExpr(e.Left)), sign)
			}
		case ast.BinaryDiv:
			leftHas := containsArctanCall(e.Left)
			rightHas := containsArctanCall(e.Right)
			if leftHas && !rightHas {
				return collectWeierstrassArctanJumpTerms(e.Left, targets, divideWeierstrassCoeff(coeff, formatExpr(e.Right)), sign)
			}
		}
	case *ast.CallExpr:
		if !isCallNamed(e, "arctan", "atan") || len(e.Args) != 1 {
			return nil
		}
		slopeSign, ok := weierstrassAffineTargetCoeffSign(e.Args[0], targets)
		if !ok || slopeSign == 0 {
			return nil
		}
		return []string{signedWeierstrassCoeff(coeff, sign*slopeSign)}
	}
	return nil
}

func containsArctanCall(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		if isCallNamed(e, "arctan", "atan") {
			return true
		}
		for _, arg := range e.Args {
			if containsArctanCall(arg) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return containsArctanCall(e.Expr)
	case *ast.BinaryExpr:
		return containsArctanCall(e.Left) || containsArctanCall(e.Right)
	}
	return false
}

func isCallNamed(call *ast.CallExpr, names ...string) bool {
	if call == nil || call.Callee == nil {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	for _, want := range names {
		if name == want {
			return true
		}
	}
	return false
}

func weierstrassAffineTargetCoeffSign(expr ast.Expr, targets map[string]bool) (int, bool) {
	sign, hasTarget, ok := weierstrassAffineTargetCoeffSignRec(expr, targets)
	if !ok || !hasTarget {
		return 0, false
	}
	return sign, true
}

func weierstrassAffineTargetCoeffSignRec(expr ast.Expr, targets map[string]bool) (sign int, hasTarget bool, ok bool) {
	if expr == nil {
		return 0, false, false
	}
	if targets[weierstrassExprKey(expr)] {
		return 1, true, true
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return 0, false, true
	case *ast.UnaryExpr:
		s, h, ok := weierstrassAffineTargetCoeffSignRec(e.Expr, targets)
		if !ok {
			return 0, false, false
		}
		if h && e.Op == ast.UnaryMinus {
			s = -s
		}
		return s, h, true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			ls, lh, lok := weierstrassAffineTargetCoeffSignRec(e.Left, targets)
			rs, rh, rok := weierstrassAffineTargetCoeffSignRec(e.Right, targets)
			if !lok || !rok {
				return 0, false, false
			}
			if e.Op == ast.BinarySub {
				rs = -rs
			}
			switch {
			case lh && !rh:
				return ls, true, true
			case rh && !lh:
				return rs, true, true
			case !lh && !rh:
				return 0, false, true
			case ls == rs:
				return ls, true, true
			default:
				return 0, true, false
			}
		case ast.BinaryMul:
			ls, lh, lok := weierstrassAffineTargetCoeffSignRec(e.Left, targets)
			rs, rh, rok := weierstrassAffineTargetCoeffSignRec(e.Right, targets)
			if !lok || !rok || (lh && rh) {
				return 0, false, false
			}
			if lh {
				factorSign, ok := signOfIndependentWeierstrassFactor(e.Right)
				return ls * factorSign, true, ok
			}
			if rh {
				factorSign, ok := signOfIndependentWeierstrassFactor(e.Left)
				return rs * factorSign, true, ok
			}
			return 0, false, true
		case ast.BinaryDiv:
			ls, lh, lok := weierstrassAffineTargetCoeffSignRec(e.Left, targets)
			_, rh, rok := weierstrassAffineTargetCoeffSignRec(e.Right, targets)
			if !lok || !rok || rh {
				return 0, false, false
			}
			if !lh {
				return 0, false, true
			}
			denSign, ok := signOfIndependentWeierstrassFactor(e.Right)
			return ls * denSign, true, ok
		case ast.BinaryPow:
			if expressionContainsWeierstrassTarget(e.Left, targets) || expressionContainsWeierstrassTarget(e.Right, targets) {
				return 0, false, false
			}
			return 0, false, true
		}
	case *ast.CallExpr:
		for _, arg := range e.Args {
			if expressionContainsWeierstrassTarget(arg, targets) {
				return 0, false, false
			}
		}
		return 0, false, true
	}
	return 0, false, true
}

func expressionContainsWeierstrassTarget(expr ast.Expr, targets map[string]bool) bool {
	if expr == nil {
		return false
	}
	if targets[weierstrassExprKey(expr)] {
		return true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return expressionContainsWeierstrassTarget(e.Expr, targets)
	case *ast.BinaryExpr:
		return expressionContainsWeierstrassTarget(e.Left, targets) || expressionContainsWeierstrassTarget(e.Right, targets)
	case *ast.CallExpr:
		for _, arg := range e.Args {
			if expressionContainsWeierstrassTarget(arg, targets) {
				return true
			}
		}
	}
	return false
}

func signOfIndependentWeierstrassFactor(expr ast.Expr) (int, bool) {
	if expr == nil {
		return 0, false
	}
	if rat, ok := evalNumericRationalConstant(expr); ok && rat != nil {
		if rat.Sign() == 0 {
			return 0, false
		}
		if rat.Sign() < 0 {
			return -1, true
		}
		return 1, true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		s, ok := signOfIndependentWeierstrassFactor(e.Expr)
		if !ok {
			return 0, false
		}
		if e.Op == ast.UnaryMinus {
			return -s, true
		}
		return s, true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			ls, lok := signOfIndependentWeierstrassFactor(e.Left)
			rs, rok := signOfIndependentWeierstrassFactor(e.Right)
			if !lok || !rok {
				return 0, false
			}
			return ls * rs, true
		case ast.BinaryDiv:
			ls, lok := signOfIndependentWeierstrassFactor(e.Left)
			rs, rok := signOfIndependentWeierstrassFactor(e.Right)
			if !lok || !rok {
				return 0, false
			}
			return ls * rs, true
		case ast.BinaryPow:
			baseSign, baseOK := signOfIndependentWeierstrassFactor(e.Left)
			exp, expOK := evalNumericRationalConstant(e.Right)
			if !baseOK || !expOK || exp == nil || !exp.IsInt() {
				return 0, false
			}
			if exp.Num().Bit(0) == 0 {
				return 1, true
			}
			return baseSign, true
		}
	case *ast.CallExpr:
		if isCallNamed(e, "sqrt") && len(e.Args) == 1 {
			argSign, ok := signOfIndependentWeierstrassFactor(e.Args[0])
			if ok && argSign > 0 {
				return 1, true
			}
		}
		if isCallNamed(e, "exp", "abs") {
			return 1, true
		}
	}
	return 0, false
}

func multiplyWeierstrassCoeff(coeff, factor string) string {
	coeff = strings.TrimSpace(coeff)
	factor = strings.TrimSpace(factor)
	if coeff == "" || coeff == "1" {
		return factor
	}
	if factor == "" || factor == "1" {
		return coeff
	}
	return "(" + coeff + ")*(" + factor + ")"
}

func divideWeierstrassCoeff(coeff, factor string) string {
	coeff = strings.TrimSpace(coeff)
	factor = strings.TrimSpace(factor)
	if factor == "" || factor == "1" {
		return coeff
	}
	if coeff == "" || coeff == "1" {
		return "1/(" + factor + ")"
	}
	return "(" + coeff + ")/(" + factor + ")"
}

func signedWeierstrassCoeff(coeff string, sign int) string {
	coeff = strings.TrimSpace(coeff)
	if coeff == "" {
		coeff = "1"
	}
	if sign >= 0 {
		return coeff
	}
	if coeff == "1" {
		return "-1"
	}
	return "-(" + coeff + ")"
}

func joinWeierstrassBranchCoeffTerms(terms []string) string {
	out := make([]string, 0, len(terms))
	for _, term := range terms {
		term = strings.TrimSpace(term)
		if term == "" {
			continue
		}
		out = append(out, term)
	}
	if len(out) == 0 {
		return ""
	}
	return strings.Join(out, " + ")
}

func weierstrassBranchFloorTerm(variable, trigArg string) string {
	arg := strings.TrimSpace(stripOuterParens(trigArg))
	if arg == "" {
		arg = strings.TrimSpace(variable)
	}
	if arg == "" {
		return ""
	}
	if isWeierstrassSimpleIdentifier(arg) {
		return "floor((" + arg + "+pi)/(2*pi))"
	}
	return "floor(((" + arg + ")+pi)/(2*pi))"
}

// replaceArctanOfTangentGenerator replaces every arctan(T), T exactly one of the targets (the
// tangent generator tan(phi), as a tower symbol or as its back-substituted call), by the angle phi:
// trigArg for a full-angle generator, (1/2)*(trigArg) for the half-angle one. See
// addWeierstrassArctanBranchCorrectionForTargets for why this is exact.
func replaceArctanOfTangentGenerator(expr ast.Expr, targets map[string]bool, trigArg string, fullAngle bool) (ast.Expr, bool) {
	angleText := strings.TrimSpace(trigArg)
	if angleText == "" {
		return expr, false
	}
	if !fullAngle {
		angleText = "(1/2)*(" + angleText + ")"
	}
	angle, err := parseStandaloneExpr(angleText)
	if err != nil || angle == nil {
		return expr, false
	}
	changed := false
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			if isCallNamed(n, "arctan", "atan") && len(n.Args) == 1 && targets[weierstrassExprKey(n.Args[0])] {
				changed = true
				return cloneExprAST(angle)
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		}
		return e
	}
	out := walk(expr)
	return out, changed
}

// tangentFullAngleBranchFloorTerm is floor((theta + pi/2)/pi), the number of poles of tan(theta)
// crossed between 0 and theta (see addWeierstrassArctanBranchCorrectionForTargets).
func tangentFullAngleBranchFloorTerm(variable, trigArg string) string {
	arg := strings.TrimSpace(stripOuterParens(trigArg))
	if arg == "" {
		arg = strings.TrimSpace(variable)
	}
	if arg == "" {
		return ""
	}
	if isWeierstrassSimpleIdentifier(arg) {
		return "floor((" + arg + "+pi/2)/pi)"
	}
	return "floor(((" + arg + ")+pi/2)/pi)"
}

func isWeierstrassSimpleIdentifier(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		if i == 0 {
			if !(r == '_' || r >= 'A' && r <= 'Z' || r >= 'a' && r <= 'z') {
				return false
			}
			continue
		}
		if !(r == '_' || r >= 'A' && r <= 'Z' || r >= 'a' && r <= 'z' || r >= '0' && r <= '9') {
			return false
		}
	}
	return true
}

// tryIntegrateGlobalReciprocalCosAffine handles the nonsingular real family
//
//	∫ dx/(a+b*cos(x)),  a>|b|>0,
//
// using the tangent-half-angle primitive plus the missing branch correction:
//
//	2/sqrt(a^2-b^2) * (atan(sqrt((a-b)/(a+b))*tan(x/2))
//	  + pi*floor((x+pi)/(2*pi))).
//
// The floor term cancels the jump of atan(tan(x/2)*...) at x=(2k+1)pi,
// producing a globally continuous antiderivative for downstream endpoint use.
func tryIntegrateGlobalReciprocalCosAffine(parsed ast.Expr, variable string) (string, bool) {
	if parsed == nil || variable == "" {
		return "", false
	}
	bin, ok := parsed.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv || !isOneLiteral(bin.Left) {
		return "", false
	}
	a, b, ok := matchConstantPlusCosDenominator(bin.Right, variable)
	if !ok || a == nil || b == nil || b.Sign() == 0 {
		return "", false
	}
	if a.Sign() <= 0 {
		return "", false
	}
	absB := new(big.Rat).Set(b)
	if absB.Sign() < 0 {
		absB.Neg(absB)
	}
	if a.Cmp(absB) <= 0 {
		return "", false
	}

	delta := new(big.Rat).Sub(new(big.Rat).Mul(a, a), new(big.Rat).Mul(b, b))
	ratio := new(big.Rat).Quo(new(big.Rat).Sub(a, b), new(big.Rat).Add(a, b))
	if delta.Sign() <= 0 || ratio.Sign() <= 0 {
		return "", false
	}
	deltaSqrt := formatPositiveRatSqrt(delta)
	ratioSqrt := formatPositiveRatSqrt(ratio)
	if deltaSqrt == "" || ratioSqrt == "" {
		return "", false
	}

	tanHalf := "tan((1/2)*" + variable + ")"
	atanArg := tanHalf
	if ratioSqrt != "1" {
		atanArg = "(" + ratioSqrt + ")*" + tanHalf
	}
	branch := "pi*floor((" + variable + "+pi)/(2*pi))"
	inner := "arctan(" + atanArg + ") + " + branch
	return normalizeKeptPatternResult("(2/" + deltaSqrt + ")*(" + inner + ")"), true
}

// tryIntegrateReciprocalAffineSinCos handles
//
//	∫ dx/(a + b*sin(theta) + c*cos(theta)), theta = q*x + r,
//
// by the exact tangent-half-angle substitution t=tan(theta/2). The
// denominator becomes (a-c)t^2 + 2bt + (a+c), so this avoids routing simple
// parametric reciprocal trig families through the much heavier generic
// Weierstrass rational integrator.
func tryIntegrateReciprocalAffineSinCos(parsed ast.Expr, variable string) (string, bool) {
	bin, ok := parsed.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv || !isOneLiteral(bin.Left) {
		return "", false
	}

	a, b, c, trigArg, scale, ok := matchAffineSinCosDenominator(bin.Right, variable)
	if !ok || scale == nil || scale.Sign() == 0 {
		return "", false
	}

	t := "tan((1/2)*(" + trigArg + "))"
	scaleDen := reciprocalTrigScaleDenominator(scale)
	// The closed forms below divide by the square root of the discriminant of the tangent-half-
	// angle quadratic (a-c)t^2 + 2bt + (a+c), i.e. b^2 + c^2 - a^2 (or a^2 - b^2, a^2 - c^2 when c or
	// b vanishes). When it is IDENTICALLY zero the quadratic has a double root and the primitive is
	// rational in t, not an arctan/atanh: 1/(a+a*cos(x)) shipped 2/sqrt(a^2 - a^2)*arctan(...), a
	// division by zero (Ferratica-mdz9k). The coefficient strings are textual, so the test is
	// the exact one in Q(symbols) (radicalStringIsZero), not a comparison with "0". Decline: the
	// degenerate quadratic is an ordinary rational integrand for the later routes and the core.
	if radicalStringIsZero("(" + b + ")^2+(" + c + ")^2-(" + a + ")^2") {
		return "", false
	}
	if trigSymbolicIsZero(c) {
		disc := "sqrt((" + a + ")^2-(" + b + ")^2)"
		arg := "((" + a + ")*" + t + "+" + b + ")/(" + disc + ")"
		return normalizeKeptPatternResult("(2)/(" + scaleDen + disc + ")*arctan(" + arg + ")"), true
	}
	if trigSymbolicIsZero(b) {
		disc := "sqrt((" + a + ")^2-(" + c + ")^2)"
		arg := "((" + a + "-" + c + ")*" + t + ")/(" + disc + ")"
		return normalizeKeptPatternResult("(2)/(" + scaleDen + disc + ")*arctan(" + arg + ")"), true
	}

	disc := "sqrt((" + b + ")^2+(" + c + ")^2-(" + a + ")^2)"
	arg := "((" + a + "-" + c + ")*" + t + "+" + b + ")/(" + disc + ")"
	return normalizeKeptPatternResult("(-2)/(" + scaleDen + disc + ")*atanh(" + arg + ")"), true
}

// tryIntegrateSinOverAffineSinSquare handles the generic local family
//
//	∫ N*sin(theta)/(B + C*sin(theta))^2 dx,  theta' independent of x.
//
// Differentiating the standard tangent-half-angle primitive gives
//
//	∫ sin(theta)/(B+C sin(theta))^2 dtheta
//	  = -2C atan((C+B tan(theta/2))/sqrt(B^2-C^2))/(B^2-C^2)^(3/2)
//	    - B cos(theta)/((B^2-C^2)(B+C sin(theta))).
//
// This is the same Weierstrass rational integration theorem as the general
// path, but written in its closed quadratic form to avoid symbolic root-sum
// resultants for the common parametric squared-denominator case.
func tryIntegrateSinOverAffineSinSquare(parsed ast.Expr, variable string) (string, bool) {
	bin, ok := parsed.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	numFn, numArg, numCoeff, ok := matchScaledSinCosTerm(bin.Left, variable)
	if !ok || numFn != "sin" || numArg == nil || trigSymbolicIsZero(numCoeff) {
		return "", false
	}

	denBase, ok := matchExactPowerBase(bin.Right, 2)
	if !ok || denBase == nil {
		return "", false
	}
	denConst, denSinCoeff, denArg, ok := matchAffineSinDenominator(denBase, variable)
	if !ok || denArg == nil || trigSymbolicIsZero(denConst) || trigSymbolicIsZero(denSinCoeff) {
		return "", false
	}
	if !sameExprKey(numArg, denArg) {
		return "", false
	}

	deriv, ok := parseDerivativeExpr(numArg, variable)
	if !ok || deriv == nil || !isConstantWrtVar(deriv, variable) {
		return "", false
	}
	derivStr := cleanSymbolicTerm(formatExpr(deriv))
	if trigSymbolicIsZero(derivStr) {
		return "", false
	}

	theta := stripOuterParens(formatExpr(numArg))
	if theta == "" {
		return "", false
	}

	B := wrapTrigFactor(denConst)
	C := wrapTrigFactor(denSinCoeff)
	// The squares are parenthesised: wrapTrigFactor leaves a negative NUMBER bare, and "B^2-" + "-2^2"
	// read as B^2 - (-(2^2)) = B^2 + 4, so every row with a negative numeric C (or B) got
	// B^2 + C^2 (or -B^2 - C^2) for B^2 - C^2: sin(x)/(3-sin(x))^2 used 10 for 8
	// (Ferratica-mdz9k).
	delta := "((" + B + ")^2-(" + C + ")^2)"
	// B^2 = C^2 makes delta identically zero and the closed form a division by zero; that
	// degenerate quadratic is rational in tan(theta/2) and belongs to the later routes
	// (Ferratica-mdz9k, exact test as in tryIntegrateReciprocalAffineSinCos).
	if radicalStringIsZero(delta) {
		return "", false
	}
	tanHalf := "tan((1/2)*(" + theta + "))"
	atanArg := "(" + C + "+" + B + "*" + tanHalf + ")/sqrt(" + delta + ")"
	denominator := "(" + denConst + "+" + denSinCoeff + "*sin(" + theta + "))"

	coeffPrefix := ""
	if strings.TrimSpace(numCoeff) != "1" {
		coeffPrefix = wrapTrigFactor(numCoeff) + "*"
	}
	derivPrefix := ""
	if strings.TrimSpace(derivStr) != "1" {
		derivPrefix = wrapTrigFactor(derivStr) + "*"
	}
	first := "(-2*" + coeffPrefix + C + "*arctan(" + atanArg + "))/(" + derivPrefix + delta + "^(3/2))"
	second := "(-" + coeffPrefix + B + "*cos(" + theta + "))/(" + derivPrefix + delta + "*" + denominator + ")"
	return normalizeKeptPatternResult(first + " + " + second), true
}

func matchExactPowerBase(expr ast.Expr, power int64) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exp, ok := evalNumericRat(pow.Right)
	if !ok || exp == nil || !exp.IsInt() || exp.Denom().Cmp(big.NewInt(1)) != 0 || exp.Num().Cmp(big.NewInt(power)) != 0 {
		return nil, false
	}
	return pow.Left, true
}

func matchAffineSinDenominator(expr ast.Expr, variable string) (constant, sinCoeff string, arg ast.Expr, ok bool) {
	constant = "0"
	sinCoeff = "0"
	for _, term := range collectAddTerms(expr) {
		fn, termArg, coeff, trigOK := matchScaledSinCosTerm(term, variable)
		if trigOK {
			if fn != "sin" || termArg == nil {
				return "", "", nil, false
			}
			if arg == nil {
				arg = termArg
			} else if !sameExprKey(arg, termArg) {
				return "", "", nil, false
			}
			sinCoeff = trigSymbolicAdd(sinCoeff, coeff)
			continue
		}
		if !isConstantWrtVar(term, variable) {
			return "", "", nil, false
		}
		constant = trigSymbolicAdd(constant, cleanSymbolicTerm(formatExpr(term)))
	}
	if arg == nil || trigSymbolicIsZero(sinCoeff) {
		return "", "", nil, false
	}
	return constant, sinCoeff, arg, true
}

func wrapTrigFactor(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return "0"
	}
	if isWeierstrassSimpleIdentifier(s) {
		return s
	}
	if _, ok := numericConstantFromString(s); ok {
		return s
	}
	if strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") {
		return s
	}
	return "(" + s + ")"
}

func matchAffineSinCosDenominator(expr ast.Expr, variable string) (a, b, c, trigArg string, scale *big.Rat, ok bool) {
	a = "0"
	b = "0"
	c = "0"
	terms := collectAddTerms(expr)
	if len(terms) == 0 {
		return "", "", "", "", nil, false
	}

	for _, term := range terms {
		fn, arg, coeff, trigOK := matchScaledSinCosTerm(term, variable)
		if trigOK {
			argStr := stripOuterParens(formatExpr(arg))
			affine, affineOK := detectAffineTrigArg(argStr, variable)
			if !affineOK || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
				return "", "", "", "", nil, false
			}
			if trigArg == "" {
				trigArg = argStr
				scale = affine.Scale
			} else if trigArg != argStr || scale.Cmp(affine.Scale) != 0 {
				return "", "", "", "", nil, false
			}
			if fn == "sin" {
				b = trigSymbolicAdd(b, coeff)
			} else {
				c = trigSymbolicAdd(c, coeff)
			}
			continue
		}
		if !isConstantWrtVar(term, variable) {
			return "", "", "", "", nil, false
		}
		a = trigSymbolicAdd(a, cleanSymbolicTerm(formatExpr(term)))
	}

	if trigArg == "" || (trigSymbolicIsZero(b) && trigSymbolicIsZero(c)) || trigSymbolicIsZero(a) {
		return "", "", "", "", nil, false
	}
	if !hasSymbolicTrigParameter(a, b, c) {
		// Purely numeric denominators are better handled by the existing
		// Weierstrass path, which adds the real branch-continuity correction.
		return "", "", "", "", nil, false
	}
	return a, b, c, trigArg, scale, true
}

func matchScaledSinCosTerm(expr ast.Expr, variable string) (fn string, arg ast.Expr, coeff string, ok bool) {
	return matchScaledCallTerm(expr, variable, "sin", "cos")
}

// matchScaledCallTerm reads a term coeff*f(arg) with coeff constant and f one of the given names.
func matchScaledCallTerm(expr ast.Expr, variable string, names ...string) (fn string, arg ast.Expr, coeff string, ok bool) {
	sign := 1
	if unary, isUnary := expr.(*ast.UnaryExpr); isUnary && unary.Op == ast.UnaryMinus {
		sign = -1
		expr = unary.Expr
	}

	if call, isCall := expr.(*ast.CallExpr); isCall && len(call.Args) == 1 && isCallNamed(call, names...) {
		return strings.ToLower(strings.TrimSpace(call.Callee.Name)), call.Args[0], trigSymbolicSignedOne(sign), true
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", nil, "", false
	}
	trigIndex := -1
	var trigCall *ast.CallExpr
	for i, factor := range factors {
		call, isCall := factor.(*ast.CallExpr)
		if !isCall || len(call.Args) != 1 || !isCallNamed(call, names...) {
			continue
		}
		if trigIndex >= 0 {
			return "", nil, "", false
		}
		trigIndex = i
		trigCall = call
	}
	if trigIndex < 0 || trigCall == nil {
		return "", nil, "", false
	}

	coeffParts := make([]string, 0, len(factors)-1)
	for i, factor := range factors {
		if i == trigIndex {
			continue
		}
		if !isConstantWrtVar(factor, variable) {
			return "", nil, "", false
		}
		coeffParts = append(coeffParts, cleanSymbolicTerm(formatExpr(factor)))
	}
	coeff = trigSymbolicProduct(coeffParts)
	if sign < 0 {
		coeff = trigSymbolicNeg(coeff)
	}
	return strings.ToLower(strings.TrimSpace(trigCall.Callee.Name)), trigCall.Args[0], coeff, true
}

func reciprocalTrigScaleDenominator(scale *big.Rat) string {
	if scale == nil || scale.Cmp(big.NewRat(1, 1)) == 0 {
		return ""
	}
	return "(" + formatRational(scale) + ")*"
}

func trigSymbolicSignedOne(sign int) string {
	if sign < 0 {
		return "-1"
	}
	return "1"
}

func cleanSymbolicTerm(s string) string {
	s = strings.TrimSpace(s)
	if strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") {
		return stripOuterParens(s)
	}
	return s
}

func trigSymbolicIsZero(s string) bool {
	return strings.TrimSpace(s) == "" || strings.TrimSpace(s) == "0"
}

func trigSymbolicAdd(a, b string) string {
	a = strings.TrimSpace(a)
	b = strings.TrimSpace(b)
	if trigSymbolicIsZero(a) {
		return b
	}
	if trigSymbolicIsZero(b) {
		return a
	}
	if strings.HasPrefix(b, "-") {
		return a + b
	}
	return a + "+" + b
}

func trigSymbolicNeg(s string) string {
	s = strings.TrimSpace(s)
	if trigSymbolicIsZero(s) {
		return "0"
	}
	if strings.HasPrefix(s, "-") {
		return strings.TrimPrefix(s, "-")
	}
	return "-" + s
}

func trigSymbolicProduct(parts []string) string {
	if len(parts) == 0 {
		return "1"
	}
	out := ""
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if trigSymbolicIsZero(p) {
			return "0"
		}
		if p == "1" {
			continue
		}
		if out == "" {
			out = p
		} else {
			out += "*" + p
		}
	}
	if out == "" {
		return "1"
	}
	return out
}

func hasSymbolicTrigParameter(parts ...string) bool {
	for _, part := range parts {
		for _, r := range part {
			if (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' {
				return true
			}
		}
	}
	return false
}

// tryIntegrateTrigSquareOverAffineSquare handles the local elementary family
//
//	∫ c*T(u)^2 / (a + b*T(u)^2) dx,  T ∈ {sin, cos}, u = k*x+m,
//
// for rational constants c,a,b with a>0 and a+b>0.  The reduction
// T^2/(a+b*T^2)=1/b-a/(b*(a+b*T^2)) leaves the standard tangent substitution
// reciprocal integral, avoiding the much heavier hypertangent/Risch path.
func tryIntegrateTrigSquareOverAffineSquare(parsed ast.Expr, variable string) (string, bool) {
	if parsed == nil || variable == "" {
		return "", false
	}
	bin, ok := parsed.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	numCoeff, trigName, arg, ok := matchScaledTrigSquare(bin.Left)
	if !ok || numCoeff == nil || numCoeff.Sign() == 0 || arg == nil {
		return "", false
	}
	a, b, denTrigName, denArg, ok := matchConstantPlusTrigSquare(bin.Right)
	if !ok || a == nil || b == nil || b.Sign() == 0 || denArg == nil {
		return "", false
	}
	if trigName != denTrigName || !sameExprKey(arg, denArg) {
		return "", false
	}
	aPlusB := new(big.Rat).Add(a, b)
	if a.Sign() <= 0 || aPlusB.Sign() <= 0 {
		return "", false
	}
	argStr := stripOuterParens(formatExpr(arg))
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}

	firstScale := new(big.Rat).Quo(numCoeff, b)
	first := applyOuterScale(firstScale, variable)

	sqrtDen := formatPositiveRatSqrt(new(big.Rat).Mul(a, aPlusB))
	if sqrtDen == "" {
		return "", false
	}
	ratio := new(big.Rat)
	switch trigName {
	case "sin":
		ratio.Quo(aPlusB, a)
	case "cos":
		ratio.Quo(a, aPlusB)
	default:
		return "", false
	}
	if ratio.Sign() <= 0 {
		return "", false
	}
	ratioSqrt := formatPositiveRatSqrt(ratio)
	if ratioSqrt == "" {
		return "", false
	}

	tanArg := "tan(" + argStr + ")"
	atanArg := tanArg
	if ratioSqrt != "1" {
		atanArg = "(" + ratioSqrt + ")*" + tanArg
	}
	atanTerm := "arctan(" + atanArg + ")"

	secondScale := new(big.Rat).Mul(numCoeff, a)
	secondScale.Quo(secondScale, b)
	secondScale.Quo(secondScale, affine.Scale)
	secondScale.Neg(secondScale)
	second := formatScaleOverSqrt(secondScale, sqrtDen, atanTerm)
	if second == "" {
		return "", false
	}

	out := joinSignedTerms([]string{first, second})
	if out == "" {
		return "", false
	}
	out = normalizeKeptPatternResult(out)
	return out, true
}

func matchScaledTrigSquare(expr ast.Expr) (*big.Rat, string, ast.Expr, bool) {
	coeff, factors := splitNumericCoeffFactors(expr)
	if len(factors) != 1 {
		return nil, "", nil, false
	}
	name, arg, ok := matchTrigSquareFactor(factors[0])
	if !ok {
		return nil, "", nil, false
	}
	return coeff, name, arg, true
}

func matchConstantPlusTrigSquare(expr ast.Expr) (*big.Rat, *big.Rat, string, ast.Expr, bool) {
	terms := additiveTermsWithSigns(expr)
	if len(terms) != 2 {
		return nil, nil, "", nil, false
	}
	var constant *big.Rat
	var coeff *big.Rat
	var trigName string
	var trigArg ast.Expr
	for _, term := range terms {
		if c, ok := evalNumericRationalConstant(term); ok && c != nil {
			if constant != nil {
				return nil, nil, "", nil, false
			}
			constant = c
			continue
		}
		tc, name, arg, ok := matchScaledTrigSquare(term)
		if !ok || tc == nil || arg == nil {
			return nil, nil, "", nil, false
		}
		if coeff != nil {
			return nil, nil, "", nil, false
		}
		coeff = tc
		trigName = name
		trigArg = arg
	}
	if constant == nil || coeff == nil || trigArg == nil {
		return nil, nil, "", nil, false
	}
	return constant, coeff, trigName, trigArg, true
}

func formatScaleOverSqrt(scale *big.Rat, sqrtDen string, inner string) string {
	if scale == nil || scale.Sign() == 0 || sqrtDen == "" || inner == "" {
		return ""
	}
	if sqrtDen == "1" {
		return applyOuterScale(scale, inner)
	}
	absScale := new(big.Rat).Abs(scale)
	numer := inner
	if absScale.Cmp(big.NewRat(1, 1)) != 0 {
		numer = "(" + formatRational(absScale) + ")*(" + inner + ")"
	}
	out := "(" + numer + ")/(" + sqrtDen + ")"
	if scale.Sign() < 0 {
		return "-(" + out + ")"
	}
	return out
}

func matchConstantPlusCosDenominator(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		if e == nil {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			if c, ok := evalNumericRationalConstant(e.Left); ok && c != nil {
				if scale, ok := matchScaledCosVar(e.Right, variable); ok {
					return c, scale, true
				}
			}
			if c, ok := evalNumericRationalConstant(e.Right); ok && c != nil {
				if scale, ok := matchScaledCosVar(e.Left, variable); ok {
					return c, scale, true
				}
			}
		case ast.BinarySub:
			if c, ok := evalNumericRationalConstant(e.Left); ok && c != nil {
				if scale, ok := matchScaledCosVar(e.Right, variable); ok {
					return c, new(big.Rat).Neg(scale), true
				}
			}
			if c, ok := evalNumericRationalConstant(e.Right); ok && c != nil {
				if scale, ok := matchScaledCosVar(e.Left, variable); ok {
					return new(big.Rat).Neg(c), scale, true
				}
			}
		}
	default:
		if scale, ok := matchScaledCosVar(expr, variable); ok {
			return big.NewRat(0, 1), scale, true
		}
	}
	return nil, nil, false
}

func matchScaledCosVar(expr ast.Expr, variable string) (*big.Rat, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil &&
		strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "cos" &&
		len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
		return big.NewRat(1, 1), true
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		if c, ok := evalNumericRationalConstant(bin.Left); ok && c != nil {
			if scale, ok := matchScaledCosVar(bin.Right, variable); ok {
				return new(big.Rat).Mul(c, scale), true
			}
		}
		if c, ok := evalNumericRationalConstant(bin.Right); ok && c != nil {
			if scale, ok := matchScaledCosVar(bin.Left, variable); ok {
				return new(big.Rat).Mul(c, scale), true
			}
		}
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		if scale, ok := matchScaledCosVar(unary.Expr, variable); ok {
			return new(big.Rat).Neg(scale), true
		}
	}
	return nil, false
}

func formatPositiveRatSqrt(r *big.Rat) string {
	if r == nil || r.Sign() <= 0 {
		return ""
	}
	if r.Cmp(big.NewRat(1, 1)) == 0 {
		return "1"
	}
	if r.IsInt() {
		return "sqrt(" + r.Num().String() + ")"
	}
	return "sqrt(" + r.RatString() + ")"
}

// tryIntegrateReciprocalTrigSumOfCubes handles
//
//	∫ c / (sin(u)^3 + cos(u)^3) dx
//
// for affine u = a*x + b with constant c. Writing z = sin(u) - cos(u) gives
//
//	dz = (sin(u) + cos(u)) du,  sin(u)^3 + cos(u)^3 = ((2-z^2)(1+z^2))/2 * (sin(u)+cos(u)),
//
// so the integral reduces exactly to
//
//	(2c/a) ∫ dz / ((2-z^2)(1+z^2))
//	  = (c/a) * [(1/(3*sqrt(2))) log((sqrt(2)+z)/(sqrt(2)-z)) + (2/3) arctan(z)].
func tryIntegrateReciprocalTrigSumOfCubes(parsed ast.Expr, variable string) (string, bool) {
	if parsed == nil || variable == "" {
		return "", false
	}

	bin, ok := parsed.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	numCoeff, ok := evalNumericRat(bin.Left)
	if !ok || numCoeff == nil || numCoeff.Sign() == 0 {
		return "", false
	}

	arg, ok := matchTrigCubeSumArgument(bin.Right)
	if !ok || arg == nil {
		return "", false
	}

	argText := stripOuterParens(formatExpr(arg))
	if argText == "" {
		return "", false
	}

	affine, ok := detectAffineTrigArg(argText, variable)
	if !ok || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}

	scale := new(big.Rat).Quo(new(big.Rat).Set(numCoeff), affine.Scale)
	z := "sin(" + argText + ") - cos(" + argText + ")"
	base := "(1/(3*sqrt(2)))*log((sqrt(2)+(" + z + "))/((sqrt(2)-(" + z + ")))) + (2/3)*arctan(" + z + ")"
	return normalizeKeptPatternResult(applyOuterScale(scale, base)), true
}

func matchTrigCubeSumArgument(expr ast.Expr) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return nil, false
	}
	if arg, ok := matchSameArgumentTrigCubes(bin.Left, bin.Right); ok {
		return arg, true
	}
	return matchSameArgumentTrigCubes(bin.Right, bin.Left)
}

func matchSameArgumentTrigCubes(left, right ast.Expr) (ast.Expr, bool) {
	leftName, leftArg, ok := matchTrigPowerArg(left, 3)
	if !ok || leftName != "sin" {
		return nil, false
	}
	rightName, rightArg, ok := matchTrigPowerArg(right, 3)
	if !ok || rightName != "cos" {
		return nil, false
	}
	if !sameExprKey(leftArg, rightArg) {
		return nil, false
	}
	return leftArg, true
}

func matchTrigPowerArg(expr ast.Expr, power int64) (string, ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return "", nil, false
	}
	exp, ok := evalNumericRat(bin.Right)
	if !ok || exp == nil || !exp.IsInt() || exp.Denom().Cmp(big.NewInt(1)) != 0 || exp.Num().Cmp(big.NewInt(power)) != 0 {
		return "", nil, false
	}
	call, ok := bin.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "sin" && name != "cos" {
		return "", nil, false
	}
	return name, call.Args[0], true
}

func matchTrigPowerFactor(expr ast.Expr) (string, ast.Expr, int, bool) {
	if expr == nil {
		return "", nil, 0, false
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if name == "sin" || name == "cos" || name == "tan" || name == "cot" {
			return name, call.Args[0], 1, true
		}
		return "", nil, 0, false
	}

	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return "", nil, 0, false
	}
	exp, ok := evalNumericRat(bin.Right)
	if !ok || exp == nil || !exp.IsInt() || exp.Sign() <= 0 || exp.Denom().Cmp(big.NewInt(1)) != 0 {
		return "", nil, 0, false
	}
	pow, err := bigIntToIntChecked(exp.Num(), "trig power")
	if err != nil || pow <= 0 {
		return "", nil, 0, false
	}
	call, ok := bin.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, 0, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "sin" && name != "cos" && name != "tan" && name != "cot" {
		return "", nil, 0, false
	}
	return name, call.Args[0], pow, true
}

// matchTrigSquaredLogDerivative tries to match g = sin(arg)^2 or cos(arg)^2 and
// numerator = k*sin(2*arg), returning k such that numerator = k*g'.
func matchTrigSquaredLogDerivative(num, g ast.Expr, variable string) (string, bool) {
	trigName, arg, ok := matchTrigSquare(g)
	if !ok {
		return "", false
	}

	numCoeff, numArg, ok := matchSinDoubleAngleCoeff(num)
	if !ok || !sameExprKey(arg, numArg) {
		return "", false
	}

	argDeriv := computeDerivative(arg, variable)
	argCoeff, ok := numericConstantFromString(argDeriv)
	if !ok || argCoeff.Sign() == 0 {
		return "", false
	}

	sign := big.NewRat(1, 1)
	if trigName == "cos" {
		sign.Neg(sign)
	}

	coeffRat := new(big.Rat).Set(numCoeff)
	coeffRat.Quo(coeffRat, argCoeff)
	coeffRat.Quo(coeffRat, sign)

	return formatRational(coeffRat), true
}

func matchTrigSquare(expr ast.Expr) (string, ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return "", nil, false
	}

	expLit, ok := pow.Right.(*ast.NumberLiteral)
	if !ok || expLit.Value == nil || expLit.Value.RatString() != "2" {
		return "", nil, false
	}

	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, false
	}
	funcName := strings.ToLower(call.Callee.Name)
	if funcName != "sin" && funcName != "cos" {
		return "", nil, false
	}
	return funcName, call.Args[0], true
}

// matchSinDoubleAngleCoeff returns coeff and arg for coeff*sin(2*arg).
func matchSinDoubleAngleCoeff(expr ast.Expr) (*big.Rat, ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			coeff, arg, ok := matchSinDoubleAngleCoeff(e.Expr)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Neg(coeff), arg, true
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryMul {
			if coeff, ok := extractNumericConstant(e.Left); ok {
				if arg, ok := matchSinDoubleAngleArg(e.Right); ok {
					return coeff, arg, true
				}
			}
			if coeff, ok := extractNumericConstant(e.Right); ok {
				if arg, ok := matchSinDoubleAngleArg(e.Left); ok {
					return coeff, arg, true
				}
			}
		}
	}

	if arg, ok := matchSinDoubleAngleArg(expr); ok {
		return big.NewRat(1, 1), arg, true
	}

	return nil, nil, false
}

func matchSinDoubleAngleArg(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(call.Callee.Name) != "sin" {
		return nil, false
	}

	mul, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || mul.Op != ast.BinaryMul {
		return nil, false
	}

	two := big.NewRat(2, 1)
	if coeff, ok := extractNumericConstant(mul.Left); ok && coeff.Cmp(two) == 0 {
		return mul.Right, true
	}
	if coeff, ok := extractNumericConstant(mul.Right); ok && coeff.Cmp(two) == 0 {
		return mul.Left, true
	}

	return nil, false
}

func expandDoubleAngleSin(expr ast.Expr) (string, bool) {
	arg, ok := matchSinDoubleAngleArg(expr)
	if !ok {
		return "", false
	}
	argStr := astToString(arg)
	return "2*sin(" + argStr + ")*cos(" + argStr + ")", true
}

// tryIntegrateAffineArctanPrimitive handles the integration-by-parts family
//
//	∫ arctan(u(x)) dx,  u'(x) ∈ Const(K), u'(x) ≠ 0.
//
// With u=a*x+b this is
//
//	(u*arctan(u) - 1/2*log(1+u^2))/a.
//
// The derivative test is intentionally phrased as "u' is variable-free" rather
// than "a,b are rational" so algebraic constants such as sqrt(2) are accepted
// while nonlinear arguments are still rejected before the formula is emitted.
func tryIntegrateAffineArctanPrimitive(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || !isCallNamed(call, "arctan", "atan") || len(call.Args) != 1 || call.Args[0] == nil {
		return "", false
	}
	argStr := strings.TrimSpace(formatExpr(call.Args[0]))
	if argStr == "" {
		return "", false
	}
	deriv, err := DifferentiateString(argStr, variable)
	if err != nil || strings.TrimSpace(deriv) == "" {
		return "", false
	}
	deriv = strings.TrimSpace(deriv)
	derivAST, errs := parser.Parse(deriv)
	if len(errs) > 0 || derivAST == nil {
		return "", false
	}
	syms := map[string]bool{}
	collectFreeSymbols(derivAST, syms)
	if syms[variable] {
		return "", false
	}
	if simplified, err := SimplifyString(deriv, variable); err == nil && strings.TrimSpace(simplified) == "0" {
		return "", false
	}
	if r, ok := evalNumericRat(derivAST); ok && r != nil && r.Sign() == 0 {
		return "", false
	}
	arg := "(" + argStr + ")"
	inner := arg + "*arctan(" + argStr + ") - (1/2)*log(1 + " + arg + "^2)"
	return normalizeKeptPatternResult("(" + inner + ")/(" + deriv + ")"), true
}

// tryIntegratePolynomialArctanPrimitive handles the general polynomial-argument
// integration-by-parts reduction
//
//	∫ arctan(p(x)) dx = x*arctan(p(x)) - ∫ x*p'(x)/(1+p(x)^2) dx.
//
// For polynomial p the remaining integral is rational, so it is delegated to the
// exact rational integrator. Affine p is intentionally left to
// tryIntegrateAffineArctanPrimitive, which emits the simpler closed form.
func tryIntegratePolynomialArctanPrimitive(expr ast.Expr, variable string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || !isCallNamed(call, "arctan", "atan") || len(call.Args) != 1 || call.Args[0] == nil {
		return "", false
	}
	coeffs, ok := astPolyCoeffsInVar(call.Args[0], variable)
	if !ok || polynomialCoeffDegree(coeffs) <= 1 {
		return "", false
	}
	argStr := strings.TrimSpace(formatExpr(call.Args[0]))
	if argStr == "" {
		return "", false
	}
	argPrime, err := DifferentiateString(argStr, variable)
	if err != nil || strings.TrimSpace(argPrime) == "" {
		return "", false
	}
	remainderIntegrand := "(" + variable + ")*(" + argPrime + ")/(1+(" + argStr + ")^2)"
	remainder, err := integrateStringSentinel(remainderIntegrand, variable)
	if err != nil {
		return "", false
	}
	remainder = strings.TrimSpace(remainder)
	if remainder == "" || isNonElementaryOutputString(remainder) || strings.Contains(remainder, "∫") {
		return "", false
	}
	out := variable + "*arctan(" + argStr + ") - (" + remainder + ")"
	return normalizeKeptPatternResult(out), true
}

func polynomialCoeffDegree(coeffs []ast.Expr) int {
	for i := len(coeffs) - 1; i >= 0; i-- {
		c := strings.TrimSpace(formatExpr(coeffs[i]))
		if c != "" && c != "0" {
			return i
		}
	}
	return -1
}

// tryIntegrateInverseTrigSubstitution detects g'(x)/sqrt(1-g(x)^2) and g'(x)/(1+g(x)^2)
// patterns and returns arcsin(g(x)) or arctan(g(x)) with the correct coefficient.
func tryIntegrateInverseTrigSubstitution(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}

	numStr := astToString(binExpr.Left)

	if inner, radius, ok := matchSqrtConstMinusSquareArg(binExpr.Right); ok {
		innerDeriv := computeDerivative(inner, variable)
		if innerDeriv == "" {
			return "", false
		}
		coeff := matchDerivativeWithCoeff(numStr, innerDeriv, variable)
		if coeff == "" {
			if trigCoeff, ok := matchTrigSquaredLogDerivative(binExpr.Left, inner, variable); ok {
				coeff = trigCoeff
			}
		}
		if coeff == "" {
			coeff = matchDerivativeWithCoeffByExactSimplification(numStr, innerDeriv, variable)
		}
		if coeff == "" {
			return "", false
		}
		innerStr := formatArcsinRadiusArgument(astToString(inner), radius)
		if coeff == "1" || coeff == "" {
			return "arcsin(" + innerStr + ")", true
		}
		return "(" + coeff + ")*arcsin(" + innerStr + ")", true
	}

	if inner, factor, ok := matchOnePlusSquareArgWithFactor(binExpr.Right); ok {
		innerDeriv := computeDerivative(inner, variable)
		if innerDeriv == "" {
			return "", false
		}
		multiplierStr := numStr
		if factor != nil {
			factorStr := astToString(factor)
			if strings.TrimSpace(factorStr) != "" && factorStr != "1" {
				multiplierStr = "(" + numStr + ")/(" + factorStr + ")"
			}
		}
		coeff := matchDerivativeWithCoeff(multiplierStr, innerDeriv, variable)
		if coeff == "" {
			return "", false
		}
		innerStr := astToString(inner)
		if coeff == "1" || coeff == "" {
			return "arctan(" + innerStr + ")", true
		}
		return "(" + coeff + ")*arctan(" + innerStr + ")", true
	}

	if inner, factor, ok := matchOneMinusSquareArgWithFactor(binExpr.Right); ok {
		innerDeriv := computeDerivative(inner, variable)
		if innerDeriv == "" {
			return "", false
		}
		multiplierStr := numStr
		if factor != nil {
			factorStr := astToString(factor)
			if strings.TrimSpace(factorStr) != "" && factorStr != "1" {
				multiplierStr = "(" + numStr + ")/(" + factorStr + ")"
			}
		}
		coeff := matchDerivativeWithCoeff(multiplierStr, innerDeriv, variable)
		if coeff == "" {
			return "", false
		}
		innerStr := astToString(inner)
		if coeff == "1" || coeff == "" {
			return "arctanh(" + innerStr + ")", true
		}
		if coeff == "-1" {
			return "-arctanh(" + innerStr + ")", true
		}
		return "(" + coeff + ")*arctanh(" + innerStr + ")", true
	}

	return "", false
}

// matchSqrtConstMinusSquareArg recognizes sqrt(A-u^2), A>0 rational.  The
// chain-rule primitive is arcsin(u/sqrt(A)); for A=1 this reduces to the
// classical sqrt(1-u^2) branch.
func matchSqrtConstMinusSquareArg(expr ast.Expr) (ast.Expr, string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call.Callee == nil || strings.ToLower(call.Callee.Name) != "sqrt" || len(call.Args) != 1 {
		return nil, "", false
	}

	arg := call.Args[0]
	binArg, ok := arg.(*ast.BinaryExpr)
	if !ok || binArg.Op != ast.BinarySub {
		return nil, "", false
	}

	constant, ok := evalNumericRat(binArg.Left)
	if !ok || constant == nil || constant.Sign() <= 0 {
		return nil, "", false
	}
	inner, ok := extractSquareBase(binArg.Right)
	if !ok {
		return nil, "", false
	}

	if constant.Cmp(big.NewRat(1, 1)) == 0 {
		return inner, "1", true
	}
	if root, ok := isRationalPerfectSquare(constant); ok && root != nil {
		return inner, formatRational(root), true
	}
	return inner, "sqrt(" + formatRational(constant) + ")", true
}

func formatArcsinRadiusArgument(innerStr, radius string) string {
	innerStr = strings.TrimSpace(innerStr)
	radius = strings.TrimSpace(radius)
	if innerStr == "" || radius == "" || radius == "1" {
		return innerStr
	}
	if strings.ContainsAny(innerStr, "+-*/ ") {
		innerStr = "(" + innerStr + ")"
	}
	return innerStr + "/(" + radius + ")"
}

// matchDerivativeWithCoeffByExactSimplification covers identities that are
// exact but not multiplicatively identical as strings, e.g.
// sin(2*x) = -D(cos(x)^2).  It accepts only when the symbolic simplifier
// reduces the quotient to a rational constant.
func matchDerivativeWithCoeffByExactSimplification(exprStr, derivStr, variable string) string {
	exprStr = strings.TrimSpace(exprStr)
	derivStr = strings.TrimSpace(derivStr)
	if exprStr == "" || derivStr == "" || derivStr == "0" {
		return ""
	}
	quotient := "(" + exprStr + ")/(" + derivStr + ")"
	simplified, err := SimplifyString(quotient, variable)
	if err == nil && strings.TrimSpace(simplified) != "" {
		parsed, errs := parser.Parse(simplified)
		if len(errs) == 0 && parsed != nil {
			if r, ok := evalNumericRat(parsed); ok && r != nil && r.Sign() != 0 {
				if coeff := formatRational(r); exactDerivativeResidualIsZero(exprStr, derivStr, coeff, variable) {
					return coeff
				}
			}
		}
	}
	for _, coeff := range []string{"1", "-1", "2", "-2", "1/2", "-1/2", "3", "-3", "1/3", "-1/3"} {
		if exactDerivativeResidualIsZero(exprStr, derivStr, coeff, variable) {
			return coeff
		}
	}
	return ""
}

func exactDerivativeResidualIsZero(exprStr, derivStr, coeff, variable string) bool {
	residual := "(" + exprStr + ")-(" + coeff + ")*(" + derivStr + ")"
	simplified, err := SimplifyString(residual, variable)
	if err != nil {
		return false
	}
	return strings.TrimSpace(simplified) == "0"
}

// tryIntegrateInverseHyperbolicSubstitution detects g'(x)/sqrt(g(x)^2±1)
// patterns and returns arcsinh(g(x)) or arccosh(g(x)) with the correct coefficient.
func tryIntegrateInverseHyperbolicSubstitution(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}

	numStr := astToString(binExpr.Left)

	if inner, ok := matchSqrtSquarePlusOneArg(binExpr.Right); ok {
		innerDeriv := computeDerivative(inner, variable)
		if innerDeriv == "" {
			return "", false
		}
		coeff := matchDerivativeWithCoeff(numStr, innerDeriv, variable)
		if coeff == "" {
			return "", false
		}
		innerStr := astToString(inner)
		if coeff == "1" || coeff == "" {
			return "arcsinh(" + innerStr + ")", true
		}
		return "(" + coeff + ")*arcsinh(" + innerStr + ")", true
	}

	if inner, ok := matchSqrtSquareMinusOneArg(binExpr.Right); ok {
		innerDeriv := computeDerivative(inner, variable)
		if innerDeriv == "" {
			return "", false
		}
		coeff := matchDerivativeWithCoeff(numStr, innerDeriv, variable)
		if coeff == "" {
			return "", false
		}
		innerStr := astToString(inner)
		if coeff == "1" || coeff == "" {
			return "arccosh(" + innerStr + ")", true
		}
		return "(" + coeff + ")*arccosh(" + innerStr + ")", true
	}

	return "", false
}

// affineTrigRationalScale returns the rational coefficient b of an affine trig argument
// a + b·variable, where the offset a may be ANY expression free of the variable — a rational, a
// symbolic constant like π/4, or a parameter. It works by differentiation: d/d(variable) of
// (a + b·variable) is the constant b (the offset differentiates away), which must be a nonzero
// rational. A derivative that still mentions the variable means the argument is non-affine (e.g.
// var² or cos(var)); a non-rational derivative (e.g. from π·var) means the scale is not rational.
// Either case returns ok=false. This generalizes detectAffineTrigArg, which only accepts a
// rational offset.
func affineTrigRationalScale(argStr, variable string) (*big.Rat, bool) {
	d, err := DifferentiateString(argStr, variable)
	if err != nil || strings.TrimSpace(d) == "" {
		return nil, false
	}
	dAST, errs := parser.Parse(d)
	if len(errs) > 0 || dAST == nil {
		return nil, false
	}
	syms := map[string]bool{}
	collectFreeSymbols(dAST, syms)
	if syms[variable] {
		return nil, false // derivative depends on the variable ⇒ argument is non-affine
	}
	r, ok := evalNumericRat(dAST)
	if !ok || r == nil || r.Sign() == 0 {
		return nil, false
	}
	return r, true
}

// tryIntegrateTrigEvenPowerReduction detects even powers of sin(arg), cos(arg),
// or tan(arg) with affine arg and applies the exact reduction recurrences before
// the heavier Weierstrass/hypertangent pipeline.
func tryIntegrateTrigEvenPowerReduction(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return "", false
	}

	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	funcName := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if funcName != "sin" && funcName != "cos" && funcName != "tan" {
		return "", false
	}

	expRat, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || expRat == nil || expRat.Sign() <= 0 || expRat.Denom().Cmp(big.NewInt(1)) != 0 {
		return "", false
	}
	n, err := bigIntToIntChecked(expRat.Num(), "trig power")
	if err != nil || n < 2 || n%2 != 0 || n > 12 {
		return "", false
	}

	argStr := strings.TrimSpace(formatExpr(call.Args[0]))
	if argStr == "" {
		return "", false
	}
	// The reduction recurrence needs only the rational scale b of the affine argument a + b·var;
	// the offset a rides along inside argStr (it appears symbolically in every trig term of the
	// result). detectAffineTrigArg requires a RATIONAL offset, so it rejects a symbolic phase like
	// π/4 — which previously forced cos/sin/tan(a + b·var)^even down the Weierstrass/hypertangent
	// path, where the secular term came out with the wrong chain-rule factor (a wrong answer that
	// then hung the secondary verifier). affineTrigRationalScale accepts ANY variable-free offset
	// (rational or symbolic), so the exact reduction handles every affine argument generally.
	scale, ok := affineTrigRationalScale(argStr, variable)
	if !ok || scale == nil || scale.Sign() == 0 {
		return "", false
	}

	var result string
	switch funcName {
	case "sin":
		result = integrateSinEvenPower(argStr, scale, n, variable)
	case "cos":
		result = integrateCosEvenPower(argStr, scale, n, variable)
	case "tan":
		result = integrateTanEvenPower(argStr, scale, n, variable)
	}
	result = strings.TrimSpace(normalizeKeptPatternResult(result))
	if result == "" {
		return "", false
	}
	return result, true
}

// tryIntegrateTrigSquareTimesAffineTrigProduct detects products of one squared
// sine/cosine factor and one affine sine/cosine factor:
//
//	c*T(u)^2*Q(v),  T,Q ∈ {sin,cos},  u=a*x+b, v=c*x+d.
//
// It applies the exact identities sin^2(u)=(1-cos(2u))/2,
// cos^2(u)=(1+cos(2u))/2 and then product-to-sum.  This keeps shifted products
// such as cos(x)^2*sin(3+2*x) out of the much heavier Weierstrass/Risch path.
func tryIntegrateTrigSquareTimesAffineTrigProduct(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	coeff, factors := splitNumericCoeffFactors(expr)
	if coeff == nil || coeff.Sign() == 0 || len(factors) != 2 {
		return "", false
	}

	squareName, squareArg, carrierName, carrierArg, ok := matchTrigSquareTimesSingleTrigFactors(factors)
	if !ok || squareArg == nil || carrierArg == nil {
		return "", false
	}

	squareAffine, ok := detectAffineTrigArg(stripOuterParens(formatExpr(squareArg)), variable)
	if !ok || squareAffine == nil || squareAffine.Scale == nil {
		return "", false
	}
	carrierAffine, ok := detectAffineTrigArg(stripOuterParens(formatExpr(carrierArg)), variable)
	if !ok || carrierAffine == nil || carrierAffine.Scale == nil {
		return "", false
	}

	baseCoeff := new(big.Rat).Quo(new(big.Rat).Set(coeff), big.NewRat(2, 1))
	productCoeff := new(big.Rat).Quo(new(big.Rat).Set(coeff), big.NewRat(4, 1))
	if squareName == "sin" {
		productCoeff.Neg(productCoeff)
	}

	terms := []string{
		integrateAffineTrigLinearTerm(carrierName, carrierAffine, baseCoeff, variable),
	}
	plusArg := combineAffineTrigArgs(carrierAffine, squareAffine, 2)
	minusArg := combineAffineTrigArgs(carrierAffine, squareAffine, -2)
	terms = append(terms,
		integrateAffineTrigLinearTerm(carrierName, plusArg, productCoeff, variable),
		integrateAffineTrigLinearTerm(carrierName, minusArg, productCoeff, variable),
	)

	out := strings.TrimSpace(joinSignedTerms(terms))
	if out == "" {
		return "", false
	}
	return normalizeKeptPatternResult(out), true
}

func matchTrigSquareTimesSingleTrigFactors(factors []ast.Expr) (squareName string, squareArg ast.Expr, carrierName string, carrierArg ast.Expr, ok bool) {
	if len(factors) != 2 {
		return "", nil, "", nil, false
	}
	if name, arg, matched := matchTrigSquareFactor(factors[0]); matched {
		if fn, cArg, cOK := isTrigCall(factors[1]); cOK {
			return name, arg, fn, cArg, true
		}
	}
	if name, arg, matched := matchTrigSquareFactor(factors[1]); matched {
		if fn, cArg, cOK := isTrigCall(factors[0]); cOK {
			return name, arg, fn, cArg, true
		}
	}
	return "", nil, "", nil, false
}

func combineAffineTrigArgs(base, delta *AffineTrigArg, deltaMultiplier int64) *AffineTrigArg {
	if base == nil || delta == nil {
		return nil
	}
	scale := new(big.Rat).Set(affineTrigRatOrZero(base.Scale))
	offset := new(big.Rat).Set(affineTrigRatOrZero(base.Offset))
	m := big.NewRat(deltaMultiplier, 1)
	scale.Add(scale, new(big.Rat).Mul(m, affineTrigRatOrZero(delta.Scale)))
	offset.Add(offset, new(big.Rat).Mul(m, affineTrigRatOrZero(delta.Offset)))
	return &AffineTrigArg{Scale: scale, Offset: offset}
}

func affineTrigRatOrZero(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(r)
}

func integrateAffineTrigLinearTerm(funcName string, affine *AffineTrigArg, coeff *big.Rat, variable string) string {
	if affine == nil || coeff == nil || coeff.Sign() == 0 || variable == "" {
		return ""
	}
	arg := formatAffineTrigArgCanonical(affine, variable)
	if arg == "" {
		return ""
	}
	if affine.Scale == nil || affine.Scale.Sign() == 0 {
		return formatScaledTrigReductionTerm(coeff, variable+"*"+funcName+"("+arg+")")
	}

	primitiveCoeff := new(big.Rat).Quo(new(big.Rat).Set(coeff), affine.Scale)
	primitiveFunc := "sin"
	if funcName == "sin" {
		primitiveCoeff.Neg(primitiveCoeff)
		primitiveFunc = "cos"
	}
	return formatScaledTrigReductionTerm(primitiveCoeff, primitiveFunc+"("+arg+")")
}

func formatAffineTrigArgCanonical(affine *AffineTrigArg, variable string) string {
	if affine == nil || variable == "" {
		return ""
	}
	scale := affineTrigRatOrZero(affine.Scale)
	offset := affineTrigRatOrZero(affine.Offset)
	if scale.Sign() == 0 {
		return formatRational(offset)
	}
	scaleTerm := formatKTimesVar(scale, variable)
	if offset.Sign() == 0 {
		return scaleTerm
	}
	absOffset := new(big.Rat).Abs(offset)
	if offset.Sign() < 0 {
		return scaleTerm + "-" + formatRational(absOffset)
	}
	return scaleTerm + "+" + formatRational(absOffset)
}

// tryIntegrateTrigOddPowerProduct detects same-argument integer products
//
//	c*sin(a*x+b)^m*cos(a*x+b)^n
//
// where at least one of m, n is odd, and applies the exact substitution
// u = cos(a*x+b) or u = sin(a*x+b) followed by binomial expansion.
func tryIntegrateTrigOddPowerProduct(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	factors := make([]ast.Expr, 0, 8)
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}

	scaleCoeff := big.NewRat(1, 1)
	var commonArg ast.Expr
	sinPow := 0
	cosPow := 0

	for _, factor := range factors {
		if factor == nil {
			return "", false
		}
		if coeff, ok := evalNumericRationalConstant(factor); ok && coeff != nil {
			scaleCoeff.Mul(scaleCoeff, coeff)
			continue
		}

		name, arg, pow, ok := matchTrigPowerFactor(factor)
		if !ok || pow <= 0 {
			return "", false
		}
		if commonArg == nil {
			commonArg = arg
		} else if !sameExprKey(commonArg, arg) {
			return "", false
		}

		switch name {
		case "sin":
			sinPow += pow
		case "cos":
			cosPow += pow
		default:
			return "", false
		}
	}

	if commonArg == nil || (sinPow == 0 && cosPow == 0) {
		return "", false
	}
	if sinPow%2 == 0 && cosPow%2 == 0 {
		return "", false
	}

	argStr := strings.TrimSpace(formatExpr(commonArg))
	if argStr == "" {
		return "", false
	}
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}

	sinOddTerms := -1
	if sinPow%2 == 1 {
		sinOddTerms = (sinPow + 1) / 2
	}
	cosOddTerms := -1
	if cosPow%2 == 1 {
		cosOddTerms = (cosPow + 1) / 2
	}

	var result string
	switch {
	case sinOddTerms > 0 && (cosOddTerms <= 0 || sinOddTerms <= cosOddTerms):
		result = integrateTrigSinOddPowerProduct(argStr, affine.Scale, scaleCoeff, sinPow, cosPow)
	case cosOddTerms > 0:
		result = integrateTrigCosOddPowerProduct(argStr, affine.Scale, scaleCoeff, sinPow, cosPow)
	default:
		return "", false
	}

	result = strings.TrimSpace(normalizeKeptPatternResult(result))
	if result == "" {
		return "", false
	}
	return result, true
}

// tryIntegrateTrigQuotientPowerReduction detects exact same-argument quotients
//
//	c*sin(u)^n/cos(u)^n = c*tan(u)^n
//	c*cos(u)^n/sin(u)^n = c*cot(u)^n
//
// with affine u=a*x+b, then applies the standard reduction recurrences
// d(tan u)=a(1+tan(u)^2) and d(cot u)=-a(1+cot(u)^2).  This keeps quotient
// powers such as cot(x)^3 out of the Weierstrass fallback, where branch-local
// half-angle output can obscure required logarithmic terms.
func tryIntegrateTrigQuotientPowerReduction(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	var (
		coeff  *big.Rat
		family string
		arg    ast.Expr
		power  int
	)
	if directCoeff, directName, directArg, directPower, directOK := matchScaledSingleTrigPowerFactor(expr); directOK &&
		(directName == "tan" || directName == "cot") && directPower%2 == 1 {
		coeff, family, arg, power = directCoeff, directName, directArg, directPower
	} else {
		div, ok := expr.(*ast.BinaryExpr)
		if !ok || div == nil || div.Op != ast.BinaryDiv {
			return "", false
		}

		numCoeff, numName, numArg, numPow, ok := matchScaledSingleTrigPowerFactor(div.Left)
		if !ok || numCoeff == nil || numPow <= 0 {
			return "", false
		}
		denCoeff, denName, denArg, denPow, ok := matchScaledSingleTrigPowerFactor(div.Right)
		if !ok || denCoeff == nil || denCoeff.Sign() == 0 || denPow <= 0 {
			return "", false
		}
		if numPow != denPow || !sameExprKey(numArg, denArg) {
			return "", false
		}

		switch {
		case numName == "sin" && denName == "cos":
			family = "tan"
		case numName == "cos" && denName == "sin":
			family = "cot"
		default:
			return "", false
		}
		coeff = new(big.Rat).Quo(new(big.Rat).Set(numCoeff), denCoeff)
		arg = numArg
		power = numPow
	}
	if coeff == nil || coeff.Sign() == 0 || power <= 0 || power > 12 || arg == nil {
		return "", false
	}

	argStr := strings.TrimSpace(formatExpr(arg))
	if argStr == "" {
		return "", false
	}
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}

	var primitive string
	if family == "tan" {
		primitive = integrateTanPower(argStr, affine.Scale, power, variable)
	} else {
		primitive = integrateCotPower(argStr, affine.Scale, power, variable)
	}
	primitive = strings.TrimSpace(primitive)
	if primitive == "" {
		return "", false
	}
	return strings.TrimSpace(normalizeKeptPatternResult(applyOuterScale(coeff, primitive))), true
}

func matchScaledSingleTrigPowerFactor(expr ast.Expr) (*big.Rat, string, ast.Expr, int, bool) {
	if expr == nil {
		return nil, "", nil, 0, false
	}
	coeff, factors := splitNumericCoeffFactors(expr)
	if coeff == nil || coeff.Sign() == 0 || len(factors) != 1 {
		return nil, "", nil, 0, false
	}
	name, arg, pow, ok := matchTrigPowerFactor(factors[0])
	if !ok || pow <= 0 {
		return nil, "", nil, 0, false
	}
	return coeff, name, arg, pow, true
}

func integrateTanPower(arg string, scale *big.Rat, n int, variable string) string {
	if scale == nil || scale.Sign() == 0 || n < 0 {
		return ""
	}
	switch n {
	case 0:
		return variable
	case 1:
		coeff := new(big.Rat).Inv(new(big.Rat).Set(scale))
		coeff.Neg(coeff)
		return formatScaledTrigReductionTerm(coeff, "log(cos("+arg+"))")
	default:
		headCoeff := new(big.Rat).Inv(new(big.Rat).Set(scale))
		headCoeff.Quo(headCoeff, big.NewRat(int64(n-1), 1))
		head := formatScaledTrigReductionTerm(headCoeff, trigFactor("tan", arg, n-1))
		tail := formatScaledTrigReductionTerm(big.NewRat(-1, 1), integrateTanPower(arg, scale, n-2, variable))
		return joinSignedTerms(filterEmptyStrings([]string{head, tail}))
	}
}

func integrateCotPower(arg string, scale *big.Rat, n int, variable string) string {
	if scale == nil || scale.Sign() == 0 || n < 0 {
		return ""
	}
	switch n {
	case 0:
		return variable
	case 1:
		coeff := new(big.Rat).Inv(new(big.Rat).Set(scale))
		return formatScaledTrigReductionTerm(coeff, "log(sin("+arg+"))")
	default:
		headCoeff := new(big.Rat).Inv(new(big.Rat).Set(scale))
		headCoeff.Quo(headCoeff, big.NewRat(int64(n-1), 1))
		headCoeff.Neg(headCoeff)
		head := formatScaledTrigReductionTerm(headCoeff, trigFactor("cot", arg, n-1))
		tail := formatScaledTrigReductionTerm(big.NewRat(-1, 1), integrateCotPower(arg, scale, n-2, variable))
		return joinSignedTerms(filterEmptyStrings([]string{head, tail}))
	}
}

// tryIntegrateAffinePlusTanDenominator handles the exact affine hypertangent
// quotient family
//
//	int n / (c + tan(a*x+b)) dx
//
// by rewriting
//
//	1/(c+tan(u)) = cos(u)/(c*cos(u)+sin(u))
//	            = c/(1+c^2) + (1/(1+c^2)) * D(c*cos(u)+sin(u))/(c*cos(u)+sin(u))
//
// with u = a*x+b. This yields
//
//	int n / (c + tan(a*x+b)) dx
//	  = n*c/(1+c^2) * x + n/(a*(1+c^2)) * log(c*cos(a*x+b)+sin(a*x+b)).
func tryIntegrateAffinePlusTanDenominator(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", false
	}

	numCoeff, ok := evalNumericRationalConstant(div.Left)
	if !ok || numCoeff == nil || numCoeff.Sign() == 0 {
		return "", false
	}

	cRat, tanCall, ok := matchConstPlusTanDenominator(div.Right)
	if !ok || cRat == nil || tanCall == nil || len(tanCall.Args) != 1 {
		return "", false
	}

	argStr := strings.TrimSpace(formatExpr(tanCall.Args[0]))
	if argStr == "" {
		return "", false
	}
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}

	onePlusCSq := new(big.Rat).Mul(new(big.Rat).Set(cRat), new(big.Rat).Set(cRat))
	onePlusCSq.Add(onePlusCSq, big.NewRat(1, 1))

	linearCoeff := new(big.Rat).Mul(new(big.Rat).Set(numCoeff), new(big.Rat).Set(cRat))
	linearCoeff.Quo(linearCoeff, new(big.Rat).Set(onePlusCSq))

	logCoeffDen := new(big.Rat).Mul(new(big.Rat).Set(affine.Scale), new(big.Rat).Set(onePlusCSq))
	if logCoeffDen.Sign() == 0 {
		return "", false
	}
	logCoeff := new(big.Rat).Inv(logCoeffDen)
	logCoeff.Mul(logCoeff, new(big.Rat).Set(numCoeff))

	logArg := buildAffinePlusTanLogArg(cRat, argStr)
	if logArg == "" {
		return "", false
	}

	var parts []string
	if linearCoeff.Sign() != 0 {
		parts = append(parts, formatRationalTermTimesVar(linearCoeff, variable))
	}
	if logCoeff.Sign() != 0 {
		switch logCoeff.Cmp(big.NewRat(1, 1)) {
		case 0:
			parts = append(parts, "log("+logArg+")")
		default:
			if logCoeff.Cmp(big.NewRat(-1, 1)) == 0 {
				parts = append(parts, "-log("+logArg+")")
			} else {
				parts = append(parts, "("+formatRational(logCoeff)+")*log("+logArg+")")
			}
		}
	}

	result := strings.TrimSpace(normalizeKeptPatternResult(joinSignedTerms(filterEmptyStrings(parts))))
	if result == "" {
		return "", false
	}
	return result, true
}

func matchScaledTanFactor(expr ast.Expr) (*big.Rat, *ast.CallExpr, bool) {
	if tanCall, ok := isTanCall(expr); ok {
		return big.NewRat(1, 1), tanCall, true
	}
	coeff := big.NewRat(1, 1)
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return nil, nil, false
	}
	var tanCall *ast.CallExpr
	for _, factor := range factors {
		if rat, ok := evalNumericRationalConstant(factor); ok && rat != nil {
			coeff = new(big.Rat).Mul(coeff, rat)
			continue
		}
		call, ok := isTanCall(factor)
		if !ok {
			return nil, nil, false
		}
		if tanCall != nil {
			return nil, nil, false
		}
		tanCall = call
	}
	if tanCall == nil || coeff.Sign() == 0 {
		return nil, nil, false
	}
	return coeff, tanCall, true
}

// tryIntegrateTanOverAffinePlusTan handles the exact quotient family
//
//	int n*tan(a*x+b)/(c+tan(a*x+b)) dx
//
// via tan(u)/(c+tan(u)) = 1 - c/(c+tan(u)).
func tryIntegrateTanOverAffinePlusTan(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", false
	}

	numCoeff, tanCall, ok := matchScaledTanFactor(div.Left)
	if !ok || numCoeff == nil || tanCall == nil || len(tanCall.Args) != 1 {
		return "", false
	}

	cRat, denTanCall, ok := matchConstPlusTanDenominator(div.Right)
	if !ok || cRat == nil || denTanCall == nil || len(denTanCall.Args) != 1 {
		return "", false
	}
	if !sameExprKey(tanCall.Args[0], denTanCall.Args[0]) {
		return "", false
	}

	argStr := strings.TrimSpace(formatExpr(tanCall.Args[0]))
	if argStr == "" {
		return "", false
	}
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return "", false
	}

	onePlusCSq := new(big.Rat).Mul(new(big.Rat).Set(cRat), new(big.Rat).Set(cRat))
	onePlusCSq.Add(onePlusCSq, big.NewRat(1, 1))

	linearCoeff := new(big.Rat).Quo(new(big.Rat).Set(numCoeff), new(big.Rat).Set(onePlusCSq))
	logCoeffDen := new(big.Rat).Mul(new(big.Rat).Set(affine.Scale), new(big.Rat).Set(onePlusCSq))
	if logCoeffDen.Sign() == 0 {
		return "", false
	}
	logCoeff := new(big.Rat).Mul(new(big.Rat).Set(numCoeff), new(big.Rat).Set(cRat))
	logCoeff.Quo(logCoeff, logCoeffDen)
	logCoeff.Neg(logCoeff)

	logArg := buildAffinePlusTanLogArg(cRat, argStr)
	if logArg == "" {
		return "", false
	}

	var parts []string
	if linearCoeff.Sign() != 0 {
		parts = append(parts, formatRationalTermTimesVar(linearCoeff, variable))
	}
	if logCoeff.Sign() != 0 {
		switch logCoeff.Cmp(big.NewRat(1, 1)) {
		case 0:
			parts = append(parts, "log("+logArg+")")
		default:
			if logCoeff.Cmp(big.NewRat(-1, 1)) == 0 {
				parts = append(parts, "-log("+logArg+")")
			} else {
				parts = append(parts, "("+formatRational(logCoeff)+")*log("+logArg+")")
			}
		}
	}

	result := strings.TrimSpace(normalizeKeptPatternResult(joinSignedTerms(filterEmptyStrings(parts))))
	if result == "" {
		return "", false
	}
	return result, true
}

func matchConstPlusTanDenominator(expr ast.Expr) (*big.Rat, *ast.CallExpr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, nil, false
	}

	switch bin.Op {
	case ast.BinaryAdd:
		if c, ok := evalNumericRationalConstant(bin.Left); ok && c != nil {
			if tanCall, ok := isTanCall(bin.Right); ok {
				return new(big.Rat).Set(c), tanCall, true
			}
		}
		if c, ok := evalNumericRationalConstant(bin.Right); ok && c != nil {
			if tanCall, ok := isTanCall(bin.Left); ok {
				return new(big.Rat).Set(c), tanCall, true
			}
		}
	case ast.BinarySub:
		// tan(u) - c = tan(u) + (-c)
		if tanCall, ok := isTanCall(bin.Left); ok {
			if c, ok := evalNumericRationalConstant(bin.Right); ok && c != nil {
				return new(big.Rat).Neg(c), tanCall, true
			}
		}
	}

	return nil, nil, false
}

func buildAffinePlusTanLogArg(cRat *big.Rat, arg string) string {
	if cRat == nil || arg == "" {
		return ""
	}
	sinTerm := "sin(" + arg + ")"
	cosTerm := "cos(" + arg + ")"
	switch cRat.Cmp(big.NewRat(0, 1)) {
	case 0:
		return sinTerm
	}
	if cRat.Cmp(big.NewRat(1, 1)) == 0 {
		return cosTerm + " + " + sinTerm
	}
	if cRat.Cmp(big.NewRat(-1, 1)) == 0 {
		return sinTerm + " - " + cosTerm
	}
	if cRat.Sign() < 0 {
		return sinTerm + " - (" + formatRational(new(big.Rat).Abs(cRat)) + ")*" + cosTerm
	}
	return "(" + formatRational(cRat) + ")*" + cosTerm + " + " + sinTerm
}

func formatRationalTermTimesVar(coeff *big.Rat, variable string) string {
	if coeff == nil || coeff.Sign() == 0 || variable == "" {
		return ""
	}
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return variable
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-" + variable
	}
	return "(" + formatRational(coeff) + ")*" + variable
}

func integrateSinEvenPower(arg string, scale *big.Rat, n int, variable string) string {
	if n == 0 {
		return variable
	}
	headCoeff := new(big.Rat).Inv(new(big.Rat).Set(scale))
	headCoeff.Quo(headCoeff, big.NewRat(int64(n), 1))
	headCoeff.Neg(headCoeff)
	head := formatScaledTrigReductionTerm(headCoeff, trigPowerProduct(arg, n-1, 1))
	tail := formatScaledTrigReductionTerm(big.NewRat(int64(n-1), int64(n)), integrateSinEvenPower(arg, scale, n-2, variable))
	return joinSignedTerms(filterEmptyStrings([]string{head, tail}))
}

func integrateCosEvenPower(arg string, scale *big.Rat, n int, variable string) string {
	if n == 0 {
		return variable
	}
	headCoeff := new(big.Rat).Inv(new(big.Rat).Set(scale))
	headCoeff.Quo(headCoeff, big.NewRat(int64(n), 1))
	head := formatScaledTrigReductionTerm(headCoeff, trigPowerProduct(arg, 1, n-1))
	tail := formatScaledTrigReductionTerm(big.NewRat(int64(n-1), int64(n)), integrateCosEvenPower(arg, scale, n-2, variable))
	return joinSignedTerms(filterEmptyStrings([]string{head, tail}))
}

func integrateTanEvenPower(arg string, scale *big.Rat, n int, variable string) string {
	if n == 0 {
		return variable
	}
	headCoeff := new(big.Rat).Inv(new(big.Rat).Set(scale))
	headCoeff.Quo(headCoeff, big.NewRat(int64(n-1), 1))
	head := formatScaledTrigReductionTerm(headCoeff, trigFactor("tan", arg, n-1))
	tail := formatScaledTrigReductionTerm(big.NewRat(-1, 1), integrateTanEvenPower(arg, scale, n-2, variable))
	return joinSignedTerms(filterEmptyStrings([]string{head, tail}))
}

func integrateTrigSinOddPowerProduct(arg string, scale, coeff *big.Rat, sinPow, cosPow int) string {
	if scale == nil || coeff == nil || scale.Sign() == 0 || sinPow <= 0 || sinPow%2 == 0 || cosPow < 0 {
		return ""
	}
	p := (sinPow - 1) / 2
	terms := make([]string, 0, p+1)
	for j := 0; j <= p; j++ {
		termCoeff := new(big.Rat).Set(coeff)
		termCoeff.Mul(termCoeff, binomialRat(p, j))
		termCoeff.Quo(termCoeff, new(big.Rat).Set(scale))
		termCoeff.Quo(termCoeff, big.NewRat(int64(cosPow+2*j+1), 1))
		if j%2 == 0 {
			termCoeff.Neg(termCoeff)
		}
		term := formatScaledTrigReductionTerm(termCoeff, trigFactor("cos", arg, cosPow+2*j+1))
		if term != "" {
			terms = append(terms, term)
		}
	}
	return joinSignedTerms(terms)
}

func integrateTrigCosOddPowerProduct(arg string, scale, coeff *big.Rat, sinPow, cosPow int) string {
	if scale == nil || coeff == nil || scale.Sign() == 0 || cosPow <= 0 || cosPow%2 == 0 || sinPow < 0 {
		return ""
	}
	q := (cosPow - 1) / 2
	terms := make([]string, 0, q+1)
	for j := 0; j <= q; j++ {
		termCoeff := new(big.Rat).Set(coeff)
		termCoeff.Mul(termCoeff, binomialRat(q, j))
		termCoeff.Quo(termCoeff, new(big.Rat).Set(scale))
		termCoeff.Quo(termCoeff, big.NewRat(int64(sinPow+2*j+1), 1))
		if j%2 == 1 {
			termCoeff.Neg(termCoeff)
		}
		term := formatScaledTrigReductionTerm(termCoeff, trigFactor("sin", arg, sinPow+2*j+1))
		if term != "" {
			terms = append(terms, term)
		}
	}
	return joinSignedTerms(terms)
}

func trigPowerProduct(arg string, sinPow, cosPow int) string {
	parts := make([]string, 0, 2)
	if sinPow > 0 {
		parts = append(parts, trigFactor("sin", arg, sinPow))
	}
	if cosPow > 0 {
		parts = append(parts, trigFactor("cos", arg, cosPow))
	}
	return strings.Join(parts, "*")
}

func trigFactor(funcName, arg string, pow int) string {
	switch pow {
	case 0:
		return ""
	case 1:
		return funcName + "(" + arg + ")"
	default:
		return funcName + "(" + arg + ")^" + strconv.Itoa(pow)
	}
}

func formatScaledTrigReductionTerm(coeff *big.Rat, inner string) string {
	if coeff == nil || inner == "" || coeff.Sign() == 0 {
		return ""
	}
	abs := new(big.Rat).Abs(coeff)
	if abs.Cmp(big.NewRat(1, 1)) == 0 {
		if coeff.Sign() < 0 {
			return "-(" + inner + ")"
		}
		return inner
	}
	term := "(" + formatRational(abs) + ")*(" + inner + ")"
	if coeff.Sign() < 0 {
		return "-" + term
	}
	return term
}

// tryIntegrateSimpleTrig handles basic trig functions with preserved arguments.
// This handles sin(arg), cos(arg), etc. where arg can be any affine expression.
//
// Integrals:
//   - sin(arg) → -cos(arg) / d(arg)/dx
//   - cos(arg) → sin(arg) / d(arg)/dx
//   - tan(arg) → -log|cos(arg)| / d(arg)/dx   (handled elsewhere)
//   - sec(arg)^2 → tan(arg) / d(arg)/dx
//   - csc(arg)^2 → -cot(arg) / d(arg)/dx
//
// For arg = a*x + b: d(arg)/dx = a, so we divide by a.
func tryIntegrateSimpleTrig(expr string, variable string) (string, bool) {
	expr = strings.TrimSpace(expr)

	// Product shortcut: sin(x)*cos(x) -> (1/2)*sin(x)^2 (keeps "sin" in output)
	if expr == fmt.Sprintf("sin(%s)*cos(%s)", variable, variable) || expr == fmt.Sprintf("cos(%s)*sin(%s)", variable, variable) {
		return fmt.Sprintf("(1/2)*sin(%s)^2", variable), true
	}

	// Match patterns like "sin(arg)", "cos(arg)", etc.
	// Also handle coefficient patterns like "2*sin(arg)" or "sin(arg)*3"

	type trigPattern struct {
		funcName   string
		resultFunc string
		sign       string // "" for positive, "-" for negative
	}

	patterns := []trigPattern{
		{"sin", "cos", "-"},
		{"cos", "sin", ""},
		{"sinh", "cosh", ""},
		{"cosh", "sinh", ""},
	}

	for _, p := range patterns {
		// Try direct match: sin(arg)
		if strings.HasPrefix(expr, p.funcName+"(") && strings.HasSuffix(expr, ")") {
			// Extract argument
			arg := expr[len(p.funcName)+1 : len(expr)-1]

			// Parse the affine argument
			affine, ok := detectAffineTrigArg(arg, variable)
			if !ok || affine.Scale == nil || affine.Scale.Sign() == 0 {
				continue
			}

			// Compute integral: result_func(arg) / scale
			var result string
			if affine.Scale.Cmp(big.NewRat(1, 1)) == 0 {
				// Scale is 1, no division needed
				result = fmt.Sprintf("%s%s(%s)", p.sign, p.resultFunc, arg)
			} else if affine.Scale.Cmp(big.NewRat(-1, 1)) == 0 {
				// Scale is -1, negate sign
				if p.sign == "-" {
					result = fmt.Sprintf("%s(%s)", p.resultFunc, arg)
				} else {
					result = fmt.Sprintf("-%s(%s)", p.resultFunc, arg)
				}
			} else {
				// General case: divide by scale
				scaleInv := new(big.Rat).Inv(affine.Scale)
				if p.sign == "-" {
					scaleInv.Neg(scaleInv)
				}
				result = fmt.Sprintf("(%s)*%s(%s)", scaleInv.RatString(), p.resultFunc, arg)
			}

			return result, true
		}

		// Try coefficient in front: c*sin(arg)
		if idx := strings.Index(expr, "*"+p.funcName+"("); idx > 0 {
			coeffPart := expr[:idx]
			rest := expr[idx+1:] // sin(arg)

			if strings.HasPrefix(rest, p.funcName+"(") && strings.HasSuffix(rest, ")") {
				arg := rest[len(p.funcName)+1 : len(rest)-1]

				affine, ok := detectAffineTrigArg(arg, variable)
				if !ok || affine.Scale == nil || affine.Scale.Sign() == 0 {
					continue
				}

				// Parse coefficient
				coeff, ok := new(big.Rat).SetString(strings.Trim(coeffPart, "() "))
				if !ok {
					continue
				}

				// Result: coeff * result_func(arg) / scale
				scaleInv := new(big.Rat).Inv(affine.Scale)
				finalCoeff := new(big.Rat).Mul(coeff, scaleInv)
				if p.sign == "-" {
					finalCoeff.Neg(finalCoeff)
				}

				var result string
				if finalCoeff.Cmp(big.NewRat(1, 1)) == 0 {
					result = fmt.Sprintf("%s(%s)", p.resultFunc, arg)
				} else if finalCoeff.Cmp(big.NewRat(-1, 1)) == 0 {
					result = fmt.Sprintf("-%s(%s)", p.resultFunc, arg)
				} else {
					result = fmt.Sprintf("(%s)*%s(%s)", finalCoeff.RatString(), p.resultFunc, arg)
				}

				return result, true
			}
		}
	}

	return "", false
}

// tryIntegrateTrigDecomposed attempts to integrate (a*sin + b*cos)/(c + d*sin)
// using algebraic decomposition before Weierstrass substitution.
// Returns (result, true) if successful, ("", false) otherwise.
func tryIntegrateTrigDecomposed(expr string, variable string, tracer Tracer) (string, bool) {
	// Check if this is a division expression
	if !strings.Contains(expr, "/") {
		return "", false
	}

	// Try to split into numerator and denominator
	// Handle parenthesized expressions like (2*sin(x)-3*cos(x))/(5+4*sin(x))
	numExpr, denExpr, ok := splitFraction(expr)
	if !ok {
		return "", false
	}

	// Try to decompose
	A, denStr, B, K, ok := TryTrigDecomposition(numExpr, denExpr, variable)
	if !ok {
		return TrySymbolicTrigDecomposition(numExpr, denExpr, variable)
	}

	tracer.AddStep("Trig Decomposition", "Decomposed into A*x + B*log(den) + K*∫(1/den)",
		fmt.Sprintf("A=%s, B=%s, K=%s", A.RatString(), B.RatString(), K.RatString()))

	// Build the result: A*x + B*log|den| + K*∫(1/den)dx
	var parts []string

	// Part 1: A*x (polynomial part)
	if A.Sign() != 0 {
		if A.Cmp(big.NewRat(1, 1)) == 0 {
			parts = append(parts, variable)
		} else if A.Cmp(big.NewRat(-1, 1)) == 0 {
			parts = append(parts, "-"+variable)
		} else {
			parts = append(parts, fmt.Sprintf("(%s)*%s", A.RatString(), variable))
		}
	}

	// Part 2: B*log|den| (logarithmic part)
	if B.Sign() != 0 {
		logArg := denStr
		if B.Cmp(big.NewRat(1, 1)) == 0 {
			parts = append(parts, fmt.Sprintf("log(%s)", logArg))
		} else if B.Cmp(big.NewRat(-1, 1)) == 0 {
			parts = append(parts, fmt.Sprintf("-log(%s)", logArg))
		} else {
			parts = append(parts, fmt.Sprintf("(%s)*log(%s)", B.RatString(), logArg))
		}
	}

	// Part 3: K*∫(1/den)dx (remainder integral)
	if K.Sign() != 0 {
		// Integrate 1/den using the standard path
		remainderExpr := fmt.Sprintf("1/(%s)", denStr)
		remainderResult, err := integrateWithoutDecomp(remainderExpr, variable, tracer)
		if err != nil {
			return "", false
		}

		// Scale by K
		if K.Cmp(big.NewRat(1, 1)) == 0 {
			parts = append(parts, remainderResult)
		} else if K.Cmp(big.NewRat(-1, 1)) == 0 {
			// Negate the result
			if strings.HasPrefix(remainderResult, "-") {
				parts = append(parts, remainderResult[1:])
			} else {
				parts = append(parts, "-"+remainderResult)
			}
		} else {
			parts = append(parts, fmt.Sprintf("(%s)*(%s)", K.RatString(), remainderResult))
		}
	}

	if len(parts) == 0 {
		return "0", true
	}

	return strings.Join(parts, " + "), true
}

// (postprocessing helpers moved to integrate_string_postprocess.go)

// substituteTanHalfGenerator replaces the symbol named generator (the Weierstrass generator
// t = tan(trigArg/2) that the trig rewrite adjoined to the tower) with tan(trigArg/2). It is applied
// after trig integration to convert results back to human-readable form.
//
// Only THAT symbol is replaced. The former substituteTanHalfAngle replaced every symbol named t, so
// a user parameter t (t/(2+cos(x))) was captured and became tan(x/2) (Ferratica-oxmgk). An
// empty generator replaces nothing.
func substituteTanHalfGenerator(s string, variable string, trigArg string, generator string) string {
	generator = strings.TrimSpace(generator)
	if generator == "" || !strings.Contains(s, generator) {
		return s
	}
	parsed, errs := parser.Parse(strings.TrimSpace(s))
	if len(errs) > 0 || parsed == nil {
		return s
	}

	var argExpr ast.Expr = ast.NewVariable(variable)
	if trigArg != "" && trigArg != variable {
		if argParsed, argErrs := parser.Parse(strings.TrimSpace(trigArg)); len(argErrs) == 0 && argParsed != nil {
			argExpr = argParsed
		}
	}
	tanHalf := ast.NewCall("tan", ast.NewDiv(argExpr, ast.NewNumberLiteral(big.NewRat(2, 1))))

	rewritten, changed := substituteSymbolInExpr(parsed, generator, tanHalf)
	if !changed {
		return s
	}
	return formatExpr(rewritten)
}

// simplifyTanHalfAngle applies trigonometric identities to rewrite tan(x/2) rational forms
// into combinations of cos(x) and sin(x), and removes constant offsets.
// Without this pass, integrals like ∫sin(x) dx appear as -2/(tan(x/2)^2+1) instead of -cos(x).
//
// "Removes constant offsets" is the point and the hazard: 2/(1+tan(x/2)^2) is 1+cos(x), not cos(x),
// so a result of this pass is a value only up to an additive constant, i.e. an ANTIDERIVATIVE
// display. FinalizeOutput therefore keeps it only after the exactness check (acceptStringRewrite):
// for simplify, diff and the like (PreserveAdditiveConstants) it must be exactly equal, and then
// the offset-removing collapse is refused (Ferratica-oxmgk).
func simplifyTanHalfAngle(s, variable string) string {
	if variable == "" {
		return s
	}
	trimmed := strings.TrimSpace(s)
	if trimmed == "" || (!strings.Contains(trimmed, "tan(") && !strings.Contains(trimmed, "arctan(")) {
		return s
	}
	parsed, errs := parser.Parse(trimmed)
	if len(errs) > 0 || parsed == nil {
		return s
	}

	terms := make([]tanHalfSignedTerm, 0, 8)
	collectTanHalfTopLevelTerms(parsed, false, &terms)
	if len(terms) == 0 {
		return s
	}

	changed := false
	for i := range terms {
		rewritten, ok := rewriteTanHalfTopLevelTerm(terms[i].expr, variable)
		if ok && rewritten != nil {
			terms[i].expr = rewritten
			changed = true
		}
	}
	if !changed {
		return s
	}

	rebuilt := rebuildTanHalfTopLevelTerms(terms)
	if rebuilt == nil {
		return s
	}
	return formatExpr(simplifyOutputAST(rebuilt, variable))
}

func collectTanHalfTopLevelTerms(expr ast.Expr, neg bool, out *[]tanHalfSignedTerm) {
	if expr == nil {
		return
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		collectTanHalfTopLevelTerms(u.Expr, !neg, out)
		return
	}
	if b, ok := expr.(*ast.BinaryExpr); ok {
		switch b.Op {
		case ast.BinaryAdd:
			collectTanHalfTopLevelTerms(b.Left, neg, out)
			collectTanHalfTopLevelTerms(b.Right, neg, out)
			return
		case ast.BinarySub:
			collectTanHalfTopLevelTerms(b.Left, neg, out)
			collectTanHalfTopLevelTerms(b.Right, !neg, out)
			return
		}
	}
	*out = append(*out, tanHalfSignedTerm{neg: neg, expr: expr})
}

func rebuildTanHalfTopLevelTerms(terms []tanHalfSignedTerm) ast.Expr {
	if len(terms) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	var out ast.Expr
	for i, t := range terms {
		if t.expr == nil {
			continue
		}
		if i == 0 {
			if t.neg {
				out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t.expr}
			} else {
				out = t.expr
			}
			continue
		}
		if t.neg {
			out = &ast.BinaryExpr{Op: ast.BinarySub, Left: out, Right: t.expr}
		} else {
			out = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: out, Right: t.expr}
		}
	}
	if out == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	return out
}

func rewriteTanHalfTopLevelTerm(term ast.Expr, variable string) (ast.Expr, bool) {
	if term == nil || variable == "" {
		return nil, false
	}
	if rewritten, ok := collapseTwoOverTanHalfSquareToCos(term, variable); ok {
		return rewritten, true
	}
	if allowUnsafeArctanTanCollapse() {
		if rewritten, ok := collapseArctanTanTopLevel(term, variable); ok {
			return rewritten, true
		}
	}
	return nil, false
}

func collapseTwoOverTanHalfSquareToCos(term ast.Expr, variable string) (ast.Expr, bool) {
	sign, den, ok := signedTwoOverDenominator(term)
	if !ok || den == nil {
		return nil, false
	}
	tanCall, ok := tanCallFromOnePlusTanSquare(den)
	if !ok || tanCall == nil {
		return nil, false
	}
	arg, ok := tanHalfToFullArg(tanCall)
	if !ok || arg == nil || !sameExprAST(arg, ast.NewVariable(variable)) {
		return nil, false
	}

	cos := ast.NewCall("cos", arg)
	if sign < 0 {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cos}, true
	}
	return cos, true
}

func signedTwoOverDenominator(expr ast.Expr) (int, ast.Expr, bool) {
	if expr == nil {
		return 0, nil, false
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		sign, den, ok := signedTwoOverDenominator(u.Expr)
		if !ok {
			return 0, nil, false
		}
		return -sign, den, true
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b.Op == ast.BinaryDiv {
		if s, ok := signedTwoLiteral(b.Left); ok {
			return s, b.Right, true
		}
	}
	return 0, nil, false
}

func signedTwoLiteral(expr ast.Expr) (int, bool) {
	if expr == nil {
		return 0, false
	}
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		if s, ok := signedTwoLiteral(u.Expr); ok {
			return -s, true
		}
	}
	r, ok := asRat(expr)
	if !ok {
		return 0, false
	}
	switch r.Cmp(big.NewRat(2, 1)) {
	case 0:
		return 1, true
	}
	if r.Cmp(big.NewRat(-2, 1)) == 0 {
		return -1, true
	}
	return 0, false
}

func collapseArctanTanTopLevel(term ast.Expr, variable string) (ast.Expr, bool) {
	if term == nil || variable == "" {
		return nil, false
	}
	sign := 1
	expr := term
	if u, ok := expr.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		sign = -1
		expr = u.Expr
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || call.Callee.Name != "arctan" || len(call.Args) != 1 {
		return nil, false
	}
	argSign := 1
	arg := call.Args[0]
	if u, ok := arg.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		argSign = -1
		arg = u.Expr
	}
	tanCall, ok := arg.(*ast.CallExpr)
	if !ok || !outputASTIsTanCall(tanCall) || len(tanCall.Args) != 1 {
		return nil, false
	}
	target := tanCall.Args[0]
	if !sameExprAST(target, ast.NewVariable(variable)) {
		half1 := ast.NewDiv(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(2, 1)))
		half2 := ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 2)), ast.NewVariable(variable))
		half3 := ast.NewMul(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(1, 2)))
		if !sameExprAST(target, half1) && !sameExprAST(target, half2) && !sameExprAST(target, half3) {
			return nil, false
		}
	}

	totalSign := sign * argSign
	if totalSign < 0 {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: target}, true
	}
	return target, true
}
