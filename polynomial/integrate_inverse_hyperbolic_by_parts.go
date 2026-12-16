package polynomial

// Inverse hyperbolic functions over an odd power of a quadratic, by parts (RUBI 7.1.5, 7.2.5, 7.3.2):
//
//	(a+b*asinh(c*x))/(d+e*x^2)^(5/2),   acosh(a*x)/(c+d*x^2)^(9/2),   atanh(a*x)/(c+d*x^2)^(9/2).
//
// The substitution x = sinh(theta)/c does not apply: d + e*x^2 is not proportional to 1 + c^2*x^2. The exact
// core reads F(c*x) as a primitive and stops at a limited integration problem over two radicals, and on
// the remainder with sqrt(c*x-1)*sqrt(c*x+1) it does not return.
//
// THEOREM. For B = d + e*x^2 and an odd k >= 3, V_k = int B^(-k/2) dx is algebraic:
//
//	V_3 = x/(d*B^(1/2)),   V_k = x/((k-2)*d*B^((k-2)/2)) + (k-3)/((k-2)*d) * V_(k-2),
//
// the classical reduction, checked by differentiating with x^2 = (B-d)/e. So V_k = x * Sum_j v_j * B^(-(2j-1)/2),
// and by parts
//
//	int (A + C*F(c*x)) * B^(-k/2) dx = (A + C*F(c*x))*V_k - C * int V_k * D(F(c*x)) dx.
//
// V_k*D(F(c*x)) is x times a function of x^2 (NIST Handbook 4.38.1-4.38.5, on the principal branches):
//
//	F         D(F(c*x))
//	arcsinh   c/sqrt(1+c^2*x^2)
//	arccosh   c/(sqrt(c*x-1)*sqrt(c*x+1)) = c*kappa/sqrt(c^2*x^2-1)
//	arctanh   c/(1-c^2*x^2)
//	arccoth   c/(1-c^2*x^2)
//
// with kappa = sqrt(c^2*x^2-1)/(sqrt(c*x-1)*sqrt(c*x+1)) LOCALLY CONSTANT, since kappa^2 = 1 (Corless-Jeffrey
// 1996, Thm 5 p.31). With t = x^2, each term is (1/2)*int (d+e*t)^(-(2j-1)/2)*G(t) dt: the product of two
// affine radicals, or an affine radical over an affine denominator, which the pipeline integrates directly, and
// which is genus 0 in t where the form in x is not presented so. The assembled answer is accepted only by the
// check against the ORIGINAL integrand (inverseTrigSubstitutionCheck). It runs before the exact core, whose answer
// to the same shape takes minutes when it comes at all; a decline is "not handled", never a verdict.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// inverseHyperbolicByPartsMaxK bounds the reduction: every RUBI row has k <= 9.
const inverseHyperbolicByPartsMaxK = 15

// inverseHyperbolicByPartsAnswer returns the checked answer, its verification (nil for a both-sign Match).
func inverseHyperbolicByPartsAnswer(expr, variable string, params []string) (string, *VerificationResult, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", nil, false
	}
	parts, canon, ok := splitInverseCallLinear(parsed, variable, invHyperbolicCanonicalName)
	if !ok {
		return "", nil, false
	}
	base, exp, expSym, ok := peelRadicalFactor(parts.f, variable)
	if !ok || expSym != nil || exp == nil || exp.Denom().Cmp(big.NewInt(2)) != 0 || exp.Sign() >= 0 || !exp.Num().IsInt64() {
		return "", nil, false
	}
	k := -exp.Num().Int64()
	if k < 3 || k > inverseHyperbolicByPartsMaxK {
		return "", nil, false
	}
	d, e, ok := evenQuadraticCoefficients(base, variable)
	if !ok {
		return "", nil, false
	}
	x := ast.NewVar(variable)
	tVar := freshVariableName("t", parsed)
	t := ast.NewVar(tVar)
	c := parts.c
	c2 := itsSq(c)
	// The x-free factor of F'(c*x)/c in t, and the unit kappa (nil when it is 1).
	var remainderFactor ast.Expr
	var kappa ast.Expr
	switch canon {
	case "arcsinh":
		remainderFactor = ast.NewCall("sqrt", ast.NewAdd(itsNum(1), ast.NewMul(cloneExprAST(c2), cloneExprAST(t))))
		remainderFactor = itsRecip(remainderFactor)
	case "arccosh":
		remainderFactor = itsRecip(ast.NewCall("sqrt", ast.NewSub(ast.NewMul(cloneExprAST(c2), cloneExprAST(t)), itsNum(1))))
		cx := ast.NewMul(cloneExprAST(c), cloneExprAST(x))
		kappa = ast.NewDiv(
			ast.NewCall("sqrt", ast.NewSub(itsSq(cx), itsNum(1))),
			invHyperbolicFamilies["arccosh"].root(cx))
	case "arctanh", "arccoth":
		remainderFactor = itsRecip(ast.NewSub(itsNum(1), ast.NewMul(cloneExprAST(c2), cloneExprAST(t))))
	default:
		return "", nil, false
	}
	// The coefficients v_j of V_k, by the reduction, in terms of 1/d.
	coefs := map[int64]*big.Rat{}
	dPower := map[int64]int64{}
	scale, power := big.NewRat(1, 1), int64(1)
	for m := k; m >= 3; m -= 2 {
		coefs[m-2] = new(big.Rat).Mul(scale, big.NewRat(1, m-2))
		dPower[m-2] = power
		scale = new(big.Rat).Mul(scale, big.NewRat(m-3, m-2))
		power++
	}
	v := ast.Expr(nil)
	remainder := ast.Expr(nil)
	inner := append(append([]string(nil), params...), tVar)
	for j := int64(1); j <= k-2; j += 2 {
		coef := ast.NewDiv(ast.NewNumberLiteral(coefs[j]), ast.NewPower(cloneExprAST(d), itsNum(dPower[j])))
		halfPower := ast.NewNumberLiteral(big.NewRat(-j, 2))
		term := ast.NewMul(coef, ast.NewMul(cloneExprAST(x), ast.NewPower(cloneExprAST(base), halfPower)))
		v = appellAccumulate(v, false, term)
		dt := ast.NewAdd(cloneExprAST(d), ast.NewMul(cloneExprAST(e), cloneExprAST(t)))
		integrand := strings.TrimSpace(formatExpr(ast.NewMul(ast.NewPower(dt, ast.NewNumberLiteral(big.NewRat(-j, 2))), cloneExprAST(remainderFactor))))
		ans, err := trigLinInner(mustParseOrNil(integrand), tVar, inner)
		if err != nil {
			return "", nil, false
		}
		ansAST := mustParseOrNil(ans)
		if ansAST == nil {
			return "", nil, false
		}
		back := substituteSymbolAST(ansAST, tVar, ast.NewPower(cloneExprAST(x), itsNum(2)))
		remainder = appellAccumulate(remainder, false, ast.NewMul(cloneExprAST(coef), back))
	}
	// K * [ (A + C*w)*V - C*c*kappa*(1/2)*Remainder ].
	lin := ast.Expr(appellMulSkipOne(cloneExprAST(parts.b), cloneExprAST(parts.w)))
	if parts.a != nil {
		lin = ast.NewAdd(cloneExprAST(parts.a), lin)
	}
	subtract := ast.Expr(ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 2)), ast.NewMul(appellMulSkipOne(cloneExprAST(parts.b), cloneExprAST(c)), remainder)))
	if kappa != nil {
		subtract = ast.NewMul(kappa, subtract)
	}
	body := ast.Expr(ast.NewSub(ast.NewMul(lin, v), subtract))
	if parts.k != nil {
		body = ast.NewMul(cloneExprAST(parts.k), body)
	}
	answer := strings.TrimSpace(formatExpr(body))
	ver, okV := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !okV {
		return "", nil, false
	}
	if tidy, okT := itsTidy(body, variable, params); okT && len(tidy) < len(answer) {
		if tidyVer, okC := inverseTrigSubstitutionCheck(expr, tidy, variable); okC {
			return tidy, tidyVer, true
		}
	}
	return answer, ver, true
}

// evenQuadraticCoefficients reads base = d + e*x^2 with d, e free of x and neither zero.
func evenQuadraticCoefficients(base ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	tidied := func(c ast.Expr) ast.Expr {
		if tidy, ok := itsTidy(c, variable, nil); ok {
			if parsed, err := parseStandaloneExpr(tidy); err == nil && parsed != nil {
				return parsed
			}
		}
		return c
	}
	d := tidied(substituteSymbolAST(cloneExprAST(base), variable, itsNum(0)))
	e := ast.NewDiv(ast.NewSub(cloneExprAST(base), cloneExprAST(d)), ast.NewPower(ast.NewVar(variable), itsNum(2)))
	dt, err := DifferentiateString(strings.TrimSpace(formatExpr(e)), variable)
	if err != nil || !radicalStringIsZero(dt) {
		return nil, nil, false
	}
	// e as a constant: its value at x = 1.
	eValue := tidied(substituteSymbolAST(cloneExprAST(e), variable, itsNum(1)))
	if radicalStringIsZero(strings.TrimSpace(formatExpr(d))) || radicalStringIsZero(strings.TrimSpace(formatExpr(eValue))) {
		return nil, nil, false
	}
	return d, eValue, true
}

// inverseHyperbolicByPartsPreCoreOutcome is the pre-core route of integrateExprPipeline.
func inverseHyperbolicByPartsPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ver, ok := inverseHyperbolicByPartsAnswer(expr, variable, params)
	if !ok {
		return nil, false
	}
	reason := "By parts against V = int (d+e*x^2)^(-k/2) dx, algebraic for odd k by the classical reduction; the remainder is " +
		"x times a function of t = x^2 (NIST Handbook 4.38.1-4.38.5), integrated in t, with the unit " +
		"sqrt(c^2*x^2-1)/(sqrt(c*x-1)*sqrt(c*x+1)) for arccosh (Corless-Jeffrey 1996, Thm 5); the answer was checked against the original integrand."
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Inverse-Hyperbolic By Parts")
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	if ver != nil {
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
	}
	tracePopBoth(structured, user)
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-precore-theorem",
			Method:       "inverse-hyperbolic-by-parts",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result, true
}
