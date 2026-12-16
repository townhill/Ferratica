package polynomial

// A half-integer power of an affine form times one exponential or hyperbolic function of an affine form:
//
//	sqrt(a+b*x)*cosh(x/2),   sinh(c+d*x)/(a+b*x)^(3/2),   (a+b*x)^(5/2)*exp(k*x).
//
// The images of RUBI 7.1.6 under the half-angle substitution have this shape. The exact core has no error
// function, and the Hypergeometric1F1 route reads a bare x^(n/2) only.
//
// THEOREM. Let v = alpha + beta*x and E = exp(k*x + phi), with beta, k nonzero constants, and q = k/beta, so
// E = exp(c)*exp(q*v) with c = phi - k*alpha/beta. For an odd n let J(n) = int v^(n/2)*E dx. Then
//
//	J(-1) = exp(c)/beta * sqrt(pi)/sqrt(q) * erfi(sqrt(q)*sqrt(v)),
//	J(n)  = v^(n/2)*E/k - n/(2*q) * J(n-2)                           for n >= 1,
//	J(n)  = v^(n/2+1)*E/(beta*(n/2+1)) - q/(n/2+1) * J(n+2)          for n <= -3,
//
// the first by s = sqrt(v), since int exp(q*s^2) ds = sqrt(pi)/(2*sqrt(q)) * erfi(sqrt(q)*s) (DLMF 7.2.1 with
// erfi z = -i*erf(i*z)), the others by parts. erfi(z)/z is an even entire function of z, so J(-1) depends on q
// and on v^(1/2) only, and no branch of sqrt(q) matters. For q = -r the same value is written
// sqrt(pi)/sqrt(r) * erf(sqrt(r)*sqrt(v)). sinh and cosh are (exp(u) -+ exp(-u))/2 (NIST Handbook 4.28.1-4.28.2).
// The answer is accepted only by the complex-AD certificate against the ORIGINAL integrand. A POST-FAILURE
// fallback, and it decides nothing: this is a special-function answer, and says nothing about elementarity.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// affineHalfPowerMaxOrder bounds |n| in the recurrence.
const affineHalfPowerMaxOrder = 31

// affineHalfPowerShape is C * v^(n/2) * G(u) with v and u affine, G in {exp, sinh, cosh}.
type affineHalfPowerShape struct {
	constant    ast.Expr
	v           ast.Expr
	alpha, beta ast.Expr
	n           int64
	fn          string
	k, phi      ast.Expr
}

// matchAffineHalfPowerExp reads the shape; ok=false is "not handled".
func matchAffineHalfPowerExp(parsed ast.Expr, variable string) (*affineHalfPowerShape, bool) {
	coef, facs, order, ok := itsFactors(parsed)
	if !ok {
		return nil, false
	}
	shape := &affineHalfPowerShape{}
	if coef.Cmp(big.NewRat(1, 1)) != 0 {
		shape.constant = ast.NewNumberLiteral(coef)
	}
	for _, key := range order {
		f := facs[key]
		if !containsVariable(f.base, variable) {
			factor := ast.Expr(ast.NewPower(cloneExprAST(f.base), ast.NewNumberLiteral(f.exp)))
			if shape.constant == nil {
				shape.constant = factor
			} else {
				shape.constant = ast.NewMul(shape.constant, factor)
			}
			continue
		}
		if call, isCall := f.base.(*ast.CallExpr); isCall && call.Callee != nil && len(call.Args) == 1 && shape.fn == "" &&
			f.exp.Cmp(big.NewRat(1, 1)) == 0 {
			name := strings.ToLower(call.Callee.Name)
			if name == "exp" || name == "sinh" || name == "cosh" {
				k, phi, affine := invTrigAffine(call.Args[0], variable)
				if !affine {
					return nil, false
				}
				shape.fn, shape.k, shape.phi = name, k, phi
				continue
			}
		}
		if shape.v != nil || f.exp.Denom().Cmp(big.NewInt(2)) != 0 || !f.exp.Num().IsInt64() {
			return nil, false
		}
		slope, offset, affine := invTrigAffine(f.base, variable)
		if !affine {
			return nil, false
		}
		shape.v, shape.alpha, shape.beta, shape.n = cloneExprAST(f.base), offset, slope, f.exp.Num().Int64()
	}
	if shape.v == nil || shape.fn == "" || shape.n > affineHalfPowerMaxOrder || shape.n < -affineHalfPowerMaxOrder {
		return nil, false
	}
	return shape, true
}

// halfPowerExpIntegral is J(n) for E = exp(sign*(k*x + phi)).
func (sh *affineHalfPowerShape) halfPowerExpIntegral(variable string, sign int64) ast.Expr {
	signed := func(e ast.Expr) ast.Expr {
		if sign < 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(e)}
		}
		return cloneExprAST(e)
	}
	// A negative numeric k flips which of erfi and erf carries the sign.
	kValue, kNumeric := extractNumericConstant(sh.k)
	positive := sign > 0
	if kNumeric && kValue.Sign() < 0 {
		positive = !positive
	}
	k := signed(sh.k)
	q := ast.Expr(ast.NewDiv(cloneExprAST(k), cloneExprAST(sh.beta)))
	exponent := ast.Expr(ast.NewMul(cloneExprAST(sh.k), ast.NewVar(variable)))
	if sh.phi != nil {
		exponent = ast.NewAdd(exponent, cloneExprAST(sh.phi))
	}
	e := ast.Expr(ast.NewCall("exp", signed(exponent)))
	power := func(n int64) ast.Expr {
		return ast.NewPower(cloneExprAST(sh.v), ast.NewNumberLiteral(big.NewRat(n, 2)))
	}
	// c = phi - k*alpha/beta, either term possibly absent.
	var c ast.Expr
	if sh.phi != nil {
		c = signed(sh.phi)
	}
	if sh.alpha != nil {
		shift := ast.NewDiv(ast.NewMul(cloneExprAST(k), cloneExprAST(sh.alpha)), cloneExprAST(sh.beta))
		if c == nil {
			c = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: shift}
		} else {
			c = ast.NewSub(c, shift)
		}
	}
	rootV := ast.NewCall("sqrt", cloneExprAST(sh.v))
	// r = q when erfi carries it, r = -q when erf does.
	r := cloneExprAST(q)
	fn := "erfi"
	if !positive {
		r = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(q)}
		fn = "erf"
	}
	rootR := ast.NewCall("sqrt", r)
	base := ast.Expr(ast.NewMul(
		ast.NewDiv(ast.NewCall("sqrt", ast.NewVar("pi")), ast.NewMul(cloneExprAST(sh.beta), rootR)),
		ast.NewCall(fn, ast.NewMul(cloneExprAST(rootR), rootV))))
	if c != nil {
		base = ast.NewMul(ast.NewCall("exp", c), base)
	}
	var j func(n int64) ast.Expr
	j = func(n int64) ast.Expr {
		switch {
		case n == -1:
			return cloneExprAST(base)
		case n >= 1:
			first := ast.NewDiv(ast.NewMul(power(n), cloneExprAST(e)), cloneExprAST(k))
			factor := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(n, 2)), cloneExprAST(q))
			return ast.NewSub(first, ast.NewMul(factor, j(n-2)))
		}
		h := ast.NewNumberLiteral(big.NewRat(n+2, 2))
		first := ast.NewDiv(ast.NewMul(power(n+2), cloneExprAST(e)), ast.NewMul(cloneExprAST(sh.beta), h))
		factor := ast.NewDiv(cloneExprAST(q), ast.NewNumberLiteral(big.NewRat(n+2, 2)))
		return ast.NewSub(first, ast.NewMul(factor, j(n+2)))
	}
	return j(sh.n)
}

// affineHalfPowerExpAnswer returns the certified answer.
func affineHalfPowerExpAnswer(expr, variable string) (string, *VerificationResult, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", nil, false
	}
	sh, ok := matchAffineHalfPowerExp(parsed, variable)
	if !ok {
		return "", nil, false
	}
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	var body ast.Expr
	switch sh.fn {
	case "exp":
		body = sh.halfPowerExpIntegral(variable, 1)
	case "sinh":
		body = ast.NewMul(half, ast.NewSub(sh.halfPowerExpIntegral(variable, 1), sh.halfPowerExpIntegral(variable, -1)))
	case "cosh":
		body = ast.NewMul(half, ast.NewAdd(sh.halfPowerExpIntegral(variable, 1), sh.halfPowerExpIntegral(variable, -1)))
	default:
		return "", nil, false
	}
	if sh.constant != nil {
		body = ast.NewMul(sh.constant, body)
	}
	answer := strings.TrimSpace(formatExpr(body))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return "", nil, false
	}
	if tidy, okT := itsTidy(body, variable, nil); okT && len(tidy) < len(answer) {
		if tidyVer := verifyHypergeometricAnswerByComplexAD(expr, tidy, variable); tidyVer.Certifies() {
			return tidy, tidyVer, true
		}
	}
	return answer, ver, true
}

// affineHalfPowerExpFallbackOutcome is the post-failure route of integrateExprPipeline.
func affineHalfPowerExpFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	// A proved verdict stays the outcome: the erf primitive agrees with the theorem rather than contradicting it.
	if outcomeProvesNonElementary(failed) {
		return nil, false
	}
	answer, ver, ok := affineHalfPowerExpAnswer(expr, variable)
	if !ok {
		return nil, false
	}
	reason := "A half-integer power of an affine form times an exponential of an affine form: by parts down to " +
		"int v^(-1/2)*exp(q*v) dv = sqrt(pi)/sqrt(q)*erfi(sqrt(q)*sqrt(v)) (DLMF 7.2.1); certified by branch-aware complex AD. " +
		"A special-function answer, which says nothing about elementarity."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Affine Half Power Times Exponential")
	traceAddStepBoth(structured, user, "Candidate", "Certified against the original integrand.", answer)
	appendServiceVerificationTrace(structured, ver)
	if user != nil {
		appendServiceVerificationTrace(user, ver)
	}
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-special-function",
			Method:       "affine-half-power-exp",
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
