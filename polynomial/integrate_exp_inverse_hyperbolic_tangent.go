package polynomial

// Exponentials of inverse hyperbolic tangents (RUBI 7.3.4, 7.4.3):
//
//	e^atanh(a*x)*x^4,   (c-a*c*x)^3/(e^(3*atanh(a*x))*x^3),   e^(2*acoth(a*x))/x.
//
// THEOREM. On the cut plane arctanh z = (1/2)*ln((1+z)/(1-z)) (NIST Handbook 4.37.24, for z off (-inf,-1] and [1,inf)),
// and there ln((1+z)/(1-z)) = ln(1+z) - ln(1-z): for z off the real axis 1+z and 1-z lie in opposite half planes and
// arg(1+z) - arg(1-z) is the angle subtended at z by the segment [-1, 1], below pi in size. So for a rational k
//
//	exp(k*arctanh z) = (1+z)^(k/2) * (1-z)^(-k/2)
//
// with principal powers, as analytic functions on the cut plane. With arccoth z = arctanh(1/z) (NIST Handbook 4.37.9)
// the same holds with 1/z for z. The integrand is then algebraic, which is what it was all along: the field builder
// reads arctanh as a logarithm and refuses exp(log(R)/2) as "algebraically dependent" on that logarithm.
//
// DOMAIN. The identity is on the cut plane, the domain of 4.37.24, and an antiderivative of the right side continues
// the integrand on BOTH sides of a cut (4.37.25 gives the two values). ON the ray z > 1 itself, where arctanh has no
// single value, cmplx.Atanh and this code's evaluators take the upper side and the right side takes the lower one: for
// odd k they differ there by a factor -1, as RUBI's reference answers do, and as the substitution of
// integrate_inverse_trig_substitution.go does on the cut of arcsin. The outcome records this assumption.
//
// Only an exponent that depends on the variable is rewritten: exp(atanh(a)) is a constant the field builder can
// hold as it is, and a symbolic k stays a transcendental monomial.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// integrateByRewritingExpOfInverseHyperbolicTangent integrates the algebraic form of an integrand with
// such an exponential through the pipeline; handled=false when it has none.
func integrateByRewritingExpOfInverseHyperbolicTangent(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, nil, false
	}
	text := strings.TrimSpace(formatExpr(parsed))
	rewrittenAST := rewriteExpOfInverseHyperbolicTangent(parsed, variable)
	if strings.TrimSpace(formatExpr(rewrittenAST)) == text {
		return nil, nil, false
	}
	// sqrt(1+x)/sqrt(1-x)*(1+x)^(1/2)*sin(x) is (1+x)*sin(x)/sqrt(1-x): z^r*z^s = z^(r+s) for principal powers.
	merged := mergeSameBaseFactors(rewrittenAST)
	// A symbolic power of a quadratic that is a constant multiple of the two linear bases: one Appell F1 with a
	// locally constant unit (integrate_exp_atanh_binomial_units.go), where the pipeline grinds in the Risch DE.
	if ans, ok := expAtanhBinomialUnitAnswer(merged, variable); ok {
		if ver := verifyHypergeometricAnswerByComplexAD(expr, ans, variable); ver.Certifies() {
			var user Tracer
			if len(tracers) > 0 {
				user = tracers[0]
			}
			reason := "exp(k*atanh(u)) = (1+u)^(k/2)*(1-u)^(-k/2) (NIST Handbook 4.37.24), a symbolic power of a quadratic written as a locally constant unit times the powers of its two linear factors (Corless-Jeffrey 1996), and the product of two linear binomials integrated by Appell F1 (NIST Handbook 16.13.1); checked against the original integrand."
			outcome := sfbpOutcome(expr, variable, opts, user, ans, ver, "exp-atanh-binomial-unit", "Exponential of atanh beside a Symbolic Binomial Power", reason)
			recordExpOfArctanhDomain(outcome)
			return outcome, nil, true
		}
	}
	if outcome, err, handled := integrateWithMobiusPowerUnit(merged, expr, variable, opts, tracers...); handled {
		recordExpOfArctanhDomain(outcome)
		return outcome, err, true
	}
	outcome, err := integrateExprPipeline(strings.TrimSpace(formatExpr(merged)), variable, opts, tracers...)
	if outcome != nil {
		outcome.Expr = expr
		recordExpOfArctanhDomain(outcome)
	}
	return outcome, err, true
}

// recordExpOfArctanhDomain states the domain of the rewrite on the outcome (see the file comment).
func recordExpOfArctanhDomain(outcome *IntegrationOutcome) {
	if outcome == nil {
		return
	}
	outcome.Assumptions = append(outcome.Assumptions, IntegrationAssumption{
		Kind: "domain",
		Text: "exp(k*atanh(u)) was read as (1+u)^(k/2)*(1-u)^(-k/2), an identity off the cuts of atanh (NIST Handbook 4.37.24); on the ray u > 1 the answer continues the integrand from below",
	})
}

// mergeSameBaseFactors writes a product with one factor per distinct base and the sum of its exponents, numerator
// over denominator. Anything itsFactors does not read is returned as it is.
func mergeSameBaseFactors(e ast.Expr) ast.Expr {
	coef, facs, order, ok := itsFactors(e)
	if !ok {
		return e
	}
	numerator := ast.Expr(nil)
	denominator := ast.Expr(nil)
	attach := func(dst *ast.Expr, factor ast.Expr) {
		if *dst == nil {
			*dst = factor
		} else {
			*dst = ast.NewMul(*dst, factor)
		}
	}
	power := func(base ast.Expr, exp *big.Rat) ast.Expr {
		switch {
		case exp.Cmp(big.NewRat(1, 1)) == 0:
			return cloneExprAST(base)
		case exp.Cmp(big.NewRat(1, 2)) == 0:
			return ast.NewCall("sqrt", cloneExprAST(base))
		}
		return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(new(big.Rat).Set(exp)))
	}
	for _, key := range order {
		f := facs[key]
		switch f.exp.Sign() {
		case 1:
			attach(&numerator, power(f.base, f.exp))
		case -1:
			attach(&denominator, power(f.base, new(big.Rat).Neg(f.exp)))
		}
	}
	if coef.Cmp(big.NewRat(1, 1)) != 0 || numerator == nil {
		c := ast.Expr(ast.NewNumberLiteral(coef))
		if numerator != nil {
			c = ast.NewMul(c, numerator)
		}
		numerator = c
	}
	if denominator == nil {
		return numerator
	}
	return ast.NewDiv(numerator, denominator)
}

// integrateWithMobiusPowerUnit handles a factor (A + B/x)^p with a symbolic exponent p next to an affine factor
// l proportional to A*x + B:
//
//	e^atanh(a*x)*(c-c/(a*x))^p = sqrt(1+a*x)/sqrt(1-a*x)*(c-c/(a*x))^p.
//
// With kappa = (A+B/x)^p * l^(-p) * x^p, D(kappa) = 0: its logarithmic derivative is p times
// D((A*x+B)/x)/((A*x+B)/x) - D(l)/l + 1/x = 0, since A*x+B and l are proportional. So kappa is locally constant
// (Bronstein, Symbolic Integration I, Lemma 3.3.2 on each interval), and the integrand is K*l^p*x^(-p) times the
// other factors, for a constant symbol K: products of affine powers. The answer is written back with K = kappa and
// checked against the original integrand. handled=false leaves the integrand to the pipeline.
func integrateWithMobiusPowerUnit(merged ast.Expr, expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error, bool) {
	_, facs, order, ok := itsFactors(merged)
	if !ok {
		return nil, nil, false
	}
	x := ast.NewVar(variable)
	for _, key := range order {
		f := facs[key]
		pow, isPow := f.base.(*ast.BinaryExpr)
		if !isPow || pow.Op != ast.BinaryPow || f.exp.Cmp(big.NewRat(1, 1)) != 0 || containsVariable(pow.Right, variable) {
			continue
		}
		if _, numeric := extractSimpleRationalLiteral(pow.Right); numeric {
			continue
		}
		// x*(A + B/x) in lowest terms, since its derivative is read for x-freeness.
		tidyLinear, okT := itsTidy(ast.NewMul(cloneExprAST(x), cloneExprAST(pow.Left)), variable, nil)
		if !okT {
			continue
		}
		linear, perr := parseStandaloneExpr(tidyLinear)
		if perr != nil || linear == nil {
			continue
		}
		slope, offset, affine := invTrigAffine(linear, variable)
		if !affine || offset == nil {
			continue
		}
		for _, otherKey := range order {
			other := facs[otherKey]
			if otherKey == key || !containsVariable(other.base, variable) {
				continue
			}
			otherSlope, otherOffset, otherAffine := invTrigAffine(other.base, variable)
			if !otherAffine || otherOffset == nil {
				continue
			}
			check := ast.NewSub(ast.NewMul(cloneExprAST(slope), cloneExprAST(otherOffset)), ast.NewMul(cloneExprAST(offset), cloneExprAST(otherSlope)))
			if !radicalStringIsZero(strings.TrimSpace(formatExpr(check))) {
				continue
			}
			return integrateMobiusPowerImage(merged, f.base, pow, other, expr, variable, opts, tracers...)
		}
	}
	return nil, nil, false
}

// integrateMobiusPowerImage integrates K * x^(-p) * l^(p+q) * (the other factors) and writes K back.
func integrateMobiusPowerImage(merged, factor ast.Expr, pow *ast.BinaryExpr, l *itsFactor, expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error, bool) {
	coef, facs, order, ok := itsFactors(merged)
	if !ok {
		return nil, nil, false
	}
	kVar := freshVariableName("K", merged)
	lKey := strings.TrimSpace(formatExpr(l.base))
	factorKey := strings.TrimSpace(formatExpr(factor))
	image := ast.Expr(ast.NewMul(ast.NewNumberLiteral(coef), ast.NewVar(kVar)))
	x := ast.NewVar(variable)
	p := cloneExprAST(pow.Right)
	image = ast.NewMul(image, ast.NewPower(cloneExprAST(x), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(p)}))
	for _, key := range order {
		f := facs[key]
		switch key {
		case factorKey:
		case lKey:
			exponent := ast.NewAdd(cloneExprAST(p), ast.NewNumberLiteral(new(big.Rat).Set(f.exp)))
			image = ast.NewMul(image, ast.NewPower(cloneExprAST(f.base), exponent))
		default:
			image = ast.NewMul(image, ast.NewPower(cloneExprAST(f.base), ast.NewNumberLiteral(new(big.Rat).Set(f.exp))))
		}
	}
	inner := *opts
	inner.Params = append(append([]string(nil), opts.Params...), kVar)
	outcome, err := integrateExprPipeline(strings.TrimSpace(formatExpr(image)), variable, &inner, tracers...)
	if err != nil || outcome == nil || strings.TrimSpace(outcome.Formatted) == "" || outcomeHasNoAntiderivative(outcome) {
		return nil, nil, false
	}
	answerAST, perrs := parser.Parse(outcome.Formatted)
	if len(perrs) > 0 || answerAST == nil {
		return nil, nil, false
	}
	kappa := ast.NewMul(
		cloneExprAST(factor),
		ast.NewMul(
			ast.NewPower(cloneExprAST(l.base), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(p)}),
			ast.NewPower(cloneExprAST(x), cloneExprAST(p))))
	answer := strings.TrimSpace(formatExpr(substituteSymbolAST(answerAST, kVar, kappa)))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, nil, false
	}
	outcome.Expr = expr
	outcome.Formatted = answer
	if outcome.Certificate != nil {
		outcome.Certificate.Verified = ver.Certifies()
		outcome.Certificate.Verification = ver
	}
	return outcome, nil, true
}

// rewriteExpOfInverseHyperbolicTangent applies the theorem to every exp(k*atanh(u)) and e^(k*atanh(u))
// of expr with u depending on variable, and to the same with acoth.
func rewriteExpOfInverseHyperbolicTangent(expr ast.Expr, variable string) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteExpOfInverseHyperbolicTangent(a, variable)
		}
		if strings.EqualFold(e.Callee.Name, "exp") && len(args) == 1 {
			if out, ok := expOfInverseHyperbolicTangent(args[0], variable); ok {
				return out
			}
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := rewriteExpOfInverseHyperbolicTangent(e.Left, variable)
		right := rewriteExpOfInverseHyperbolicTangent(e.Right, variable)
		if e.Op == ast.BinaryPow && isEulerSymbolExpr(left) {
			if out, ok := expOfInverseHyperbolicTangent(right, variable); ok {
				return out
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteExpOfInverseHyperbolicTangent(e.Expr, variable)}
	}
	return expr
}

// expOfInverseHyperbolicTangent writes exp(exponent) algebraically when exponent = k*atanh(u) or
// k*acoth(u) with k a nonzero rational and u depending on variable.
func expOfInverseHyperbolicTangent(exponent ast.Expr, variable string) (ast.Expr, bool) {
	k, u, ok := rationalMultipleOfInverseHyperbolicTangent(exponent)
	if !ok || k.Sign() == 0 || !containsVariable(u, variable) {
		return nil, false
	}
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	top := ast.Expr(ast.NewAdd(one(), cloneExprAST(u)))
	bottom := ast.Expr(ast.NewSub(one(), cloneExprAST(u)))
	h := new(big.Rat).Quo(k, big.NewRat(2, 1))
	if h.Sign() < 0 {
		top, bottom = bottom, top
		h.Neg(h)
	}
	power := func(base ast.Expr) ast.Expr {
		switch {
		case h.Cmp(big.NewRat(1, 1)) == 0:
			return base
		case h.Cmp(big.NewRat(1, 2)) == 0:
			return ast.NewCall("sqrt", base)
		}
		return ast.NewPower(base, ast.NewNumberLiteral(new(big.Rat).Set(h)))
	}
	return ast.NewDiv(power(top), power(bottom)), true
}

// rationalMultipleOfInverseHyperbolicTangent reads exponent = k*atanh(u) or k*acoth(u), returning k and
// the atanh argument (1/u for acoth).
func rationalMultipleOfInverseHyperbolicTangent(exponent ast.Expr) (*big.Rat, ast.Expr, bool) {
	switch e := exponent.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return nil, nil, false
		}
		switch strings.ToLower(e.Callee.Name) {
		case "atanh", "arctanh", "artanh":
			return big.NewRat(1, 1), e.Args[0], true
		case "acoth", "arccoth", "arcoth":
			return big.NewRat(1, 1), ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(e.Args[0])), true
		}
	case *ast.UnaryExpr:
		if e != nil && e.Op == ast.UnaryMinus {
			if k, u, ok := rationalMultipleOfInverseHyperbolicTangent(e.Expr); ok {
				return new(big.Rat).Neg(k), u, true
			}
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryMul:
			if c, ok := extractNumericConstant(e.Left); ok {
				if k, u, okInner := rationalMultipleOfInverseHyperbolicTangent(e.Right); okInner {
					return new(big.Rat).Mul(c, k), u, true
				}
			}
			if c, ok := extractNumericConstant(e.Right); ok {
				if k, u, okInner := rationalMultipleOfInverseHyperbolicTangent(e.Left); okInner {
					return new(big.Rat).Mul(c, k), u, true
				}
			}
		case ast.BinaryDiv:
			if c, ok := extractNumericConstant(e.Right); ok && c.Sign() != 0 {
				if k, u, okInner := rationalMultipleOfInverseHyperbolicTangent(e.Left); okInner {
					return new(big.Rat).Quo(k, c), u, true
				}
			}
		}
	}
	return nil, nil, false
}
