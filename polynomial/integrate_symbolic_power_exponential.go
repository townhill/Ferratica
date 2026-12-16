package polynomial

// A non-integer power of an affine function times exponentials of affine arguments, in incomplete Gamma functions
// (Ferratica-88iku; RUBI 6.2.1 rows x^(m+j)*cosh(a+b*x) and (c+d*x)^m*cosh(a+b*x), and their exp, sinh,
// sin and cos relatives in 2.3, 4.1.10, 4.2.10 and 6.1.1).
//
// integrate_symbolic_power_sinusoid.go has this theorem for one sin or cos and is reachable only as the image of
// an inverse-trig substitution. This file states it for one exponential, reads the cofactor of the power as a sum
// of exponentials, and is a route of its own.
//
// READING. The integrand is u^p * W with u = alpha + beta*t, beta != 0, p free of t and not an integer literal,
// and W a sum of modes c*K*exp(kappa*t + phi), read by gtReader (integrate_gaussian_trig_image.go) through
//
//	sinh(q) = (exp(q) - exp(-q))/2,  cosh(q) = (exp(q) + exp(-q))/2      (NIST Handbook 4.28.1, 4.28.2)
//	sin(q) = (exp(i*q) - exp(-i*q))/(2i),  cos(q) = (exp(i*q) + exp(-i*q))/2          (4.14.1, 4.14.2)
//	a^g = exp(g*log(a)) for a free of t                                                      (4.2.26)
//
// each an identity of values. Integer powers of u among the factors are absorbed into p.
//
// THEOREM. Let kappa != 0, mu = kappa/beta, delta = phi - mu*alpha (so kappa*t + phi = mu*u + delta) and
// z = -mu*u. Then
//
//	G = (1/kappa) * exp(delta) * u^p * z^(-p) * Gamma(p+1, z)      has      D_t G = u^p * exp(kappa*t + phi).
//
// Proof. d/dz Gamma(a, z) = -z^(a-1)*e^(-z) (NIST Handbook 8.8.13) and dz/dt = -kappa give
// D_t Gamma(p+1, z) = kappa * z^p * exp(mu*u). The factor u^p*z^(-p) is locally constant: its logarithmic
// derivative is p*beta/u - p*beta/u = 0 (Corless-Jeffrey 1996, the factor exp(2*pi*i*w*K)). It is kept in the
// answer, so the formula holds on every branch of the two powers. QED.
// A mode with kappa = 0 is the power rule, exp(phi)*u^(p+1)/(beta*(p+1)).
//
// SCOPE. An integer p belongs to the core and to the Ei routes. A coefficient that vanishes only for special
// parameter values is treated as nonzero; the caller certifies the candidate against the ORIGINAL integrand, so a
// wrong reading is a decline, never an answer. An incomplete-Gamma answer is a special-function antiderivative,
// not a proof that no elementary one exists.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const speMethod = "symbolic-power-exponential"

// speFactor is one factor of a product; inverse marks a denominator.
type speFactor struct {
	e       ast.Expr
	inverse bool
}

// speFactors flattens products, quotients and unary minus.
func speFactors(e ast.Expr, inverse bool, out []speFactor) []speFactor {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return speFactors(n.Expr, inverse, append(out, speFactor{egNum(-1), false}))
		}
		if n.Op == ast.UnaryPlus {
			return speFactors(n.Expr, inverse, out)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return speFactors(n.Right, inverse, speFactors(n.Left, inverse, out))
		case ast.BinaryDiv:
			return speFactors(n.Right, !inverse, speFactors(n.Left, inverse, out))
		}
	}
	return append(out, speFactor{e, inverse})
}

// spePowerOf reads f as base^exponent with the variable in the base only; a bare factor has exponent 1.
func spePowerOf(f speFactor, variable string) (base, exponent ast.Expr, ok bool) {
	if !containsVariable(f.e, variable) {
		return nil, nil, false
	}
	base, exponent = f.e, egNum(1)
	if pow, isPow := f.e.(*ast.BinaryExpr); isPow && pow.Op == ast.BinaryPow {
		if containsVariable(pow.Right, variable) {
			return nil, nil, false
		}
		base, exponent = pow.Left, cloneExprAST(pow.Right)
	}
	if f.inverse {
		exponent = egNeg(exponent)
	}
	return base, exponent, true
}

// speReciprocalExponential writes 1/e as an exponential in the numerator when e is exp(g) or B^g with B free of
// the variable: 1/exp(g) = exp(-g), and 1/B^g = B^(-g) because B^g is exp(g*log B) with the one principal log B
// (NIST Handbook 4.2.26, 4.2.32). Both are identities of values for every complex g, with no branch condition.
// An integer power goes through: 1/E^k = (1/E)^k for an integer literal k. ok=false for any other factor (a
// denominator such as cosh(g) is not one exponential).
func speReciprocalExponential(e ast.Expr, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
			return egCall("exp", egNeg(cloneExprAST(n.Args[0]))), true
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return nil, false
		}
		if !containsVariable(n.Left, variable) && containsVariable(n.Right, variable) {
			return ast.NewPower(cloneExprAST(n.Left), egNeg(cloneExprAST(n.Right))), true
		}
		if speIsIntegerLiteral(n.Right) {
			if inner, ok := speReciprocalExponential(n.Left, variable); ok {
				return ast.NewPower(inner, cloneExprAST(n.Right)), true
			}
		}
	}
	return nil, false
}

func speIsIntegerLiteral(e ast.Expr) bool {
	r, numeric := evalNumericRationalConstant(e)
	return numeric && r != nil && r.IsInt()
}

// speSplit writes e as base^p * cofactor: the base is the one of the first power whose exponent is not an integer
// literal, p collects every power of that base, and the cofactor is the product of the other factors.
func speSplit(e ast.Expr, variable string) (base, p, cofactor ast.Expr, ok bool) {
	factors := speFactors(e, false, nil)
	for i, f := range factors {
		if rewritten, ok := speTangentReciprocal(f, variable); ok {
			factors[i] = speFactor{rewritten, false}
			continue
		}
		if !f.inverse {
			continue
		}
		if flipped, ok := speReciprocalExponential(f.e, variable); ok {
			factors[i] = speFactor{flipped, false}
		}
	}
	// C(q)^k/(c0 +- c0*T(q))^n = C(q)^(k-2n)*(1 -+ T(q))^n/c0^n, an identity of meromorphic functions
	// (integrate_trig_square_special_image.go, Ferratica-v0ocm): the quotient is then a sum of exponentials.
	factors = tsiCancelFactors(factors, variable)
	baseKey := ""
	for _, f := range factors {
		if b, exponent, isPow := spePowerOf(f, variable); isPow && !speIsIntegerLiteral(exponent) {
			base, baseKey = b, strings.TrimSpace(formatExpr(b))
			break
		}
	}
	if base == nil {
		return nil, nil, nil, false
	}
	cofactor = egNum(1)
	for _, f := range factors {
		if b, exponent, isPow := spePowerOf(f, variable); isPow && strings.TrimSpace(formatExpr(b)) == baseKey {
			if p == nil {
				p = exponent
			} else {
				p = egAdd(p, exponent)
			}
			continue
		}
		if f.inverse {
			cofactor = egDiv(cofactor, cloneExprAST(f.e))
		} else {
			cofactor = egMul(cofactor, cloneExprAST(f.e))
		}
	}
	if speIsIntegerLiteral(p) {
		return nil, nil, nil, false
	}
	return base, p, cofactor, true
}

// speTangentReciprocal rewrites a denominator factor (alpha + c*T(q))^k, k a positive integer literal and alpha free
// of x, as a numerator ((1 +- exp(-2*sigma*w))/(2*alpha))^k, sigma = +-1, when c is one of
//
//	T = tanh: c = sigma*alpha,    w = q,    sign +      T = coth: c = sigma*alpha,     w = q,    sign -
//	T = tan:  c = i*sigma*alpha,  w = i*q,  sign +      T = cot:  c = -i*sigma*alpha,  w = i*q,  sign -
//
// The hyperbolic rows are NIST Handbook 4.28.1-4.28.4 with coth = cosh/sinh (Ferratica-496b9):
//
//	1/(1+tanh q) = (1+exp(-2q))/2,  1/(1-tanh q) = (1+exp(2q))/2,
//	1/(1+coth q) = (1-exp(-2q))/2,  1/(1-coth q) = (1-exp(2q))/2.
//
// The circular rows are 4.14.1-4.14.4 and 4.14.7 (Ferratica-33fku): 1 + i*tan q = e^(iq)/cos q and
// 1 - i*cot q = -i*e^(iq)/sin q by 4.14.3, so
//
//	1/(1+i*tan q) = cos(q)*e^(-iq) = (1+exp(-2iq))/2,     1/(1-i*tan q) = (1+exp(2iq))/2,
//	1/(1-i*cot q) = i*sin(q)*e^(-iq) = (1-exp(-2iq))/2,   1/(1+i*cot q) = (1-exp(2iq))/2.
//
// All are identities of meromorphic functions. Other coefficients (a+b*tanh q, a+b*tan q with b != +-i*a) are not a
// finite sum of exponentials: declined. The coefficient tests compare c with sigma*alpha or +-i*sigma*alpha as
// written, so they never multiply two i's; a reading that needed i^2 = -1 declines.
func speTangentReciprocal(f speFactor, variable string) (ast.Expr, bool) {
	if !f.inverse || !containsVariable(f.e, variable) {
		return nil, false
	}
	base, k := f.e, int64(1)
	if pow, isPow := f.e.(*ast.BinaryExpr); isPow && pow.Op == ast.BinaryPow {
		r, numeric := evalNumericRationalConstant(pow.Right)
		if !numeric || r == nil || !r.IsInt() || r.Sign() <= 0 || !r.Num().IsInt64() || r.Num().Int64() > 8 {
			return nil, false
		}
		base, k = pow.Left, r.Num().Int64()
	}
	sum, ok := base.(*ast.BinaryExpr)
	if !ok || (sum.Op != ast.BinaryAdd && sum.Op != ast.BinarySub) {
		return nil, false
	}
	if containsVariable(sum.Left, variable) || !containsVariable(sum.Right, variable) {
		return nil, false
	}
	sign := int64(1)
	if sum.Op == ast.BinarySub {
		sign = -1
	}
	var call *ast.CallExpr
	alpha, coeff := cloneExprAST(sum.Left), egNum(sign)
	for _, g := range speFactors(sum.Right, false, nil) {
		c, isCall := g.e.(*ast.CallExpr)
		switch {
		case !containsVariable(g.e, variable):
			if g.inverse {
				coeff = egDiv(coeff, cloneExprAST(g.e))
			} else {
				coeff = egMul(coeff, cloneExprAST(g.e))
			}
		case isCall && !g.inverse && call == nil && c.Callee != nil && len(c.Args) == 1 && speTangentKind(c.Callee.Name) != "":
			call = c
		default:
			return nil, false
		}
	}
	if call == nil {
		return nil, false
	}
	kind := speTangentKind(call.Callee.Name)
	// unit*alpha is the coefficient c for sigma = 1: alpha for tanh and coth, i*alpha for tan, -i*alpha for cot.
	unit := egNum(1)
	switch kind {
	case "tan":
		unit = sfhImag()
	case "cot":
		unit = egNeg(sfhImag())
	}
	unitAlpha := func() ast.Expr { return egMul(cloneExprAST(unit), cloneExprAST(alpha)) }
	isZero := func(e ast.Expr) bool { return radicalStringIsZero(strings.TrimSpace(formatExpr(e))) }
	var sigma int64
	switch {
	case isZero(egSub(cloneExprAST(coeff), unitAlpha())):
		sigma = 1
	case isZero(egAdd(cloneExprAST(coeff), unitAlpha())):
		sigma = -1
	default:
		return nil, false
	}
	if isZero(alpha) {
		return nil, false
	}
	w := cloneExprAST(call.Args[0])
	if kind == "tan" || kind == "cot" {
		w = egMul(sfhImag(), w)
	}
	expo := egCall("exp", egMul(egNum(-2*sigma), w))
	var numerator ast.Expr
	if kind == "tanh" || kind == "tan" {
		numerator = egAdd(egNum(1), expo)
	} else {
		numerator = egSub(egNum(1), expo)
	}
	return egPowInt(egDiv(numerator, egMul(egNum(2), alpha)), k), true
}

// speTangentKind is the lower-case name of a tanh, coth, tan or cot callee, and "" for any other.
func speTangentKind(name string) string {
	switch lower := strings.ToLower(name); lower {
	case "tanh", "coth", "tan", "cot":
		return lower
	}
	return ""
}

// speScalar is a.ast() with a coefficient -1 written as a unary minus.
func speScalar(a gtScalar) ast.Expr {
	if a.expr != nil && a.rat.Cmp(big.NewRat(-1, 1)) == 0 {
		return egNeg(cloneExprAST(a.expr))
	}
	return a.ast()
}

// symbolicPowerExponentialAnswer is the theorem of the file comment summed over the modes of the cofactor, or
// ok=false when e is not of the shape or has no mode with kappa != 0.
func symbolicPowerExponentialAnswer(e ast.Expr, variable string) (string, bool) {
	text, gammaTerms := speAnswer(e, variable)
	return text, gammaTerms > 0
}

// speAnswer is the candidate and its number of incomplete-Gamma terms; zero terms is "not handled".
func speAnswer(e ast.Expr, variable string) (string, int) {
	u, p, cofactor, ok := speSplit(e, variable)
	if !ok {
		return "", 0
	}
	beta, alpha, ok := invTrigAffine(u, variable)
	if !ok {
		return "", 0
	}
	sum, ok := gtReader{t: variable, wide: true, phase: true}.modes(cofactor)
	if !ok {
		return "", 0
	}
	var answer ast.Expr
	gammaTerms := 0
	for _, m := range sum.list() {
		if !m.q[2].zero() || m.n != 0 {
			return "", 0
		}
		coefficient := egMul(m.c.ast(), m.K.ast())
		kappa, phi := speScalar(m.q[1]), speScalar(m.q[0])
		negKappa := speScalar(m.q[1].scale(big.NewRat(-1, 1)))
		if m.k.Sign() != 0 {
			kappa = egAdd(kappa, egMul(egRat(m.k), sfhImag()))
			negKappa = egAdd(negKappa, egMul(egRat(new(big.Rat).Neg(m.k)), sfhImag()))
		}
		var term ast.Expr
		if m.q[1].zero() && m.k.Sign() == 0 {
			onePlus := egAdd(cloneExprAST(p), egNum(1))
			term = egDiv(ast.NewPower(cloneExprAST(u), cloneExprAST(onePlus)), egMul(cloneExprAST(beta), onePlus))
			if !m.q[0].zero() {
				term = egMul(egCall("exp", phi), term)
			}
		} else {
			gammaTerms++
			mu := egDiv(cloneExprAST(kappa), cloneExprAST(beta))
			delta := egSub(phi, egMul(cloneExprAST(mu), spsOrZero(alpha)))
			z := egMul(egDiv(negKappa, cloneExprAST(beta)), cloneExprAST(u))
			term = egDiv(egNum(1), kappa)
			if delta = rewriteNeutralElements(delta); !egIsNum(delta, 0) {
				term = egMul(term, egCall("exp", delta))
			}
			term = egMul(term, ast.NewPower(cloneExprAST(u), cloneExprAST(p)))
			term = egMul(term, ast.NewPower(cloneExprAST(z), egNeg(cloneExprAST(p))))
			term = egMul(term, egCall("GAMMA", egAdd(cloneExprAST(p), egNum(1)), z))
		}
		term = egMul(coefficient, term)
		if answer == nil {
			answer = term
		} else {
			answer = egAdd(answer, term)
		}
	}
	if gammaTerms == 0 || answer == nil {
		return "", 0
	}
	text := strings.TrimSpace(formatExpr(answer))
	if parsed, errs := parser.Parse(text); len(errs) > 0 || parsed == nil {
		return "", 0
	}
	return text, gammaTerms
}

// speQuickShape: a power, and an exponential or a function the reader writes in exponentials.
func speQuickShape(expr string) bool {
	if !strings.Contains(expr, "^") {
		return false
	}
	lower := strings.ToLower(expr)
	for _, mark := range []string{"exp(", "sinh(", "cosh(", "sin(", "cos(", "^(", "tanh(", "coth(", "tan(", "cot("} {
		if strings.Contains(lower, mark) {
			return true
		}
	}
	return false
}

// speExponentDependsOnParameter: the exponent of the power has a nonzero derivative in one of its symbols. Such an
// integrand is elementary only when every mode has kappa = 0, which symbolicPowerExponentialAnswer declines.
func speExponentDependsOnParameter(parsed ast.Expr, variable string) bool {
	_, p, _, ok := speSplit(parsed, variable)
	if !ok {
		return false
	}
	text := strings.TrimSpace(formatExpr(p))
	for _, symbol := range extractSymbolicParams(p, variable) {
		if d, err := DifferentiateString(text, symbol); err == nil && !radicalStringIsZero(strings.TrimSpace(d)) {
			return true
		}
	}
	return false
}

// symbolicPowerExponentialPreCoreOutcome runs the route before the exact core when the exponent depends on a
// parameter and the cofactor has at least two exponentials: the core decides nothing there, and the routes between spend minutes on
// (c+d*x)^m*cos(a+b*x)^2*sin(a+b*x)^3 and (c+d*x)^m*(a+b*sin(e+f*x))^2 (RUBI 4.7.3, 4.1.10).
func symbolicPowerExponentialPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return speOutcome(expr, variable, nil, opts, user, true)
}

// symbolicPowerExponentialFallbackOutcome is the post-failure route of integrateExprPipeline, for the numeric
// non-integer exponents as well.
func symbolicPowerExponentialFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return speOutcome(expr, variable, failed, opts, user, false)
}

// speOutcome is the route. It is a leaf: it makes no inner request.
func speOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, preCore bool) (*IntegrationOutcome, bool) {
	if !speQuickShape(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	if preCore && !speExponentDependsOnParameter(parsed, variable) {
		return nil, false
	}
	answer, gammaTerms := speAnswer(parsed, variable)
	// One exponential alone has older routes (GammaInc for exp(-x)*x^(a-1)): before the core this route answers
	// only the sums, and takes the single exponential after those routes have declined.
	if gammaTerms == 0 || (preCore && gammaTerms < 2) {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s not certified on %q: %s (%s)\n", speMethod, expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "A power u^p of an affine function, p not an integer, times a sum of exponentials of affine arguments " +
		"(sinh, cosh, sin, cos written in exponentials, NIST Handbook 4.28.1-4.28.2 and 4.14.1-4.14.2): each mode by " +
		"d/dz Gamma(a,z) = -z^(a-1)*e^(-z) (NIST Handbook 8.8.13); the answer was checked against the original integrand. " +
		"It is a special-function antiderivative, not a proof that no elementary one exists."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, speMethod, "Symbolic Power Exponential Route", reason), true
}
