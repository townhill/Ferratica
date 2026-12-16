package polynomial

// A non-integer power of an affine function times a POLYNOMIAL times exponentials of affine arguments, in one
// incomplete Gamma function per exponential (Ferratica-1gnw8; RUBI 2.1 F^(a+b*(c+d*x))*x^m*(e+f*x)^2 and its
// sinh, cosh, sin, cos relatives).
//
// THE GAP. integrate_symbolic_power_exponential.go states the theorem for u^p*exp(kappa*t + phi) and declines a mode
// t^n*exp(...), n > 0. Expanding the product sends each t^n*u^p to other routes only when u is t itself or n = 1, so
// x^2*(1+x)^m*exp(x) had no answer.
//
// MATHEMATICS. Notation and reading of that file: u = alpha + beta*t, p free of t and not an integer literal,
// mu = kappa/beta, delta = phi - mu*alpha, z = -mu*u, the cofactor a sum of modes c*t^n*exp(kappa*t + phi). For one
// pair (kappa, phi) collect the modes into Q(t)*exp(kappa*t + phi) and write Q in u, t = (u - alpha)/beta:
//
//	Q(t) = sum_j q_j*u^j,      q_j = sum_(n >= j) c_n * binomial(n, j) * (-alpha)^(n-j) / beta^n.
//
// For kappa != 0 the theorem with p + j for p gives int u^(p+j)*exp(kappa*t + phi) dt =
// (1/kappa)*exp(delta)*u^(p+j)*z^(-p-j)*Gamma(p+j+1, z), and u^j*z^(-j) = (-1/mu)^j for an integer j. So with
// b_j = q_j*(-1/mu)^j,
//
//	int Q(t)*u^p*exp(kappa*t + phi) dt = (1/kappa)*exp(delta)*u^p*z^(-p) * sum_j b_j*Gamma(p+1+j, z).
//
// Gamma(a+1, z) = a*Gamma(a, z) + z^a*e^(-z) (NIST Handbook 8.8.2) reduces the sum from the top, s_N = b_N and
// s_(j-1) = b_(j-1) + (p+j)*s_j, to s_0*Gamma(p+1, z) + e^(-z)*sum_(j>=1) s_j*z^(p+j). Since
// exp(delta)*e^(-z) = exp(kappa*t + phi),
//
//	the integral is (1/kappa)*u^p * ( s_0*exp(delta)*z^(-p)*Gamma(p+1, z) + exp(kappa*t + phi)*sum_(j>=1) s_j*z^j ).
//
// s_0 = 0 (tested exactly) leaves an elementary answer: (x+m+1)*x^m*exp(x) has s_0 = 0 and gives x^(m+1)*exp(x).
// For kappa = 0 the group is the power rule, exp(phi)*sum_j q_j*u^(p+j+1)/(beta*(p+j+1)).
//
// PLACEMENT AND SCOPE. Last resort, outermost request only (bppfLastResortRequest), so it replaces no answer of the
// additive split, of monomial-power-exponential or of the core; and as an image route of
// integrate_power_unit_transport.go. A leaf: no inner request. The candidate is certified against the integrand by
// branch-aware complex AD and checked on the real axis. A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const spePolynomialMethod = "symbolic-power-polynomial-exponential"

// speGroup collects the modes of one exponential: c_n is the coefficient of t^n.
type speGroup struct {
	kappa, negKappa, phi ast.Expr
	constant             bool // kappa = 0
	phiZero              bool
	c                    []ast.Expr // nil entries are zero
}

// speGroups sorts the modes of a cofactor by exponential. polynomial reports a mode t^n with n > 0.
func speGroups(sum *gtSum) (groups []*speGroup, polynomial, ok bool) {
	byKey := map[string]*speGroup{}
	for _, m := range sum.list() {
		if !m.q[2].zero() || m.n < 0 {
			return nil, false, false
		}
		key := m.q[1].key() + "|" + m.q[0].key() + "|" + m.k.RatString()
		g := byKey[key]
		if g == nil {
			g = &speGroup{kappa: speScalar(m.q[1]), negKappa: speScalar(m.q[1].scale(big.NewRat(-1, 1))), phi: speScalar(m.q[0]),
				constant: m.q[1].zero() && m.k.Sign() == 0, phiZero: m.q[0].zero()}
			if m.k.Sign() != 0 {
				g.kappa = egAdd(g.kappa, egMul(egRat(m.k), sfhImag()))
				g.negKappa = egAdd(g.negKappa, egMul(egRat(new(big.Rat).Neg(m.k)), sfhImag()))
			}
			byKey[key] = g
			groups = append(groups, g)
		}
		for len(g.c) <= m.n {
			g.c = append(g.c, nil)
		}
		// The sum combines modes with equal constants as written; e*f and f*e arrive as two modes.
		coefficient := egMul(m.c.ast(), m.K.ast())
		if g.c[m.n] != nil {
			coefficient = egAdd(g.c[m.n], coefficient)
		}
		g.c[m.n] = coefficient
		polynomial = polynomial || m.n > 0
	}
	return groups, polynomial, true
}

// inPowersOfU returns the q_j of the file comment.
func (g *speGroup) inPowersOfU(eg *egCtx, alpha, beta ast.Expr) []ast.Expr {
	q := make([]ast.Expr, len(g.c))
	for j := range q {
		var sum ast.Expr = egNum(0)
		for n := j; n < len(g.c); n++ {
			if g.c[n] == nil || n > j && egIsNum(alpha, 0) {
				continue
			}
			binomial := ast.NewInteger(new(big.Int).Binomial(int64(n), int64(j)))
			term := egMul(egMul(binomial, cloneExprAST(g.c[n])), egPowInt(egNeg(cloneExprAST(alpha)), int64(n-j)))
			sum = egAdd(sum, egDiv(term, egPowInt(cloneExprAST(beta), int64(n))))
		}
		q[j] = eg.simplified(sum)
	}
	return q
}

// simplified is simp with the powers of the imaginary unit reduced, or e itself when the builder cannot read e. The
// builder carries i as a symbol, so i^2 + 1 would not test as zero.
func (c *egCtx) simplified(e ast.Expr) ast.Expr {
	s, ok := c.simp(e)
	if !ok {
		return e
	}
	reduced := reduceImaginaryUnitPowers(s)
	if sfbpKey(reduced) == sfbpKey(s) {
		return s
	}
	if again, ok := c.simp(reduced); ok {
		return again
	}
	return reduced
}

// integral returns the integral of u^p times the group, and whether an incomplete Gamma function is left in it.
func (g *speGroup) integral(eg *egCtx, u, p, alpha, beta ast.Expr, variable string) (answer ast.Expr, gamma bool) {
	q := g.inPowersOfU(eg, alpha, beta)
	if g.constant {
		return g.powerRule(eg, q, u, p, beta), false
	}
	step := eg.simplified(egDiv(egNeg(cloneExprAST(beta)), cloneExprAST(g.kappa))) // -1/mu
	s := make([]ast.Expr, len(q))
	var carry ast.Expr = egNum(0)
	for j := len(q) - 1; j >= 0; j-- {
		carry = egMul(egAdd(cloneExprAST(p), egNum(int64(j+1))), carry)
		carry = eg.simplified(egAdd(egMul(q[j], egPowInt(cloneExprAST(step), int64(j))), carry))
		s[j] = carry
	}
	z := egMul(egDiv(cloneExprAST(g.negKappa), cloneExprAST(beta)), cloneExprAST(u))
	var elementary ast.Expr = egNum(0)
	for j := len(s) - 1; j >= 1; j-- {
		if !eg.isZero(s[j]) {
			elementary = egAdd(elementary, egMul(s[j], egPowInt(cloneExprAST(z), int64(j))))
		}
	}
	t := ast.Expr(ast.NewVar(variable))
	total := egMul(elementary, egCall("exp", egAdd(egMul(cloneExprAST(g.kappa), t), cloneExprAST(g.phi))))
	if gamma = !eg.isZero(s[0]); gamma {
		delta := egSub(cloneExprAST(g.phi), egMul(egDiv(cloneExprAST(g.kappa), cloneExprAST(beta)), cloneExprAST(alpha)))
		term := s[0]
		if delta = rewriteNeutralElements(delta); !egIsNum(delta, 0) {
			term = egMul(term, egCall("exp", delta))
		}
		term = egMul(term, ast.NewPower(cloneExprAST(z), egNeg(cloneExprAST(p))))
		total = egAdd(egMul(term, egCall("GAMMA", egAdd(cloneExprAST(p), egNum(1)), z)), total)
	}
	return egMul(egDiv(ast.NewPower(cloneExprAST(u), cloneExprAST(p)), cloneExprAST(g.kappa)), total), gamma
}

// powerRule is the group with kappa = 0.
func (g *speGroup) powerRule(eg *egCtx, q []ast.Expr, u, p, beta ast.Expr) ast.Expr {
	var sum ast.Expr = egNum(0)
	for j, c := range q {
		if eg.isZero(c) {
			continue
		}
		exponent := egAdd(cloneExprAST(p), egNum(int64(j+1)))
		sum = egAdd(sum, egDiv(egMul(c, ast.NewPower(cloneExprAST(u), exponent)), egMul(cloneExprAST(beta), cloneExprAST(exponent))))
	}
	if g.phiZero {
		return sum
	}
	return egMul(egCall("exp", cloneExprAST(g.phi)), sum)
}

// spePolynomialAnswer is the theorem of the file comment. ok=false when e is not of the shape, or when no mode
// carries a power of t (integrate_symbolic_power_exponential.go has read that integrand).
func spePolynomialAnswer(e ast.Expr, variable string) (text string, gamma, ok bool) {
	u, p, cofactor, ok := speSplit(e, variable)
	if !ok {
		return "", false, false
	}
	beta, alpha, ok := invTrigAffine(u, variable)
	if !ok {
		return "", false, false
	}
	alpha = spsOrZero(alpha)
	sum, ok := gtReader{t: variable, wide: true, phase: true}.modes(cofactor)
	if !ok {
		return "", false, false
	}
	groups, polynomial, ok := speGroups(sum)
	if !ok || !polynomial {
		return "", false, false
	}
	eg := newEgCtx(variable, e)
	var answer ast.Expr = egNum(0)
	for _, g := range groups {
		part, hasGamma := g.integral(eg, u, p, alpha, beta, variable)
		answer = egAdd(answer, part)
		gamma = gamma || hasGamma
	}
	text = strings.TrimSpace(formatExpr(answer))
	if parsed, errs := parser.Parse(text); len(errs) > 0 || parsed == nil {
		return "", false, false
	}
	return text, gamma, true
}

// spePolynomialLastResortOutcome is the route at the end of the post-failure chain of integrateExprPipeline; request
// is bppfLastResortRequest of the pipeline's frame.
func spePolynomialLastResortOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProvesNonElementary(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	return spePolynomialOutcome(expr, variable, failed, opts, user)
}

// spePolynomialOutcome builds and certifies the answer.
func spePolynomialOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !speQuickShape(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, gamma, ok := spePolynomialAnswer(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s not certified on %q: %s (%s)\n", spePolynomialMethod, expr, answer, ver.Details)
		}
		return nil, false
	}
	if bppfRefutedOnRealAxis(spePolynomialMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	reason := "A power u^p of an affine function, p not an integer, times a polynomial and exponentials of affine arguments: the " +
		"polynomial is written in u, each exponential gives a sum of Gamma(p+1+j, z) by d/dz Gamma(a,z) = -z^(a-1)*e^(-z) " +
		"(NIST Handbook 8.8.13), reduced to one Gamma(p+1, z) by Gamma(a+1,z) = a*Gamma(a,z) + z^a*e^(-z) (8.8.2); the answer " +
		"was checked against the original integrand."
	if gamma {
		reason += " It is a special-function antiderivative, not a proof that no elementary one exists."
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, spePolynomialMethod, "Symbolic Power times Polynomial and Exponential", reason), true
}
