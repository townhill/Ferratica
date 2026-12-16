package polynomial

// Functions of one logarithm L = log(Y), Y = const*W^alpha or const*(N/D)^alpha with W, N, D affine, times powers of the
// same affine forms, in erf/erfi, Ei and incomplete Gamma functions (Ferratica-c5vv0; RUBI 2.2
// F^(f*(a+b*log(c*(d+e*x)^n)^2))*(g+h*x)^3, 3.1 (f+g*x)^2*sqrt(a+b*log(c*(d+e*x)^n)), 3.2
// (a*g+b*g*x)^m*(c*i+d*i*x)^(-2-m)/(A+B*log(e*((a+b*x)/(c+d*x))^n))^2, 3.3 x^2*(a+b*log(c*log(d*x^n)^p))).
//
// THEOREM. alpha is a constant (a number or an expression in the parameters) read off the nesting of the powers. With
// principal powers dL = alpha*dW/W off the cuts: the branch factors of (z1*z2)^w and (z^v)^w are locally constant
// (Corless-Jeffrey, The Unwinding Number, 1996, Theorem 5 (b), (c), p.31). For a Moebius M = N/D likewise
// dL = alpha*dM/M. The integrand is expanded into terms C(x)*G(L), and each cofactor is written
//
//	C(x) dx = sum_j r_j V_j dL/alpha,      dV_j/V_j = sigma_j*dL/alpha,      r_j, sigma_j constants,
//
// where V_j = K*W^(j+1), K the product of the symbolic and fractional powers, as written. (Affine: a polynomial in x is
// one in W and dx = dW/w1. Moebius: dx = D^2/Delta dM, Delta = n1*d0-n0*d1, D = Delta/(n1-d1*M), x = (d0*M-n0)/(n1-d1*M),
// and the exponents of K must add up to an integer k; V_j = K*D^(-k)*M^(j+1).) Then
//
//	nu_j = V_j/Y^(sigma_j/alpha)     has     D(nu_j) = 0,      Y^(sigma_j/alpha) = exp(sigma_j*L/alpha) exactly,
//
// so nu_j is locally constant and the integral is sum_j r_j nu_j/alpha * int G(L) exp(sigma_j*L/alpha) dL, a
// one-dimensional integral (integrate_log_chart_kernels.go):
//
//	u^P, u = a+b*L            Ei (P an integer), erf/erfi (P half an odd integer), Gamma(P+1, .) (any other P)
//	log(c*u^p)                by parts: that logarithm and Ei
//	exp(q0+q1*L+q2*L^2)       erf/erfi after completing the square
//
// RUBI keeps nu_j in its answers as (d+e*x)/(c*(d+e*x)^n)^(1/n); so does this route. No power is merged.
//
// ELEMENTARY INTEGRALS. Orders that differ by an integer are reduced to one representative, and its coefficient is
// tested for zero exactly: a term with a special function appears only with a nonzero coefficient. Two spellings of one u or of
// one carrier are brought to one first (normalPower, normalCarrier).
//
// IT DISPLACES NOTHING. As the last-resort route it runs after every other, on the outermost request only, not after a
// proof of the core and not when any route left a formula. The early hook (logChartManyParametersOutcome) is restricted
// to integrands on which the core runs for minutes; see there. The answer is certified against
// the ORIGINAL integrand by branch-aware complex AD and checked on the real axis. A decline is "not handled", never a
// verdict.

import (
	"fmt"
	"os"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	logChartMethod = "log-chart"
	// lcMaxDegree bounds the degree of a polynomial cofactor (CLAUDE.md section 7 override, a hang guard on the size of the
	// expansion: past it the route declines).
	lcMaxDegree = 40
	// logChartManyParameters is the number of free parameters from which the early hook runs. It chooses which route runs
	// first, never a verdict: below it the post-failure order is kept.
	logChartManyParameters = 6
)

func logChartTrace(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, logChartMethod+": "+format+"\n", args...)
	}
}

// logChartAnswer builds the antiderivative within the deadline of opts (nil: none).
func logChartAnswer(parsed ast.Expr, variable string, opts *IntegrateOptions) (answer ast.Expr, chart *lcChart, ok bool) {
	defer func() {
		if r := recover(); r != nil { // the exact arithmetic of the field builder may panic on an unread shape
			logChartTrace("panic: %v", r)
			answer, chart, ok = nil, nil, false
		}
	}()
	c, ok := newLCChart(parsed, variable)
	if !ok {
		return nil, nil, false
	}
	c.expired = opts.integrationDeadlineExpired
	terms, ok := c.terms(parsed)
	if !ok {
		return nil, nil, false
	}
	var pieces []lcPiece
	for _, t := range terms {
		ps, ok := c.pieces(t)
		if !ok || len(pieces)+len(ps) > lcMaxTerms {
			return nil, nil, false
		}
		pieces = append(pieces, ps...)
	}
	if answer, ok = c.integrate(pieces); !ok || !c.charge(answer) {
		return nil, nil, false
	}
	return c.eg.cleanup(answer), c, true
}

// pieces writes coef*C(x) dx as sum_j r_j V_j dL/alpha.
func (c *lcChart) pieces(t lcTerm) ([]lcPiece, bool) {
	t = c.pullChartFactors(t)
	poly := t.poly
	if poly == nil {
		poly = []ast.Expr{egNum(1)}
	}
	if len(poly) > lcMaxDegree+1 {
		return nil, false
	}
	if c.d == nil {
		return c.affinePieces(t, poly)
	}
	return c.mobiusPieces(t, poly)
}

func (c *lcChart) affinePieces(t lcTerm, poly []ast.Expr) ([]lcPiece, bool) {
	rho, ok := c.simp(egNeg(egDiv(c.n.c0, c.n.c1)))
	if !ok {
		return nil, false
	}
	shifted, ok := c.eg.shiftCoeffs(poly, rho) // the polynomial in W/w1 = x - rho
	if !ok {
		return nil, false
	}
	var out []lcPiece
	for i, s := range shifted {
		if c.isZero(s) {
			continue
		}
		r, ok := c.simp(egDiv(egMul(t.coef, s), egPowInt(c.n.c1, int64(i)+1)))
		if !ok {
			return nil, false
		}
		p, ok := c.piece(t, r, t.carrier, t.intN+int64(i)+1)
		if !ok {
			return nil, false
		}
		out = append(out, p)
	}
	return out, true
}

// mobiusPieces: N = M*D, so C(x) dx = [K*D^(-k)] * M^a * D^t * poly(x)/Delta dM with a = intN, t = intN+intD+k+2, and
// D^t*poly(x) = Delta^t * sum_i p_i (d0*M-n0)^i (n1-d1*M)^(-t-i) is a polynomial in M exactly when deg poly <= -t.
func (c *lcChart) mobiusPieces(t lcTerm, poly []ast.Expr) ([]lcPiece, bool) {
	sum, ok := c.simp(egAdd(t.symN, t.symD))
	if !ok {
		return nil, false
	}
	kr, isNum := extractSimpleRationalLiteral(sum)
	if !isNum || kr == nil || !kr.IsInt() || !kr.Num().IsInt64() {
		return nil, false
	}
	k := kr.Num().Int64()
	e := t.intN + t.intD + k + 2
	if int64(len(poly)-1) > -e || -e > lcMaxDegree {
		return nil, false
	}
	var q []ast.Expr
	for i, p := range poly {
		term := []ast.Expr{p}
		if term, ok = c.mulPolyPower(term, []ast.Expr{egNeg(c.n.c0), c.d.c0}, int64(i)); !ok {
			return nil, false
		}
		if term, ok = c.mulPolyPower(term, []ast.Expr{c.n.c1, egNeg(c.d.c1)}, -e-int64(i)); !ok {
			return nil, false
		}
		for j, s := range term {
			if j == len(q) {
				q = append(q, egNum(0))
			}
			q[j] = egAdd(q[j], s)
		}
	}
	carrier := t.carrier
	if k != 0 {
		carrier = lcMergePowers(append(append([]lcPower(nil), carrier...), lcPower{c.d.expr, egNum(-k)}))
	}
	var out []lcPiece
	for j, s := range q {
		if c.isZero(s) {
			continue
		}
		r, ok := c.simp(egMul(egMul(t.coef, s), egPowInt(c.delta, e-1)))
		if !ok {
			return nil, false
		}
		p, ok := c.piece(t, r, carrier, t.intN+int64(j)+1)
		if !ok {
			return nil, false
		}
		out = append(out, p)
	}
	return out, true
}

func (c *lcChart) mulPolyPower(a, b []ast.Expr, k int64) ([]ast.Expr, bool) {
	ok := true
	for i := int64(0); i < k && ok; i++ {
		a, ok = c.mulPoly(a, b)
	}
	return a, ok
}

// piece is r*V dL/alpha with V = prod(carrier)*W^j (M^j).
func (c *lcChart) piece(t lcTerm, r ast.Expr, carrier []lcPower, j int64) (lcPiece, bool) {
	sigma, ok := c.simp(egAdd(t.symN, egNum(j)))
	if !ok {
		return lcPiece{}, false
	}
	base := c.n.expr
	if c.d != nil {
		base = ast.NewDiv(c.n.expr, c.d.expr)
	}
	v := ast.Expr(egNum(1))
	var keys []string
	for _, f := range lcMergePowers(append(append([]lcPower(nil), carrier...), lcPower{base, egNum(j)})) {
		e, ok := c.simp(f.exponent)
		if !ok {
			return lcPiece{}, false
		}
		if !c.isZero(e) {
			v = egMul(v, ast.NewPower(f.base, e))
			keys = append(keys, sfbpKey(f.base)+"^"+sfbpKey(e))
		}
	}
	sort.Strings(keys)
	return lcPiece{r: r, v: v, sigma: sigma, key: strings.Join(keys, "*"), term: t}, true
}

// logChartOutcome builds the answer and certifies it against the original integrand. With proven set it also declines an
// answer whose special functions are not shown to be independent (independentSpecials).
func logChartOutcome(expr, variable string, opts *IntegrateOptions, user Tracer, proven bool) (*IntegrationOutcome, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answerAST, chart, ok := logChartAnswer(parsed, variable, opts)
	if !ok {
		return nil, false
	}
	if proven && !chart.independentSpecials() {
		logChartTrace("left to the core, special functions that may cancel: %s", sfbpKey(answerAST))
		return nil, false
	}
	answer := sfbpKey(answerAST)
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		logChartTrace("not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	if bppfRefutedOnRealAxis(logChartMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, logChartMethod, "One Logarithm as the Variable", chart.reason()), true
}

// logChartLastResortOutcome is the last-resort route of integrateExprPipeline; request is bppfLastResortRequest of the
// pipeline's frame.
func logChartLastResortOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProofBlocksSpecialAnswers(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	return logChartOutcome(expr, variable, opts, user, false)
}

// logChartManyParametersOutcome runs before the core on the integrands of this route with a logarithm of
// (N/D)^alpha, alpha a SYMBOLIC constant, and logChartManyParameters or more free parameters. The core adjoins M^alpha as an
// exponential beside log(M), and its arithmetic over six or more parameters takes minutes (RUBI 3.2 (A+B*log(e*((a+b*x)/(c+d*x))^n))
// /((a*g+b*g*x)^4*(c*i+d*i*x)^2) and (a*g+b*g*x)^m*(c*i+d*i*x)^(-2-m)/(A+B*log(e*((a+b*x)/(c+d*x))^n))^2: over 200 s, then no answer).
//
// No elementary answer is displaced. x and the carriers are exponentials of multiples of u up to constants, so the integrand
// is a sum of f_kappa(u)*exp(kappa*u) with f_kappa in C(u), or in C(u, u^P) for a P that is not an integer, and has an elementary
// integral exactly when each equation y'+kappa*y = f_kappa has a solution in that field (Bronstein, Symbolic Integration I, 2nd
// ed., Theorem 5.9.1 and its proof, pp.160-161, for each exponential in turn). reduceClass brings f_kappa to one representative,
// c*u^P0 with P0 = -1, -1/2 or the lowest order of its class, whose equation has no solution for c != 0: a solution has a pole of
// order P0+1 <= 0 at u = 0 or a leading term that nothing cancels. So a special function appears only where no elementary
// antiderivative exists for generic parameters, PROVIDED the terms with one exponential are in one group and the coefficient c is
// nonzero: independentSpecials checks both, and an answer that fails it is left to the core.
// Outermost request only: an image or a piece of another route keeps the order of its own chain.
func logChartManyParametersOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsLogCall(parsed) || len(collectFreeParams(parsed, variable)) < logChartManyParameters {
		return nil, false
	}
	if !logChartSymbolicMobius(parsed, variable) || bppfLastResortRequest(nil) != lastResortOutermost {
		return nil, false
	}
	return logChartOutcome(expr, variable, opts, user, true)
}

// logChartSymbolicMobius reports a logarithm of const*(N/D)^alpha with alpha not a number.
func logChartSymbolicMobius(parsed ast.Expr, variable string) (ok bool) {
	defer func() {
		if r := recover(); r != nil { // as in logChartAnswer
			ok = false
		}
	}()
	c, read := newLCChart(parsed, variable)
	if !read || c.d == nil {
		return false
	}
	_, numeric := extractSimpleRationalLiteral(c.alpha)
	return !numeric
}

// reason is the certificate text.
func (c *lcChart) reason() string {
	chart := sfbpKey(c.n.expr)
	if c.d != nil {
		chart = "(" + chart + ")/(" + sfbpKey(c.d.expr) + ")"
	}
	return "With L = log(" + c.yKey + ") and T = " + chart + ", dL = alpha*dT/T, alpha = " + sfbpKey(c.alpha) +
		", and every cofactor is a sum of constants times V dL with dV/V = sigma*dL/alpha: V/exp(sigma*L/alpha) is locally constant " +
		"(Corless-Jeffrey, The Unwinding Number, Theorem 5 p.31) and the integral is one-dimensional in L: int u^P*e^(kappa*u) du in Ei, " +
		"erf/erfi or Gamma(P+1, -kappa*u) (NIST Handbook 6.2.5, 8.8.2, 8.8.13; DLMF 7.2.1), a Gaussian in L in erf/erfi. " +
		"The answer was checked against the original integrand."
}
