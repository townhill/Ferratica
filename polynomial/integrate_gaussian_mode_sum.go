package polynomial

// Sums of Gaussian modes as a post-failure route (Ferratica-hoebr; RUBI 6.1.5 / 6.2.x rows
// f^(a+b*x+c*x^2)*sinh(d+e*x+f*x^2)^n and, through the radical substitutions, (c+d*x)^(k/2)*cosh(a+b*x)^n).
//
// integrate_gaussian_trig_image.go integrates a sum of modes c*K*t^n*exp(A*t^2 + B*t + C) and was reachable only
// as the image of an inverse-trig substitution. This file reads more integrands as such sums and makes the
// integration a route of its own.
//
// READING (gtReader with wide = true), each an identity of values:
//
//	sinh(q) = (exp(q) - exp(-q))/2, cosh(q) = (exp(q) + exp(-q))/2     (NIST Handbook 4.28.1, 4.28.2)
//	sin(q) = (exp(i*q) - exp(-i*q))/(2i), cos(q) = (exp(i*q) + exp(-i*q))/2       (NIST Handbook 4.14.1, 4.14.2)
//	a^g = exp(g*log(a)) for a free of the variable                      (the definition of the power, 4.2.26)
//	division by a monomial c*K*t^n lowers the power of t
//
// with q, g polynomials of degree <= 2 in t whose coefficients may be symbolic. sin and cos are read in two passes
// (Ferratica-o8us8.1; RUBI 4.7.6 rows f^(a+b*x+c*x^2)*sin(d+e*x+f*x^2)^n and e^(x^2)*cos(a+b*x)). The
// first reads only sin(k*t), cos(k*t) with k rational, k kept in the mode's k, exactly as before. When it, or the
// integration of what it read, declines, the second (quadraticTrig) reads sin(q), cos(q) for every q of degree
// <= 2, phase and symbolic coefficients included, with i*q in the mode's exponent. Its modes have complex A, B, C
// (e.g. A = c*log(f) + i*f), which the integration below takes as they are: completing the square and DLMF 7.2.1
// are identities over C, and erfi(r*u)/r is even in r, so any root r of A serves. Opposite exponents i*p_j and
// -i*p_j cancel exactly in gtScalar.add (same expression, rational parts summing to zero): the cross terms of
// sin(q)^2 give a mode free of q, and a mode whose A cancels to 0 (f^(a+b*x)*sin(d+f*x^2)^2) is integrated by
// the A = 0 rule below.
//
// INTEGRATION of one mode, E = exp(A*t^2 + B*t + C):
//
//	A != 0, n = 0:   the erf/erfi term of gtGaussian (DLMF 7.2.1), for symbolic A, B, C as well.
//	A != 0, B = 0:   d/dt[t^(n-1)*E] = (n-1)*t^(n-2)*E + 2A*t^n*E, so
//	                 I_n = t^(n-1)*E/(2A) - (n-1)/(2A)*I_(n-2)                         (n >= 2),   I_1 = E/(2A),
//	                 I_n = (t^(n+1)*E - 2A*I_(n+2))/(n+1)                              (n <= -2, n even).
//	                 An odd n < 0 ends at I_(-1), an exponential integral of t^2: see the linear-term rule below.
//	A = 0, B != 0:   int t^n*exp(B*t + C) dt = exp(B*t + C)*sum_j (-1)^j n!/(n-j)! t^(n-j)/B^(j+1)   (n >= 0).
//	A = 0, B = 0:    a monomial, n != -1.
//
// LINEAR TERM (Ferratica-3y4a2), B != 0 with n != 0, and odd n < 0 with B = 0. The product rule gives
// d/dt[t^j*E] = j*t^(j-1)*E + (2A*t + B)*t^j*E, hence, with I_j = int t^j*E dt,
//
//	I_(j+1) = (t^j*E - j*I_(j-1) - B*I_j)/(2A)           (j >= 0; the I_(-1) term has coefficient 0 at j = 0),
//	I_(j-1) = (t^j*E - 2A*I_(j+1) - B*I_j)/j             (j <= -1).
//
// So I_n = sum_j p_j*t^j*E + alpha_n*I_0 + beta_n*I_(-1) with alpha_n, beta_n Laurent polynomials in B and 1/(2A)
// (integrate_gaussian_mode_sum_linear.go). I_0 is the erf/erfi term above (DLMF 7.2.1). I_(-1) = int E/t dt is not
// erf-elementary, so per exponential the total I_(-1) coefficient sum c*K*beta_n over all its modes must be
// PROVABLY zero (radicalStringIsZero), else the route declines. The decline is not a proof: the cancellation may be
// invisible to the zero test, or genuinely absent, in which case the integral needs int E/t dt.
//
// The erf terms enter linearly (Singer-Saunders-Caviness 1985, Theorem 1.1). A coefficient that is zero only for
// special parameter values is treated as nonzero; the candidate is then certified against the ORIGINAL integrand
// by the caller (complex AD at two parameter sets), so a wrong reading is a decline, never an answer. An erf
// answer is a special-function antiderivative, not a proof that no elementary one exists.

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hyperbolic is sinh(q) or cosh(q) in exponentials, q a polynomial of degree <= 2.
func (g gtReader) hyperbolic(name string, arg ast.Expr) (*gtSum, bool) {
	q, ok := gtPolynomial(arg, g.t)
	if !ok {
		return nil, false
	}
	plus, minus := gtUnitMode(), gtUnitMode()
	plus.q = q
	for j := range q {
		minus.q[j] = q[j].scale(big.NewRat(-1, 1))
	}
	half, none := big.NewRat(1, 2), new(big.Rat)
	plus.c, minus.c = gtC(half, none), gtC(half, none)
	if name == "sinh" {
		minus.c = gtC(big.NewRat(-1, 2), none)
	}
	out := newGtSum()
	out.add(plus)
	out.add(minus)
	return out, true
}

// constantBasePower is a^g = exp(g*log(a)) for a base free of the variable.
func (g gtReader) constantBasePower(n *ast.BinaryExpr) (*gtSum, bool) {
	if lit, isLit := extractSimpleRationalLiteral(n.Left); isLit && lit != nil && lit.Sign() <= 0 {
		return nil, false
	}
	p, ok := gtPolynomial(n.Right, g.t)
	if !ok {
		return nil, false
	}
	logBase := gtScalar{rat: big.NewRat(1, 1), expr: ast.NewCall("log", cloneExprAST(n.Left))}
	m := gtUnitMode()
	for j := range p {
		m.q[j] = p[j].mul(logBase)
	}
	return gtSingle(m), true
}

// negativeMonomialPower reads t^(-k), k a positive integer.
func (g gtReader) negativeMonomialPower(n *ast.BinaryExpr) (sum *gtSum, handled, ok bool) {
	sym, isSym := n.Left.(*ast.Symbol)
	if !isSym || sym.Name != g.t {
		return nil, false, false
	}
	lit, isLit := extractSimpleRationalLiteral(n.Right)
	if !isLit || lit == nil || !lit.IsInt() || lit.Sign() >= 0 {
		return nil, false, false
	}
	if new(big.Rat).Neg(lit).Cmp(big.NewRat(gtMaxPower, 1)) > 0 {
		return nil, true, false
	}
	m := gtUnitMode()
	m.n = int(lit.Num().Int64())
	return gtSingle(m), true, true
}

// overMonomial reads L/R for a denominator that is a single monomial c*K*t^n (no exponential).
func (g gtReader) overMonomial(n *ast.BinaryExpr) (*gtSum, bool) {
	den, ok := g.modes(n.Right)
	if !ok {
		return nil, false
	}
	list := den.list()
	if len(list) != 1 {
		return nil, false
	}
	d := list[0]
	if d.k.Sign() != 0 || !d.q[0].zero() || !d.q[1].zero() || !d.q[2].zero() || d.c.im.Sign() != 0 || d.c.re.Sign() == 0 {
		return nil, false
	}
	inv := gtUnitMode()
	inv.c = gtC(new(big.Rat).Inv(d.c.re), new(big.Rat))
	inv.n = -d.n
	if d.K.expr != nil {
		inv.K = gtScalar{rat: big.NewRat(1, 1), expr: ast.NewDiv(sfbpRat(big.NewRat(1, 1)), d.K.ast())}
	}
	num, okN := g.modes(n.Left)
	if !okN {
		return nil, false
	}
	return gtProduct(num, gtSingle(inv))
}

// gmsTerm is rat*(2A)^pow*t^tpow*E, or rat*(2A)^pow*I_0 when it is the Gaussian remainder.
type gmsTerm struct {
	rat  *big.Rat
	pow  int
	tpow int
}

// gmsReduce writes I_n = int t^n*exp(A*t^2 + C) dt as elementary terms plus a multiple of I_0 (gauss nil when the
// multiple is zero), by the two recurrences of the file comment. ok=false for an odd n < 0.
func gmsReduce(n int) (terms []gmsTerm, gauss *gmsTerm, ok bool) {
	coef := gmsTerm{rat: big.NewRat(1, 1)}
	cur := n
	if n >= 0 {
		for ; cur >= 2; cur -= 2 {
			terms = append(terms, gmsTerm{rat: new(big.Rat).Set(coef.rat), pow: coef.pow - 1, tpow: cur - 1})
			coef = gmsTerm{rat: new(big.Rat).Mul(coef.rat, big.NewRat(int64(1-cur), 1)), pow: coef.pow - 1}
		}
		if cur == 1 {
			return append(terms, gmsTerm{rat: coef.rat, pow: coef.pow - 1}), nil, true
		}
		return terms, &coef, true
	}
	for ; cur < 0; cur += 2 {
		if cur == -1 {
			return nil, nil, false
		}
		step := big.NewRat(1, int64(cur+1))
		terms = append(terms, gmsTerm{rat: new(big.Rat).Mul(coef.rat, step), pow: coef.pow, tpow: cur + 1})
		coef = gmsTerm{rat: new(big.Rat).Neg(new(big.Rat).Mul(coef.rat, step)), pow: coef.pow + 1}
	}
	return terms, &coef, true
}

func gmsVar() ast.Expr { return ast.NewVar(gtVariablePlaceholder) }

func gmsPow(base ast.Expr, k int) ast.Expr {
	if k == 1 {
		return base
	}
	return ast.NewPower(base, sfbpRat(big.NewRat(int64(k), 1)))
}

// gmsScaled is c*K*rat*body.
func gmsScaled(m gtMode, rat *big.Rat, body ast.Expr) ast.Expr {
	out := body
	if m.K.expr != nil {
		out = ast.NewMul(m.K.ast(), out)
	}
	if rat.Cmp(big.NewRat(1, 1)) != 0 {
		out = ast.NewMul(sfbpRat(rat), out)
	}
	return ast.NewMul(m.c.ast(), out)
}

// gmsExponential is the terms of int c*K*t^n*exp(B*t + C) dt (A = 0, no trig phase).
func gmsExponential(m gtMode) ([]ast.Expr, bool) {
	B := m.q[1]
	if B.zero() {
		if m.n == -1 {
			return nil, false
		}
		body := ast.Expr(gmsPow(gmsVar(), m.n+1))
		if !m.q[0].zero() {
			body = ast.NewMul(ast.NewCall("exp", m.q[0].ast()), body)
		}
		return []ast.Expr{gmsScaled(m, big.NewRat(1, int64(m.n+1)), body)}, true
	}
	if m.n < 0 {
		return nil, false
	}
	e := func() ast.Expr {
		arg := ast.Expr(ast.NewMul(B.ast(), gmsVar()))
		if !m.q[0].zero() {
			arg = ast.NewAdd(arg, m.q[0].ast())
		}
		return ast.NewCall("exp", arg)
	}
	var out []ast.Expr
	fall := big.NewRat(1, 1) // (-1)^j n!/(n-j)!
	for j := 0; j <= m.n; j++ {
		if j > 0 {
			fall.Mul(fall, big.NewRat(int64(-(m.n-j+1)), 1))
		}
		body := ast.Expr(e())
		if m.n-j > 0 {
			body = ast.NewMul(gmsPow(gmsVar(), m.n-j), body)
		}
		body = ast.NewDiv(body, gmsPow(B.ast(), j+1))
		out = append(out, gmsScaled(m, new(big.Rat).Set(fall), body))
	}
	return out, true
}

// gmsSymbolicReduce is int c*K*t^n*exp(A*t^2 + C) dt for n != 0 (B = 0, no trig phase): elementary terms, and the
// Gaussian remainder added to gauss.
func gmsSymbolicReduce(m gtMode, gauss *gtSum) ([]ast.Expr, bool) {
	terms, rest, ok := gmsReduce(m.n)
	if !ok {
		return nil, false
	}
	twoA := func() ast.Expr { return ast.NewMul(sfbpRat(big.NewRat(2, 1)), m.q[2].ast()) }
	e := func() ast.Expr {
		arg := ast.Expr(ast.NewMul(m.q[2].ast(), ast.NewPower(gmsVar(), sfbpRat(big.NewRat(2, 1)))))
		if !m.q[0].zero() {
			arg = ast.NewAdd(arg, m.q[0].ast())
		}
		return ast.NewCall("exp", arg)
	}
	var out []ast.Expr
	for _, t := range terms {
		body := ast.Expr(e())
		if t.tpow != 0 {
			body = ast.NewMul(gmsPow(gmsVar(), t.tpow), body)
		}
		if t.pow != 0 {
			body = ast.NewMul(gmsPow(twoA(), t.pow), body)
		}
		out = append(out, gmsScaled(m, t.rat, body))
	}
	if rest != nil && rest.rat.Sign() != 0 {
		base := m
		base.n = 0
		base.c = m.c.mul(gtC(rest.rat, new(big.Rat)))
		if rest.pow != 0 {
			base.K = m.K.mul(gtScalar{rat: big.NewRat(1, 1), expr: gmsPow(twoA(), rest.pow)})
		}
		gauss.add(base)
	}
	return out, true
}

// gaussianModeSumAnswer integrates expr in t when it reads as a sum of modes with at least one Gaussian
// (A != 0); the answer is a candidate for the caller to certify. The first reading keeps sin(k*t), cos(k*t)
// (k rational) in the mode's k, as before Ferratica-o8us8.1, so every answer it gives is unchanged. Only
// when that reading or its integration declines is expr read again with quadraticTrig, every trig argument a
// polynomial of degree <= 2 with symbolic coefficients and every frequency in q.
func gaussianModeSumAnswer(expr ast.Expr, t string) (string, bool) {
	if answer, ok := gaussianModeSumOfReading(gtReader{t: t, wide: true}, expr); ok {
		return answer, true
	}
	return gaussianModeSumOfReading(gtReader{t: t, wide: true, quadraticTrig: true}, expr)
}

// gaussianModeSumOfReading integrates expr read as a sum of modes by g.
func gaussianModeSumOfReading(g gtReader, expr ast.Expr) (string, bool) {
	sum, ok := g.modes(expr)
	if !ok {
		return "", false
	}
	modes := sum.list()
	hasGaussian := false
	for _, m := range modes {
		hasGaussian = hasGaussian || !m.q[2].zero()
	}
	if !hasGaussian {
		return "", false
	}
	el := &gtElementary{terms: map[string]*gtElemTerm{}}
	gauss := newGtSum()
	var terms []ast.Expr
	var linear gmsLinear
	for _, m := range modes {
		A, B := m.q[2], m.q[1]
		var extra []ast.Expr
		okM := true
		switch {
		case A.zero():
			if m.k.Sign() != 0 {
				return "", false
			}
			extra, okM = gmsExponential(m)
		case m.n == 0:
			gauss.add(m)
		case A.expr == nil && B.zero() && m.n > 0:
			gtReduce(m, gauss, el)
		case B.zero() && m.k.Sign() == 0 && (m.n > 0 || m.n%2 == 0):
			extra, okM = gmsSymbolicReduce(m, gauss)
		case m.k.Sign() == 0:
			linear.add(m)
		default:
			return "", false
		}
		if !okM {
			return "", false
		}
		terms = append(terms, extra...)
	}
	if !linear.finish(&terms, gauss) {
		return "", false
	}
	for _, m := range gauss.list() {
		g, okG := gtGaussian(m)
		if !okG {
			return "", false
		}
		terms = append(terms, ast.NewMul(m.c.ast(), g))
	}
	keys := append([]string(nil), el.order...)
	sort.Strings(keys)
	for _, key := range keys {
		if term := el.terms[key]; !term.c.zero() {
			terms = append(terms, ast.NewMul(term.c.ast(), term.body))
		}
	}
	if len(terms) == 0 {
		return "", false
	}
	out := terms[0]
	for _, term := range terms[1:] {
		out = ast.NewAdd(out, term)
	}
	return strings.ReplaceAll(strings.TrimSpace(formatExpr(out)), gtVariablePlaceholder, g.t), true
}

// gmsQuickShape: an exponential, a hyperbolic sine or cosine, or a power with the variable in the exponent.
func gmsQuickShape(expr string) bool {
	lower := strings.ToLower(expr)
	return strings.Contains(lower, "exp(") || strings.Contains(lower, "sinh(") || strings.Contains(lower, "cosh(") ||
		strings.Contains(lower, "^(") || strings.Contains(lower, "e^")
}

// gaussianModeSumFallbackOutcome is the post-failure route of integrateExprPipeline. It is a leaf (it makes no
// inner request), so it also answers the image requests of the substitution routes: (c+d*x)^(k/2)*cosh(a+b*x)^n
// reaches it as 2*s^(k+1)/d*cosh(a + b*(s^2-c)/d)^n with s = sqrt(c+d*x), and the substituting route certifies
// the back-substituted answer against its own integrand again.
func gaussianModeSumFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !gmsQuickShape(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := gaussianModeSumAnswer(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "gaussian-mode-sum not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Sum of modes t^n*exp(A*t^2 + B*t + C) (sinh, cosh and constant-base powers written in exponentials, NIST Handbook 4.28.1-4.28.2), " +
		"each integrated by completing the square (DLMF 7.2.1) and the reduction d/dt[t^(n-1)*E] = (n-1)*t^(n-2)*E + 2A*t^n*E; " +
		"the answer was checked against the original integrand. It is a special-function antiderivative, not a proof that no elementary one exists."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "gaussian-mode-sum", "Gaussian Mode Sum Route", reason), true
}
