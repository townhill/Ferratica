package polynomial

// R(x)*exp(g(x)) in the exponential integral and the upper incomplete gamma function (RUBI 2.2, 8.4-8.6):
//
//	F^(c*(a+b*x))/(d+e*x)^3,  f^(a+b*x^3)*x^4,  e^(e/(c+d*x)^3)*(a+b*x)^3,  F^(a+b/(c+d*x))/(e+f*x)^2,
//	e^(a+b*x)/(c+d*x^2),  f^(a+b*x+c*x^2)/(b+2*c*x)^3,  sqrt(e^(a+b*x))/x^2.
//
// THEOREM. For constants m, k, a nonzero rational n and u affine in x,
//
//	int u^m exp(k*u^n) du = -(1/n) u^(m+1) (-k*u^n)^(-s) Gamma(s, -k*u^n),   s = (m+1)/n,
//
// by the chain rule and d/dz Gamma(a,z) = -z^(a-1) e^(-z) (NIST Handbook 8.8.13): the factor
// u^(m+1)*(-k*u^n)^(-s) is locally constant (Corless-Jeffrey 1996), and is KEPT in the printed answer for n < 0,
// which makes the formula right on every branch. For n > 0 the unit jumps at u = 0, where the integrand is
// integrable, so the jumping constant -(1/n)*unit*Gamma(s) is dropped (NIST 8.2.3, 8.2.6) and the term is
// printed as u^(m+1)/(m+1)*M(s, s+1, k*u^n) (8.5.2), or with erf/erfi for s = 1/2 (8.4.1): continuous on the
// real line (Ferratica-1pfgo; egLowerGammaTerm). For an integer s the same integral is (1/n) J_(s-1)(k, u^n) with
// J_j(b,v) = int v^j e^(b*v) dv (integrate_exp_gamma_terms.go): elementary for s >= 1, Ei for s <= 0
// (NIST 6.2.5), which is how the answers are printed.
//
// SHAPE. exp(g) with g = A + k*u^n, u = x - rho: a polynomial of degree n >= 1 (rho from the two top
// coefficients), or A + k/(x-rho)^N (n = -N). For n = 1 the cofactor R is any rational function whose
// denominator has explicit roots (an affine power, or x^j times a quadratic: partial fractions, Ei at each simple
// pole). For n = -1 the substitution t = 1/(x-rho) makes the integrand a rational function times exp(A+k*t). For
// |n| >= 2 the cofactor must be a Laurent polynomial in u, and each term is the theorem.
//
// A constant base F^g is exp(g*log F) (numeric bases through their prime factorization), sqrt(exp(g)) is
// exp(g/2) times the locally constant unit sqrt(exp(g))/exp(g/2) (+-1), kept in the answer.
//
// ACCEPTANCE. Only the check of the assembled answer against the ORIGINAL integrand decides
// (inverseTrigSubstitutionCheck); a decline is "not handled", never a verdict. An integrand whose terms are all
// elementary is left to the core; one whose special-function terms cancel is answered.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// egFactored is the integrand as C * R(x) * exp(g(x)) * unit.
type egFactored struct {
	c, r, g, unit ast.Expr
	hasExp        bool
}

// egLogOfBase is log(base), through the prime factorization of a rational base.
func egLogOfBase(base ast.Expr) ast.Expr {
	r, ok := extractNumericConstant(base)
	if !ok || r.Sign() <= 0 {
		return egCall("log", base)
	}
	var sum ast.Expr
	add := func(n *big.Int, sign int64) bool {
		if !n.IsInt64() || n.Int64() > 1_000_000 {
			sum = egAdd(sum, egMul(egNum(sign), egCall("log", ast.NewNumberLiteral(new(big.Rat).SetInt(n)))))
			return true
		}
		v := n.Int64()
		for p := int64(2); v > 1; p++ {
			cnt := int64(0)
			for v%p == 0 {
				v /= p
				cnt++
			}
			if cnt > 0 {
				sum = egAdd(sum, egMul(egNum(sign*cnt), egCall("log", egNum(p))))
			}
			if p*p > v && v > 1 {
				sum = egAdd(sum, egMul(egNum(sign), egCall("log", egNum(v))))
				break
			}
		}
		return true
	}
	add(r.Num(), 1)
	add(r.Denom(), -1)
	if sum == nil {
		return egNum(0)
	}
	return sum
}

// egExponentOf reads b as exp(g): exp(g), e^g, F^g with F free of x.
func egExponentOf(b ast.Expr, variable string) (ast.Expr, bool) {
	switch n := b.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !containsVariable(n.Left, variable) && containsVariable(n.Right, variable) {
			if s, ok := n.Left.(*ast.Symbol); ok && s.Name == "e" {
				return n.Right, true
			}
			return egMul(n.Right, egLogOfBase(n.Left)), true
		}
	}
	return nil, false
}

// egFactor splits the integrand into constant, rational-in-x, exponent and unit parts.
func egFactor(e ast.Expr, variable string) (egFactored, bool) {
	out := egFactored{c: egNum(1), r: egNum(1), g: egNum(0), unit: egNum(1)}
	ok := true
	var walk func(x ast.Expr, inv bool)
	attach := func(dst *ast.Expr, f ast.Expr, inv bool) {
		if inv {
			*dst = egDiv(*dst, f)
		} else {
			*dst = egMul(*dst, f)
		}
	}
	signed := func(g ast.Expr, inv bool) ast.Expr {
		if inv {
			return egNeg(g)
		}
		return g
	}
	walk = func(x ast.Expr, inv bool) {
		switch n := x.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				out.c = egNeg(out.c)
				walk(n.Expr, inv)
				return
			}
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left, inv)
				walk(n.Right, inv)
				return
			case ast.BinaryDiv:
				walk(n.Left, inv)
				walk(n.Right, !inv)
				return
			}
		}
		if !containsVariable(x, variable) {
			attach(&out.c, x, inv)
			return
		}
		if g, isExp := egExponentOf(x, variable); isExp {
			out.g = egAdd(out.g, signed(g, inv))
			out.hasExp = true
			return
		}
		if call, isCall := x.(*ast.CallExpr); isCall && call.Callee != nil && strings.EqualFold(call.Callee.Name, "sqrt") && len(call.Args) == 1 {
			if g, isExp := egExponentOf(call.Args[0], variable); isExp {
				half := egDiv(g, egNum(2))
				out.g = egAdd(out.g, signed(half, inv))
				out.hasExp = true
				attach(&out.unit, egDiv(x, egCall("exp", half)), inv)
				return
			}
		}
		if pw, isPow := x.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow {
			if g, isExp := egExponentOf(pw.Left, variable); isExp {
				if lit, okL := extractSimpleRationalLiteral(pw.Right); okL && lit != nil {
					out.g = egAdd(out.g, signed(egMul(egRat(lit), g), inv))
					out.hasExp = true
					return
				}
			}
		}
		attach(&out.r, x, inv)
	}
	walk(e, false)
	if !ok || !out.hasExp {
		return out, false
	}
	return out, true
}

// expGammaAnswer builds the antiderivative of the parsed integrand.
func expGammaAnswer(parsed ast.Expr, variable string) (ast.Expr, bool) {
	f, ok := egFactor(parsed, variable)
	if !ok {
		return nil, false
	}
	if ans, ok, handled := expLogAnswer(f, parsed, variable); handled {
		return ans, ok
	}
	if ans, ok, handled := expGammaFractionalAnswer(f, parsed, variable); handled {
		return ans, ok
	}
	c := newEgCtx(variable, parsed)
	// Exponent: g = P/Q over Q(params)(x).
	gn, gd, ok := c.norm(f.g)
	if !ok {
		return nil, false
	}
	gp, okP := astPolyCoeffsInVar(gn, variable)
	gq, okQ := astPolyCoeffsInVar(gd, variable)
	if !okP || !okQ {
		return nil, false
	}
	gpc, okA := c.polyCoeffs(gn)
	gqc, okB := c.polyCoeffs(gd)
	_ = gp
	_ = gq
	if !okA || !okB {
		return nil, false
	}
	x := ast.Expr(ast.NewVar(variable))
	gExpr, ok := c.simp(f.g)
	if !ok {
		return nil, false
	}
	_ = gExpr
	shape, ok := c.exponentShape(gpc, gqc)
	if !ok {
		return nil, false
	}
	rn, rd, ok := c.norm(f.r)
	if !ok {
		return nil, false
	}
	rnc, okN := c.polyCoeffs(rn)
	rdc, okD := c.polyCoeffs(rd)
	if !okN || !okD {
		return nil, false
	}
	expFull := egCall("exp", cloneExprAST(f.g))
	expA := egCall("exp", c.restore(shape.a))
	var acc *egExpIntegral
	switch {
	case shape.n == 1:
		acc, ok = c.expTimesRational(rnc, rdc, shape.k, x)
	case shape.n == -1:
		acc, ok = c.mobiusInverse(rn, rd, shape, x)
	default:
		u := ast.Expr(ast.NewSub(x, shape.rho))
		if egIsNum(shape.rho, 0) {
			u = x
		}
		acc, ok = c.gammaLaurent(rnc, rdc, shape, u, 1, egNum(1))
	}
	if !ok || len(acc.special) == 0 {
		return nil, false
	}
	elem, special := egOrZero(acc.elem), acc.specialSum(variable)
	if special == nil {
		// The special-function terms cancel: the integral is exp(g)*elem. The route answers it itself, because it runs
		// before the core for many parameters and after the core has failed otherwise (Ferratica-h3ae8).
		if normal, okS := c.simp(elem); okS {
			elem = normal
		}
	}
	total := egAdd(egMul(expFull, elem), egMul(expA, egOrZero(special)))
	return egMul(egMul(f.c, f.unit), total), true
}

func egOrZero(e ast.Expr) ast.Expr {
	if e == nil {
		return egNum(0)
	}
	return e
}

// egShape is g = a + k*(x-rho)^n.
type egShape struct {
	a, k, rho ast.Expr
	n         int
}

// exponentShape reads g = P/Q as A + k*(x-rho)^n, exactly.
func (c *egCtx) exponentShape(p, q []ast.Expr) (egShape, bool) {
	var sh egShape
	if len(q) == 1 {
		pc := make([]ast.Expr, len(p))
		for i := range p {
			v, ok := c.simp(egDiv(p[i], q[0]))
			if !ok {
				return sh, false
			}
			pc[i] = v
		}
		n := len(pc) - 1
		if n < 1 || n > 24 {
			return sh, false
		}
		if n == 1 {
			return egShape{a: pc[0], k: pc[1], rho: egNum(0), n: 1}, true
		}
		rho, ok := c.simp(egNeg(egDiv(pc[n-1], egMul(egNum(int64(n)), pc[n]))))
		if !ok {
			return sh, false
		}
		shifted, ok := c.shiftCoeffs(pc, rho)
		if !ok {
			return sh, false
		}
		for i := 1; i < n; i++ {
			if !c.isZero(shifted[i]) {
				return sh, false
			}
		}
		return egShape{a: shifted[0], k: shifted[n], rho: rho, n: n}, true
	}
	rho, delta, nn, ok := c.purePower(q)
	if !ok || nn > 24 || len(p) > nn+1 {
		return sh, false
	}
	// P - A*Q must be the constant k*delta, A = coefficient of x^nn in P over delta.
	a := egNum(0)
	if len(p) == nn+1 {
		a, ok = c.simp(egDiv(p[nn], delta))
		if !ok {
			return sh, false
		}
	}
	for i := 0; i < len(q); i++ {
		pi := egNum(0)
		if i < len(p) {
			pi = p[i]
		}
		rem, ok := c.simp(egSub(pi, egMul(a, q[i])))
		if !ok {
			return sh, false
		}
		if i >= 1 && !c.isZero(rem) {
			return sh, false
		}
		if i == 0 {
			k, ok := c.simp(egDiv(rem, delta))
			if !ok || c.isZero(k) {
				return sh, false
			}
			sh = egShape{a: a, k: k, rho: rho, n: -nn}
		}
	}
	return sh, true
}

// mobiusInverse is the case n = -1: t = 1/(x-rho), R(x) dx = -R(rho+1/t)/t^2 dt.
func (c *egCtx) mobiusInverse(rn, rd ast.Expr, sh egShape, x ast.Expr) (*egExpIntegral, bool) {
	const tName = "tq"
	if containsSymbolNamed(rn, tName) || containsSymbolNamed(rd, tName) {
		return nil, false
	}
	ct := c.withVariable(tName)
	t := ast.Expr(ast.NewVar(tName))
	image := substituteSymbolAST(ast.NewDiv(rn, rd), c.variable, egAdd(sh.rho, egDiv(egNum(1), t)))
	image = egNeg(egDiv(image, egPowInt(t, 2)))
	num, den, ok := ct.norm(image)
	if !ok {
		return nil, false
	}
	nc, okN := ct.polyCoeffs(num)
	dc, okD := ct.polyCoeffs(den)
	if !okN || !okD {
		return nil, false
	}
	acc, ok := ct.expTimesRational(nc, dc, sh.k, t)
	if !ok {
		return nil, false
	}
	back := egDiv(egNum(1), ast.NewSub(x, sh.rho))
	if sh.rho != nil && egIsNum(sh.rho, 0) {
		back = egDiv(egNum(1), x)
	}
	acc.elem = substituteSymbolAST(egOrZero(acc.elem), tName, back)
	for i := range acc.special {
		acc.special[i].function = substituteSymbolAST(acc.special[i].function, tName, back)
	}
	return acc, true
}

func containsSymbolNamed(e ast.Expr, name string) bool { return containsVariable(e, name) }

// gammaLaurent is |n| >= 2 (or n = -1 kept for symmetry): the cofactor is a Laurent polynomial in u = x-rho.
func (c *egCtx) gammaLaurent(rnc, rdc []ast.Expr, sh egShape, u ast.Expr, q int64, scale ast.Expr) (*egExpIntegral, bool) {
	var delta ast.Expr = rdc[0]
	pole := 0
	if len(rdc) > 1 {
		rho, d, m, ok := c.purePower(rdc)
		if !ok {
			return nil, false
		}
		same, ok := c.simp(egSub(rho, sh.rho))
		if !ok || !c.isZero(same) {
			return nil, false
		}
		delta, pole = d, m
	}
	shifted, ok := c.shiftCoeffs(rnc, sh.rho)
	if !ok {
		return nil, false
	}
	acc := &egExpIntegral{}
	n := big.NewRat(int64(sh.n), q)
	w := egPowRat(u, n)
	for i, ri := range shifted {
		if c.isZero(ri) {
			continue
		}
		coef, ok := c.simp(egDiv(egMul(ri, scale), delta))
		if !ok {
			return nil, false
		}
		m := big.NewRat(int64(i-pole), q)
		s := new(big.Rat).Quo(new(big.Rat).Add(m, big.NewRat(1, 1)), n)
		if !s.IsInt() {
			elem, scale, special := egGammaReduced(coef, u, m, n, sh.k)
			acc.elem = egAdd(acc.elem, elem)
			acc.addSpecial(scale, nil, special)
			continue
		}
		j := int(s.Num().Int64()) - 1
		elem, ei := egJ(j, sh.k, w)
		scale := egMul(coef, egRat(new(big.Rat).Quo(big.NewRat(1, 1), n)))
		acc.elem = egAdd(acc.elem, egMul(scale, elem))
		if !egIsNum(ei, 0) {
			acc.addSpecial(egMul(scale, ei), nil, egCall("Ei", egMul(sh.k, w)))
		}
	}
	return acc, true
}

// expGammaFallbackOutcome is the route as integrateExprPipeline calls it.
func expGammaFallbackOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsVariable(parsed, variable) {
		return nil, false
	}
	answerAST, ok := egRun(parsed, variable)
	if !ok {
		answerAST, ok = egRunLog(parsed, variable)
	}
	if !ok {
		return nil, false
	}
	answerAST = newEgCtx(variable, parsed).cleanup(answerAST)
	answer := strings.TrimSpace(formatExpr(answerAST))
	ver, accepted := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !accepted {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "exp-gamma refuted on %q: %s\n", expr, answer)
		}
		return nil, false
	}
	if !containsNamedSpecialFunction(answer) {
		if exact, _, certified := exactFieldCertificateForShippedString(expr, answer, variable); certified {
			ver = exact
		}
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "R(x)*exp(g(x)) with g = A + k*u^n, u affine: int u^m exp(k u^n) du = -(1/n) u^(m+1) (-k u^n)^(-s) Gamma(s, -k u^n), " +
		"s = (m+1)/n (NIST Handbook 8.8.13 and the chain rule; the unit u^(m+1)(-k u^n)^(-s) is locally constant, Corless-Jeffrey 1996), " +
		"for n > 0 without the unit's jumping constant: u^(m+1)/(m+1) M(s, s+1, k u^n), erf/erfi for s = 1/2 (NIST 8.2.3, 8.2.6, 8.5.2, 8.4.1), " +
		"Ei and elementary terms for an integer s (NIST 6.2.5), partial fractions at explicit poles; the answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "exp-gamma", "Exponential Integral / Incomplete Gamma", reason), true
}

func egRun(parsed ast.Expr, variable string) (answer ast.Expr, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "exp-gamma panic: %v\n", r)
			}
			answer, ok = nil, false
		}
	}()
	return expGammaAnswer(parsed, variable)
}

// egGammaReduced is coef * int u^m exp(k*u^n) du for a non-integer order s = (m+1)/n, with s brought into (0, 1) by
// parts (the recurrence NIST 8.8.2 in integral form), so that only Gamma(s0, .) of a small order is evaluated:
//
//	I(m) = (u^(m-n+1) E - (m-n+1) I(m-n)) / (k n)     (s > 1),
//	I(m) = (u^(m+1) E - k n I(m+n)) / (m+1)           (s < 0),     E = exp(k u^n)
//
// (both are d/du [u^p E] = p u^(p-1) E + k n u^(p+n-1) E). elem multiplies exp(g) in the caller, and scale multiplies
// special: every order m of one class modulo n ends in the same special.
func egGammaReduced(coef, u ast.Expr, m, n *big.Rat, k ast.Expr) (elem, scale, special ast.Expr) {
	one := big.NewRat(1, 1)
	m = new(big.Rat).Set(m)
	for guard := 0; guard < 64; guard++ {
		s := new(big.Rat).Quo(new(big.Rat).Add(m, one), n)
		switch {
		case s.Cmp(one) > 0:
			p := new(big.Rat).Sub(new(big.Rat).Add(m, one), n)
			kn := egMul(k, egRat(n))
			elem = egAdd(elem, egMul(coef, egDiv(egPowRat(u, p), kn)))
			coef = egMul(egNeg(egDiv(egRat(p), kn)), coef)
			m.Sub(m, n)
		case s.Sign() < 0:
			mp := new(big.Rat).Add(m, one)
			elem = egAdd(elem, egMul(coef, egDiv(egPowRat(u, mp), egRat(mp))))
			coef = egMul(egNeg(egDiv(egMul(k, egRat(n)), egRat(mp))), coef)
			m.Add(m, n)
		default:
			return elem, coef, egGammaTerm(u, m, n, k)
		}
	}
	return elem, coef, egGammaTerm(u, m, n, k)
}

func egRunLog(parsed ast.Expr, variable string) (answer ast.Expr, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = nil, false
		}
	}()
	if answer, ok = logGammaAnswer(parsed, variable); ok {
		return answer, true
	}
	return logPowerMonomialAnswer(parsed, variable)
}

// expLogAnswer is exp(g)*log(W) with g and W affine, by parts (the derivative of log W is W'/W):
//
//	int e^g log W dx = e^g log W / g' - (1/g') int e^g W'/W dx,
//
// and the last integral is exp(g)/(x-rho) of expTimesRational.
func expLogAnswer(f egFactored, parsed ast.Expr, variable string) (ast.Expr, bool, bool) {
	call, isCall := f.r.(*ast.CallExpr)
	if !isCall || call.Callee == nil || !(strings.EqualFold(call.Callee.Name, "log") || strings.EqualFold(call.Callee.Name, "ln")) || len(call.Args) != 1 {
		return nil, false, false
	}
	c := newEgCtx(variable, parsed)
	gc, okG := c.polyCoeffs(f.g)
	wc, okW := c.polyCoeffs(call.Args[0])
	if !okG || !okW || len(gc) != 2 || len(wc) != 2 {
		return nil, false, true
	}
	inner := egMul(egMul(wc[1], egCall("exp", cloneExprAST(f.g))), egDiv(egNum(1), call.Args[0]))
	sub, ok := egRun(inner, variable)
	if !ok {
		return nil, false, true
	}
	beta := gc[1]
	total := egSub(egMul(egCall("exp", cloneExprAST(f.g)), egCall("log", call.Args[0])), sub)
	return egMul(egMul(f.c, f.unit), egDiv(total, beta)), true, true
}

// egManyParameters is the number of free parameters from which expGammaManyParametersOutcome runs before the core.
const egManyParameters = 5

// expGammaManyParametersOutcome is expGammaFallbackOutcome for an integrand with egManyParameters or more free
// parameters, see integrateExprPipeline.
func expGammaManyParametersOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(collectFreeParams(parsed, variable)) < egManyParameters {
		return nil, false
	}
	return expGammaFallbackOutcome(expr, variable, opts, user)
}
