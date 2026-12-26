package polynomial

import (
	"errors"
	"math/big"

	"ferratica/ast"
)

// Power series of the Bessel functions for the engine of series_taylor.go.

// errBesselSeries is the decline of a series with a Bessel function.
var errBesselSeries = errors.New("no series in whole powers was found: Y and K have a logarithm at 0, and J and I of an order that is not an integer a branch point")

// bessel is the expansion of F_nu(u), where F is J, Y, I or K and nu does not contain the variable. With a = u at
// the point and w = u - a:
//
//   - a = 0 and an integer order: (10.2.2) and (10.25.2) for J and I. Y and K have a logarithm there, which is only
//     expanded for a limit (besselLogarithmic).
//
//   - otherwise Bessel's equation (10.2.1), (10.25.1), z^2 F” + z F' + (s z^2 - nu^2) F = 0 with s = 1 for J, Y and -1
//     for I, K, gives the coefficients f_m of w^m from f_0 = F_nu(a) and f_1 = (nu/a) F_nu(a) -+ F_(nu+1)(a) (10.6.2),
//     (10.29.2):
//
//     a^2 (m+1)(m+2) f_(m+2) = -(a (m+1)(2m+1) f_(m+1) + (m^2 + s a^2 - nu^2) f_m + 2 s a f_(m-1) + s f_(m-2)).
func (t *tsEngine) bessel(call *ast.CallExpr, kind byte, env map[string]*tsSeries) (*tsSeries, error) {
	folded, _ := besselFold(call)
	if again, _ := besselCall(folded); again == nil {
		return t.eval(folded, env) // a value, or minus the function of the positive order
	}
	call, _ = besselCall(folded)
	for name := range env {
		if containsVariable(call.Args[0], name) {
			return nil, errSeriesDeclined
		}
	}
	arg, err := t.eval(call.Args[1], env)
	if err != nil {
		return nil, err
	}
	if t.logarithmIn(arg) {
		return nil, errSeriesDeclined
	}
	g, err := t.regular(arg)
	if err != nil {
		return nil, err
	}
	a := t.reduce(g[0])
	if a.isZero() {
		n, ok := besselIntegerOrder(call.Args[0])
		if !ok || n < 0 {
			return nil, errSeriesDeclined
		}
		if kind == 'J' || kind == 'I' {
			return t.besselAtZero(arg, n, kind, nil)
		}
		return t.besselLogarithmic(arg, n, kind)
	}
	if r, ok := spRationalConstant(a); ok && r.Sign() < 0 && !(kind == 'J' || kind == 'I') {
		return nil, errSeriesDeclined // on the cut of Y and K
	}
	if _, whole := besselIntegerOrder(call.Args[0]); !whole {
		if r, ok := spRationalConstant(a); !ok || r.Sign() < 0 {
			if ok {
				return nil, errSeriesDeclined
			}
		}
	}
	if err := t.nonzero(a); err != nil {
		return nil, err
	}
	nu, err := spFromAST(call.Args[0], t.g, true)
	if err != nil {
		return nil, errSeriesDeclined
	}
	inverse, err := spReciprocal(a, t.g, true)
	if err != nil {
		return nil, errSeriesDeclined
	}
	w := t.add(arg, t.constant(a), -1)
	if len(w.c) == 0 && w.prec == tsUnbounded {
		f0, err := t.besselConstant(call, 0, a)
		if err != nil {
			return nil, err
		}
		return t.constant(f0), nil
	}
	top := t.work
	if len(w.c) > 0 {
		top = t.work / w.val
	}
	f, err := t.besselTaylor(call, kind, nu, a, inverse, top)
	if err != nil {
		return nil, err
	}
	return t.compose(f, w)
}

// besselConstant is the constant F_(nu+by)(a).
func (t *tsEngine) besselConstant(call *ast.CallExpr, by int64, a *spPoly) (*spPoly, error) {
	text, _ := a.format(t.g)
	at, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, errSeriesDeclined
	}
	p, err := spFromAST(besselShifted(ast.NewCall(call.Callee.Name, call.Args[0], at), by), t.g, true)
	if err != nil {
		return nil, errSeriesDeclined
	}
	return t.reduce(p), nil
}

func (t *tsEngine) besselTaylor(call *ast.CallExpr, kind byte, nu, a, inverse *spPoly, top int) ([]*spPoly, error) {
	var failed error
	mul := func(x, y *spPoly) *spPoly {
		p, err := x.mul(y)
		if err != nil {
			failed = err
			return spZero()
		}
		return cancelInverses(t.reduce(p), t.g)
	}
	number := func(n int) *big.Rat { return big.NewRat(int64(n), 1) }
	f0, err := t.besselConstant(call, 0, a)
	if err != nil {
		return nil, err
	}
	next, err := t.besselConstant(call, 1, a)
	if err != nil {
		return nil, err
	}
	sign, s := -1, 1
	if kind == 'I' {
		sign = 1
	}
	if kind == 'I' || kind == 'K' {
		s = -1
	}
	f := []*spPoly{f0, mul(mul(nu, inverse), f0).add(next, sign)}
	inverseSquare := mul(inverse, inverse)
	middle := mul(a, a).add(spZero(), 1)
	if s < 0 {
		middle = middle.neg()
	}
	middle = middle.add(mul(nu, nu), -1) // s a^2 - nu^2
	for m := 0; m+2 <= top; m++ {
		sum := spScaled(mul(a, f[m+1]), number((m+1)*(2*m+1)))
		sum = sum.add(mul(middle.add(spConst(number(m*m)), 1), f[m]), 1)
		if m >= 1 {
			sum = sum.add(spScaled(mul(a, f[m-1]), number(2*s)), 1)
		}
		if m >= 2 {
			sum = sum.add(f[m-2], s)
		}
		f = append(f, spScaled(mul(sum, inverseSquare), big.NewRat(-1, int64((m+1)*(m+2)))))
	}
	return f, failed
}

// cancelInverses takes the common powers out of a generator and its reciprocal, which are two generators of g.
func cancelInverses(p *spPoly, g *spGens) *spPoly {
	inverseOf := map[string]int{}
	for i, name := range g.names {
		if g.inverse[i] {
			inverseOf[name] = i
		}
	}
	out := &spPoly{terms: make(map[string]*big.Int, len(p.terms)), den: p.den}
	for key, c := range p.terms {
		idx, exp := spKeyPairs(key)
		at := map[int]int{}
		for j, gi := range idx {
			at[gi] = j
		}
		for j, gi := range idx {
			if other, ok := inverseOf[g.names[gi]]; ok && !g.inverse[gi] {
				if k, ok := at[other]; ok {
					common := min(exp[j], exp[k])
					exp[j], exp[k] = exp[j]-common, exp[k]-common
				}
			}
		}
		var restIdx, restExp []int
		for j := range idx {
			if exp[j] > 0 {
				restIdx, restExp = append(restIdx, idx[j]), append(restExp, exp[j])
			}
		}
		k := spKey(restIdx, restExp)
		if out.terms[k] == nil {
			out.terms[k] = new(big.Int)
		}
		if out.terms[k].Add(out.terms[k], c); out.terms[k].Sign() == 0 {
			delete(out.terms, k)
		}
	}
	return out
}

// compose is sum f_k w^k for a series w without a constant term; the terms of f that are left out are beyond t.work.
func (t *tsEngine) compose(f []*spPoly, w *tsSeries) (*tsSeries, error) {
	out := &tsSeries{prec: tsUnbounded}
	for k := len(f) - 1; k >= 0; k-- {
		var err error
		if out, err = t.mul(out, w); err != nil {
			return nil, err
		}
		out = t.add(out, t.constant(f[k]), 1)
	}
	out.prec = min(out.prec, t.work)
	return t.trim(out), nil
}

// besselAtZero is, for a series z without a constant term and with an optional weight c_k,
//
//	(z/2)^n sum c_k (-+z^2/4)^k/(k! (n+k)!),
//
// which is J_n(z) or I_n(z) without the weight (10.2.2), (10.25.2).
func (t *tsEngine) besselAtZero(z *tsSeries, n int, kind byte, weight func(k int) *spPoly) (*tsSeries, error) {
	if len(z.c) == 0 && z.prec != tsUnbounded {
		return nil, errSeriesWiden
	}
	valuation := max(1, z.val)
	top := t.work / valuation
	f := make([]*spPoly, top+1)
	for i := range f {
		f[i] = spZero()
	}
	denominator := new(big.Int).Lsh(factorialBigInt(min(n, top+1)), uint(min(n, top+1))) // 2^(n+2k) k! (n+k)!
	for k := 0; n+2*k <= top; k++ {
		if k > 0 {
			denominator.Mul(denominator, big.NewInt(4*int64(k)*int64(n+k)))
		}
		c := new(big.Rat).SetFrac(big.NewInt(1), denominator)
		if (kind == 'J' || kind == 'Y') && k%2 == 1 {
			c.Neg(c)
		}
		if weight == nil {
			f[n+2*k] = spConst(c)
		} else {
			f[n+2*k] = spScaled(weight(k), c)
		}
	}
	return t.compose(f, z)
}

// besselLogarithmic is Y_n(z) or K_n(z) for z -> 0+, by (10.8.1) and (10.31.1), with the logarithm of the variable
// as a constant of the engine. It is for the limits only, where t.logarithm is set.
func (t *tsEngine) besselLogarithmic(z *tsSeries, n int, kind byte) (*tsSeries, error) {
	logarithm, err := t.logarithmOf(z)
	if err != nil {
		return nil, err
	}
	halfLog, err := t.eval(ast.NewCall("log", integerAST(2)), nil)
	if err != nil {
		return nil, err
	}
	logarithm = t.add(logarithm, halfLog, -1) // ln(z/2)
	regular, err := t.besselAtZero(z, n, kind, nil)
	if err != nil {
		return nil, err
	}
	gammaSymbol, err := t.eval(&ast.Symbol{Name: "EulerGamma"}, nil)
	if err != nil {
		return nil, err
	}
	digammas, err := t.besselAtZero(z, n, kind, func(k int) *spPoly { // psi(k+1) + psi(n+k+1), by (5.4.14)
		sum := new(big.Rat)
		for _, m := range []int{k, n + k} {
			for j := 1; j <= m; j++ {
				sum.Add(sum, big.NewRat(1, int64(j)))
			}
		}
		return spConst(sum).add(spScaled(gammaSymbol.at(0), big.NewRat(2, 1)), -1)
	})
	if err != nil {
		return nil, err
	}
	product, err := t.mul(logarithm, regular)
	if err != nil {
		return nil, err
	}
	// The finite sum: sum_(k<n) (n-k-1)!/k! (+-1)^k (z/2)^(2k-n).
	finite := &tsSeries{prec: tsUnbounded}
	if n > 0 {
		inverse, err := t.inverse(z)
		if err != nil {
			return nil, err
		}
		for k := 0; k < n; k++ {
			c := new(big.Rat).SetFrac(factorialBigInt(n-k-1), factorialBigInt(k))
			if kind == 'K' && k%2 == 1 {
				c.Neg(c)
			}
			base, power := inverse, n-2*k
			if power < 0 {
				base, power = z, -power
				c.Quo(c, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(power))))
			} else {
				c.Mul(c, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(power))))
			}
			term := t.constant(spConst(c))
			for ; power > 0; power-- {
				if term, err = t.mul(term, base); err != nil {
					return nil, err
				}
			}
			finite = t.add(finite, term, 1)
		}
	}
	if kind == 'Y' { // (2 ln(z/2) J_n - finite - digammas)/pi
		out := t.add(t.add(t.add(product, product, 1), finite, -1), digammas, -1)
		overPi, err := t.eval(ast.NewDiv(integerAST(1), &ast.Symbol{Name: "pi"}), nil)
		if err != nil {
			return nil, err
		}
		return t.mul(out, overPi)
	}
	sign := 1 // (finite + (-1)^n digammas)/2 - (-1)^n ln(z/2) I_n
	if n%2 == 1 {
		sign = -1
	}
	half, err := t.mul(t.add(finite, digammas, sign), t.constant(spConst(big.NewRat(1, 2))))
	if err != nil {
		return nil, err
	}
	return t.add(half, product, -sign), nil
}

// logarithmOf is ln z for z = c h^m (1 + ...) with c > 0 and h -> 0+: ln c + m ln h + ln(1 + ...).
func (t *tsEngine) logarithmOf(z *tsSeries) (*tsSeries, error) {
	if t.logarithm == "" {
		return nil, errSeriesDeclined
	}
	if len(z.c) == 0 {
		if z.prec != tsUnbounded {
			return nil, errSeriesWiden
		}
		return nil, errSeriesDeclined
	}
	lead := t.reduce(z.c[0])
	if t.constantSign(lead) <= 0 {
		return nil, errSeriesDeclined
	}
	inverse, err := spReciprocal(lead, t.g, true)
	if err != nil {
		return nil, errSeriesDeclined
	}
	unit := &tsSeries{c: append([]*spPoly{}, z.c...), prec: z.prec}
	if z.prec != tsUnbounded {
		unit.prec -= z.val
	}
	if unit, err = t.mul(unit, t.constant(inverse)); err != nil {
		return nil, err
	}
	slope, err := t.logDerivative(unit)
	if err != nil {
		return nil, err
	}
	start := spZero()
	if !spEqual(lead, spConst(big.NewRat(1, 1))) {
		if start, err = t.kernel("log", lead); err != nil {
			return nil, err
		}
	}
	gi, err := t.g.intern(t.logarithm, false, true)
	if err != nil {
		return nil, err
	}
	start = start.add(spScaled(spGen(gi), big.NewRat(int64(z.val), 1)), 1)
	return t.integrate(start, slope, unit.prec)
}

// logarithmIn reports a coefficient of s with the logarithm of the variable, which only sums, products and quotients
// may have: the other rules take the coefficients for constants.
func (t *tsEngine) logarithmIn(s *tsSeries) bool {
	if t.logarithm == "" {
		return false
	}
	for _, c := range s.c {
		if c != nil && t.mentionsLogarithm(c) {
			return true
		}
	}
	return false
}

// constantSign is the sign of a real number without symbols, 0 where it is not known.
func (t *tsEngine) constantSign(p *spPoly) int {
	if r, ok := spRationalConstant(p); ok {
		return r.Sign()
	}
	text, _ := p.format(t.g)
	return besselConstantSign(text)
}

// besselConstantSign is the sign of the number text, by its certain digits, or 0.
func besselConstantSign(text string) int {
	e, err := NewDigitsEvaluator(text, "")
	if err != nil {
		return 0
	}
	v := e.Eval(nil, 5)
	if v.Err != "" || v.Re == "" {
		return 0
	}
	re, _, err := big.ParseFloat(v.Re, 10, 64, big.ToNearestEven)
	im, _, errIm := big.ParseFloat(v.Im, 10, 64, big.ToNearestEven)
	if err != nil || errIm != nil || im.Sign() != 0 {
		return 0
	}
	return re.Sign()
}
