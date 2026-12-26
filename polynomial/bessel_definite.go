package polynomial

import (
	"math/big"
	"strings"
)

// The Bessel functions J, Y, I and K in the normal form of definite integration (definite_form.go), where an atom has the
// name besselj, bessely, besseli or besselk and the arguments (order, argument).
//
// J_n and I_n are entire for an integer n. J_nu and I_nu for any other order, and Y and K, have the cut u <= 0
// ((10.2.2), (10.2.3), (10.25.2), (10.25.3) of the NIST Handbook of Mathematical Functions).

func dfBesselKind(name string) byte {
	switch name {
	case "besselj", "bessely", "besseli", "besselk":
		return strings.ToUpper(name)[len(name)-1]
	}
	return 0
}

// dfBesselInteger is an integer order of moderate size.
func dfBesselInteger(order *dfForm) (int64, bool) {
	q, ok := order.rat()
	if !ok || !q.IsInt() || q.Num().CmpAbs(big.NewInt(1000)) > 0 {
		return 0, false
	}
	return q.Num().Int64(), true
}

// dfBesselEntire reports a function that is analytic at every argument.
func dfBesselEntire(name string, order *dfForm) bool {
	_, whole := dfBesselInteger(order)
	return whole && (name == "besselj" || name == "besseli")
}

// bessel builds a call: negative integer orders and the parity as in besselFold, and the value at 0.
func (v *dfEnv) bessel(name string, order, u *dfForm) *dfForm {
	kind := dfBesselKind(name)
	n, whole := dfBesselInteger(order)
	entire := kind == 'J' || kind == 'I'
	if whole && n < 0 {
		out := v.bessel(name, dfIntForm(-n), u)
		if n%2 != 0 && (kind == 'J' || kind == 'Y') {
			return v.neg(out)
		}
		return out
	}
	if u.isZero() {
		switch q, numeric := order.rat(); {
		case !entire:
			v.fail("division by zero")
		case whole && n == 0:
			return dfOneForm
		case numeric && q.Sign() > 0:
			return dfZeroForm
		}
	}
	if whole && entire && dfNegativeLeading(u) { // (10.11.1), (10.34.1)
		out := v.bessel(name, order, v.neg(u))
		if n%2 != 0 {
			return v.neg(out)
		}
		return out
	}
	return dfAtomForm(newDfAtom(dfCall, name, nil, order, u), dfOneRat)
}

// besselDerivative is the derivative with respect to the argument, as besselDerivativeInArgument.
func (v *dfEnv) besselDerivative(name string, order, u *dfForm) *dfForm {
	kind := dfBesselKind(name)
	above := v.bessel(name, v.add(order, dfOneForm), u)
	if order.isZero() {
		if kind == 'I' {
			return above
		}
		return v.neg(above)
	}
	below := v.bessel(name, v.sub(order, dfOneForm), u)
	switch kind {
	case 'I':
		return v.scale(v.add(below, above), dfHalfRat)
	case 'K':
		return v.scale(v.add(below, above), big.NewRat(-1, 2))
	}
	return v.scale(v.sub(below, above), dfHalfRat)
}

// besselSeries is sum weight(k) (-+1)^k (w/2)^(n+2k)/(k! (n+k)!) for a small w: J_n or I_n without a weight, (10.2.2),
// (10.25.2).
func (d *dsEnv) besselSeries(alternating bool, n int64, w *dsSeries, weight func(k int64) *dfForm) *dsSeries {
	return d.powerSeries(w, func(m int64) *dfForm {
		k := (m - n) / 2
		if m < n || (m-n)%2 != 0 {
			return dfZeroForm
		}
		den := new(big.Int).Lsh(new(big.Int).Mul(factorialBigInt(int(k)), factorialBigInt(int(n+k))), uint(m))
		c := new(big.Rat).SetFrac(big.NewInt(1), den)
		if alternating && k%2 == 1 {
			c.Neg(c)
		}
		if weight == nil {
			return dfRatForm(c)
		}
		return d.v.scale(weight(k), c)
	})
}

// besselAtZero expands a function whose argument s tends to 0; nil where Taylor's series applies.
func (d *dsEnv) besselAtZero(a *dfAtom, s *dsSeries) *dsSeries {
	v := d.v
	kind := dfBesselKind(a.name)
	n, whole := dfBesselInteger(a.args[0])
	if !whole || n < 0 {
		v.fail(a.name + " of an order that is not an integer stands at 0")
	}
	if kind == 'J' || kind == 'I' {
		return d.besselSeries(kind == 'J', n, s, nil)
	}
	if d.leadSign(s) < 0 {
		v.fail(a.name + " of a negative argument stands at a singular point")
	}
	// (10.8.1) and (10.31.1).
	alternating := kind == 'Y'
	half := d.scaled(s, dfRatForm(dfHalfRat))
	logarithmic := d.times(d.log(half), d.besselSeries(alternating, n, s, nil))
	digammas := d.besselSeries(alternating, n, s, func(k int64) *dfForm { // psi(k+1) + psi(n+k+1)
		sum := new(big.Rat)
		for _, m := range []int64{k, n + k} {
			for j := int64(1); j <= m; j++ {
				sum.Add(sum, big.NewRat(1, j))
			}
		}
		return v.sub(dfRatForm(sum), v.scale(v.eulerGamma(), big.NewRat(2, 1)))
	})
	finite := d.constant(dfZeroForm)
	for k := int64(0); k < n; k++ {
		c := new(big.Rat).SetFrac(factorialBigInt(int(n-k-1)), factorialBigInt(int(k)))
		if kind == 'K' && k%2 == 1 {
			c.Neg(c)
		}
		term := d.rational(c)
		if n != 2*k {
			term = d.scaled(d.power(half, big.NewRat(2*k-n, 1)), dfRatForm(c))
		}
		finite = d.sum(finite, term)
	}
	if kind == 'Y' {
		sum := d.sum(d.scaled(logarithmic, dfIntForm(2)), d.negated(finite), d.negated(digammas))
		return d.scaled(sum, v.inv(dfPiForm))
	}
	sign := int64(1)
	if n%2 == 1 {
		sign = -1
	}
	return d.sum(d.scaled(finite, dfRatForm(dfHalfRat)), d.scaled(digammas, dfRatForm(big.NewRat(sign, 2))), d.scaled(logarithmic, dfIntForm(-sign)))
}

// besselAtInfinity expands a function whose real argument s tends to infinity: J and Y are O(s^(-1/2)) (10.7.8), I and K
// have the first term of (10.40.1), (10.40.2) and an error of the next order.
func (d *dsEnv) besselAtInfinity(a *dfAtom, s *dsSeries) *dsSeries {
	v := d.v
	kind := dfBesselKind(a.name)
	if !v.isReal(a.args[0]) {
		v.fail(a.name + " of an order that is not real stands at infinity")
	}
	if d.leadSign(s) < 0 {
		n, _ := dfBesselInteger(a.args[0])
		if !dfBesselEntire(a.name, a.args[0]) {
			v.fail(a.name + " of a negative argument stands at infinity")
		}
		out := d.besselAtInfinity(a, d.negated(s))
		if n%2 != 0 {
			return d.negated(out)
		}
		return out
	}
	if kind == 'J' || kind == 'Y' {
		return d.boundedBy(d.power(s, big.NewRat(-1, 2)))
	}
	twoPi := v.scale(dfPiForm, big.NewRat(2, 1))
	lead := d.scaled(d.times(d.exp(s), d.power(s, big.NewRat(-1, 2))), v.pow(twoPi, big.NewRat(-1, 2)))
	if kind == 'K' {
		lead = d.scaled(d.times(d.exp(d.negated(s)), d.power(s, big.NewRat(-1, 2))), v.pow(v.scale(dfPiForm, dfHalfRat), dfHalfRat))
	}
	return d.sum(lead, d.boundedBy(d.times(lead, d.power(s, dfMinusOneRat))))
}
