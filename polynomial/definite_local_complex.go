package polynomial

import "math/big"

// Expansions at infinity of the polylogarithms and of the exponential integrals in any direction of the
// complex plane, for dsEnv.callAtInfinity.

// logOfConstant is v.log, with the logarithm of a constant a + b*i with nonzero a and b written as
// log(a^2 + b^2)/2 + i*arg(a + b*i), so that log(1+i) - log(1-i) is i*pi/2.
func (v *dfEnv) logOfConstant(c *dfForm) *dfForm {
	if len(c.terms) < 2 || !c.isConstant() || v.isReal(c) {
		return v.log(c)
	}
	re, im, ok := v.parts(c)
	if !ok || re.isZero() || im.isZero() || v.sign(re) == 0 || v.sign(im) == 0 {
		return v.log(c)
	}
	angle := v.call("arctan", []*dfForm{v.div(im, re)})
	if v.sign(re) < 0 {
		angle = v.add(angle, v.scale(dfPiForm, big.NewRat(int64(v.sign(im)), 1)))
	}
	size := v.log(v.add(v.powInt(re, 2), v.powInt(im, 2)))
	return v.add(v.scale(size, dfHalfRat), v.mul2(dfImagUnit, angle))
}

// polylogAtInfinity is the inversion formula for an integer order n >= 2,
//
//	Li_n(u) = (-1)^(n-1)*Li_n(1/u) - (2*pi*i)^n/n! * B_n(1/2 + log(-u)/(2*pi*i)),  u not in (0, 1],
//
// NIST Handbook 25.12.13 with s = n and 25.11.14. On the cut, u > 1, the principal logarithm of -u has the
// imaginary part pi. That is the value from below the cut, where Im Li_n(u) = -pi*log(u)^(n-1)/(n-1)!, and it
// is the principal value of the evaluator. An expansion that runs beside the cut gets its side from dsEnv.log.
func (d *dsEnv) polylogAtInfinity(a *dfAtom, s *dsSeries) *dsSeries {
	v := d.v
	order, ok := a.args[0].rat()
	if !ok || !order.IsInt() || order.Cmp(big.NewRat(2, 1)) < 0 || order.Cmp(big.NewRat(40, 1)) > 0 {
		v.fail("polylog of an argument that tends to infinity could not be expanded")
	}
	n := order.Num().Int64()
	log := d.log(d.negated(s))
	mirrored := d.callAt(&dfAtom{kind: dfCall, name: "polylog", args: []*dfForm{a.args[0], dfZeroForm}}, nil, d.power(s, dfMinusOneRat))
	if n%2 == 0 {
		mirrored = d.negated(mirrored)
	}
	parts := []*dsSeries{mirrored}
	power := d.constant(dfOneForm) // log(-u)^(n-k), from k = n down
	for k := n; k >= 0; k-- {
		if k%2 == 0 {
			parts = append(parts, d.scaled(power, v.polylogInversionTerm(n, k)))
		}
		if k > 0 {
			power = d.times(power, log)
		}
	}
	return d.sum(parts...)
}

// polylogInversionTerm is the coefficient of log(-u)^(n-k) above for an even k:
// -(2*pi*i)^k/(k!*(n-k)!) * B_k(1/2), with B_k(1/2) = (2^(1-k) - 1)*B_k (NIST Handbook 24.4.27).
func (v *dfEnv) polylogInversionTerm(n, k int64) *dfForm {
	b, err := BernoulliNumber(int(k))
	if err != nil {
		v.fail("a Bernoulli number could not be computed")
	}
	half := new(big.Rat).SetFrac(big.NewInt(2), new(big.Int).Lsh(big.NewInt(1), uint(k)))
	c := new(big.Rat).Mul(b, half.Sub(half, dfOneRat))
	c.Mul(c, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(k))))
	c.Quo(c, new(big.Rat).SetInt(new(big.Int).Mul(new(big.Int).MulRange(1, k), new(big.Int).MulRange(1, n-k))))
	if k%4 == 0 {
		c.Neg(c)
	}
	return v.scale(v.powInt(dfPiForm, k), c)
}

// complexIntegralsAtInfinity expands the exponential integrals along a direction that is not the real axis,
// or beside it (x - i). The incomplete gamma function has the expansion NIST Handbook 8.11.2,
//
//	Gamma(s, z) = z^(s-1)*exp(-z)*(1 + O(1/z)),  abs(ph z) < 3*pi/2,
//
// which covers every principal argument. The others follow from it:
//
//	Ei(z) = log(z) - log(-z) - E1(-z)                         off the real axis (6.2.1-6.2.6),
//	Ci(z) = -(E1(i*z) + E1(-i*z))/2,                          abs(ph z) < pi/2 (6.5.5-6.5.6),
//	Si(z) = pi/2 + i/2*(E1(-i*z) - E1(i*z)),                  abs(ph z) < pi/2,
//
// with Si(-z) = -Si(z) and Ci(z) = Ci(-z) + log(z) - log(-z), and Si(i*w) = i*Shi(w), Ci(i*w) = Chi(w) +
// log(i*w) - log(w) on the imaginary axis, where Shi and Chi grow like exp(abs(w))/(2*abs(w)).
func (d *dsEnv) complexIntegralsAtInfinity(a *dfAtom, s *dsSeries) *dsSeries {
	v := d.v
	inverse := func(w *dsSeries) *dsSeries { return d.power(w, dfMinusOneRat) }
	e1 := func(w *dsSeries) *dsSeries {
		tail := d.times(d.exp(d.negated(w)), inverse(w))
		return d.sum(tail, d.boundedBy(d.times(tail, inverse(w))))
	}
	turn := func() *dsSeries { return d.sum(d.log(s), d.negated(d.log(d.negated(s)))) }
	d.requireLeading(s)
	re, im, ok := v.parts(s.terms[0].c)
	if !ok || d.oscillates(s.terms[0].q) {
		v.fail(a.name + " of an argument that tends to infinity could not be expanded")
	}
	switch a.name {
	case "GammaInc":
		tail := d.times(d.exp(d.negated(s)), d.complexPower(s, v.sub(a.args[0], dfOneForm)))
		return d.sum(tail, d.boundedBy(d.times(tail, inverse(s))))
	case "Ei":
		return d.sum(turn(), d.negated(e1(d.negated(s))))
	case "Shi", "Chi":
		if !im.isZero() {
			break
		}
		sign := int64(v.chooseSign(re))
		size := d.scaled(s, dfIntForm(sign))
		tail := d.scaled(d.times(d.exp(size), inverse(size)), dfRatForm(dfHalfRat))
		if a.name == "Shi" {
			tail = d.scaled(tail, dfIntForm(sign))
		}
		return d.sum(tail, d.boundedBy(d.times(tail, inverse(s))))
	case "Si", "Ci":
		if re.isZero() { // s = i*w
			w := d.scaled(s, v.neg(dfImagUnit))
			name := map[string]string{"Si": "Shi", "Ci": "Chi"}[a.name]
			out := d.complexIntegralsAtInfinity(&dfAtom{kind: dfCall, name: name}, w)
			if a.name == "Si" {
				out = d.scaled(out, dfImagUnit)
			}
			return out // the constant of Ci is smaller than the error
		}
		sign := int64(v.chooseSign(re))
		z := d.scaled(s, dfIntForm(sign))
		up, down := e1(d.scaled(z, dfImagUnit)), e1(d.scaled(z, v.neg(dfImagUnit)))
		if a.name == "Si" {
			half := v.scale(dfImagUnit, dfHalfRat)
			out := d.sum(d.constant(v.scale(dfPiForm, dfHalfRat)), d.scaled(down, half), d.scaled(up, v.neg(half)))
			return d.scaled(out, dfIntForm(sign))
		}
		out := d.scaled(d.sum(up, down), dfRatForm(big.NewRat(-1, 2)))
		if sign < 0 {
			out = d.sum(out, turn())
		}
		return out
	}
	v.fail(a.name + " of a complex argument that tends to infinity could not be expanded")
	return nil
}

// complexPower is the principal power s^r for an exponent that may hold parameters.
func (d *dsEnv) complexPower(s *dsSeries, r *dfForm) *dsSeries {
	if q, ok := r.rat(); ok {
		return d.power(s, q)
	}
	return d.exp(d.scaled(d.log(s), r))
}
