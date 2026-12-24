package ball

import "math"

// GammaUpper is the incomplete gamma function Gamma(a, z) = int_z^inf t^(a-1)*e^(-t) dt, with the principal power
// z^a (NIST 8.2.2). For a large |z| it takes the asymptotic expansion, and otherwise
// Gamma(a) - z^a/a*1F1(a; a+1; -z) (8.5.1, 8.2.3), or for a = -n the formula 8.4.15 with
// E1(z) = -gamma - Log z - sum_{k>=1} (-z)^k/(k*k!) (6.6.2).
func (c Ctx) GammaUpper(a, z Complex) Complex {
	if z.IsZero() {
		sign, known := a.Re.sign()
		if known && sign > 0 {
			return c.Gamma(a)
		}
		if !known {
			stop(Precision, "the sign of a parameter is not decided")
		}
		stop(Undefined, "the incomplete gamma function at 0")
	}
	if z.HasZero() {
		stop(Precision, "an argument cannot be told from 0")
	}
	if z.lower().float()*bitsPerE > float64(c.Prec)*0.9 {
		if v, ok := c.gammaUpperAsymptotic(a, z); ok {
			return v
		}
	}
	size := entire(z)
	extra := bitsPerE*(size+math.Max(0, z.Re.approx())) + 2*math.Log2(size+2) + 32
	w := c.more(extra + 2*math.Max(0, a.log2()))
	if a.IsReal() {
		if n, ok := a.Re.smallInt(); ok {
			if n > 0 && float64(n) < 8*float64(c.Prec) {
				// (n-1)!*e^(-z)*sum_{k<n} z^k/k! (8.4.8)
				sum, term := FromInt(1), FromInt(1)
				for k := int64(1); k < int64(n); k++ {
					w.tick(8)
					term = w.divReal(w.Mul(term, z), Int(k))
					sum = w.Add(sum, term)
				}
				return c.roundC(w.Mul(w.Mul(w.Gamma(a), w.Exp(z.Neg())), sum))
			}
			if n <= 0 {
				return c.roundC(w.gammaUpperNegative(-n, z))
			}
		}
	}
	if isPole(a) {
		stop(Limit, "a parameter is too large")
	}
	series := w.hyp([]Complex{a}, []Complex{w.addInt(a, 1)}, z.Neg())
	return c.roundC(w.Sub(w.Gamma(a), w.Mul(w.Div(w.Pow(z, a), a), series)))
}

// gammaUpperNegative is Gamma(-n, z) = (-1)^n/n!*(E1(z) - e^(-z)*sum_{k<n} (-1)^k*k!/z^(k+1)) (NIST 8.4.15).
func (c Ctx) gammaUpperNegative(n int, z Complex) Complex {
	if float64(n) > 8*float64(c.Prec) {
		stop(Limit, "a parameter is too large")
	}
	e1 := c.Add(c.Log(z), FromReal(c.EulerGamma())).Neg()
	e1 = c.Sub(e1, c.powerOverK(z.Neg()))
	if n == 0 {
		return e1
	}
	inv := c.invC(z)
	sum, term := FromInt(0), inv
	for k := int64(0); k < int64(n); k++ {
		c.tick(8)
		sum = c.Add(sum, term)
		term = c.Mul(c.scaleInt(term, -(k+1)), inv)
	}
	v := c.Sub(e1, c.Mul(c.Exp(z.Neg()), sum))
	if n%2 == 1 {
		v = v.Neg()
	}
	return c.Div(v, c.Gamma(FromInt(int64(n+1))))
}

// powerOverK is sum_{k>=1} z^k/(k*k!) = z*2F2(1, 1; 2, 2; z).
func (c Ctx) powerOverK(z Complex) Complex {
	one, two := FromInt(1), FromInt(2)
	return c.Mul(z, c.hyp([]Complex{one, one}, []Complex{two, two}, z))
}

// gammaUpperAsymptotic is z^(a-1)*e^(-z)*(sum_{k<n} u_k + R_n) with u_k = b*(b-1)...(b-k+1)/z^k, b = a-1 (NIST 8.11.2).
//
// The bound of R_n. Substituting t -> z+t, Gamma(a, z) = z^b*e^(-z)*int_0^inf e^(-t)*(1+t/z)^b dt. Let
// phi = |ph z| <= pi and d = max(0, phi-pi/2). The path is turned to ph t = d/2, away from the singularity t = -z, so
// that |e^(-t)| = e^(-|t|*C) with C = cos(d/2) >= cos(pi/4), and |1+s*t/z| >= C for 0 <= s <= 1. Taylor's formula
// for (1+u)^b,
//
//	r_n(u) = n*C(b,n)*u^n*int_0^1 (1-s)^(n-1)*(1+s*u)^(b-n) ds,
//
// is at most |C(b,n)|*|u|^n*C^(Re b-n)*e^(pi*|Im b|) for n >= Re b. Integrated, with int |t|^n*|e^(-t)| |dt| =
// n!/C^(n+1): |R_n| <= |u_n|*C^(Re b-2n-1)*e^(pi*|Im b|). For z < 0 this is the value with ph z = pi.
//
// ok is false where the bound does not reach the precision.
func (c Ctx) gammaUpperAsymptotic(a, z Complex) (Complex, bool) {
	w := c.more(16 + math.Max(0, a.log2()))
	b := w.addInt(a, -1)
	inv := w.invC(z)
	cosine := 1.0
	if z.Re.mid.Sign() < 0 {
		phi := math.Atan2(math.Abs(z.Im.approx()), z.Re.approx())
		slack := 1e-9 + 4*(z.Re.rad.add(z.Im.rad)).div(z.lower()).float()
		cosine = math.Cos(math.Min((phi-math.Pi/2+slack)/2, math.Pi/4)) * (1 - 1e-12)
	}
	logCos := math.Log(cosine)
	reB, imB := b.Re.approx()+b.Re.rad.float(), math.Abs(b.Im.approx())+b.Im.rad.float()
	sum, u := FromInt(1), FromInt(1)
	last := math.Inf(1)
	for n := 1; ; n++ {
		w.tick(8)
		u = w.Mul(w.Mul(u, w.addInt(b, int64(1-n))), inv)
		if u.IsZero() {
			break // b is a whole number >= 0: the expansion ends
		}
		if float64(n) >= reB {
			r := u.upper().mul(magExp((reB-float64(2*n+1))*logCos + imB*3.1415926536 + 1e-9))
			if size := r.log2(); size < -float64(c.Prec) {
				sum = sum.widenLike(r, a.IsReal() && z.IsReal() && z.Re.mid.Sign() > 0) // for z < 0 the rest is complex
				break
			} else if size >= last {
				return Complex{}, false
			} else {
				last = size
			}
		} else if n > 1<<20 {
			return Complex{}, false
		}
		sum = w.Add(sum, u)
	}
	return c.roundC(w.Mul(w.Mul(w.Pow(z, b), w.Exp(z.Neg())), sum)), true
}

// ExpIntegralE is E_s(z) = z^(s-1)*Gamma(1-s, z) (NIST 8.19.1), 1/(s-1) at z = 0.
func (c Ctx) ExpIntegralE(s, z Complex) Complex {
	w := c.more(16)
	b := w.addInt(s, -1)
	if z.IsZero() {
		sign, known := b.Re.sign()
		if known && sign > 0 {
			return c.invC(b)
		}
		if !known {
			stop(Precision, "the sign of a parameter is not decided")
		}
		stop(Undefined, "the exponential integral E_n at 0")
	}
	return c.roundC(w.Mul(w.Pow(z, b), w.GammaUpper(b.Neg(), z)))
}

// powerOverKAny is powerOverK for a small and for a large argument: it is -E1(-z) - gamma - Log(-z).
func (c Ctx) powerOverKAny(z Complex) Complex {
	if z.IsZero() {
		return z
	}
	w := c.more(16)
	if z.lower().float()*bitsPerE > float64(c.Prec)*0.9 {
		if e1, ok := w.gammaUpperAsymptotic(FromInt(0), z.Neg()); ok {
			v := w.Add(e1, w.Add(w.Log(z.Neg()), FromReal(w.EulerGamma()))).Neg()
			if z.IsReal() {
				v.Im = Int(0)
			}
			return c.roundC(v)
		}
	}
	size := entire(z)
	return c.roundC(c.more(bitsPerE*2*size + 16).powerOverK(z))
}

// logPlusGamma is Log z + Euler's constant.
func (c Ctx) logPlusGamma(z Complex) Complex {
	if z.IsZero() {
		stop(Undefined, "a logarithmic singularity at 0")
	}
	return c.Add(c.Log(z), FromReal(c.EulerGamma()))
}

// Ei is the exponential integral gamma + Log z + sum_{k>=1} z^k/(k*k!) (NIST 6.6.1), with the imaginary part pi for
// z < 0. Left of the imaginary axis it is -E1(-z) +- pi*i.
func (c Ctx) Ei(z Complex) Complex {
	w := c.more(16)
	if z.Re.approx() < -1 {
		side := 1
		if !z.IsReal() {
			var known bool
			if side, known = z.Im.sign(); !known {
				stop(Precision, "the side of a branch cut is not decided")
			}
		}
		v := w.GammaUpper(FromInt(0), z.Neg()).Neg()
		turn := w.pi()
		if side < 0 {
			turn = turn.neg()
		}
		return c.roundC(Complex{v.Re, w.add(v.Im, turn)})
	}
	return c.roundC(w.Add(w.logPlusGamma(z), w.powerOverKAny(z)))
}

// Li is the logarithmic integral Ei(Log z) (NIST 6.2.8).
func (c Ctx) Li(z Complex) Complex {
	w := c.more(16)
	l := w.Log(z)
	if l.IsZero() {
		stop(Undefined, "the logarithmic integral at 1")
	}
	return c.roundC(w.Ei(l))
}

// evenOdd is (g(z)+g(-z))/2 and (g(z)-g(-z))/2 for g = powerOverK at u*z, u = 1 or i.
func (c Ctx) evenOdd(z Complex, circular bool) (even, odd Complex) {
	w := c.more(16 + math.Max(0, -2*z.log2()))
	arg := z
	if circular {
		arg = z.mulI()
	}
	up := w.powerOverKAny(arg)
	if circular && z.IsReal() {
		// the two values are conjugate
		return FromReal(c.round(up.Re)), Complex{Int(0), c.round(up.Im)}
	}
	down := w.powerOverKAny(arg.Neg())
	return c.roundC(shiftC(w.Add(up, down), -1)), c.roundC(shiftC(w.Sub(up, down), -1))
}

// Si is the sine integral, the odd part of powerOverK(i*z) over i (NIST 6.2.9, 6.6.5).
func (c Ctx) Si(z Complex) Complex { return c.Shi(z.mulI()).mulNegI() }

// Ci is the cosine integral gamma + Log z + the even part of powerOverK(i*z) (NIST 6.2.13, 6.6.6).
func (c Ctx) Ci(z Complex) Complex {
	head := c.logPlusGamma(z)
	even, _ := c.evenOdd(z, true)
	return c.Add(head, even)
}

// Shi is the hyperbolic sine integral (NIST 6.2.15).
func (c Ctx) Shi(z Complex) Complex {
	if z.IsZero() {
		return z
	}
	_, odd := c.evenOdd(z, false)
	if z.Re.IsZero() {
		odd.Re = Int(0)
	}
	return odd
}

// Chi is the hyperbolic cosine integral gamma + Log z + the even part of powerOverK (NIST 6.2.16).
func (c Ctx) Chi(z Complex) Complex {
	head := c.logPlusGamma(z)
	even, _ := c.evenOdd(z, false)
	return c.Add(head, even)
}

// Erf is the error function: 2*z/sqrt(pi)*1F1(1/2; 3/2; -z^2), or with the factor e^(-z^2) and 1F1(1; 3/2; z^2) where
// that has the positive terms (NIST 7.6.1, 7.6.2), or 1 - erfc z for a large z.
func (c Ctx) Erf(z Complex) Complex {
	if z.IsZero() {
		return z
	}
	w := c.more(16)
	z2 := w.Mul(z, z)
	if z2.lower().float()*bitsPerE > float64(c.Prec)*0.9 && z2.lower().float() > 1 {
		if z.Re.approx() < 0 {
			return c.Erf(z.Neg()).Neg()
		}
		v := w.Sub(FromInt(1), w.Erfc(z))
		if z.Re.IsZero() {
			v.Re = Int(0)
		}
		return c.roundC(v)
	}
	size := entire(z2)
	w = c.more(bitsPerE*(size-math.Abs(z2.Re.approx())) + 24)
	z2 = w.Mul(z, z)
	three := FromReal(Float(1.5))
	var sum Complex
	if z2.Re.approx() > 0 {
		sum = w.Mul(w.Exp(z2.Neg()), w.hyp([]Complex{FromInt(1)}, []Complex{three}, z2))
	} else {
		sum = w.hyp([]Complex{half()}, []Complex{three}, z2.Neg())
	}
	return c.roundC(w.divReal(shiftC(w.Mul(z, sum), 1), w.sqrt(w.pi())))
}

// Erfc is 1 - erf z, and Gamma(1/2, z^2)/sqrt(pi) for a large z right of the imaginary axis (NIST 7.11.2).
func (c Ctx) Erfc(z Complex) Complex {
	w := c.more(16)
	if z.Re.approx() < 0 {
		return c.roundC(w.Sub(FromInt(2), w.Erfc(z.Neg())))
	}
	z2 := w.Mul(z, z)
	if r := z2.lower().float(); r*bitsPerE > float64(c.Prec)*0.9 && r > 1 {
		if sign, known := z.Re.sign(); known && (sign > 0 || z.Im.mid.Sign() > 0) {
			if g, ok := w.gammaUpperAsymptotic(half(), z2); ok {
				return c.roundC(w.divReal(g, w.sqrt(w.pi())))
			}
		} else if known {
			return c.roundC(w.Sub(FromInt(2), w.Erfc(z.Neg())))
		}
	}
	w = c.more(16 + bitsPerE*math.Max(0, z2.Re.approx()))
	return c.roundC(w.Sub(FromInt(1), w.erfSeries(z)))
}

// erfSeries is erf z by its series.
func (c Ctx) erfSeries(z Complex) Complex {
	z2 := c.Mul(z, z)
	w := c.more(bitsPerE*entire(z2) + 24)
	z2 = w.Mul(z, z)
	sum := w.hyp([]Complex{half()}, []Complex{FromReal(Float(1.5))}, z2.Neg())
	return c.roundC(w.divReal(shiftC(w.Mul(z, sum), 1), w.sqrt(w.pi())))
}

// Erfi is -i*erf(i*z).
func (c Ctx) Erfi(z Complex) Complex { return c.Erf(z.mulI()).mulNegI() }

// Fresnel is C(z) and S(z) = int_0^z cos, sin (pi*t^2/2) dt, from C + i*S = (1+i)/2*erf(sqrt(pi)/2*(1-i)*z) and the
// same with -i for i (NIST 7.5.8).
func (c Ctx) Fresnel(z Complex) (cosine, sine Complex) {
	if z.IsZero() {
		return z, z
	}
	if z.Re.IsZero() { // C(i*y) = i*C(y), S(i*y) = -i*S(y)
		cosine, sine = c.Fresnel(z.mulNegI())
		return cosine.mulI(), sine.mulNegI()
	}
	w := c.more(16 + math.Max(0, -2*z.log2()))
	root := shift(w.sqrt(w.pi()), -1)
	one := Complex{Int(1), Int(-1)}
	up := shiftC(w.Mul(Complex{Int(1), Int(1)}, w.Erf(w.scale(w.Mul(one, z), root))), -1)
	if z.IsReal() {
		return FromReal(c.round(up.Re)), FromReal(c.round(up.Im))
	}
	down := shiftC(w.Mul(one, w.Erf(w.scale(w.Mul(one.conj(), z), root))), -1)
	return c.roundC(shiftC(w.Add(up, down), -1)), c.roundC(shiftC(w.Sub(up, down), -1).mulNegI())
}
