// The algebra K(w)[S, C]/(S^2 - w, C^2 - 1 + w) of integrate_trig_elliptic.go: elements, products, inverses.

package polynomial

import ()

// talg is an element c0 + c1 S + c2 C + c3 S C of K(w)[S, C]/(S^2 - w, C^2 - 1 + w); index = (S power) +
// 2*(C power).
type talg [4]ekw

func algZero() talg { return talg{ekwZero(), ekwZero(), ekwZero(), ekwZero()} }
func algFromKW(a ekw) talg {
	t := algZero()
	t[0] = a
	return t
}
func algOne() talg { return algFromKW(ekwOne()) }

func (a talg) isZero() bool {
	for _, c := range a {
		if !c.isZero() {
			return false
		}
	}
	return true
}

func algAdd(cx *ekCtx, a, b talg) (talg, error) {
	var out talg
	for i := range out {
		c, err := ekwAdd(cx, a[i], b[i])
		if err != nil {
			return out, err
		}
		out[i] = c
	}
	return out, nil
}

func algNeg(a talg) talg {
	var out talg
	for i := range out {
		out[i] = ekwNeg(a[i])
	}
	return out
}

func algMul(cx *ekCtx, a, b talg) (talg, error) {
	out := algZero()
	oneMinusW := ekwPoly(ekPoly{ekConst(1), ekConst(-1)})
	w := ekwPoly(ekpW())
	for i := 0; i < 4; i++ {
		if a[i].isZero() {
			continue
		}
		for j := 0; j < 4; j++ {
			if b[j].isZero() {
				continue
			}
			prod, err := ekwMul(cx, a[i], b[j])
			if err != nil {
				return out, err
			}
			sPow, cPow := (i&1)+(j&1), (i>>1&1)+(j>>1&1)
			if sPow == 2 {
				if prod, err = ekwMul(cx, prod, w); err != nil {
					return out, err
				}
			}
			if cPow == 2 {
				if prod, err = ekwMul(cx, prod, oneMinusW); err != nil {
					return out, err
				}
			}
			idx := (sPow & 1) | (cPow&1)<<1
			if out[idx], err = ekwAdd(cx, out[idx], prod); err != nil {
				return out, err
			}
		}
	}
	return out, nil
}

// algConj flips the sign of the components odd in S (sFlip) and/or in C (cFlip).
func algConj(a talg, sFlip, cFlip bool) talg {
	out := a
	for i := range out {
		flip := (sFlip && i&1 == 1) != (cFlip && i>>1&1 == 1)
		if flip {
			out[i] = ekwNeg(a[i])
		}
	}
	return out
}

// inKW reports whether a lies in K(w): its S, C and S C coordinates are zero.
//
// The inverse of a lies in K(w) only if a does. Multiplication by r in K(w) scales each coordinate of
// the K(w)-basis 1, S, C, S C, so a*r = 1 with r in K(w) forces a = (1/r, 0, 0, 0). Callers that only
// want an inverse LINEAR in w (linearOf reads the first coordinate and needs the others zero) can
// therefore decline an a outside K(w) without inverting it. That inversion goes through the norm, the
// product of the three conjugates over Q(parameters), and it is where the prepass spent minutes on
// (a+b*sec(u)+c*tan(u))^(1/2)/sec(u)^(1/2) (RUBI 4.7.6).
func (a talg) inKW() bool {
	return a[1].isZero() && a[2].isZero() && a[3].isZero()
}

func algInv(cx *ekCtx, a talg) (talg, error) {
	if a.isZero() {
		return a, errEllipticDecline
	}
	if a.inKW() {
		// The norm of a in K(w) is a^4 and the conjugates are a itself, so the general formula
		// below returns a^3/a^4 = 1/a. Invert in K(w) directly.
		inv, err := ekwInv(cx, a[0])
		if err != nil {
			return a, err
		}
		return algFromKW(inv), nil
	}
	if cx.e1 && !cx.quadOdd && a[1].isZero() && a[2].isZero() && !a[3].isZero() && !a[0].isZero() {
		// E1 modes: a = alpha + beta S C inverts through alpha^2 - beta^2 w (1 - w). A factor of it other
		// than w and 1 - w is a quadratic pole with an odd part, which this route always declines
		// (ellipticParts.answer); saying so now spares the arithmetic of the full inversion.
		w1w := ekwPoly(ekPoly{ekConst(0), ekConst(1), ekConst(-1)})
		aa, err := ekwMul(cx, a[0], a[0])
		if err != nil {
			return a, err
		}
		bb, err := ekwMul(cx, a[3], a[3])
		if err != nil {
			return a, err
		}
		bw, err := ekwMul(cx, bb, w1w)
		if err != nil {
			return a, err
		}
		n2, err := ekwSub(cx, aa, bw)
		if err != nil {
			return a, err
		}
		num := n2.num
		if num.deg() > 2 {
			return a, errEllipticDecline
		}
		if num.deg() == 2 {
			disc := ekSub(cx, ekMul(cx, num[1], num[1]), ekMul(cx, ekConst(4), ekMul(cx, num[0], num[2])))
			if _, split := ellipticSqrtInK(disc); !split {
				return a, errEllipticDecline
			}
		}
	}
	c1 := algConj(a, true, false)
	c2 := algConj(a, false, true)
	c3 := algConj(a, true, true)
	rest, err := algMul(cx, c1, c2)
	if err != nil {
		return a, err
	}
	if rest, err = algMul(cx, rest, c3); err != nil {
		return a, err
	}
	norm, err := algMul(cx, a, rest)
	if err != nil {
		return a, err
	}
	if !norm[1].isZero() || !norm[2].isZero() || !norm[3].isZero() || norm[0].isZero() {
		return a, errEllipticDecline
	}
	ninv, err := ekwInv(cx, norm[0])
	if err != nil {
		return a, err
	}
	out := algZero()
	for i := range out {
		if out[i], err = ekwMul(cx, rest[i], ninv); err != nil {
			return a, err
		}
	}
	return out, nil
}

func algPow(cx *ekCtx, a talg, n int) (talg, error) {
	if n < 0 {
		inv, err := algInv(cx, a)
		if err != nil {
			return a, err
		}
		a, n = inv, -n
	}
	if n > ellipticMaxPower {
		return a, errEllipticDecline
	}
	out := algOne()
	var err error
	for i := 0; i < n; i++ {
		if out, err = algMul(cx, out, a); err != nil {
			return out, err
		}
	}
	return out, nil
}

// constantOf reads an element of K (only the first component, free of w).
func (a talg) constantOf(cx *ekCtx) (*RationalFunc, bool) {
	if !a[1].isZero() || !a[2].isZero() || !a[3].isZero() {
		return nil, false
	}
	return a[0].constant(cx)
}

// linearOf reads a polynomial of exact degree one in w (only the first component).
func (a talg) linearOf(cx *ekCtx) (ekPoly, bool) {
	if !a[1].isZero() || !a[2].isZero() || !a[3].isZero() {
		return nil, false
	}
	k := a[0]
	if k.den.deg() != 0 || k.num.deg() != 1 {
		return nil, false
	}
	inv, err := ekInv(cx, k.den[0])
	if err != nil {
		return nil, false
	}
	return ekpScale(cx, k.num, inv), true
}
