package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// A scalar consequence of a coordinate system on an arbitrary curve.
// All entries are in Q(x)[θ]. Using scalar consequences for the bounds
// in (R₂) allows a power basis with poles, including at singular fibres.
// No assumption on the splitting or ramification of the curve is needed.
type mrOperator struct {
	a   []mxPoly // coefficient of D^j at position j
	rhs []mxPoly
}

func mrClearTheta(row mxPoly, theta string) ([]mxPoly, bool) {
	common := mxOne()
	nums, dens := make([]mxPoly, len(row)), make([]mxPoly, len(row))
	for i, v := range row {
		var err error
		nums[i], dens[i], err = mxFromRF(v, theta)
		if err != nil {
			return nil, false
		}
		common = mxLCM(common, dens[i])
	}
	for i := range row {
		q, ok := mxExactDiv(common, dens[i])
		if !ok {
			return nil, false
		}
		nums[i] = mxMul(nums[i], q)
	}
	return nums, true
}

// Replace u by v/E in L(u), expanding each derivative by Leibniz.
func (cv *mrCurve) clearCoordinate(row mxPoly, d int, E mxPoly) (mrOperator, bool) {
	if mxDeg(E) > 0 {
		b := make(mxPoly, len(row))
		copy(b[d+1:], row[d+1:])
		h := mxToRF(E, cv.theta).Inv()
		for k := 0; k <= d; k++ {
			for j := k; j <= d; j++ {
				c := polynomial.NewRationalConst(new(big.Rat).SetInt(new(big.Int).Binomial(int64(j), int64(k))))
				b[j-k] = mxAt(b, j-k).Add(row[j].Mul(c).Mul(h)).Simplify()
			}
			if k < d {
				h = cv.D.DerivRationalFunc(h).Simplify()
			}
		}
		row = b
	}
	p, ok := mrClearTheta(row, cv.theta)
	if !ok || mxIsZero(p[d]) {
		return mrOperator{}, false
	}
	return mrOperator{p[:d+1], p[d+1:]}, true
}

// At a normal prime P a pole of order m lowers the valuation of D^j u
// by j. Outside the leading coefficient only the last derivative could
// contribute. At P | T use the primitive part of
//
//	Σ a_j T^(d-j) (DT)^j (-m)...(-m-j+1).
//
// Its P-content has order d+s, s=min(ord_P(a_j)-j), by independence
// of the falling factorials. A pole m>s must kill its reduction. The
// common content of the a_j covers the forcing case m<=s.
func (cv *mrCurve) normalBound(L mrOperator) (mxPoly, bool) {
	d := len(L.a) - 1
	lead := L.a[d]
	T, ok := mxExactDiv(lead, mrThetaGCD(lead, mxDerivative(lead), cv.x))
	if !ok {
		return nil, false
	}
	T = mxMonic(T)
	if cv.isExp && mxRFZero(mxAt(T, 0)) {
		T = T[1:]
	}
	E := mxOne()
	if mxDeg(T) < 1 {
		return E, true
	}
	dt, err := mxPolyFromRF(cv.D.DerivRationalFunc(mxToRF(T, cv.theta)).Simplify(), cv.theta)
	if err != nil || mxDeg(mrThetaGCD(dt, T, cv.x)) != 0 {
		return nil, false
	}
	// Compute the content in the falling-factorial basis, before
	// multiplying by DT (a unit modulo T). Starting at the leading
	// coefficient keeps all gcds small, even for a moving prime.
	P := make([]mxPoly, d+1)
	var content, factor mxPoly
	for j := d; j >= 0; j-- {
		v := L.a[j]
		if !mxIsZero(v) {
			content = mrThetaGCD(content, v, cv.x)
			P[j] = mxMul(v, mxPow(T, d-j))
			factor = mrThetaGCD(factor, P[j], cv.x)
		}
	}
	E = content
	if cv.isExp {
		for len(E) > 1 && mxRFZero(E[0]) {
			E = E[1:]
		}
	}
	q := make([]mxPoly, d+1)
	for j, v := range P {
		if q[j], ok = mxExactDiv(v, factor); !ok {
			return nil, false
		}
	}
	orders, ok := cv.normalPoleOrders(q, dt, T)
	if !ok {
		return nil, false
	}
	if len(orders) == 0 {
		return E, true
	}
	h := make([]mxPoly, d+1)
	for j := range q {
		h[j] = mxMod(mxMul(mxMod(q[j], T), mxPow(dt, j)), T)
	}
	for _, m := range orders {
		if m > mrMaxExceptionalOrder {
			return nil, false
		}
		var v mxPoly
		c := big.NewRat(1, 1)
		for j := range h {
			v = mxAdd(v, mxScale(h[j], polynomial.NewRationalConst(new(big.Rat).Set(c))))
			c.Mul(c, big.NewRat(-m-int64(j), 1))
		}
		piece := mxGCD
		if len(cv.baseField.Extensions) == 0 {
			piece = func(a, b mxPoly) mxPoly { return mrThetaGCD(a, b, cv.x) }
		}
		if g := piece(T, v); mxDeg(g) > 0 {
			E = mxLCM(E, mxPow(g, int(m)))
		}
	}
	return E, true
}

// Top (or bottom) θ coefficient. D preserves the θ filtration at
// infinity, and also at zero for an exponential.
func (L mrOperator) edge(zero bool) (int, mxPoly, int) {
	order := func(p mxPoly) int {
		if zero {
			for i, c := range p {
				if !mxRFZero(c) {
					return -i
				}
			}
		}
		return mxDeg(p)
	}
	s := order(L.a[len(L.a)-1])
	for _, p := range L.a {
		if !mxIsZero(p) {
			s = max(s, order(p))
		}
	}
	a := make(mxPoly, len(L.a))
	for j, p := range L.a {
		a[j] = mxAt(p, absInt(s))
	}
	b := 0
	for _, p := range L.rhs {
		if !mxIsZero(p) {
			b = max(b, order(p)-s)
		}
	}
	return s, mxDense(a), b
}

// Choose an x-place witnessing that θ is a monomial. D log(u) has
// a simple pole. Du has a pole of order >=2 or a polynomial part.
func (cv *mrCurve) witnessPlace() (hzPoly, bool) {
	n, d, ok := hessRFToDense(cv.etaPrime, cv.x)
	if !ok || hzIsZero(n) {
		return nil, false
	}
	if cv.isExp && hzDeg(n) >= hzDeg(d) {
		return nil, true
	}
	factors, cert, err := factorUnivariateQCertifiedFn(hzToPOF(d, cv.x))
	if !cert || err != nil {
		return nil, false
	}
	for _, f := range factors {
		p, ok := hessPOFToDense(f)
		if !ok || hzDeg(p) < 1 {
			continue
		}
		ord := hzVal(d, p) - hzVal(n, p)
		if cv.isExp && ord >= 2 || !cv.isExp && ord == 1 {
			return p, true
		}
	}
	return nil, false
}

// Leading x coefficient in the residue field. P=nil denotes infinity.
func (cv *mrCurve) localX(v *polynomial.RationalFunc, P hzPoly) (int, hzPoly, bool) {
	n, d, ok := hessRFToDense(v, cv.x)
	if !ok || hzIsZero(n) {
		return 0, nil, false
	}
	if P == nil {
		return hzDeg(d) - hzDeg(n), hzConst(new(big.Rat).Quo(hzLead(n), hzLead(d))), true
	}
	a, b := hzVal(n, P), hzVal(d, P)
	n, _, _ = hzDivMod(n, hzPow(P, a))
	d, _, _ = hzDivMod(d, hzPow(P, b))
	inv, ok := hzInvMod(d, P)
	return a - b, hzMod(hzMul(n, inv), P), ok
}

// A nonzero rational coordinate of a residue-field polynomial gives
// necessary integer roots. Return bounds on both signs, including 0.
func mrIntegerRange(p hwPoly) (int, int, bool) {
	var f hzPoly
	for j, v := range p {
		if hzIsZero(v) {
			continue
		}
		coord := hzDeg(v)
		f = make(hzPoly, j+1)
		for k := range f {
			f[k] = hzCoef(p[k], coord)
		}
	}
	if len(f) < 2 {
		return 0, 0, len(f) == 1
	}
	roots, ok := rationalRootsCertified(hzToPOF(f, "m"), "m", false)
	if !ok {
		return 0, 0, false
	}
	lo, hi := 0, 0
	for _, r := range roots {
		if !r.IsInt() {
			continue
		}
		if !r.Num().IsInt64() || r.Num().Int64() < -mrMaxExceptionalOrder || r.Num().Int64() > mrMaxExceptionalOrder {
			return 0, 0, false
		}
		m := int(r.Num().Int64())
		lo, hi = min(lo, m), max(hi, m)
	}
	return lo, hi, true
}

// Beyond the forcing bound, a nonzero leading u(x) θ^m must satisfy
// Σ a_j (D_x + m η')^j u = 0. At the witness place m η' strictly
// dominates the logarithmic derivative of any rational function for
// m != 0. Thus the lowest x terms give a nonzero polynomial in m.
func (cv *mrCurve) expBound(L mrOperator, zero bool) (int, bool) {
	_, a, bound := L.edge(zero)
	if len(cv.baseField.Extensions) > 0 {
		return cv.towerExpBound(a, zero, bound)
	}
	P, ok := cv.witnessPlace()
	if !ok {
		return 0, false
	}
	h, c, ok := cv.localX(cv.etaPrime, P)
	if !ok {
		return 0, false
	}
	var ind hwPoly
	best := 0
	for j, v := range a {
		if mxRFZero(v) {
			continue
		}
		e, t, ok := cv.localX(v, P)
		if !ok {
			return 0, false
		}
		e += h * j
		if ind == nil || e < best {
			best = e
			ind = make(hwPoly, len(a))
		}
		if e == best {
			ind[j] = hzMul(t, hzPow(c, j))
			if P != nil {
				ind[j] = hzMod(ind[j], P)
			}
		}
	}
	lo, hi, ok := mrIntegerRange(ind)
	if zero {
		return max(bound, -lo), ok
	}
	return max(bound, hi), ok
}

// For θ = log η the top θ coefficient alone does not see its degree.
// Use a simple pole P of Dθ as a second filtration. At x-order l the
// leading operator of D^j is
//
//	∏_{i<j} ((l-i)P' + h ∂θ),   h = P Dθ mod P.
//
// Terms from earlier x-orders are known forcing terms. This is a
// triangular recurrence in x with ordinary polynomial equations in θ.
func (cv *mrCurve) logBound(L mrOperator) (int, bool) {
	s, top, bound := L.edge(false)
	if len(cv.baseField.Extensions) > 0 {
		return cv.towerLogBound(L, s, top, bound)
	}
	// For degree > bound the leading coefficient solves the homogeneous
	// top equation over Q(x). Its numerator degree bounds its P-order.
	a, ok := mrClearRow(top, cv.x)
	if !ok {
		return 0, false
	}
	_, last, ok := mrRationalBounds(a, nil, cv.x)
	if !ok {
		return 0, false
	}
	P, ok := cv.witnessPlace()
	if !ok || P == nil {
		return 0, false
	}
	R := hzRing{m: P}
	dp := R.red(mrPolynomialDerivative(P))
	ord, h, ok := cv.localX(cv.etaPrime, P)
	if !ok || ord != -1 {
		return 0, false
	}
	// H_j is the coefficient of P^(shift+j) in a_j.
	var H []hwPoly
	shift := 0
	maxDeg := -1
	for j, v := range L.a {
		for i, c := range v {
			if mxRFZero(c) {
				continue
			}
			e, t, ok := cv.localX(c, P)
			if !ok {
				return 0, false
			}
			e -= j
			if H == nil || e < shift {
				shift = e
				H = make([]hwPoly, len(L.a))
				maxDeg = -1
			}
			if e == shift {
				if H[j] == nil {
					H[j] = make(hwPoly, len(v))
				}
				H[j][i] = t
				maxDeg = max(maxDeg, i)
			}
		}
	}
	// At the first x-order compare the highest θ power. Terms involving
	// ∂θ drop degree, leaving an indicial polynomial in l.
	var ind hwPoly
	falling := hwPoly{hzInt(1)}
	for j, p := range H {
		ind = R.wAdd(ind, R.wScale(falling, R.wCoef(p, maxDeg)))
		falling = R.wMul(falling, hwPoly{hzScale(dp, big.NewRat(-int64(j), 1)), dp})
	}
	first, _, ok := mrIntegerRange(ind)
	if !ok {
		return 0, false
	}
	rhsDeg := -1
	for _, v := range L.rhs {
		rhsDeg = max(rhsDeg, mxDeg(v))
		for _, c := range v {
			if mxRFZero(c) {
				continue
			}
			e, _, ok := cv.localX(c, P)
			if !ok {
				return 0, false
			}
			first = min(first, e-shift)
		}
	}
	// Every coefficient of the x-expansion through 'last' has bounded
	// θ-degree. At least one contains the leading θ monomial of Y.
	prev := -1
	for l := first; l <= last; l++ {
		B := make([]hwPoly, len(H))
		prod := hwPoly{hzInt(1)}
		for j, p := range H {
			for i, t := range prod {
				B[i] = R.wAdd(B[i], R.wScale(p, t))
			}
			prod = R.wMul(prod, hwPoly{hzScale(dp, big.NewRat(int64(l-j), 1)), h})
		}
		delta := -len(B)
		for j, p := range B {
			if len(p) > 0 {
				delta = max(delta, len(p)-1-j)
			}
		}
		var condition hwPoly
		fall := hwPoly{hzInt(1)}
		for j, p := range B {
			condition = R.wAdd(condition, R.wScale(fall, R.wCoef(p, delta+j)))
			fall = R.wMul(fall, hwPoly{hzInt(-int64(j)), hzInt(1)})
		}
		_, hi, ok := mrIntegerRange(condition)
		if !ok {
			return 0, false
		}
		forcing := rhsDeg
		if prev >= 0 {
			forcing = max(forcing, prev+s)
		}
		prev = max(prev, hi)
		if forcing >= 0 {
			prev = max(prev, forcing-delta)
		}
		if prev > mrMaxExceptionalOrder {
			return 0, false
		}
	}
	return max(bound, prev), true
}

func (cv *mrCurve) coordinateBounds(row mxPoly, d int) (mrOperator, mxPoly, int, bool) {
	L, ok := cv.clearCoordinate(row, d, mxOne())
	if !ok {
		return L, nil, 0, false
	}
	E, ok := cv.normalBound(L)
	if !ok {
		return L, nil, 0, false
	}
	if cv.isExp {
		q, ok := cv.expBound(L, true)
		if !ok {
			return L, nil, 0, false
		}
		E = mxMul(E, mxMonomial(polynomial.NewRationalOne(), q))
	}
	L, ok = cv.clearCoordinate(row, d, E)
	if !ok {
		return L, nil, 0, false
	}
	var degree int
	if cv.isExp {
		degree, ok = cv.expBound(L, false)
	} else {
		degree, ok = cv.logBound(L)
	}
	return L, E, degree, ok
}

// A degree-preserving coprime image proves the resultant nonzero.
// Avoid coefficient swell in a Euclidean chain over Q(x) when a
// small rational specialization suffices. Otherwise use the polynomial
// gcd (mrGCD: a subresultant PRS under a work budget, then Brown's
// modular gcd). The Euclidean chain of mxGCD is only the fallback: with a nontrivial gcd its coefficients in x swell as well, and
// it did not finish on y³ = x + θ or on y³ − y = θ.
func mrThetaGCD(a, b mxPoly, x string) mxPoly {
	if mxDeg(a) == 0 || mxDeg(b) == 0 {
		return mxOne()
	}
	if mxDeg(a) > 0 && mxDeg(b) > 0 {
		for _, v := range []int64{1, -1, 2} {
			point := map[string]*big.Rat{x: big.NewRat(v, 1)}
			image := func(p mxPoly) hzPoly {
				f := make(hzPoly, len(p))
				for i, c := range p {
					r, why := parametricEvalRationalFunc(c, point)
					if why != "" {
						return nil
					}
					f[i] = r
				}
				return f
			}
			f, g := image(a), image(b)
			if hzDeg(f) == mxDeg(a) && hzDeg(g) == mxDeg(b) && hzDeg(hzGCD(f, g)) == 0 {
				return mxOne()
			}
		}
		if g, ok := mrGCD(mrAsPolynomial(a, mrThetaGCDVar), mrAsPolynomial(b, mrThetaGCDVar)); ok {
			if out, err := mxFromPolyOverField(g, mrThetaGCDVar); err == nil && !mxIsZero(out) {
				return mxMonic(out)
			}
		}
	}
	return mxGCD(a, b)
}

// mrThetaGCDVar stands for θ inside mrThetaGCD, whose arguments are coefficient lists.
const mrThetaGCDVar = "__mr_theta"
