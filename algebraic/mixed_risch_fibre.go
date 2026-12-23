package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Use T=1/θ at infinity and T=θ at zero. Write
//
//	a = a0 T^(-d) U(T), U(0)=1,    y = b T^(-d/n) U^(1/n), b^n=a0.
//
// Weight w means the coefficient of T^(-w/n). Put g=gcd(n,d), r=n/g.
// A place corresponds to one irreducible factor P of t^g-a0, t=b^r.
// Its residue field is k[t]/P. We store coefficients modulo P(b^r):
// at a given weight only b^i with d*i=w mod n can occur. Thus each
// coefficient belongs to a single copy b^s k[t]/P, 0<=s<r. This
// also records the twist of the leading coefficient at ramified places.
type mrFibre struct {
	cv              *mrCurve
	d, r, sign      int // sign = +1 at infinity, -1 at zero
	unit, modulus   mxPoly
	dlogB           *polynomial.RationalFunc
	places          []mrPlace
	geometricDegree int                      // degree of b over Q̄(x)
	scale           *polynomial.RationalFunc // b^geometricDegree = scale·ω
}

type mrPlace struct {
	mod, idempotent mxPoly // P(b^r), CRT projector in k[b]/(b^n-a0)
	// phi is the monic Q-irreducible factor of Z^l − c behind mod (b^geometricDegree = scale·ω,
	// phi(ω) = 0); nil for the single place of l = 1, or when its coefficients are not rational.
	phi hzPoly
}

func (cv *mrCurve) fibre(zero bool) (*mrFibre, bool) {
	a, err := mxPolyFromRF(cv.a, cv.theta)
	if err != nil || mxIsZero(a) {
		return nil, false
	}
	f := &mrFibre{cv: cv, d: cv.d, sign: 1}
	if zero {
		e := 0
		for mxRFZero(a[e]) {
			e++
		}
		f.d, f.sign, a = -e, -1, a[e:]
	} else {
		a = mxReverse(a, cv.d)
	}
	lc := a[0]
	f.unit = mxScale(a, lc.Inv())
	f.dlogB = cv.baseField.DerivOp.DerivRationalFunc(lc).Div(lc).Div(mxRatConst(int64(cv.n))).Simplify()
	f.modulus = mxSub(mxMonomial(polynomial.NewRationalOne(), cv.n), mxConst(lc))
	g := mrIntGCD(cv.n, f.d)
	f.r = cv.n / g

	// a0=c h^l, where l is the gcd of g and the finite orders of
	// a0. Over an algebraic closure of the constants the factors
	// t^(g/l)-ζ h (ζ^l=c) are irreducible by the orders of h.
	// Group them by the certified Q-factors of Z^l-c. This includes
	// x-dependent residue extensions, not just constant extensions.
	l, h, c, ok := mrSpecialPower(lc, cv.x, g)
	if !ok {
		return nil, false
	}
	f.geometricDegree, f.scale = cv.n/l, h
	if l == 1 {
		f.places = []mrPlace{{mod: f.modulus, idempotent: mxOne()}}
		return f, true
	}
	p := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), l).Sub(polynomial.NewPolyOverFieldConst(c))
	factors, cert, err := factorUnivariateQCertifiedFn(p)
	if err != nil || !cert {
		return nil, false
	}
	product := mxOne()
	for _, factor := range factors {
		if factor.Degree() < 1 {
			continue
		}
		var mod mxPoly
		for j, v := range coeffsFromPoly(factor, factor.Degree()+1) {
			mod = mxAdd(mod, mxMonomial(v.Mul(powRationalFunc(h, factor.Degree()-j)), j*(cv.n/l)))
		}
		mod = mxMonic(mod)
		co, ok := mxExactDiv(f.modulus, mod)
		if !ok {
			return nil, false
		}
		inv, ok := mxInvMod(co, mod)
		if !ok {
			return nil, false
		}
		place := mrPlace{mod: mod, idempotent: mxMul(co, inv)}
		if dense, ok := polyOverFieldDenseCoeffs(factor, factor.Degree()+1); ok {
			place.phi = hzMonic(hzPoly(dense))
		}
		f.places = append(f.places, place)
		product = mxMul(product, mod)
	}
	return f, mxEqual(product, f.modulus)
}

// Keep weights >= low in the Puiseux expansion, before reducing at
// any place. This includes lower terms of polar coordinates even when
// their principal parts cancel on just one orbit.
type mrSeries map[int]mxPoly

func (f *mrFibre) expand(u mrElem, low int) (mrSeries, bool) {
	n := f.cv.n
	out := mrSeries{}
	for i, v := range u {
		if mxRFZero(v) {
			continue
		}
		num, den, err := mxFromRF(v, f.cv.theta)
		if err != nil || mxIsZero(num) {
			return nil, false
		}
		order := func(p mxPoly) (mxPoly, int) {
			if f.sign == 1 {
				return mxReverse(p, mxDeg(p)), mxDeg(p)
			}
			j := 0
			for mxRFZero(p[j]) {
				j++
			}
			return p[j:], -j
		}
		num, a := order(num)
		den, b := order(den)
		top := n*(a-b) + f.d*i
		if top < low {
			continue
		}
		m := (top - low) / n
		q := seriesQuotient(num, den, m)
		power := seriesRationalPower(f.unit, big.NewRat(int64(i), int64(n)), m)
		for j, v := range mxMul(q, power) {
			if j <= m && !mxRFZero(v) {
				w := top - n*j
				out[w] = mxAdd(out[w], mxMonomial(v, i))
			}
		}
	}
	return out, true
}

func (s mrSeries) highest(place mrPlace, top int) int {
	for w, v := range s {
		if w > top && !mxIsZero(mxMod(v, place.mod)) {
			top = w
		}
	}
	return top
}

// In the weight-w copy of the residue field, D acts on b^i by
// i·Dlog(b), plus sign·(w/n)η' for an exponential. For a logarithm
// the θ derivative lowers weight by n and enters the RHS instead.
func (f *mrFibre) twist(w int) (int, bool) {
	for i := 0; i < f.r; i++ {
		if (f.d*i-w)%f.cv.n == 0 {
			return i, true
		}
	}
	return 0, false
}

func (f *mrFibre) coordinates(v mxPoly, s int) mxPoly {
	var out mxPoly
	for i := s; i < len(v); i += f.r {
		out = append(out, mxAt(v, i))
	}
	return out
}

// Solve DX+aX=sum c_k rhs_k in the copy b^s k[t]/P. The caller
// includes the exponential shift in a. Only w mod n selects the copy.
func (f *mrFibre) equation(place mrPlace, w int, a mxPoly, rhs []mxPoly) ([]mrSystemSolution, bool) {
	s, ok := f.twist(w)
	if !ok {
		return nil, false
	}
	dim := mxDeg(place.mod) / f.r
	A := make([]mxPoly, dim)
	for i := range A {
		A[i] = make(mxPoly, dim)
	}
	for j := range A {
		e := s + f.r*j
		col := mxMod(mxMul(a, mxMonomial(polynomial.NewRationalOne(), e)), place.mod)
		for i := range A {
			A[i][j] = mxAt(col, s+f.r*i)
		}
		A[j][j] = A[j][j].Add(f.dlogB.Mul(mxRatConst(int64(e)))).Simplify()
	}
	B := make([]mxPoly, len(rhs))
	for k, v := range rhs {
		v = mxMod(v, place.mod)
		for i, c := range v {
			if i%f.r != s && !mxRFZero(c) {
				return nil, false
			}
		}
		B[k] = f.coordinates(v, s)
	}
	sols, ok := f.cv.rationalSystem(A, B)
	if !ok {
		return nil, false
	}
	for k, sol := range sols {
		var v mxPoly
		for j, c := range sol.y {
			v = mxAdd(v, mxMonomial(c, s+f.r*j))
		}
		sols[k].y = v
	}
	return sols, true
}

// For a hidden pole put m=w/n. Then R=-sign·Tr(F_0)/[L:k]
// differs from m·η' by a rational multiple of a norm's logarithmic
// derivative, hence by a proper fraction with only simple poles.
// With common denominator H this forces the polynomial part and the
// numerator modulo gcd(H,H') to agree. At least one coefficient of
// η' survives these projections since it is a nonzero derivative in
// Q(x). One such coefficient fixes the only possible m. The actual
// homogeneous equation below decides whether it works.
func (f *mrFibre) exponentialCandidate(place mrPlace, a mxPoly) (*big.Rat, bool) {
	sum := polynomial.NewRationalZero()
	for i := 0; i < mxDeg(place.mod); i += f.r {
		col := mxMod(mxMul(a, mxMonomial(polynomial.NewRationalOne(), i)), place.mod)
		sum = sum.Add(mxAt(col, i))
	}
	R := sum.Div(mxRatConst(int64(-f.sign * (mxDeg(place.mod) / f.r)))).Simplify()
	u, v, ok := hessRFToDense(R, f.cv.x)
	b, d, read := hessRFToDense(f.cv.etaPrime, f.cv.x)
	if !ok || !read {
		return nil, false
	}
	H := hzMul(v, d)
	N, M := hzMul(u, d), hzMul(b, v)
	if hzDeg(M) < hzDeg(H) {
		repeated := hzGCD(H, mrPolynomialDerivative(H))
		N, M = hzMod(N, repeated), hzMod(M, repeated)
	}
	if hzIsZero(M) {
		return nil, false
	}
	return new(big.Rat).Quo(hzCoef(N, hzDeg(M)), hzLead(M)), true
}

// exceptionalWeight tests the actual coefficient needed for a pole,
// not existence in an arbitrary algebraic closure. For an exponential
// X must be nonzero in b^s k[t]/P and
//
//	DX + (F_0 + sign·w/n·η')X = 0.
//
// At r=1 this is Def 3.2 in the residue field (X or 1/X depending on
// the end). The twist gives the corresponding test for fractional
// orders. For a logarithm Prop 3.5 needs F_{-n}+(w/n)θ' = Dv:
// a primitive in a larger algebraic field descends by normalized trace.
func (p *mixedRischProblem) exceptionalWeight(f *mrFibre, place mrPlace, terms mrSeries) (int, bool) {
	n := p.cv.n
	var m *big.Rat
	a := mxMod(terms[0], place.mod)
	if p.cv.isExp {
		var ok bool
		m, ok = f.exponentialCandidate(place, a)
		if !ok {
			return 0, false
		}
	} else {
		// Solve Dv = c_0 F_{-n} + c_1 θ' directly in the residue
		// field. The monomial property makes c_1/c_0 unique.
		sols, ok := f.equation(place, 0, nil, []mxPoly{terms[-n], mxConst(p.cv.etaPrime)})
		if !ok {
			return 0, false
		}
		for _, sol := range sols {
			if sol.c[0].Sign() != 0 {
				m = new(big.Rat).Quo(sol.c[1], sol.c[0])
				break
			}
		}
	}
	if m == nil || m.Sign() <= 0 {
		return 0, true
	}
	order := new(big.Rat).Mul(m, big.NewRat(int64(n), 1))
	if !order.IsInt() {
		return 0, true
	}
	// Only the twist needs w modulo n. Keep the shift exact even
	// for a trace candidate too large to fit in a machine integer.
	class := int(new(big.Int).Mod(order.Num(), big.NewInt(int64(n))).Int64())
	if _, ok := f.twist(class); !ok {
		return 0, true
	}
	if p.cv.isExp {
		shift := new(big.Rat).Mul(m, big.NewRat(int64(f.sign), 1))
		a = mxAdd(a, mxConst(p.cv.etaPrime.Mul(polynomial.NewRationalConst(shift))))
		sols, ok := f.equation(place, class, a, nil)
		if !ok || len(sols) == 0 {
			return 0, ok
		}
	}
	return p.exceptionalOrder(order, "in the residue field")
}

// Bound each principal part in the coordinates of (R_2). A polar
// coefficient forces the leading term algebraically. On regular
// branches use Prop 3.4 or 3.5 with the orbit's own value of μ.
// The maximum of the local weights bounds each power-basis coordinate:
// the leading polynomial in b has degree < n and cannot vanish modulo
// every pairwise coprime P(b^r).
func (p *mixedRischProblem) regularOrbitBound(F, G mrElem) (int, bool) {
	f, ok := p.cv.fibre(false)
	if !ok {
		return 0, false
	}
	low := 0
	if !p.cv.isExp {
		low = -p.cv.n
	}
	fs, ok := f.expand(F, low)
	if !ok {
		return 0, false
	}
	// When every branch is regular the maximum W(G) suffices.
	// Otherwise read the local orders through -n for Prop 3.5.
	wG, zero, ok := p.cv.topWeight(G)
	if !ok || zero {
		return 0, false
	}
	var gs mrSeries
	for w := range fs {
		if w > 0 {
			gs, ok = f.expand(G, low)
			if !ok {
				return 0, false
			}
			break
		}
	}
	A := 0
	for _, place := range f.places {
		g := wG
		if gs != nil {
			g = gs.highest(place, low)
		}
		if phi := fs.highest(place, 0); phi > 0 {
			A = max(A, g-phi)
			continue
		}
		g -= low
		w, ok := p.exceptionalWeight(f, place, fs)
		if !ok {
			return 0, false
		}
		A = max(A, g, w)
	}
	p.note("Props 3.4–3.5: leading equations on %d residue factors at θ = ∞ (index %d) give W(Z) ≤ %d", len(f.places), f.r, A)
	return A, true
}
