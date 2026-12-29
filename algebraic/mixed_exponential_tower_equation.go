package algebraic

import (
	"fmt"
	"math"
	"math/big"

	"ferratica/polynomial"
)

// The equation γ' + F·γ = g over k = k0(t), t = log(u) or exp(u), when k0 has algebraic generators
// (mixed_exponential_algebraic_base.go; Ferratica-wmv7q).
//
// Source: M. Bronstein, Symbolic Integration I, Ch. 6. The chapter takes any differential field k0 of
// characteristic 0 with a monomial t over it (p.181):
//
//	WeakNormalizer p.183, RdeNormalDenominator p.185, RdeSpecialDenomExp p.190,
//	RdeBoundDegreePrim p.198, RdeBoundDegreeExp p.200, SPDE p.203,
//	PolyRischDENoCancel1 p.208, PolyRischDECancelPrim p.212, PolyRischDECancelExp p.213.
//
// RELATION TO polynomial.RischDEGeneral. Its driver implements these pages for one right side, and
// asks this solver the questions that arise in a k0 with an algebraic generator (coefficient_family.go;
// Ferratica-cwp38). Here the whole solution space for several right sides is kept. Every coefficient is kept in its normal form modulo the relations of k0 (mxField.reduce), and the
// equations in k0 go back to mixedAlgebraicBase.family.
//
// Weak normalization uses the integer roots of the residue resultant. Cancellation
// uses the solution space over k0, including its homogeneous part. Arithmetic or
// representation failures propagate as declines, never non-elementarity proofs.

// mixedTowerLevel is k0[t] with its derivation.
type mixedTowerLevel struct {
	below       *mixedAlgebraicBase // k0
	K           *mxField            // the arithmetic of k0
	t           string
	exponential bool                     // Dt = eta·t; otherwise Dt = eta
	eta         *polynomial.RationalFunc // ∈ k0
	at          map[string]int64         // a homomorphism from k0 to F_p, see image; nil when none was found
}

// level returns k as k0(t), or nil when its top generator t is not a logarithm or an exponential.
func (b *mixedAlgebraicBase) level() *mixedTowerLevel {
	top := b.field.GetTopExtension()
	if top == nil || top.Type == polynomial.ExtensionAlgebraic {
		return nil
	}
	eta := b.field.DerivOp.VarDeriv[top.Var]
	exponential := top.Type == polynomial.ExtensionExp
	if exponential {
		eta = eta.Div(mxVarRF(top.Var)).Simplify()
	}
	below := &mixedAlgebraicBase{x: b.x, lower: b.lower, field: b.field.GetSubField(), degree: b.degree}
	eta, ok := mixedReduceModuloLower(eta, b.lower, b.field)
	if !ok || eta.IsZero() || !mixedExpElementOf(eta, below.field) {
		return nil
	}
	K := &mxField{reduce: func(r *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
		return mixedReduceModuloLower(r, below.lower, below.field)
	}}
	return &mixedTowerLevel{below: below, K: K, t: top.Var, exponential: exponential, eta: eta, at: below.image()}
}

// solve proposes γ ∈ k0(t) with γ' + F·γ = g.
func (l *mixedTowerLevel) solve(F, g *polynomial.RationalFunc) (gamma *polynomial.RationalFunc, ok bool) {
	err := mxFieldGuard(func() error {
		family := l.family(F, mxPoly{g})
		gamma, ok = mixedParticular(family)
		return nil
	})
	return gamma, ok && err == nil
}

func mixedParticular(family []mrSystemSolution) (*polynomial.RationalFunc, bool) {
	for _, v := range family {
		if v.c[0].Sign() != 0 {
			return mxAt(v.y, 0).Div(polynomial.NewRationalConst(v.c[0])).Simplify(), true
		}
	}
	return nil, false
}

// fraction returns r ∈ k0(t) in lowest terms with a monic denominator.
func (l *mixedTowerLevel) fraction(r *polynomial.RationalFunc) (mxFrac, error) {
	num, den, err := l.K.fromRF(r, l.t)
	if err != nil {
		return mxFrac{}, err
	}
	return l.lowest(num, den), nil
}

func (l *mixedTowerLevel) lowest(num, den mxPoly) mxFrac {
	if mxIsZero(num) {
		return mxFrac{nil, mxOne()}
	}
	c := l.gcd(num, den)
	num, _ = l.K.exactDiv(num, c)
	den, _ = l.K.exactDiv(den, c)
	inverse := l.K.cinv(mxLC(den))
	return mxFrac{l.K.scale(num, inverse), l.K.scale(den, inverse)}
}

func (l *mixedTowerLevel) sub(a, b mxFrac) mxFrac {
	return l.lowest(mxSub(l.K.mul(a.num, b.den), l.K.mul(b.num, a.den)), l.K.mul(a.den, b.den))
}

func (l *mixedTowerLevel) scale(a mxFrac, p mxPoly) mxFrac { return l.lowest(l.K.mul(a.num, p), a.den) }

// mixedImagePrime is the prime of image: below 2^31, for the int64 arithmetic modulo p, and so large that
// the images of coprime polynomials are rarely not coprime.
const mixedImagePrime = 1<<31 - 1

// mixedImageAttempts bounds the points tried by image. One point in two has a square root of x²+1.
const mixedImageAttempts = 64

// image returns the value modulo mixedImagePrime of every generator of k: arbitrary values of x and of
// the logarithms and exponentials, and roots of the minimal polynomials at those values, for which some
// points must be tried. nil when no point was found. k has no parameters and no algebraic constants
// (mixedAlgebraicPrefix); an element with one would have no image, and coprime then proves nothing.
//
// As in reduceTowerCompatibleModP, it defines a ring homomorphism φ to F_p on the elements whose
// coefficients have denominators that do not vanish at the point.
func (b *mixedAlgebraicBase) image() map[string]int64 {
	const p, multiplier = int64(mixedImagePrime), int64(48271)
	value := int64(1)
	for range mixedImageAttempts {
		value = value * multiplier % p
		at, ok, next := map[string]int64{b.x: value}, true, value
		for _, e := range b.field.Extensions {
			if e.Type != polynomial.ExtensionAlgebraic {
				next = next * multiplier % p
				at[e.Var] = next
				continue
			}
			coeffs, defined := reduceLevelMinPolyModP(e.MinimalPoly, e.Var, at, p)
			if ok = defined && len(coeffs) > 1 && coeffs[len(coeffs)-1] != 0; ok {
				// Not firstUnivariateRootModP, whose fallback scans all p residues.
				root, found, decided := smallestRootModPCantorZassenhaus(coeffs, p)
				at[e.Var], ok = root, found && decided
			}
			if !ok {
				break
			}
		}
		if ok {
			return at
		}
	}
	return nil
}

// gcd is the monic gcd in k0[t]. Most of them are 1, which Euclid's algorithm over k0 finds only after a
// great swell of its coefficients, so coprime is asked first.
func (l *mixedTowerLevel) gcd(a, b mxPoly) mxPoly {
	if l.coprime(a, b) {
		return mxOne()
	}
	return l.K.gcd(a, b)
}

// coprime reports a proof that gcd(a, b) = 1. The homomorphism φ of image keeps both degrees, so that
// φ(res(a, b)) = res(φ(a), φ(b)), and the right side is not 0 when φ(a) and φ(b) are coprime.
func (l *mixedTowerLevel) coprime(a, b mxPoly) bool {
	if l.at == nil {
		return false
	}
	fa, okA := l.imageOf(a)
	fb, okB := l.imageOf(b)
	return okA && okB && len(modpGCD(fa, fb, mixedImagePrime)) == 1
}

// imageOf returns φ(p), when it is defined and has the degree of p.
func (l *mixedTowerLevel) imageOf(p mxPoly) ([]int64, bool) {
	out := make([]int64, mxDeg(p)+1)
	for i := range out {
		c, ok := evalRationalFuncAtIntsModP(mxAt(p, i), l.at, mixedImagePrime)
		if !ok {
			return nil, false
		}
		out[i] = c
	}
	return out, len(out) > 0 && out[len(out)-1] != 0
}

// derivative is D on k0[t].
func (l *mixedTowerLevel) derivative(p mxPoly) mxPoly {
	var out mxPoly
	for i := 0; i <= mxDeg(p); i++ {
		c := mxAt(p, i)
		out = mxAdd(out, mxMonomial(l.K.canon(l.below.field.DerivOp.DerivRationalFunc(c)), i))
		j := i - 1
		if l.exponential {
			j = i
		}
		if i > 0 {
			out = mxAdd(out, mxMonomial(l.K.cmul(c, l.eta).Mul(mxRatConst(int64(i))), j))
		}
	}
	return out
}

// splitSpecial returns p = t^m·n with n(0) ≠ 0 for an exponential t, whose only monic irreducible special
// polynomial is t, and m = 0 for a logarithm, which has none.
func (l *mixedTowerLevel) splitSpecial(p mxPoly) (n mxPoly, m int) {
	if !l.exponential {
		return p, 0
	}
	for m < len(p) && mxRFZero(p[m]) {
		m++
	}
	return p[m:], m
}

// weakNormalizer removes all positive integral residues of f at normal places (p.183).
func (l *mixedTowerLevel) weakNormalizer(f mxFrac) mxPoly {
	q := mxOne()
	dn, _ := l.splitSpecial(f.den)
	repeated := l.gcd(dn, mxDerivative(dn))
	star, _ := l.K.exactDiv(dn, repeated)
	d1, _ := l.K.exactDiv(star, l.gcd(star, repeated))
	if mxDeg(d1) < 1 {
		return q
	}
	cofactor, _ := l.K.exactDiv(f.den, d1)
	inverse, ok := l.K.invMod(cofactor, d1)
	if !ok {
		panic(mxFieldFailure{fmt.Errorf("normal denominator cofactor is not invertible")})
	}
	a, dd1 := l.K.mod(l.K.mul(inverse, f.num), d1), l.derivative(d1)
	for _, n := range l.positiveResidues(a, dd1, d1) {
		p := l.gcd(mxSub(a, l.K.scale(dd1, mxRatConst(int64(n)))), d1)
		if mxDeg(p) > 0 {
			if n > (math.MaxInt-1-mxDeg(q))/mxDeg(p) {
				panic(mxFieldFailure{fmt.Errorf("weak normalizer degree overflow")})
			}
			q = l.K.mul(q, l.K.pow(p, n))
		}
	}
	return q
}

// Up to a nonzero factor, res_t(a − Z Dd, d) is the characteristic
// polynomial of multiplication by r = a/Dd in K[t]/d. Compute its
// coefficients by Newton sums. Trace(v) is the coefficient of t^(n−1)
// in v d' mod d by Lagrange interpolation (d monic and squarefree).
func (l *mixedTowerLevel) positiveResidues(a, dd, d mxPoly) []int {
	K, n := l.K, mxDeg(d)
	inv, ok := K.invMod(dd, d)
	if !ok {
		panic(mxFieldFailure{fmt.Errorf("normal factor does not have invertible derivative")})
	}
	r := K.mod(K.mul(a, inv), d)
	v := mxDerivative(d)
	tr, char := make(mxPoly, n+1), make(mxPoly, n+1)
	char[n] = polynomial.NewRationalOne()
	for i := 1; i <= n; i++ {
		v = K.mod(K.mul(v, r), d)
		tr[i] = mxAt(v, n-1)
		sum := polynomial.NewRationalZero()
		for j := 1; j <= i; j++ {
			sum = sum.Add(K.cmul(tr[j], char[n-i+j]))
		}
		char[n-i] = sum.Div(mxRatConst(-int64(i)))
	}
	// A rational root must annihilate every power-basis coordinate
	// after clearing denominators, including all lower monomial powers.
	var g hzPoly
	for _, row := range mixedExpRows(char) {
		g = hzGCD(g, row)
		if hzDeg(g) == 0 {
			return nil
		}
	}
	roots, complete := rationalRootsCertified(hzToPOF(g, "Z"), "Z", false)
	if !complete {
		panic(mxFieldFailure{fmt.Errorf("uncertified residue roots")})
	}
	var out []int
	seen := map[int]bool{}
	for _, root := range roots {
		if !root.IsInt() || root.Sign() <= 0 {
			continue
		}
		m := mixedTowerInteger(root)
		if seen[m] {
			continue
		}
		seen[m] = true
		out = append(out, m)
	}
	return out
}

func mixedTowerInteger(r *big.Rat) int {
	if !r.Num().IsInt64() || r.Num().Int64() >= math.MaxInt || r.Num().Int64() <= math.MinInt {
		panic(mxFieldFailure{fmt.Errorf("unrepresentable tower exponent %v", r)})
	}
	return int(r.Num().Int64())
}

// shift returns p·t^m; for m < 0, t^(−m) divides p.
func (l *mixedTowerLevel) shift(p mxPoly, m int) mxPoly {
	if mxIsZero(p) || m == 0 {
		return p
	}
	if m < 0 {
		return p[-m:]
	}
	return l.K.mul(p, mxMonomial(polynomial.NewRationalOne(), m))
}

// family solves Dy + F y = Σ c_i g_i. Keep all the constants, including the
// homogeneous solution. In particular this supplies both Chapter 6 oracles
// Dz/z = alpha (empty right side) and alpha = Dz + m eta (two right sides).
// The y coordinate is a single field element on return.
func (l *mixedTowerLevel) family(F *polynomial.RationalFunc, gs mxPoly) []mrSystemSolution {
	f, err := l.fraction(F)
	if err != nil {
		panic(mxFieldFailure{err})
	}
	K := l.K
	w := l.weakNormalizer(f)
	if mxDeg(w) > 0 {
		f = l.sub(f, mxFrac{l.derivative(w), w})
	}
	rhs := make([]mxFrac, len(gs))
	for i, g := range gs {
		r, err := l.fraction(g)
		if err != nil {
			panic(mxFieldFailure{err})
		}
		rhs[i] = l.scale(r, w)
	}
	// RdeNormalDenominator (p.185), with the lcm of the right sides.
	// Multiply through by any uncancelled normal denominator. Its
	// divisibility conditions on the c_i are imposed by polynomialFamily.
	common := K.elemFromFracs(rhs)
	dn, ds := l.splitSpecial(f.den)
	en, es := l.splitSpecial(common.den)
	p := l.gcd(dn, en)
	h, _ := K.exactDiv(l.gcd(en, mxDerivative(en)), l.gcd(p, mxDerivative(p)))
	a := K.mul(dn, h)
	b := mxSub(K.mul(h, f.num), l.shift(K.mul(dn, l.derivative(h)), ds))
	ah := K.mul(a, h)
	factor := l.gcd(ah, en)
	mult, _ := K.exactDiv(ah, factor)
	extra, _ := K.exactDiv(en, factor)
	a, b = K.mul(a, extra), K.mul(b, extra)
	C := common.A
	for i := range C {
		C[i] = K.mul(C[i], mult)
	}
	// RdeSpecialDenomExp, p.190. Orders are for b/t^ds and c/t^es.
	n := 0
	if l.exponential {
		_, vb := l.splitSpecial(b)
		nb, nc := vb-ds, 0
		for _, c := range C {
			if !mxIsZero(c) {
				_, vc := l.splitSpecial(c)
				nc = min(nc, vc-es)
			}
		}
		n = min(0, nc-min(0, nb))
		if !mxIsZero(b) && nb == 0 {
			alpha := K.cmul(mxAt(b, vb).Neg(), K.cinv(mxAt(a, 0)))
			if m, _, ok := l.logShift(alpha); ok {
				n = min(n, m)
			}
		}
		N := max(0, -nb, n-nc)
		b = mxAdd(l.shift(b, N-ds), K.scale(l.shift(a, N), l.eta.Mul(mxRatConst(int64(n)))))
		a = l.shift(a, N)
		for i, c := range C {
			C[i] = l.shift(c, N-n-es)
		}
	}
	dc := -1
	for _, c := range C {
		dc = max(dc, mxDeg(c))
	}
	sols := l.polynomialFamily(a, b, C, l.degreeBound(a, b, dc))
	den := mxToRF(l.shift(K.mul(h, w), -n), l.t)
	for i, v := range sols {
		sols[i].y = mxPoly{mxToRF(v.y, l.t).Div(den).Simplify()}
	}
	return sols
}

// RdeBoundDegreePrim and RdeBoundDegreeExp (pp.198,200).
func (l *mixedTowerLevel) degreeBound(a, b mxPoly, dc int) int {
	da, db := mxDeg(a), mxDeg(b)
	if db > da {
		return max(0, dc-db)
	}
	if l.exponential {
		n := max(0, dc-da)
		if db == da {
			alpha := l.K.cmul(mxLC(b).Neg(), l.K.cinv(mxLC(a)))
			if m, _, ok := l.logShift(alpha); ok {
				n = max(n, m)
			}
		}
		return n
	}
	n := max(0, dc-da+1)
	if da == 0 || db < da-1 {
		return n
	}
	// For equal degrees and Dz/z = -lc(b)/lc(a), the coefficient
	// of t^(da-1) in -(a Dz + b z)/(z lc(a)) is independent of z.
	inv := l.K.cinv(mxLC(a))
	beta := mxAt(b, da-1).Neg()
	if db == da {
		alpha := l.K.cmul(mxLC(b).Neg(), inv)
		if _, ok := l.below.logFactor(alpha); !ok {
			return n
		}
		beta = beta.Sub(l.K.cmul(mxAt(a, da-1), alpha))
	}
	beta = l.K.cmul(beta, inv)
	for _, v := range l.below.family(polynomial.NewRationalZero(), mxPoly{beta, l.eta.Neg()}) {
		if v.c[0].Sign() != 0 {
			m := new(big.Rat).Quo(v.c[1], v.c[0])
			if m.IsInt() {
				n = max(n, mixedTowerInteger(m))
			}
			break
		}
	}
	return n
}

// Combine entire right sides with the same constants at every degree.
func mixedCombine(C []mxPoly, weights []*big.Rat) mxPoly {
	var v mxPoly
	for i, w := range weights {
		if w.Sign() != 0 {
			v = mxAdd(v, mxScale(C[i], polynomial.NewRationalConst(w)))
		}
	}
	return v
}

// polynomialFamily implements SPDE (p.203) columnwise. A remainder
// modulo gcd(a,b) need only vanish on the final linear combination.
// Intersecting with the original equation also imposes the degree bound.
func (l *mixedTowerLevel) polynomialFamily(a, b mxPoly, C []mxPoly, n int) []mrSystemSolution {
	gens := l.spde(a, b, C, n)
	residuals := make([]mxPoly, len(gens))
	excess := make([]mxPoly, len(gens))
	for i, v := range gens {
		lhs := mxAdd(l.K.mul(a, l.derivative(v.y)), l.K.mul(b, v.y))
		residuals[i] = mxSub(lhs, mixedCombine(C, v.c))
		if mxDeg(v.y) > n {
			excess[i] = v.y[n+1:]
		}
	}
	rows := append(mixedCoefficientRows(residuals), mixedCoefficientRows(excess)...)
	if len(rows) == 0 {
		return gens
	}
	var out []mrSystemSolution
	for _, v := range rationalNullspaceBasis(rows, len(gens)) {
		out = append(out, mixedTowerCombine(gens, v))
	}
	return out
}

// Unlike fixed-length coordinate vectors the polynomials may have
// different degrees.
func mixedTowerCombine(gens []mrSystemSolution, w []*big.Rat) mrSystemSolution {
	sol := mrSystemSolution{c: make([]*big.Rat, len(gens[0].c))}
	for i := range sol.c {
		sol.c[i] = new(big.Rat)
	}
	for i, r := range w {
		if r.Sign() == 0 {
			continue
		}
		sol.y = mxAdd(sol.y, mxScale(gens[i].y, polynomial.NewRationalConst(r)))
		for j, c := range gens[i].c {
			sol.c[j].Add(sol.c[j], new(big.Rat).Mul(c, r))
		}
	}
	return sol
}

func mixedInitialFamily(size int) []mrSystemSolution {
	out := make([]mrSystemSolution, size)
	for i := range out {
		out[i].c = make([]*big.Rat, size)
		for j := range out[i].c {
			out[i].c[j] = new(big.Rat)
		}
		out[i].c[i].SetInt64(1)
	}
	return out
}

func (l *mixedTowerLevel) spde(a, b mxPoly, C []mxPoly, n int) []mrSystemSolution {
	if n < 0 {
		return mixedInitialFamily(len(C))
	}
	K := l.K
	g := l.gcd(a, b)
	a, _ = K.exactDiv(a, g)
	b, _ = K.exactDiv(b, g)
	rhs := make([]mxPoly, len(C))
	for i, c := range C {
		rhs[i], _, _ = K.divMod(c, g)
	}
	if mxDeg(a) == 0 {
		inv := K.cinv(mxLC(a))
		for i, c := range rhs {
			rhs[i] = K.scale(c, inv)
		}
		return l.monicFamily(K.scale(b, inv), rhs, n)
	}
	inverse, ok := K.invMod(b, a)
	if !ok {
		panic(mxFieldFailure{fmt.Errorf("SPDE inverse failed")})
	}
	R := make([]mxPoly, len(C))
	for i, c := range rhs {
		r := K.mod(K.mul(c, inverse), a)
		z, _ := K.exactDiv(mxSub(c, K.mul(b, r)), a)
		R[i] = r
		rhs[i] = mxSub(z, l.derivative(r))
	}
	sols := l.spde(a, mxAdd(b, l.derivative(a)), rhs, n-mxDeg(a))
	for i, v := range sols {
		sols[i].y = mxAdd(K.mul(a, v.y), mixedCombine(R, v.c))
	}
	return sols
}

// PolyRischDENoCancel1 (p.208) and PolyRischDECancelPrim/Exp
// (pp.211–213). With b = Dz/z + m eta, solve D(z t^m q) = z t^m c.
// Index the Laurent coefficients by their original degrees so even a
// negative m never becomes an index into a polynomial.
func (l *mixedTowerLevel) monicFamily(b mxPoly, C []mxPoly, n int) []mrSystemSolution {
	sols := mixedInitialFamily(len(C))
	K := l.K
	if db := mxDeg(b); db > 0 {
		inv := K.cinv(mxLC(b))
		for i, c := range C {
			for j := min(n, mxDeg(c)-db); j >= 0; j-- {
				term := mxMonomial(K.cmul(mxAt(c, j+db), inv), j)
				sols[i].y = mxAdd(sols[i].y, term)
				c = mxSub(c, mxAdd(l.derivative(term), K.mul(b, term)))
			}
		}
		return sols
	}
	F := mxAt(b, 0)
	var z *polynomial.RationalFunc
	var m int
	if F.IsZero() {
		z = polynomial.NewRationalOne()
	} else if l.exponential {
		m, z, _ = l.logShift(F)
	} else {
		z, _ = l.below.logFactor(F)
	}
	if z != nil {
		F = polynomial.NewRationalZero()
		for i, c := range C {
			C[i] = K.scale(c, z)
		}
	}
	// Descend with the homogeneous freedom intact. For a primitive,
	// a constant in degree j+1 contributes (j+1) Dt in degree j.
	for j := n; j >= 0; j-- {
		f := F
		if l.exponential {
			f = f.Add(l.eta.Mul(mxRatConst(int64(j)).Add(mxRatConst(int64(m)))))
		}
		rhs := make(mxPoly, len(sols))
		for i, v := range sols {
			rhs[i] = mxAt(mixedCombine(C, v.c), j)
			if !l.exponential {
				rhs[i] = rhs[i].Sub(K.cmul(mxAt(v.y, j+1), l.eta).Mul(mxRatConst(int64(j + 1))))
			}
		}
		var next []mrSystemSolution
		for _, s := range l.below.family(f, rhs) {
			var v mrSystemSolution
			if len(sols) > 0 {
				v = mixedTowerCombine(sols, s.c)
			} else {
				v.c = make([]*big.Rat, len(C))
				for i := range v.c {
					v.c[i] = new(big.Rat)
				}
			}
			v.y = mxAdd(v.y, mxMonomial(mxAt(s.y, 0), j))
			next = append(next, v)
		}
		sols = next
	}
	if z != nil {
		inv := K.cinv(z)
		for i, v := range sols {
			sols[i].y = K.scale(v.y, inv)
		}
	}
	return sols
}
