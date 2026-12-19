package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// Exact half-plane placement of the poles of a rational function with coefficients in Q(i),
// for the Hilbert transform (hilbert_transform.go).
//
// Counting. For h in Q(i)[t] with no real root, the argument principle along the real axis gives
// Delta_{-inf}^{+inf} arg h = pi (n_+ - n_-), where n_+ and n_- count the roots of h in the upper
// and lower half-planes (each factor t - alpha turns by +pi when Im alpha > 0 and by -pi when
// Im alpha < 0). Write (1 + i) h = A + i B with A, B in Q[t]. For monic h both have degree
// deg h and leading coefficient 1, so A/B tends to 1 at both ends and arg((1+i)h) crosses a
// multiple of pi exactly where A/B jumps from -inf to +inf (+1) or from +inf to -inf (-1).
// Hence n_+ - n_- is the Cauchy index Ind_{-inf}^{+inf}(A/B), which the signed remainder
// sequence B, A, -rem, ... gives exactly as V(-inf) - V(+inf) (Sturm's theorem in Cauchy-index
// form; Basu, Pollack and Roy, Algorithms in Real Algebraic Geometry, Thm 2.58). The roots of h
// on the real line are the real roots of gcd(Re h, Im h), counted by an ordinary Sturm sequence.
// Everything is rational arithmetic: no root is approximated.
//
// Splitting. Over Q(i) the denominator is factored by the certified Trager factorization
// (FactorOverNumberFieldCertified). An irreducible factor whose roots all lie in one half-plane
// needs nothing more. A quadratic factor with one root on each side is split over
// L = Q(i)(delta), delta^2 = Delta (its discriminant): see hilbertDeltaBlock. Other factors with
// roots on both sides are declined: their upper-half-plane part has coefficients in a larger
// algebraic extension that this code does not construct.

// hrPoly is a dense polynomial with rational coefficients (index k holds the coefficient of
// t^k), kept trimmed.
type hrPoly []*big.Rat

func (p hrPoly) trim() hrPoly {
	n := len(p)
	for n > 0 && p[n-1].Sign() == 0 {
		n--
	}
	return p[:n]
}

func (p hrPoly) deg() int { return len(p) - 1 }

func (p hrPoly) at(k int) *big.Rat {
	if k < 0 || k >= len(p) {
		return new(big.Rat)
	}
	return p[k]
}

func hrCombine(a, b hrPoly, sign int) hrPoly {
	out := make(hrPoly, max(len(a), len(b)))
	for k := range out {
		if sign > 0 {
			out[k] = new(big.Rat).Add(a.at(k), b.at(k))
		} else {
			out[k] = new(big.Rat).Sub(a.at(k), b.at(k))
		}
	}
	return out.trim()
}

func hrNeg(a hrPoly) hrPoly {
	out := make(hrPoly, len(a))
	for k, c := range a {
		out[k] = new(big.Rat).Neg(c)
	}
	return out
}

// hrRem returns the remainder of a modulo b (b nonzero).
func hrRem(a, b hrPoly) hrPoly {
	r := make(hrPoly, len(a))
	for k, c := range a {
		r[k] = new(big.Rat).Set(c)
	}
	r = r.trim()
	lc := b[len(b)-1]
	for len(r) >= len(b) {
		shift := len(r) - len(b)
		c := new(big.Rat).Quo(r[len(r)-1], lc)
		for k, y := range b {
			r[shift+k].Sub(r[shift+k], new(big.Rat).Mul(c, y))
		}
		r = r[:len(r)-1].trim()
	}
	return r
}

func hrDeriv(a hrPoly) hrPoly {
	if len(a) <= 1 {
		return nil
	}
	out := make(hrPoly, len(a)-1)
	for k := 1; k < len(a); k++ {
		out[k-1] = new(big.Rat).Mul(a[k], big.NewRat(int64(k), 1))
	}
	return out.trim()
}

func hrGCD(a, b hrPoly) hrPoly {
	a, b = a.trim(), b.trim()
	for len(b) != 0 {
		a, b = b, hrRem(a, b)
	}
	return a
}

// hrVariations counts the sign changes of the sequence at +inf or -inf, read off the leading
// coefficients.
func hrVariations(seq []hrPoly, plusInf bool) int {
	count, last := 0, 0
	for _, p := range seq {
		s := p[len(p)-1].Sign()
		if !plusInf && p.deg()%2 == 1 {
			s = -s
		}
		if last != 0 && s != last {
			count++
		}
		last = s
	}
	return count
}

// hrCauchyIndex returns Ind_{-inf}^{+inf}(num/den): the jumps of num/den from -inf to +inf minus
// those from +inf to -inf, from the signed remainder sequence den, num, -rem, ...
func hrCauchyIndex(num, den hrPoly) int {
	num, den = num.trim(), den.trim()
	if len(num) == 0 || len(den) == 0 {
		return 0
	}
	seq := []hrPoly{den, num}
	for {
		next := hrNeg(hrRem(seq[len(seq)-2], seq[len(seq)-1]))
		if len(next) == 0 {
			break
		}
		seq = append(seq, next)
	}
	return hrVariations(seq, false) - hrVariations(seq, true)
}

// hrRealRootCount returns the number of distinct real roots of p (Sturm's theorem: the Cauchy
// index of p'/p).
func hrRealRootCount(p hrPoly) int {
	p = p.trim()
	if p.deg() < 1 {
		return 0
	}
	return hrCauchyIndex(hrDeriv(p), p)
}

// hilbertHalfPlaneCounts returns, for a nonconstant monic h in Q(i)[t], the number of its
// distinct real roots and, when there are none, the number of its roots (with multiplicity) in
// the upper half-plane.
func hilbertHalfPlaneCounts(h hpoly) (realRoots, upper int, err error) {
	if h.deg() < 1 || !h.lc().equal(hqOne()) {
		return 0, 0, errors.New("internal error: half-plane count needs a monic nonconstant polynomial")
	}
	re, im, ok := hpRealImag(h)
	if !ok {
		return 0, 0, errors.New("internal error: half-plane count needs constant coefficients")
	}
	if realRoots = hrRealRootCount(hrGCD(re, im)); realRoots > 0 {
		return realRoots, 0, nil
	}
	// (1 + i)(re + i im) = (re - im) + i (re + im); both parts are monic of degree deg h.
	n := h.deg()
	ind := hrCauchyIndex(hrCombine(re, im, -1), hrCombine(re, im, +1))
	if (n+ind)%2 != 0 || ind < -n || ind > n {
		return 0, 0, fmt.Errorf("internal error: Cauchy index %d inconsistent with degree %d", ind, n)
	}
	return 0, (n + ind) / 2, nil
}

// hilbertFactor is one irreducible monic factor with its multiplicity.
type hilbertFactor struct {
	poly hpoly
	mult int
}

const (
	hilbertImagUnitVar = "hilbertImagUnit"
	hilbertMainVar     = "hilbertMainVar"
)

// hilbertFactorGaussian factors a monic parameter-free polynomial over Q(i) into monic
// irreducible factors with multiplicities. An uncertified factorization is an error: the
// half-plane placement needs the irreducible factors.
func hilbertFactorGaussian(h hpoly) ([]hilbertFactor, error) {
	if h.deg() < 1 {
		return nil, nil
	}
	if h.deg() == 1 {
		return []hilbertFactor{{h, 1}}, nil
	}
	alpha := NewRationalFunc(NewPolyVar(hilbertImagUnitVar), NewPolyConst(big.NewRat(1, 1)))
	coeffs := make([]*RationalFunc, len(h))
	for k, c := range h {
		coeffs[k] = c.re.Add(c.im.Mul(alpha))
	}
	f := polyOverFieldFromCoeffs(hilbertMainVar, coeffs)
	minPoly := buildPolyOverFieldFromRatCoeffs([]*big.Rat{big.NewRat(1, 1), new(big.Rat), big.NewRat(1, 1)}, hilbertImagUnitVar)
	factors, certified, err := FactorOverNumberFieldCertified(f, minPoly, hilbertImagUnitVar, hilbertMainVar)
	if err != nil {
		return nil, fmt.Errorf("factorization over Q(i): %w", err)
	}
	if !certified {
		return nil, errors.New("the factorization of the denominator over Q(i) could not be certified complete")
	}
	var out []hilbertFactor
	for _, fac := range factors {
		if fac.Degree() < 1 {
			continue
		}
		p, err := hilbertFromGaussianPOF(fac)
		if err != nil {
			return nil, err
		}
		if p, err = hpMonic(p); err != nil {
			return nil, err
		}
		if n := len(out); n > 0 && hpEqual(out[n-1].poly, p) {
			out[n-1].mult++
			continue
		}
		merged := false
		for k := range out {
			if hpEqual(out[k].poly, p) {
				out[k].mult++
				merged = true
				break
			}
		}
		if !merged {
			out = append(out, hilbertFactor{p, 1})
		}
	}
	// The product of the factors must be h itself.
	prod := hpOne()
	for _, f := range out {
		prod = hpMul(prod, hpPow(f.poly, f.mult))
	}
	if !hpEqual(prod, h) {
		return nil, errors.New("internal error: the factors over Q(i) do not multiply back to the denominator")
	}
	return out, nil
}

// hilbertFromGaussianPOF reads a polynomial whose coefficients are c0 + c1*alpha, alpha = i.
func hilbertFromGaussianPOF(p *PolyOverField) (hpoly, error) {
	out := make(hpoly, p.Degree()+1)
	for k := range out {
		out[k] = hqZero()
	}
	set := func(exp int, c *RationalFunc) error {
		if c == nil || c.IsZero() {
			return nil
		}
		cp := RationalFuncToPolyOverField(c, hilbertImagUnitVar)
		if cp == nil || cp.Degree() > 1 {
			return errors.New("internal error: a coefficient over Q(i) is not reduced")
		}
		re, im := NewRationalZero(), NewRationalZero()
		if cp.Const != nil {
			re = cp.Const
		}
		for tm := cp.Head; tm != nil; tm = tm.Next {
			if tm.Exp == 1 {
				im = tm.Coeff
			}
		}
		v := hq{re, im}
		if !v.isConst() {
			return errors.New("internal error: a coefficient over Q(i) is not constant")
		}
		out[exp] = v
		return nil
	}
	if err := set(0, p.Const); err != nil {
		return nil, err
	}
	for tm := p.Head; tm != nil; tm = tm.Next {
		if err := set(tm.Exp, tm.Coeff); err != nil {
			return nil, err
		}
	}
	return hpTrim(out), nil
}

// hl is the element a + b*delta of L = Q(i)(delta), delta^2 = d. L is a field because d is
// not a square in Q(i) (the quadratic is irreducible there).
type hl struct {
	a, b hq
	d    hq
}

func (x hl) add(y hl) hl   { return hl{x.a.add(y.a), x.b.add(y.b), x.d} }
func (x hl) sub(y hl) hl   { return hl{x.a.sub(y.a), x.b.sub(y.b), x.d} }
func (x hl) sigma() hl     { return hl{x.a, x.b.neg(), x.d} }
func (x hl) scale(c hq) hl { return hl{x.a.mul(c), x.b.mul(c), x.d} }
func (x hl) isZero() bool  { return x.a.isZero() && x.b.isZero() }

func (x hl) mul(y hl) hl {
	return hl{x.a.mul(y.a).add(x.b.mul(y.b).mul(x.d)), x.a.mul(y.b).add(x.b.mul(y.a)), x.d}
}

func (x hl) inv() (hl, error) {
	n := x.a.mul(x.a).sub(x.b.mul(x.b).mul(x.d))
	ni, err := n.inv()
	if err != nil {
		return hl{}, err
	}
	return hl{x.a.mul(ni), x.b.neg().mul(ni), x.d}, nil
}

// hlPoly is a dense polynomial over L.
type hlPoly []hl

func hlPolyMul(p, q hlPoly, d hq) hlPoly {
	out := make(hlPoly, len(p)+len(q)-1)
	for k := range out {
		out[k] = hl{hqZero(), hqZero(), d}
	}
	for i, x := range p {
		for j, y := range q {
			out[i+j] = out[i+j].add(x.mul(y))
		}
	}
	return out
}

// hlLinearPow returns (t - r)^m.
func hlLinearPow(r hl, m int) hlPoly {
	one := hl{hqOne(), hqZero(), r.d}
	out := hlPoly{one}
	lin := hlPoly{hl{hqZero(), hqZero(), r.d}.sub(r), one}
	for range m {
		out = hlPolyMul(out, lin, r.d)
	}
	return out
}

// hlTaylor returns the coefficients of P(c + u) in u (a parameter-free P over Q(i)).
func hlTaylor(p hpoly, c hl) []hl {
	coeffs := make([]hl, len(p))
	for k, x := range p {
		coeffs[k] = hl{x, hqZero(), c.d}
	}
	// Repeated synthetic division by (t - c).
	n := len(coeffs)
	for i := 0; i < n; i++ {
		for k := n - 2; k >= i; k-- {
			coeffs[k] = coeffs[k].add(c.mul(coeffs[k+1]))
		}
	}
	return coeffs
}

// hilbertDeltaBlock returns W0 in Q(i)[t] with H[P/h^m] = delta*W0/h^m, where h = t^2 + beta*t +
// gamma is monic over Q(i), irreducible there, with one root in each half-plane, deg P < 2m, and
// delta is the square root of Delta = beta^2 - 4*gamma with Im delta > 0.
//
// With r_pm = (-beta pm delta)/2, Im r_+ - Im r_- = Im delta > 0, so r_+ is the root in the upper
// half-plane. Over L, P/h^m = U/(t - r_+)^m + V/(t - r_-)^m with deg U, deg V < m, and the
// automorphism sigma: delta -> -delta, which fixes P and h and swaps r_+ and r_-, gives
// V = sigma(U). Then H[P/h^m] = i (V (t - r_+)^m - U (t - r_-)^m)/h^m (Table B-7 entries 3-4
// with the derivative rule (9.3.4)), and its numerator W satisfies sigma(W) = -W, i.e.
// W = delta*W0 with W0 over Q(i). Every step is checked: the partial-fraction identity
// P = U (t - r_-)^m + sigma(U) (t - r_+)^m in L[t], and W = delta*W0 coefficient by coefficient.
func hilbertDeltaBlock(h hpoly, m int, p hpoly) (hpoly, error) {
	if h.deg() != 2 || p.deg() >= 2*m {
		return nil, errors.New("internal error: malformed quadratic block")
	}
	beta, gamma := h[1], h[0]
	delta2 := beta.mul(beta).sub(gamma.mul(hqInt(4)))
	half := hqRat(big.NewRat(1, 2))
	rPlus := hl{beta.neg().mul(half), half, delta2}
	rMinus := rPlus.sigma()
	deltaInv, err := hl{hqZero(), hqOne(), delta2}.inv()
	if err != nil {
		return nil, err
	}
	// (u + delta)^(-m) = sum_k (-1)^k C(m+k-1, k) delta^(-m-k) u^k, and P(r_+ + u) = sum_k p_k u^k.
	pk := hlTaylor(p, rPlus)
	series := make([]hl, m)
	pow := hl{hqOne(), hqZero(), delta2}
	for range m {
		pow = pow.mul(deltaInv)
	}
	binom := big.NewInt(1)
	for k := range m {
		c := new(big.Rat).SetInt(binom)
		if k%2 == 1 {
			c.Neg(c)
		}
		series[k] = pow.scale(hqRat(c))
		pow = pow.mul(deltaInv)
		binom.Mul(binom, big.NewInt(int64(m+k)))
		binom.Quo(binom, big.NewInt(int64(k+1)))
	}
	// U(t) = sum_{k<m} a_k (t - r_+)^k with a_k the Laurent coefficients.
	zero := hl{hqZero(), hqZero(), delta2}
	U := hlPoly{zero}
	for k := m - 1; k >= 0; k-- {
		a := zero
		for j := 0; j <= k; j++ {
			if j < len(pk) {
				a = a.add(pk[j].mul(series[k-j]))
			}
		}
		// Horner in (t - r_+): U = U*(t - r_+) + a.
		U = hlPolyMul(U, hlLinearPow(rPlus, 1), delta2)
		U[0] = U[0].add(a)
	}
	V := make(hlPoly, len(U))
	for k, x := range U {
		V[k] = x.sigma()
	}
	termPlus := hlPolyMul(U, hlLinearPow(rMinus, m), delta2) // U (t - r_-)^m
	termMinus := hlPolyMul(V, hlLinearPow(rPlus, m), delta2) // V (t - r_+)^m
	for k := range max(max(len(termPlus), len(termMinus)), len(p)) {
		sum := hlAt(termPlus, k, delta2).add(hlAt(termMinus, k, delta2))
		if !sum.sub(hl{p.coeff(k), hqZero(), delta2}).isZero() {
			return nil, errors.New("internal error: the partial fractions over Q(i)(delta) do not add up")
		}
	}
	w0 := make(hpoly, max(len(termPlus), len(termMinus)))
	for k := range w0 {
		// W = i (V (t - r_+)^m - U (t - r_-)^m).
		wk := hlAt(termMinus, k, delta2).sub(hlAt(termPlus, k, delta2))
		wk = hl{wk.a.mulI(), wk.b.mulI(), delta2}
		if !wk.a.isZero() {
			return nil, errors.New("internal error: the transform of a conjugate block is not delta times a polynomial over Q(i)")
		}
		w0[k] = wk.b
	}
	return hpTrim(w0), nil
}

func hlAt(p hlPoly, k int, d hq) hl {
	if k < len(p) {
		return p[k]
	}
	return hl{hqZero(), hqZero(), d}
}
