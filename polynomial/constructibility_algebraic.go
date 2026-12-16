package polynomial

// Exact minimal polynomials over Q of real algebraic expressions (Ferratica-px7xq).
//
// This is the engine behind step 3 of the constructibility decision. For an expression built from
// rational numbers, + - * /, integer and rational powers, sqrt/cbrt/root, and cos/sin/tan of
// rational multiples of pi, it computes the MINIMAL polynomial of the value over Q, exactly, one
// subexpression at a time:
//
//  1. An ANNIHILATING polynomial R(x) of the combined value is computed from the minimal
//     polynomials P_a, P_b of the operands by symmetric functions of the roots (Newton's
//     identities on the power sums). With p_k(P) the k-th power sum of the roots of P (with
//     multiplicity):
//     alpha + beta  : p_k = sum_l C(k,l) p_l(alpha) p_{k-l}(beta)   (degree deg P_a * deg P_b)
//     alpha * beta  : p_k = p_k(alpha) p_k(beta)                    (degree deg P_a * deg P_b)
//     alpha^k       : p_j = p_{jk}(alpha)                           (degree deg P_a)
//     alpha^(1/n)   : R(x) = P_a(x^n)                               (degree n deg P_a)
//     1/alpha, -alpha, alpha + q, q alpha (q rational): reversal and substitution of P_a.
//     R vanishes at the value because the value is one of the listed sums/products/powers of
//     roots; it is generally REDUCIBLE and may have the value as only one of several conjugate
//     families.
//  2. R is factored over Q with FactorUnivariateQCertified (every factor proven irreducible, else
//     the engine declines), and the value is a root of exactly one distinct irreducible factor: if
//     only one factor occurs it is the minimal polynomial; otherwise rigorous interval
//     enclosures of the value (constructibility_interval.go) discard every factor whose enclosure
//     excludes 0, at doubling precision until exactly one remains. The factor whose enclosure
//     always contains 0 is never discarded, so an enclosure that cannot separate the factors makes
//     the engine decline (errCvCap); it never guesses.
//
// Declining is not a verdict: callers turn every error returned here into "unknown", except
// errCvUndefined (a division by zero), which is a genuine error of the input.

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

var (
	errCvUnsupported = errors.New("expression is outside the exact algebraic fragment")
	errCvCap         = errors.New("resource cap reached")
	errCvUndefined   = errors.New("expression is undefined (division by zero)")
)

const (
	// cvDegreeCap bounds the degree of every annihilating polynomial that is factored. Factoring a
	// degree-36 polynomial is routine; beyond it the engine declines rather than run unbounded.
	cvDegreeCap = 36
	// cvPowerCap bounds |k| in alpha^k and the index n in alpha^(1/n).
	cvPowerCap = 64
)

// cvPrecisions is the schedule of grid precisions (bits) for interval enclosures.
var cvPrecisions = []uint{64, 128, 256, 512, 1024, 2048, 4096}

// cvAlg is a real algebraic number: its minimal polynomial over Q (monic, irreducible, ascending
// coefficients) and an enclosure oracle for its value at a requested precision.
type cvAlg struct {
	poly []*big.Rat
	eval func(p uint) (cvIv, error)
}

func (a *cvAlg) degree() int { return len(a.poly) - 1 }

func (a *cvAlg) isZero() bool { return len(a.poly) == 2 && a.poly[0].Sign() == 0 }

// rational reports the value when the number is rational (degree 1).
func (a *cvAlg) rational() (*big.Rat, bool) {
	if len(a.poly) != 2 {
		return nil, false
	}
	return new(big.Rat).Neg(a.poly[0]), true
}

func cvRationalAlg(q *big.Rat) *cvAlg {
	val := new(big.Rat).Set(q)
	return &cvAlg{
		poly: []*big.Rat{new(big.Rat).Neg(val), big.NewRat(1, 1)},
		eval: func(uint) (cvIv, error) { return cvIvPoint(val), nil },
	}
}

// ---------------------------------------------------------------------------------------------
// Polynomial helpers over Q (ascending coefficients)
// ---------------------------------------------------------------------------------------------

func cvPolyMonic(c []*big.Rat) []*big.Rat {
	lead := c[len(c)-1]
	out := make([]*big.Rat, len(c))
	for i, x := range c {
		out[i] = new(big.Rat).Quo(x, lead)
	}
	return out
}

// cvPolyShiftArg returns P(x + s).
func cvPolyShiftArg(c []*big.Rat, s *big.Rat) []*big.Rat {
	// Horner with polynomial accumulator: acc = acc*(x+s) + c_i.
	acc := []*big.Rat{new(big.Rat).Set(c[len(c)-1])}
	for i := len(c) - 2; i >= 0; i-- {
		next := make([]*big.Rat, len(acc)+1)
		for j := range next {
			next[j] = new(big.Rat)
		}
		for j, a := range acc {
			next[j+1].Add(next[j+1], a)
			next[j].Add(next[j], new(big.Rat).Mul(a, s))
		}
		next[0].Add(next[0], c[i])
		acc = next
	}
	return acc
}

// cvPolyNegArg returns the monic polynomial of -alpha.
func cvPolyNegArg(c []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(c))
	for i, x := range c {
		if i%2 == 1 {
			out[i] = new(big.Rat).Neg(x)
		} else {
			out[i] = new(big.Rat).Set(x)
		}
	}
	return cvPolyMonic(out)
}

// cvPolyScaleArg returns the monic polynomial of q*alpha, q != 0.
func cvPolyScaleArg(c []*big.Rat, q *big.Rat) []*big.Rat {
	d := len(c) - 1
	out := make([]*big.Rat, len(c))
	for i, x := range c {
		pw := new(big.Rat).SetInt(new(big.Int).Exp(q.Num(), big.NewInt(int64(d-i)), nil))
		pw.Quo(pw, new(big.Rat).SetInt(new(big.Int).Exp(q.Denom(), big.NewInt(int64(d-i)), nil)))
		out[i] = new(big.Rat).Mul(x, pw)
	}
	return cvPolyMonic(out)
}

// cvPolyReverse returns the monic polynomial of 1/alpha (alpha != 0, so c[0] != 0).
func cvPolyReverse(c []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(c))
	for i := range c {
		out[i] = new(big.Rat).Set(c[len(c)-1-i])
	}
	return cvPolyMonic(out)
}

// cvPolySubstPow returns P(x^n).
func cvPolySubstPow(c []*big.Rat, n int) []*big.Rat {
	out := make([]*big.Rat, (len(c)-1)*n+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, x := range c {
		out[i*n].Set(x)
	}
	return out
}

// cvPowerSums returns p_0..p_N of the roots of the monic polynomial c (p_0 = deg c), by Newton's
// identities.
func cvPowerSums(c []*big.Rat, N int) []*big.Rat {
	m := len(c) - 1
	p := make([]*big.Rat, N+1)
	p[0] = big.NewRat(int64(m), 1)
	for k := 1; k <= N; k++ {
		s := new(big.Rat)
		lim := k - 1
		if lim > m {
			lim = m
		}
		for i := 1; i <= lim; i++ {
			s.Add(s, new(big.Rat).Mul(c[m-i], p[k-i]))
		}
		if k <= m {
			s.Add(s, new(big.Rat).Mul(big.NewRat(int64(k), 1), c[m-k]))
		}
		p[k] = s.Neg(s)
	}
	return p
}

// cvPolyFromPowerSums returns the monic degree-N polynomial whose roots have power sums p_1..p_N
// (Newton's identities, e_k = (1/k) sum_{i=1..k} (-1)^(i-1) e_{k-i} p_i).
func cvPolyFromPowerSums(ps []*big.Rat, N int) []*big.Rat {
	e := make([]*big.Rat, N+1)
	e[0] = big.NewRat(1, 1)
	for k := 1; k <= N; k++ {
		s := new(big.Rat)
		for i := 1; i <= k; i++ {
			t := new(big.Rat).Mul(e[k-i], ps[i])
			if i%2 == 0 {
				t.Neg(t)
			}
			s.Add(s, t)
		}
		e[k] = s.Quo(s, big.NewRat(int64(k), 1))
	}
	out := make([]*big.Rat, N+1)
	for k := 0; k <= N; k++ { // coefficient of x^(N-k) is (-1)^k e_k
		c := new(big.Rat).Set(e[k])
		if k%2 == 1 {
			c.Neg(c)
		}
		out[N-k] = c
	}
	return out
}

func cvAnnihilatorSum(a, b []*big.Rat) []*big.Rat {
	m, n := len(a)-1, len(b)-1
	N := m * n
	pa, pb := cvPowerSums(a, N), cvPowerSums(b, N)
	ps := make([]*big.Rat, N+1)
	row := []*big.Int{big.NewInt(1)} // binomial row C(k, .)
	for k := 0; k <= N; k++ {
		if k > 0 {
			next := make([]*big.Int, k+1)
			next[0], next[k] = big.NewInt(1), big.NewInt(1)
			for j := 1; j < k; j++ {
				next[j] = new(big.Int).Add(row[j-1], row[j])
			}
			row = next
		}
		s := new(big.Rat)
		for l := 0; l <= k; l++ {
			t := new(big.Rat).Mul(pa[l], pb[k-l])
			t.Mul(t, new(big.Rat).SetInt(row[l]))
			s.Add(s, t)
		}
		ps[k] = s
	}
	return cvPolyFromPowerSums(ps, N)
}

func cvAnnihilatorProduct(a, b []*big.Rat) []*big.Rat {
	N := (len(a) - 1) * (len(b) - 1)
	pa, pb := cvPowerSums(a, N), cvPowerSums(b, N)
	ps := make([]*big.Rat, N+1)
	for k := 1; k <= N; k++ {
		ps[k] = new(big.Rat).Mul(pa[k], pb[k])
	}
	return cvPolyFromPowerSums(ps, N)
}

func cvAnnihilatorPower(a []*big.Rat, k int) []*big.Rat {
	m := len(a) - 1
	pa := cvPowerSums(a, m*k)
	ps := make([]*big.Rat, m+1)
	for j := 1; j <= m; j++ {
		ps[j] = pa[j*k]
	}
	return cvPolyFromPowerSums(ps, m)
}

// ---------------------------------------------------------------------------------------------
// Factor selection
// ---------------------------------------------------------------------------------------------

func cvPolyEqual(a, b []*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

// cvFactorQ returns the DISTINCT monic non-constant irreducible factors of the polynomial, or an
// error when the factorization is not certified complete.
func cvFactorQ(c []*big.Rat) ([][]*big.Rat, error) {
	f := polyOverFieldFromRatCoeffs(c, "x")
	factors, certified, err := FactorUnivariateQCertified(f)
	if err != nil {
		return nil, fmt.Errorf("%w: factoring failed: %v", errCvCap, err)
	}
	if !certified {
		return nil, fmt.Errorf("%w: factorization over Q is not certified irreducible", errCvCap)
	}
	var out [][]*big.Rat
	for _, fac := range factors {
		if fac.Degree() < 1 {
			continue
		}
		coeffs, err := polyOverFieldCoeffsAscendingRat(fac)
		if err != nil {
			return nil, fmt.Errorf("%w: %v", errCvCap, err)
		}
		coeffs = cvPolyMonic(coeffs)
		dup := false
		for _, have := range out {
			if cvPolyEqual(have, coeffs) {
				dup = true
				break
			}
		}
		if !dup {
			out = append(out, coeffs)
		}
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("%w: annihilating polynomial has no non-constant factor", errCvCap)
	}
	return out, nil
}

// cvSelectFactor returns the irreducible factor of the annihilating polynomial that vanishes at
// the value enclosed by eval.
func cvSelectFactor(annih []*big.Rat, eval func(uint) (cvIv, error)) ([]*big.Rat, error) {
	if len(annih)-1 > cvDegreeCap {
		return nil, fmt.Errorf("%w: annihilating polynomial of degree %d exceeds %d", errCvCap, len(annih)-1, cvDegreeCap)
	}
	factors, err := cvFactorQ(annih)
	if err != nil {
		return nil, err
	}
	if len(factors) == 1 {
		return factors[0], nil
	}
	for _, p := range cvPrecisions {
		iv, err := eval(p)
		if errors.Is(err, errCvPrecision) {
			continue
		}
		if err != nil {
			return nil, err
		}
		var keep [][]*big.Rat
		for _, f := range factors {
			if cvPolyIv(f, iv, p).containsZero() {
				keep = append(keep, f)
			}
		}
		if len(keep) == 1 {
			return keep[0], nil
		}
		if len(keep) == 0 {
			return nil, fmt.Errorf("%w: no factor of the annihilating polynomial vanishes on the enclosure", errCvCap)
		}
	}
	return nil, fmt.Errorf("%w: interval enclosures of up to %d bits do not separate the conjugate factors", errCvCap, cvPrecisions[len(cvPrecisions)-1])
}

// cvSign returns the sign of a (0 only when a is exactly 0).
func cvSign(a *cvAlg) (int, error) {
	if a.isZero() {
		return 0, nil
	}
	for _, p := range cvPrecisions {
		iv, err := a.eval(p)
		if errors.Is(err, errCvPrecision) {
			continue
		}
		if err != nil {
			return 0, err
		}
		if iv.lo.Sign() > 0 {
			return 1, nil
		}
		if iv.hi.Sign() < 0 {
			return -1, nil
		}
	}
	return 0, fmt.Errorf("%w: the sign of a nonzero algebraic number was not resolved", errCvCap)
}

// ---------------------------------------------------------------------------------------------
// Arithmetic on cvAlg
// ---------------------------------------------------------------------------------------------

func cvNeg(a *cvAlg) *cvAlg {
	return &cvAlg{
		poly: cvPolyNegArg(a.poly),
		eval: func(p uint) (cvIv, error) {
			iv, err := a.eval(p)
			if err != nil {
				return cvIv{}, err
			}
			return iv.neg(), nil
		},
	}
}

func cvShift(a *cvAlg, q *big.Rat) *cvAlg { // a + q
	qq := new(big.Rat).Set(q)
	return &cvAlg{
		poly: cvPolyShiftArg(a.poly, new(big.Rat).Neg(qq)),
		eval: func(p uint) (cvIv, error) {
			iv, err := a.eval(p)
			if err != nil {
				return cvIv{}, err
			}
			return iv.add(cvIvPoint(qq)), nil
		},
	}
}

func cvScale(a *cvAlg, q *big.Rat) *cvAlg { // q * a, q != 0
	qq := new(big.Rat).Set(q)
	return &cvAlg{
		poly: cvPolyScaleArg(a.poly, qq),
		eval: func(p uint) (cvIv, error) {
			iv, err := a.eval(p)
			if err != nil {
				return cvIv{}, err
			}
			return iv.mul(cvIvPoint(qq), p), nil
		},
	}
}

func cvInv(a *cvAlg) (*cvAlg, error) {
	if a.isZero() {
		return nil, errCvUndefined
	}
	return &cvAlg{
		poly: cvPolyReverse(a.poly),
		eval: func(p uint) (cvIv, error) {
			iv, err := a.eval(p)
			if err != nil {
				return cvIv{}, err
			}
			return iv.inv(p)
		},
	}, nil
}

func cvAdd(a, b *cvAlg) (*cvAlg, error) {
	if q, ok := a.rational(); ok {
		return cvShift(b, q), nil
	}
	if q, ok := b.rational(); ok {
		return cvShift(a, q), nil
	}
	if (a.degree())*(b.degree()) > cvDegreeCap {
		return nil, fmt.Errorf("%w: sum of degrees %d and %d exceeds %d", errCvCap, a.degree(), b.degree(), cvDegreeCap)
	}
	eval := func(p uint) (cvIv, error) {
		x, err := a.eval(p)
		if err != nil {
			return cvIv{}, err
		}
		y, err := b.eval(p)
		if err != nil {
			return cvIv{}, err
		}
		return x.add(y), nil
	}
	poly, err := cvSelectFactor(cvAnnihilatorSum(a.poly, b.poly), eval)
	if err != nil {
		return nil, err
	}
	return &cvAlg{poly: poly, eval: eval}, nil
}

func cvSub(a, b *cvAlg) (*cvAlg, error) { return cvAdd(a, cvNeg(b)) }

func cvMul(a, b *cvAlg) (*cvAlg, error) {
	if a.isZero() || b.isZero() {
		return cvRationalAlg(new(big.Rat)), nil
	}
	if q, ok := a.rational(); ok {
		return cvScale(b, q), nil
	}
	if q, ok := b.rational(); ok {
		return cvScale(a, q), nil
	}
	if a.degree()*b.degree() > cvDegreeCap {
		return nil, fmt.Errorf("%w: product of degrees %d and %d exceeds %d", errCvCap, a.degree(), b.degree(), cvDegreeCap)
	}
	eval := func(p uint) (cvIv, error) {
		x, err := a.eval(p)
		if err != nil {
			return cvIv{}, err
		}
		y, err := b.eval(p)
		if err != nil {
			return cvIv{}, err
		}
		return x.mul(y, p), nil
	}
	poly, err := cvSelectFactor(cvAnnihilatorProduct(a.poly, b.poly), eval)
	if err != nil {
		return nil, err
	}
	return &cvAlg{poly: poly, eval: eval}, nil
}

func cvDiv(a, b *cvAlg) (*cvAlg, error) {
	inv, err := cvInv(b)
	if err != nil {
		return nil, err
	}
	return cvMul(a, inv)
}

func cvPowInt(a *cvAlg, k int) (*cvAlg, error) {
	if k > cvPowerCap || k < -cvPowerCap {
		return nil, fmt.Errorf("%w: exponent %d exceeds %d", errCvCap, k, cvPowerCap)
	}
	if k == 0 {
		if a.isZero() {
			return nil, fmt.Errorf("%w (0^0)", errCvUndefined)
		}
		return cvRationalAlg(big.NewRat(1, 1)), nil
	}
	if k < 0 {
		inv, err := cvInv(a)
		if err != nil {
			return nil, err
		}
		return cvPowInt(inv, -k)
	}
	if k == 1 || a.isZero() {
		return a, nil
	}
	if q, ok := a.rational(); ok {
		pw := new(big.Rat).SetInt(new(big.Int).Exp(q.Num(), big.NewInt(int64(k)), nil))
		pw.Quo(pw, new(big.Rat).SetInt(new(big.Int).Exp(q.Denom(), big.NewInt(int64(k)), nil)))
		return cvRationalAlg(pw), nil
	}
	eval := func(p uint) (cvIv, error) {
		x, err := a.eval(p)
		if err != nil {
			return cvIv{}, err
		}
		acc := x
		for i := 1; i < k; i++ {
			acc = acc.mul(x, p)
		}
		return acc, nil
	}
	poly, err := cvSelectFactor(cvAnnihilatorPower(a.poly, k), eval)
	if err != nil {
		return nil, err
	}
	return &cvAlg{poly: poly, eval: eval}, nil
}

// cvRoot is the principal real n-th root of a number >= 0. A negative radicand is declined: its
// principal n-th root is not real, and which branch a caller means is not fixed here.
func cvRoot(a *cvAlg, n int) (*cvAlg, error) {
	if n < 2 || n > cvPowerCap {
		return nil, fmt.Errorf("%w: root index %d", errCvCap, n)
	}
	if a.isZero() {
		return a, nil
	}
	sign, err := cvSign(a)
	if err != nil {
		return nil, err
	}
	if sign < 0 {
		return nil, fmt.Errorf("%w: the principal root of index %d of a negative number is not real", errCvComplex, n)
	}
	if a.degree()*n > cvDegreeCap {
		return nil, fmt.Errorf("%w: degree %d root of a degree %d number exceeds %d", errCvCap, n, a.degree(), cvDegreeCap)
	}
	eval := func(p uint) (cvIv, error) {
		x, err := a.eval(p)
		if err != nil {
			return cvIv{}, err
		}
		return cvIvRoot(x, n, p)
	}
	poly, err := cvSelectFactor(cvPolySubstPow(a.poly, n), eval)
	if err != nil {
		return nil, err
	}
	return &cvAlg{poly: poly, eval: eval}, nil
}

// cvPowRat is a^e for rational e, as (a^(1/q))^p.
func cvPowRat(a *cvAlg, e *big.Rat) (*cvAlg, error) {
	if !e.Num().IsInt64() || !e.Denom().IsInt64() {
		return nil, fmt.Errorf("%w: exponent %s", errCvCap, e.RatString())
	}
	p, q := e.Num().Int64(), e.Denom().Int64()
	if p > cvPowerCap || p < -cvPowerCap || q > cvPowerCap {
		return nil, fmt.Errorf("%w: exponent %s", errCvCap, e.RatString())
	}
	if q == 1 {
		return cvPowInt(a, int(p))
	}
	root, err := cvRoot(a, int(q))
	if err != nil {
		return nil, err
	}
	return cvPowInt(root, int(p))
}

// ---------------------------------------------------------------------------------------------
// cos(r*pi): minimal polynomial from the cyclotomic polynomial
// ---------------------------------------------------------------------------------------------

// cvCosIndex returns n >= 1 with cos(r*pi) = cos(2*pi*k/n), gcd(k, n) = 1: n is the denominator of
// r/2 in lowest terms.
func cvCosIndex(r *big.Rat) *big.Int {
	return new(big.Rat).Quo(r, big.NewRat(2, 1)).Denom()
}

// cvCosMinPoly is the minimal polynomial of cos(2*pi*k/n) for gcd(k, n) = 1, n >= 3. For
// n >= 3 the cyclotomic polynomial Phi_n (irreducible of degree phi(n), Lang VI Thm 3.1, p.278 and the end of p.279) is
// palindromic of even degree 2m, Phi_n(z) = z^m Psi(z + 1/z) with Psi monic of degree m, and
// 2cos(2 pi k/n) = zeta^k + zeta^-k is a root of Psi; [Q(zeta+1/zeta):Q] = m because
// [Q(zeta):Q(zeta+1/zeta)] = 2, so Psi is its minimal polynomial.
func cvCosMinPoly(n int) ([]*big.Rat, error) {
	phi, err := cyclotomicPolyIntMemo(n)
	if err != nil {
		return nil, err
	}
	c := phi.Coeffs
	deg := len(c) - 1
	if deg%2 != 0 || deg < 2 {
		return nil, fmt.Errorf("cyclotomic polynomial of index %d has odd degree", n)
	}
	m := deg / 2
	// T_j(t) = z^j + z^-j as a polynomial in t = z + 1/z: T_0 = 2, T_1 = t, T_j = t T_{j-1} - T_{j-2}.
	T := make([][]*big.Int, m+1)
	T[0] = []*big.Int{big.NewInt(2)}
	T[1] = []*big.Int{big.NewInt(0), big.NewInt(1)}
	for j := 2; j <= m; j++ {
		T[j] = make([]*big.Int, j+1)
		for i := range T[j] {
			T[j][i] = new(big.Int)
		}
		for i, x := range T[j-1] {
			T[j][i+1].Add(T[j][i+1], x)
		}
		for i, x := range T[j-2] {
			T[j][i].Sub(T[j][i], x)
		}
	}
	psi := make([]*big.Int, m+1)
	for i := range psi {
		psi[i] = new(big.Int)
	}
	psi[0].Add(psi[0], c[m])
	for j := 1; j <= m; j++ {
		for i, x := range T[j] {
			psi[i].Add(psi[i], new(big.Int).Mul(c[m+j], x))
		}
	}
	// cos = t/2: Psi(2x) / 2^m.
	out := make([]*big.Rat, m+1)
	for i := range psi {
		out[i] = new(big.Rat).SetFrac(new(big.Int).Lsh(psi[i], uint(i)), cvPow2(uint(m)))
	}
	return cvPolyMonic(out), nil
}

// cvCosPiAlg is cos(r*pi) for rational r.
func cvCosPiAlg(r *big.Rat) (*cvAlg, error) {
	rr := new(big.Rat).Set(r)
	n := cvCosIndex(rr)
	eval := func(p uint) (cvIv, error) { return cvCosPiIv(rr, p), nil }
	switch {
	case n.Cmp(big.NewInt(1)) == 0:
		return cvRationalAlg(big.NewRat(1, 1)), nil
	case n.Cmp(big.NewInt(2)) == 0:
		return cvRationalAlg(big.NewRat(-1, 1)), nil
	}
	// phi(n) >= sqrt(n/2), so a degree phi(n)/2 <= cvDegreeCap forces n <= 2*(2*cvDegreeCap)^2; a
	// larger n is declined without factoring it.
	if n.Cmp(big.NewInt(2*(2*cvDegreeCap)*(2*cvDegreeCap))) > 0 {
		return nil, fmt.Errorf("%w: cos(2*pi*k/%s) has degree above %d over Q", errCvCap, n.String(), cvDegreeCap)
	}
	phi, err := eulerPhiBig(n)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", errCvCap, err)
	}
	if new(big.Int).Rsh(phi, 1).Cmp(big.NewInt(cvDegreeCap)) > 0 {
		return nil, fmt.Errorf("%w: cos(2*pi*k/%s) has degree %s over Q, above %d", errCvCap, n.String(), new(big.Int).Rsh(phi, 1).String(), cvDegreeCap)
	}
	poly, err := cvCosMinPoly(int(n.Int64()))
	if err != nil {
		return nil, fmt.Errorf("%w: %v", errCvCap, err)
	}
	return &cvAlg{poly: poly, eval: eval}, nil
}

var cvHalf = big.NewRat(1, 2)

// cvTrigPiAlg is cos/sin/tan(r*pi). sin(r pi) = cos((1/2 - r) pi); tan = sin/cos.
func cvTrigPiAlg(fn string, r *big.Rat) (*cvAlg, error) {
	switch fn {
	case "cos":
		return cvCosPiAlg(r)
	case "sin":
		return cvCosPiAlg(new(big.Rat).Sub(cvHalf, r))
	case "tan":
		s, err := cvCosPiAlg(new(big.Rat).Sub(cvHalf, r))
		if err != nil {
			return nil, err
		}
		c, err := cvCosPiAlg(r)
		if err != nil {
			return nil, err
		}
		return cvDiv(s, c)
	}
	return nil, errCvUnsupported
}

// ---------------------------------------------------------------------------------------------
// AST front end
// ---------------------------------------------------------------------------------------------

func cvCallName(c *ast.CallExpr) string {
	if c == nil || c.Callee == nil {
		return ""
	}
	return strings.ToLower(c.Callee.Name)
}

// cvLinearInPi evaluates arg as c0 + c1*pi with rational c0, c1.
func cvLinearInPi(n ast.Expr) (c0, c1 *big.Rat, ok bool) {
	zero := func() *big.Rat { return new(big.Rat) }
	switch e := n.(type) {
	case *ast.NumberLiteral:
		if e == nil || e.Value == nil {
			return nil, nil, false
		}
		return new(big.Rat).Set(e.Value), zero(), true
	case *ast.Symbol:
		if e != nil && strings.EqualFold(e.Name, "pi") {
			return zero(), big.NewRat(1, 1), true
		}
		return nil, nil, false
	case *ast.UnaryExpr:
		a0, a1, ok := cvLinearInPi(e.Expr)
		if !ok {
			return nil, nil, false
		}
		if e.Op == ast.UnaryMinus {
			return a0.Neg(a0), a1.Neg(a1), true
		}
		return a0, a1, true
	case *ast.BinaryExpr:
		a0, a1, okA := cvLinearInPi(e.Left)
		b0, b1, okB := cvLinearInPi(e.Right)
		if !okA || !okB {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			return a0.Add(a0, b0), a1.Add(a1, b1), true
		case ast.BinarySub:
			return a0.Sub(a0, b0), a1.Sub(a1, b1), true
		case ast.BinaryMul:
			if a1.Sign() == 0 {
				return b0.Mul(b0, a0), b1.Mul(b1, a0), true
			}
			if b1.Sign() == 0 {
				return a0.Mul(a0, b0), a1.Mul(a1, b0), true
			}
			return nil, nil, false
		case ast.BinaryDiv:
			if b1.Sign() != 0 || b0.Sign() == 0 {
				return nil, nil, false
			}
			return a0.Quo(a0, b0), a1.Quo(a1, b0), true
		}
	}
	return nil, nil, false
}

// cvTrigAtom recognizes cos/sin/tan(r*pi) with rational r (pi-coefficient only, no constant term).
func cvTrigAtom(n ast.Expr) (fn string, r *big.Rat, ok bool) {
	call, isCall := n.(*ast.CallExpr)
	if !isCall || len(call.Args) != 1 {
		return "", nil, false
	}
	switch name := cvCallName(call); name {
	case "cos", "sin", "tan":
		c0, c1, ok := cvLinearInPi(call.Args[0])
		if !ok || c0.Sign() != 0 {
			return "", nil, false
		}
		return name, c1, true
	}
	return "", nil, false
}

// cvBuild computes the exact minimal polynomial of the real value of n.
func cvBuild(n ast.Expr) (*cvAlg, error) {
	switch e := n.(type) {
	case nil:
		return nil, errCvUnsupported
	case *ast.NumberLiteral:
		if e == nil || e.Value == nil {
			return nil, errCvUnsupported
		}
		return cvRationalAlg(e.Value), nil
	case *ast.ComplexLiteral:
		return nil, fmt.Errorf("%w: complex literal", errCvComplex)
	case *ast.Symbol:
		return nil, fmt.Errorf("%w: symbol %q", errCvUnsupported, e.Name)
	case *ast.UnaryExpr:
		a, err := cvBuild(e.Expr)
		if err != nil {
			return nil, err
		}
		if e.Op == ast.UnaryMinus {
			return cvNeg(a), nil
		}
		return a, nil
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			exp, ok := evalNumericRat(e.Right)
			if !ok {
				return nil, fmt.Errorf("%w: non-rational exponent", errCvUnsupported)
			}
			base, err := cvBuild(e.Left)
			if err != nil {
				return nil, err
			}
			return cvPowRat(base, exp)
		}
		a, err := cvBuild(e.Left)
		if err != nil {
			return nil, err
		}
		b, err := cvBuild(e.Right)
		if err != nil {
			return nil, err
		}
		switch e.Op {
		case ast.BinaryAdd:
			return cvAdd(a, b)
		case ast.BinarySub:
			return cvSub(a, b)
		case ast.BinaryMul:
			return cvMul(a, b)
		case ast.BinaryDiv:
			return cvDiv(a, b)
		}
		return nil, errCvUnsupported
	case *ast.CallExpr:
		name := cvCallName(e)
		switch name {
		case "sqrt", "cbrt", "cuberoot":
			if len(e.Args) != 1 {
				return nil, errCvUnsupported
			}
			a, err := cvBuild(e.Args[0])
			if err != nil {
				return nil, err
			}
			idx := 2
			if name != "sqrt" {
				idx = 3
			}
			return cvRoot(a, idx)
		case "root", "nthroot", "surd":
			if len(e.Args) != 2 {
				return nil, errCvUnsupported
			}
			idx, ok := evalNumericRat(e.Args[1])
			if !ok || !idx.IsInt() || !idx.Num().IsInt64() || idx.Num().Int64() < 2 {
				return nil, fmt.Errorf("%w: root index", errCvUnsupported)
			}
			a, err := cvBuild(e.Args[0])
			if err != nil {
				return nil, err
			}
			if idx.Num().Int64() > cvPowerCap {
				return nil, fmt.Errorf("%w: root index %s", errCvCap, idx.RatString())
			}
			return cvRoot(a, int(idx.Num().Int64()))
		}
		if fn, r, ok := cvTrigAtom(e); ok {
			return cvTrigPiAlg(fn, r)
		}
		return nil, fmt.Errorf("%w: function %q", errCvUnsupported, name)
	}
	return nil, errCvUnsupported
}
