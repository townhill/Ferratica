package polynomial

// Robust recovery of the root set of a rendered root-sum block's defining polynomial P
// (Ferratica-bv3j).
//
// WHY THE OLD PATH WAS NOT ENOUGH. The verifier used to interpolate P's coefficients in float64 on
// the unit circle and run Durand-Kerner on them. With a wide coefficient range the small
// coefficients sink below the rounding error of the large ones: for
//
//	P = -6499837226778624*d^5*b^13*z^6 + 117649     at (b, d) = (3.1, 1.7)
//
// the true |z| is 9.0e-4 and the computed roots had |z| about 2.2e-3, so a CORRECT answer for
// (c+d*x)^(7/6)/(a+b*x)^(1/6) was refuted. The residual check that was meant to catch this scaled
// its tolerance by max|coeff| * |z|^deg, which is meaningless when the roots are tiny, and the
// roots (even correct ones) can still be so ill-conditioned that a 1e-9 relative change in one of
// them moves D(answer) by a factor of 250, so float64 Newton polishing alone does not help either.
//
// THE REPAIR, IN THE ORDER IT RUNS (once per (block, binding), never per sample):
//
//  1. P's coefficients are recovered by interpolation at 256 bits (rsBigPrec) on the unit circle,
//     where the Vandermonde system is a DFT and well conditioned.
//  2. The printed P must really be a polynomial of that degree: it is evaluated at two points that
//     were not interpolation nodes and must agree with the interpolant. This is what makes
//     "exactly deg roots" a theorem about the printed P and not about the interpolant.
//  3. A degree drop (leading coefficient below 2^-200 of the largest) declines the binding.
//  4. Float64 seeds come from Durand-Kerner on the coefficients rescaled by rho = |c_j0/c_deg|^(1/(deg-j0))
//     (the geometric mean root modulus), which removes the dynamic range that sank the old path.
//  5. Each seed is Newton-polished at 256 bits against the PRINTED P through the dual evaluator.
//  6. The root set is accepted only if it has exactly deg members, every pair is at least
//     rsMinRootSeparatio * max|z| apart (a RELATIVE rule: z^2 = 0 still declines, while the tiny,
//     well-separated roots of a rendered residue polynomial pass), and every
//     root annihilates the printed P to within 2^-190 of the size of its own terms plus an absolute
//     floor 2^-230 * max|c| (the floor is what lets a genuine zero root, z*(a+b*z^3), pass).
//
// Failure at any step declines the binding: an unusable binding contributes no sample, and no
// failure here is ever read as a disagreement.

import (
	"math"
	"math/big"
	"math/cmplx"
)

// rsBlockRoots is one block's full root multiset at one binding: r256 are the polished roots, r64
// their roundings for the float64 evaluator.
type rsBlockRoots struct {
	r64  []complex128
	r256 []rsBigComplex
}

const (
	// rsRootDegreeDropBits: a leading coefficient below 2^-rsRootDegreeDropBits of the largest is a
	// degree drop, not a coefficient.
	rsRootDegreeDropBits = 200
	// rsRootResidualBits and rsRootResidualFloorBits: see the file header, step 6.
	rsRootResidualBits      = 190
	rsRootResidualFloorBits = 230
	// rsRootConsistencyBits: tolerance of the "printed P is a polynomial of degree deg" check.
	rsRootConsistencyBits = 200
	// rsRootNewtonBits: Newton stops when the step is below 2^-this of the root (or of the root
	// scale, for a zero root).
	rsRootNewtonBits = 230
	rsRootNewtonMax  = 200
)

// rsPow2 returns 2^-bits as a 256-bit float.
func rsPow2(bits int) *big.Float {
	return rsBFloat().SetMantExp(rsBFloat().SetInt64(1), -bits)
}

func rsBigFloat64(f *big.Float) float64 {
	v, _ := f.Float64()
	return v
}

// rsRecoverRoots returns the full, validated root multiset of blk's defining polynomial at the
// given parameter binding. ok=false is a decline: the polynomial mentions the integration
// variable (INVARIANT 1), has an unsupported node, a degree outside [1, rsMaxRootDegree], a
// degree drop, is not a polynomial of its estimated degree, or its roots are repeated, poorly
// separated or not roots of the printed polynomial (INVARIANTS 2 and 3).
func rsRecoverRoots(blk numericRootSumBlock, binding map[string]complex128, variable string) (r64 []complex128, r256 []rsBigComplex, ok bool) {
	defer func() {
		if recover() != nil {
			r64, r256, ok = nil, nil, false
		}
	}()
	// INVARIANT 1. The derivative formula treats each root as a CONSTANT, which is legitimate only
	// when P does not involve the integration variable.
	if variable != "" && exprMentionsSymbol(blk.rootPoly, variable) {
		return nil, nil, false
	}
	deg := rootSumDegreeIn(blk.rootPoly, blk.zVar)
	if deg < 1 || deg > rsMaxRootDegree {
		return nil, nil, false
	}
	env, ok := newRsBigEnv(binding)
	if !ok {
		return nil, nil, false
	}
	evalAt := func(z rsBigComplex, deriv bool) (rsBigDual, bool) {
		d := rsBigZero()
		if deriv {
			d = rsBigOne()
		}
		env.syms[blk.zVar] = rsBigDual{z, d}
		return env.evalTop(blk.rootPoly)
	}

	// 1. Coefficients at 256 bits.
	coeffs, ok := rsInterpolateCoeffs256(deg, func(z rsBigComplex) (rsBigComplex, bool) {
		p, ok := evalAt(z, false)
		return p.v, ok
	})
	if !ok {
		return nil, nil, false
	}
	maxC := rsBFloat()
	for _, c := range coeffs {
		if a := rsBigAbs(c); a.Cmp(maxC) > 0 {
			maxC = a
		}
	}
	if maxC.Sign() == 0 {
		return nil, nil, false
	}
	// 3. Degree drop.
	if rsBigAbs(coeffs[deg]).Cmp(rsBFloat().Mul(maxC, rsPow2(rsRootDegreeDropBits))) <= 0 {
		return nil, nil, false
	}
	// Lowest coefficient that is not rounding noise.
	noise := rsBFloat().Mul(maxC, rsPow2(rsRootDegreeDropBits))
	j0 := 0
	for j0 < deg && rsBigAbs(coeffs[j0]).Cmp(noise) <= 0 {
		j0++
	}
	// j0 low coefficients at the noise level mean a root of multiplicity j0 at z = 0, up to
	// rounding: a REPEATED root when j0 >= 2 (z^2 = 0; the pinned x^(7/2)*(A+B*x^2)/(a+b*x^2)
	// answer on the degenerate slice A = a, B = b, whose printed constant term a^5*(b*A - a*B)^4
	// evaluates to 2^-250 of the leading one at 256 bits). The sum over the roots of a non-squarefree
	// P is not what the rendered answer means, so the binding declines here, whatever tiny distinct
	// values Newton would polish those noise roots to. A single zero root (z*(a + b*z^3)) is fine.
	if j0 >= 2 {
		return nil, nil, false
	}

	// 4. Scaled float64 seeds.
	rho := 1.0
	if j0 < deg {
		ratio, ok := rsBigDiv(coeffs[j0], coeffs[deg])
		if !ok {
			return nil, nil, false
		}
		rf := rsBigFloat64(rsBigAbs(ratio))
		if rf > 0 && !math.IsInf(rf, 0) {
			rho = math.Pow(rf, 1/float64(deg-j0))
		}
	}
	if rho <= 0 || math.IsInf(rho, 0) || math.IsNaN(rho) {
		return nil, nil, false
	}
	scaled := make([]complex128, deg+1)
	for k := 0; k <= deg; k++ {
		if k < j0 {
			continue // rounding noise standing in for an exact zero coefficient
		}
		c, ok := coeffs[k].c128()
		if !ok {
			return nil, nil, false
		}
		scaled[k] = c * complex(math.Pow(rho, float64(k)), 0)
		if cmplx.IsInf(scaled[k]) || cmplx.IsNaN(scaled[k]) {
			return nil, nil, false
		}
	}
	seeds, ok := rsSeedRoots(scaled)
	if !ok || len(seeds) != deg {
		return nil, nil, false
	}
	seedMax := 0.0
	for i := range seeds {
		seeds[i] *= complex(rho, 0)
		if a := cmplx.Abs(seeds[i]); a > seedMax {
			seedMax = a
		}
	}
	if seedMax == 0 {
		seedMax = rho
	}

	// 2. The printed P must be a polynomial of degree <= deg: compare it with the interpolant at two
	// points that were not nodes (a degree-deg polynomial is fixed by deg+1 values, so one more
	// agreement at a generic point is a proof of the structure up to roundoff).
	for _, probe := range []complex128{cmplx.Rect(1, 1.0), cmplx.Rect(rho, 2.1)} {
		zp, ok := rsBigFromComplex(probe)
		if !ok {
			return nil, nil, false
		}
		want, ok := evalAt(zp, false)
		if !ok {
			return nil, nil, false
		}
		got, mag := rsHornerAbs(coeffs, zp)
		tol := rsBFloat().Add(
			rsBFloat().Mul(mag, rsPow2(rsRootConsistencyBits)),
			rsBFloat().Mul(maxC, rsPow2(rsRootResidualFloorBits)))
		if rsBigAbs(rsBigSub(want.v, got)).Cmp(tol) > 0 {
			return nil, nil, false
		}
	}

	// 5. Newton at 256 bits against the printed P.
	zTol := rsPow2(rsRootNewtonBits)
	scaleTol := rsBFloat().Mul(rsBFloat().SetFloat64(seedMax), zTol)
	roots := make([]rsBigComplex, deg)
	for i, s := range seeds {
		z, ok := rsBigFromComplex(s)
		if !ok {
			return nil, nil, false
		}
		for it := 0; it < rsRootNewtonMax; it++ {
			p, ok := evalAt(z, true)
			if !ok {
				return nil, nil, false
			}
			st, ok := rsBigDiv(p.v, p.d)
			if !ok {
				return nil, nil, false
			}
			z = rsBigSub(z, st)
			sa := rsBigAbs(st)
			if sa.Cmp(rsBFloat().Mul(rsBigAbs(z), zTol)) <= 0 || sa.Cmp(scaleTol) <= 0 {
				break
			}
		}
		roots[i] = z
	}

	// 6. Validation.
	out64 := make([]complex128, deg)
	maxAbs := 0.0
	for i, z := range roots {
		c, ok := z.c128()
		if !ok || cmplx.IsNaN(c) {
			return nil, nil, false
		}
		out64[i] = c
		if a := cmplx.Abs(c); a > maxAbs {
			maxAbs = a
		}
	}
	// Separation is RELATIVE to the root scale max|z|, not to max(1, max|z|). The absolute rule
	// came from the float64 path, where roots closer than 1e-6 could not be told apart; after the
	// 256-bit Newton polish and the residual check below they can, and the roots of a rendered
	// orbit polynomial are routinely tiny: the residues of 1/(x^2*(216+108*x^2+324*x^3+18*x^4+x^6))
	// print as the roots of a sextic with |z| from 2.6e-9 to 1.4e-8, pairwise 3e-9 apart (relative
	// separation about 1), and the absolute rule declined every one of them, so a correct answer
	// read DIFFER unseen (RUBI 1.3.1, batch 09). What the rule exists for is a REPEATED root, which
	// has separation 0 at every scale: a polynomial all of whose roots vanish is one (for deg > 1),
	// and so is any pair closer than rsMinRootSeparatio*max|z|.
	if maxAbs == 0 && deg > 1 {
		return nil, nil, false
	}
	minSeparation := rsMinRootSeparatio * maxAbs
	for i := 0; i < deg; i++ {
		for j := i + 1; j < deg; j++ {
			d, ok := rsBigSub(roots[i], roots[j]).c128()
			if !ok || cmplx.Abs(d) < minSeparation {
				return nil, nil, false
			}
		}
	}
	floor := rsBFloat().Mul(maxC, rsPow2(rsRootResidualFloorBits))
	for _, z := range roots {
		p, ok := evalAt(z, false)
		if !ok {
			return nil, nil, false
		}
		_, mag := rsHornerAbs(coeffs, z)
		tol := rsBFloat().Add(rsBFloat().Mul(mag, rsPow2(rsRootResidualBits)), floor)
		if rsBigAbs(p.v).Cmp(tol) > 0 {
			return nil, nil, false
		}
	}
	return out64, roots, true
}

// rsHornerAbs evaluates sum c_k z^k and the term-size bound sum |c_k| |z|^k.
func rsHornerAbs(coeffs []rsBigComplex, z rsBigComplex) (val rsBigComplex, mag *big.Float) {
	val = rsBigZero()
	mag = rsBFloat()
	za := rsBigAbs(z)
	for k := len(coeffs) - 1; k >= 0; k-- {
		val = rsBigAdd(rsBigMul(val, z), coeffs[k])
		mag = rsBFloat().Add(rsBFloat().Mul(mag, za), rsBigAbs(coeffs[k]))
	}
	return val, mag
}

// rsInterpolateCoeffs256 recovers the coefficients c_0..c_deg of the polynomial that eval agrees
// with at deg+1 points on the unit circle, by Gauss-Jordan elimination with partial pivoting at 256
// bits. The nodes are float64 roots of unity (exact as 256-bit numbers), so the Vandermonde matrix
// is the DFT matrix up to 1e-16 and its condition number stays near 1 at every degree.
func rsInterpolateCoeffs256(deg int, eval func(rsBigComplex) (rsBigComplex, bool)) ([]rsBigComplex, bool) {
	n := deg + 1
	m := make([][]rsBigComplex, n)
	for i := 0; i < n; i++ {
		node, ok := rsBigFromComplex(cmplx.Rect(1, 2*math.Pi*float64(i)/float64(n)))
		if !ok {
			return nil, false
		}
		pv, ok := eval(node)
		if !ok {
			return nil, false
		}
		m[i] = make([]rsBigComplex, n+1)
		pw := rsBigOne()
		for j := 0; j < n; j++ {
			m[i][j] = pw
			pw = rsBigMul(pw, node)
		}
		m[i][n] = pv
	}
	for col := 0; col < n; col++ {
		piv := col
		best := rsBigAbs2(m[col][col])
		for r := col + 1; r < n; r++ {
			if a := rsBigAbs2(m[r][col]); a.Cmp(best) > 0 {
				piv, best = r, a
			}
		}
		if best.Sign() == 0 {
			return nil, false
		}
		m[col], m[piv] = m[piv], m[col]
		for r := 0; r < n; r++ {
			if r == col {
				continue
			}
			f, ok := rsBigDiv(m[r][col], m[col][col])
			if !ok {
				return nil, false
			}
			for c := col; c <= n; c++ {
				m[r][c] = rsBigSub(m[r][c], rsBigMul(f, m[col][c]))
			}
		}
	}
	out := make([]rsBigComplex, n)
	for i := 0; i < n; i++ {
		q, ok := rsBigDiv(m[i][n], m[i][i])
		if !ok {
			return nil, false
		}
		out[i] = q
	}
	return out, true
}

// rsSeedRoots returns approximate roots of s[0] + s[1] t + ... + s[n] t^n (s[n] != 0) by
// Durand-Kerner from a ring of radius the Fujiwara-style bound of the coefficients. These are
// SEEDS: they are always Newton-polished and validated against the printed polynomial at 256
// bits, so no residual or trimming rule is applied here (rootSumRootsComplex trims a "small"
// leading coefficient and demands |p(r)| < 1e-7, both of which are wrong for rescaled
// polynomials with a wide coefficient range).
func rsSeedRoots(s []complex128) ([]complex128, bool) {
	n := len(s) - 1
	if n < 1 || s[n] == 0 {
		return nil, false
	}
	mon := make([]complex128, n+1)
	radius := 0.0
	for k := 0; k <= n; k++ {
		mon[k] = s[k] / s[n]
		if k < n && mon[k] != 0 {
			if r := math.Pow(cmplx.Abs(mon[k]), 1/float64(n-k)); r > radius {
				radius = r
			}
		}
	}
	if radius == 0 {
		radius = 1
	}
	roots := make([]complex128, n)
	for i := range roots {
		roots[i] = cmplx.Rect(radius, 2*math.Pi*float64(i)/float64(n)+0.7)
	}
	ev := func(t complex128) complex128 {
		acc := complex(0, 0)
		for i := n; i >= 0; i-- {
			acc = acc*t + mon[i]
		}
		return acc
	}
	for it := 0; it < 1000; it++ {
		maxStep := 0.0
		for i := range roots {
			den := complex(1, 0)
			for j := range roots {
				if i != j {
					den *= roots[i] - roots[j]
				}
			}
			if cmplx.Abs(den) < 1e-300 {
				den = complex(1e-300, 0)
			}
			st := ev(roots[i]) / den
			roots[i] -= st
			if a := cmplx.Abs(st); a > maxStep {
				maxStep = a
			}
		}
		if maxStep <= 1e-15*radius {
			break
		}
	}
	for _, r := range roots {
		if cmplx.IsNaN(r) || cmplx.IsInf(r) {
			return nil, false
		}
	}
	return roots, true
}

// rsRecoverBindingRoots recovers every block's roots at one binding. ok=false when any block
// declines, which makes the whole binding unusable (the answer cannot be evaluated without all of
// its sums).
func rsRecoverBindingRoots(blocks []numericRootSumBlock, binding map[string]complex128, variable string) ([]rsBlockRoots, bool) {
	out := make([]rsBlockRoots, len(blocks))
	for i, b := range blocks {
		r64, r256, ok := rsRecoverRoots(b, binding, variable)
		if !ok {
			return nil, false
		}
		out[i] = rsBlockRoots{r64: r64, r256: r256}
	}
	return out, true
}
