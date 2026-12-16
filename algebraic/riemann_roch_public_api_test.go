// riemann_roch_public_api_test.go
//
// Regression coverage for Ferratica-2qmq: the public RiemannRochBasis and
// RiemannRochBasisGeneral now route through hyperellipticRiemannRochExact (the certified
// solver, Ferratica-3lho) and return an error wrapping ErrRiemannRochUncertified
// whenever the divisor/curve falls outside that solver's documented scope, instead of
// silently returning a heuristic (and sometimes wrong) span. See riemann_roch.go's
// certifiedRiemannRochBasis and riemann_roch_hyperelliptic.go's file comment for the exact
// scope.
//
// This file checks every returned "certified" space two ways that are INDEPENDENT of the
// solver's own linear algebra:
//   - membership: ord_Q(F) >= -D_Q at every place checked, including at infinity via a
//     closed-form valuation derived directly from the degrees of F's coefficient rational
//     functions (never by asking the solver), and at finite places via
//     valuationAtPlaceWithPuiseux (a Puiseux-series valuation, a different code path from the
//     solver's local-conditions linear system).
//   - linear independence: sampling F = A(x) + B(x)*y at several rational points and checking
//     the resulting vectors have full rank over Q via exact Gaussian elimination.
//
// Uses buildHyperellipticBasis and polyFromCoeffs from class_group_bounds_reduction_test.go,
// and linearPrime / mustDivisor / splitBranchIndices from riemann_roch_hyperelliptic_test.go
// (same package).
package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// ---------------------------------------------------------------------------------------
// Independent verification helpers.
// ---------------------------------------------------------------------------------------

// divisorCoeffAt looks up D's coefficient at place pl. Place's Prime field is a *pointer*, so
// two Place values built independently (as in this file's checkPlaces slices vs. the Places
// used to build D) can carry equal-content but distinct-pointer primes; a direct map lookup
// would then miss. Try the fast direct lookup first (works whenever the SAME Place value, and
// so the same Prime pointer, was reused), then fall back to matching by Kind, BranchIdx, and
// Prime.String().
func divisorCoeffAt(D *Divisor, pl Place) int {
	if D == nil {
		return 0
	}
	if n, ok := D.Coeffs[pl]; ok {
		return n
	}
	for p2, n := range D.Coeffs {
		if p2.Kind != pl.Kind || p2.BranchIdx != pl.BranchIdx {
			continue
		}
		if p2.Kind == PlaceInfinite {
			return n
		}
		if p2.Prime == nil || pl.Prime == nil {
			continue
		}
		if p2.Prime.String() == pl.Prime.String() {
			return n
		}
	}
	return 0
}

// ordAtInfinityIndependent computes ord_∞(F) for F = A(x) + B(x)*y on a quadratic extension
// y^2 = f(x) of odd degree degF, WITHOUT going through the solver: ord_∞(x) = -2 (the single
// place at infinity is ramified of index 2), so ord_∞(A) = 2*(deg den(A) - deg num(A)), and
// ord_∞(y) = -degF, so ord_∞(B*y) = 2*(deg den(B) - deg num(B)) - degF. These two parts have
// different parity (one even, one odd) so they never cancel, and ord_∞(F) is the min of
// whichever parts are present. Returns (0, false) only if F is identically zero.
func ordAtInfinityIndependent(t *testing.T, F *AlgebraicFunction, degF int) (int, bool) {
	t.Helper()
	if F == nil || F.Rep == nil {
		return 0, false
	}
	A := coeffAtPolyOverField(F.Rep, 0)
	B := coeffAtPolyOverField(F.Rep, 1)

	haveA := A != nil && !A.IsZero()
	haveB := B != nil && !B.IsZero()
	if !haveA && !haveB {
		return 0, false
	}

	var best int
	set := false
	if haveA {
		ordA := 2 * (A.Den.Degree() - A.Num.Degree())
		best = ordA
		set = true
	}
	if haveB {
		ordB := 2*(B.Den.Degree()-B.Num.Degree()) - degF
		if !set || ordB < best {
			best = ordB
		}
		set = true
	}
	return best, set
}

// polyMVDenseCoeffsAtVar extracts the dense coefficient vector (index = exponent) of a
// univariate PolyMV p in variable varName, provided every coefficient is a rational constant.
// Returns ([], true) for the zero polynomial.
func polyMVDenseCoeffsAtVar(p *polynomial.PolyMV, varName string) ([]*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return []*big.Rat{}, true
	}
	if p.Var == "" {
		if p.Const == nil {
			return []*big.Rat{}, true
		}
		return []*big.Rat{new(big.Rat).Set(p.Const)}, true
	}
	if p.Var != varName {
		return nil, false
	}
	deg := p.Degree()
	coeffs := make([]*big.Rat, deg+1)
	for i := range coeffs {
		coeffs[i] = new(big.Rat)
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		if term.Coeff.Var != "" || term.Coeff.Const == nil {
			return nil, false
		}
		if term.Exp < 0 || term.Exp > deg {
			return nil, false
		}
		coeffs[term.Exp] = new(big.Rat).Set(term.Coeff.Const)
	}
	return coeffs, true
}

// polyOrderOfVanishingAt returns the multiplicity of root a in the polynomial given by
// coeffsLowToHigh (index = exponent), via plain synthetic (Ruffini) division -- elementary
// exact-rational arithmetic, no polynomial-package internals. Returns -1 for the identically
// zero polynomial (order undefined/infinite).
func polyOrderOfVanishingAt(coeffsLowToHigh []*big.Rat, a *big.Rat) int {
	c := make([]*big.Rat, len(coeffsLowToHigh))
	for i, v := range coeffsLowToHigh {
		if v == nil {
			c[i] = new(big.Rat)
		} else {
			c[i] = new(big.Rat).Set(v)
		}
	}
	order := 0
	for {
		n := len(c) - 1
		if n < 0 {
			return -1
		}
		allZero := true
		for _, v := range c {
			if v.Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero {
			return -1
		}
		// Horner evaluation at a.
		val := new(big.Rat)
		if c[n] != nil {
			val.Set(c[n])
		}
		for i := n - 1; i >= 0; i-- {
			val.Mul(val, a)
			val.Add(val, c[i])
		}
		if val.Sign() != 0 {
			return order
		}
		// Deflate by synthetic division: b0 = c[n]; b_i = c[n-i] + a*b_{i-1} for i=1..n
		// (b_n is the remainder, which must be 0 here since val above already confirmed it).
		b := make([]*big.Rat, n+1)
		b[0] = new(big.Rat)
		if c[n] != nil {
			b[0].Set(c[n])
		}
		for i := 1; i <= n; i++ {
			ci := c[n-i]
			if ci == nil {
				ci = new(big.Rat)
			}
			b[i] = new(big.Rat).Add(ci, new(big.Rat).Mul(a, b[i-1]))
		}
		newC := make([]*big.Rat, n)
		for i := 0; i < n; i++ {
			newC[n-1-i] = b[i]
		}
		c = newC
		order++
	}
}

// rationalFuncOrderOfVanishingAt returns v_a(r) = v_a(Num) - v_a(Den) for a nonzero r.
func rationalFuncOrderOfVanishingAt(r *polynomial.RationalFunc, baseVar string, a *big.Rat) (int, bool) {
	if r == nil || r.IsZero() {
		return 0, false
	}
	numCoeffs, ok1 := polyMVDenseCoeffsAtVar(r.Num, baseVar)
	if !ok1 {
		return 0, false
	}
	denCoeffs, ok2 := polyMVDenseCoeffsAtVar(r.Den, baseVar)
	if !ok2 {
		return 0, false
	}
	vNum := polyOrderOfVanishingAt(numCoeffs, a)
	vDen := polyOrderOfVanishingAt(denCoeffs, a)
	if vNum < 0 || vDen < 0 {
		return 0, false
	}
	return vNum - vDen, true
}

// finiteRamifiedValuationElementary computes ord_Q(F) for F = A(x)+B(x)*y at a place Q
// ramified over the linear prime x-a: ord_Q(F) = min(2*v_a(A), 2*v_a(B)+1), since the A- and
// B-parts have different parity in the local uniformizer and so never cancel -- the same
// elementary fact riemann_roch_hyperelliptic.go's file comment documents (and the solver
// itself relies on), but computed here from scratch via plain polynomial root-order
// arithmetic, with no dependency on Puiseux series construction and no call into the solver.
func finiteRamifiedValuationElementary(F *AlgebraicFunction, baseVar string, a *big.Rat) (int, bool) {
	A := coeffAtPolyOverField(F.Rep, 0)
	B := coeffAtPolyOverField(F.Rep, 1)
	haveA := A != nil && !A.IsZero()
	haveB := B != nil && !B.IsZero()
	if !haveA && !haveB {
		return 0, false
	}
	var best int
	set := false
	if haveA {
		if v, ok := rationalFuncOrderOfVanishingAt(A, baseVar, a); ok {
			cand := 2 * v
			if !set || cand < best {
				best = cand
			}
			set = true
		} else {
			return 0, false
		}
	}
	if haveB {
		if v, ok := rationalFuncOrderOfVanishingAt(B, baseVar, a); ok {
			cand := 2*v + 1
			if !set || cand < best {
				best = cand
			}
			set = true
		} else {
			return 0, false
		}
	}
	return best, set
}

// valuationAtFinitePlaceIndependent computes ord_Q(F) at a finite place, independent of
// hyperellipticRiemannRochExact, preferring valuationAtPlaceWithPuiseux (a Puiseux-series
// valuation, a completely different code path from the solver's local-conditions linear
// system).
//
// valuationAtPlaceWithPuiseux cannot always certify: building an explicit rational Puiseux
// branch at a RAMIFIED place over x=a needs a rational leading coefficient sqrt(g(a)) (where
// f(x) = (x-a)*g(x)), and on y^2=x^3-x and y^2=x^5-x every ramified point has g(a) a
// non-square rational (verified: even valuationAtPlaceWithPuiseux(1, P0, ...) errors with
// "ExtendPuiseux: ∂F/∂y coefficient is zero" on both curves) -- a pre-existing scope
// limitation of the Puiseux branch machinery in puiseux.go/places.go, unrelated to this
// package's Riemann-Roch changes and out of scope to fix here. When that happens (and only
// then, i.e. only after the Puiseux path itself errors) this falls back to the elementary,
// solver-independent ramified formula above, which needs no algebraic branch coefficient at
// all. Split/inert places (case B's Qp/Qm) always succeed via the primary Puiseux path, since
// a split place's defining feature is exactly a RATIONAL branch value.
func valuationAtFinitePlaceIndependent(F *AlgebraicFunction, pl Place, basis *IntegralBasis, baseVar string) (int, error) {
	v, err := valuationAtPlaceWithPuiseux(F, pl, basis)
	if err == nil {
		return v, nil
	}
	if pl.Prime != nil && pl.Prime.Degree() == 1 {
		roots, rerr := extractRootsOfFactor(pl.Prime)
		if rerr == nil && len(roots) == 1 {
			if a, aok := ratFromConstRationalFunc(roots[0]); aok {
				if val, ok := finiteRamifiedValuationElementary(F, baseVar, a); ok {
					return val, nil
				}
			}
		}
	}
	return 0, err
}

// checkLDMembers verifies, for every element of space, that ord_Q(F) >= -D_Q at infinity
// (independent closed form) and at every place in checkPlaces (via
// valuationAtFinitePlaceIndependent -- see its comment for why it sometimes falls back from
// valuationAtPlaceWithPuiseux to the elementary ramified formula).
func checkLDMembers(
	t *testing.T,
	name string,
	space []*AlgebraicFunction,
	D *Divisor,
	basis *IntegralBasis,
	checkPlaces []Place,
	degF int,
) {
	t.Helper()
	ext := basis.Extension
	inf := InfinitePlace(ext)
	DInf := divisorCoeffAt(D, inf)

	for i, F := range space {
		if F == nil || F.Rep == nil || F.Rep.IsZero() {
			t.Errorf("%s: element %d is nil/zero (basis elements must be non-zero)", name, i)
			continue
		}

		if ordInf, ok := ordAtInfinityIndependent(t, F, degF); ok {
			if ordInf < -DInf {
				t.Errorf("%s: element %d fails at infinity: ord_inf=%d < -D_inf=%d", name, i, ordInf, -DInf)
			}
		}

		// {1, y} is an integral basis (f squarefree), so F = A + B*y can only have finite
		// poles where den(A) or den(B) vanishes. Require every such root to lie on a checked
		// (linear) prime, so the per-place checks below cover every finite pole of F.
		for part, R := range []*polynomial.RationalFunc{coeffAtPolyOverField(F.Rep, 0), coeffAtPolyOverField(F.Rep, 1)} {
			if R == nil || R.IsZero() {
				continue
			}
			denCoeffs, ok := polyMVDenseCoeffsAtVar(R.Den, ext.BaseVar)
			if !ok {
				t.Errorf("%s: element %d: y^%d coefficient has a non-rational denominator %v", name, i, part, R.Den)
				continue
			}
			covered := 0
			seen := map[string]bool{}
			for _, pl := range checkPlaces {
				if pl.Prime == nil || pl.Prime.Degree() != 1 || seen[pl.Prime.String()] {
					continue
				}
				seen[pl.Prime.String()] = true
				roots, rerr := extractRootsOfFactor(pl.Prime)
				if rerr != nil || len(roots) != 1 {
					continue
				}
				if a, aok := ratFromConstRationalFunc(roots[0]); aok {
					if v := polyOrderOfVanishingAt(denCoeffs, a); v > 0 {
						covered += v
					}
				}
			}
			if covered != len(denCoeffs)-1 {
				t.Errorf("%s: element %d: y^%d coefficient's denominator %v has roots outside the checked places", name, i, part, R.Den)
			}
		}

		for _, pl := range checkPlaces {
			DQ := divisorCoeffAt(D, pl)
			val, err := valuationAtFinitePlaceIndependent(F, pl, basis, ext.BaseVar)
			if err != nil {
				t.Errorf("%s: element %d: valuation at %v failed: %v", name, i, pl, err)
				continue
			}
			if val < -DQ {
				t.Errorf("%s: element %d fails at %v: ord=%d < -D_Q=%d", name, i, pl, val, -DQ)
			}
		}
	}
}

// ratSamplePointPool is a pool of non-integer rationals. Every finite place used in this
// file's test cases is a linear prime x-a with a a small integer (0, 1, -1, 2, ...), so a
// non-integer x-value can never land on one of those poles; the pool is larger than the
// 8 samples we need so a few can be skipped if a particular candidate's denominator
// (introduced by the "allowed denominator" of the specific L(D) in question) happens to
// vanish there.
func ratSamplePointPool() []*big.Rat {
	return []*big.Rat{
		big.NewRat(7, 3), big.NewRat(11, 5), big.NewRat(13, 7), big.NewRat(17, 11),
		big.NewRat(19, 13), big.NewRat(23, 17), big.NewRat(29, 19), big.NewRat(31, 23),
		big.NewRat(37, 29), big.NewRat(41, 31), big.NewRat(43, 37), big.NewRat(47, 41),
		big.NewRat(53, 43), big.NewRat(59, 47), big.NewRat(-7, 3), big.NewRat(-11, 5),
	}
}

// rationalMatrixRank computes rank(rows) over Q via exact Gauss-Jordan elimination.
func rationalMatrixRank(rows [][]*big.Rat) int {
	if len(rows) == 0 {
		return 0
	}
	nCols := len(rows[0])
	m := len(rows)
	mat := make([][]*big.Rat, m)
	for i := range rows {
		mat[i] = make([]*big.Rat, nCols)
		for j := 0; j < nCols; j++ {
			if j < len(rows[i]) && rows[i][j] != nil {
				mat[i][j] = new(big.Rat).Set(rows[i][j])
			} else {
				mat[i][j] = new(big.Rat)
			}
		}
	}
	rank := 0
	for col := 0; col < nCols && rank < m; col++ {
		pivot := -1
		for r := rank; r < m; r++ {
			if mat[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		mat[rank], mat[pivot] = mat[pivot], mat[rank]
		inv := new(big.Rat).Inv(mat[rank][col])
		for j := col; j < nCols; j++ {
			mat[rank][j].Mul(mat[rank][j], inv)
		}
		for r := 0; r < m; r++ {
			if r == rank || mat[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(mat[r][col])
			for j := col; j < nCols; j++ {
				mat[r][j].Sub(mat[r][j], new(big.Rat).Mul(factor, mat[rank][j]))
			}
		}
		rank++
	}
	return rank
}

// checkLinearlyIndependent samples every element of space at up to 8 shared rational points
// (skipping points where any element's A or B has a vanishing denominator) and checks that
// the resulting sample vectors (A(x_1),B(x_1),...,A(x_8),B(x_8)) have full rank len(space)
// over Q. This proves linear independence over Q (a full-rank sampled evaluation is a
// certificate: a dependency Σc_i F_i = 0 would force Σc_i·vec_i = 0 at every sample).
func checkLinearlyIndependent(t *testing.T, name string, space []*AlgebraicFunction, baseVar string) {
	t.Helper()
	if len(space) == 0 {
		return
	}
	const wantSamples = 8
	type sampleVec struct {
		vals []*big.Rat
	}
	perElem := make([]sampleVec, len(space))
	for i := range perElem {
		perElem[i].vals = make([]*big.Rat, 0, 2*wantSamples)
	}

	collected := 0
	for _, s := range ratSamplePointPool() {
		if collected >= wantSamples {
			break
		}
		ok := true
		row := make([][2]*big.Rat, len(space))
		for i, F := range space {
			A := coeffAtPolyOverField(F.Rep, 0)
			B := coeffAtPolyOverField(F.Rep, 1)
			av, aok := evalRationalFuncAtRat(A, baseVar, s)
			if !aok {
				ok = false
				break
			}
			bv, bok := evalRationalFuncAtRat(B, baseVar, s)
			if !bok {
				ok = false
				break
			}
			row[i] = [2]*big.Rat{av, bv}
		}
		if !ok {
			continue
		}
		for i := range space {
			perElem[i].vals = append(perElem[i].vals, row[i][0], row[i][1])
		}
		collected++
	}
	if collected < wantSamples {
		t.Fatalf("%s: could not find %d safe sample points (found %d)", name, wantSamples, collected)
	}

	rows := make([][]*big.Rat, len(space))
	for i := range space {
		rows[i] = perElem[i].vals
	}
	rank := rationalMatrixRank(rows)
	if rank != len(space) {
		t.Errorf("%s: basis not linearly independent over Q: rank=%d, want %d", name, rank, len(space))
	}
}

// checkBothPublicAPIsAgree calls both RiemannRochBasis and RiemannRochBasisGeneral, requires
// both to succeed with identical dimension, and returns the RiemannRochBasis result for
// further checks.
func checkBothPublicAPIsAgree(t *testing.T, name string, D *Divisor, basis *IntegralBasis, wantDim int) []*AlgebraicFunction {
	t.Helper()
	spaceA, errA := RiemannRochBasis(D, basis)
	if errA != nil {
		t.Fatalf("%s: RiemannRochBasis: unexpected error: %v", name, errA)
	}
	spaceB, errB := RiemannRochBasisGeneral(D, basis)
	if errB != nil {
		t.Fatalf("%s: RiemannRochBasisGeneral: unexpected error: %v", name, errB)
	}
	if len(spaceA) != len(spaceB) {
		t.Errorf("%s: dimension mismatch: RiemannRochBasis=%d, RiemannRochBasisGeneral=%d", name, len(spaceA), len(spaceB))
	}
	if len(spaceA) != wantDim {
		t.Errorf("%s: dim = %d, want %d", name, len(spaceA), wantDim)
	}
	return spaceA
}

// ---------------------------------------------------------------------------------------
// A. y^2 = x^3 - x (g=1, degF=3).
// ---------------------------------------------------------------------------------------

func TestRiemannRochPublicAPI_XCubedMinusX(t *testing.T) {
	f := polyFromCoeffs(map[int]int64{3: 1, 1: -1})
	basis := buildHyperellipticBasis(t, f)
	ext := basis.Extension
	inf := InfinitePlace(ext)
	P0 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 0), BranchIdx: 0}
	const degF = 3

	// The 2qmq repro: D = ∞ -> dim 1, and the element must NOT contain x (ord_∞ = 0, not -2).
	dInf := mustDivisor(ext, func(d *Divisor) { d.AddPlace(inf, 1) })
	spaceInf := checkBothPublicAPIsAgree(t, "inf", dInf, basis, 1)
	checkLDMembers(t, "inf", spaceInf, dInf, basis, []Place{P0}, degF)
	checkLinearlyIndependent(t, "inf", spaceInf, ext.BaseVar)
	if ordv, ok := ordAtInfinityIndependent(t, spaceInf[0], degF); !ok || ordv != 0 {
		t.Errorf("L(inf): element has ord_inf=%d (ok=%v), want 0 (x must not be in L(inf))", ordv, ok)
	}

	// D = k*∞ for k=0..6 -> dims 1,1,2,3,4,5,6.
	wantDims := []int{1, 1, 2, 3, 4, 5, 6}
	for k, want := range wantDims {
		kk := k
		d := mustDivisor(ext, func(d *Divisor) {
			if kk > 0 {
				d.AddPlace(inf, kk)
			}
		})
		space := checkBothPublicAPIsAgree(t, "k*inf", d, basis, want)
		checkLDMembers(t, "k*inf", space, d, basis, []Place{P0}, degF)
		checkLinearlyIndependent(t, "k*inf", space, ext.BaseVar)
		if kk >= 2 {
			found := false
			for _, F := range space {
				if v, ok := ordAtInfinityIndependent(t, F, degF); ok && v == -kk {
					found = true
					break
				}
			}
			if !found {
				t.Errorf("L(%d*inf): no element attains ord_inf = -%d", kk, kk)
			}
		}
	}

	// D = P0 -> dim 1.
	dP0 := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P0, 1) })
	spaceP0 := checkBothPublicAPIsAgree(t, "P0", dP0, basis, 1)
	checkLDMembers(t, "P0", spaceP0, dP0, basis, []Place{P0}, degF)

	// D = 2*P0 -> dim 2, some element attains ord_P0 = -2.
	d2P0 := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P0, 2) })
	space2P0 := checkBothPublicAPIsAgree(t, "2P0", d2P0, basis, 2)
	checkLDMembers(t, "2P0", space2P0, d2P0, basis, []Place{P0}, degF)
	checkLinearlyIndependent(t, "2P0", space2P0, ext.BaseVar)
	{
		found := false
		for _, F := range space2P0 {
			v, err := valuationAtFinitePlaceIndependent(F, P0, basis, ext.BaseVar)
			if err != nil {
				t.Errorf("2P0: valuation at P0 failed: %v", err)
				continue
			}
			if v == -2 {
				found = true
			}
		}
		if !found {
			t.Errorf("L(2P0): no element attains ord_P0 = -2")
		}
	}

	// D = 2∞ - P0 -> dim 1 (spanned by x): ord_P0 >= 1, ord_inf >= -2.
	d2InfMinusP0 := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf, 2)
		d.AddPlace(P0, -1)
	})
	space2InfMinusP0 := checkBothPublicAPIsAgree(t, "2inf-P0", d2InfMinusP0, basis, 1)
	checkLDMembers(t, "2inf-P0", space2InfMinusP0, d2InfMinusP0, basis, []Place{P0}, degF)

	// D = ∞ - P0 (degree 0, non-principal 2-torsion class) -> certified EMPTY.
	dInfMinusP0 := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf, 1)
		d.AddPlace(P0, -1)
	})
	checkBothPublicAPIsAgree(t, "inf-P0", dInfMinusP0, basis, 0)

	// D = -∞ -> certified EMPTY.
	dNegInf := mustDivisor(ext, func(d *Divisor) { d.AddPlace(inf, -1) })
	checkBothPublicAPIsAgree(t, "-inf", dNegInf, basis, 0)
}

// ---------------------------------------------------------------------------------------
// B. y^2 = x^3 + 1 (g=1). x=0 splits since f(0)=1 is a nonzero rational square.
// ---------------------------------------------------------------------------------------

func TestRiemannRochPublicAPI_XCubedPlus1(t *testing.T) {
	f := polyFromCoeffs(map[int]int64{3: 1, 0: 1})
	basis := buildHyperellipticBasis(t, f)
	ext := basis.Extension
	inf := InfinitePlace(ext)
	const degF = 3

	plusIdx, minusIdx := splitBranchIndices(t, ext, 0)
	xPrime0 := linearPrime("x", 0)
	Qp := Place{Kind: PlaceFinite, Prime: xPrime0, BranchIdx: plusIdx}
	Qm := Place{Kind: PlaceFinite, Prime: xPrime0, BranchIdx: minusIdx}

	// D = Qp -> dim 1.
	dQp := mustDivisor(ext, func(d *Divisor) { d.AddPlace(Qp, 1) })
	spaceQp := checkBothPublicAPIsAgree(t, "Qp", dQp, basis, 1)
	checkLDMembers(t, "Qp", spaceQp, dQp, basis, []Place{Qp, Qm}, degF)

	// D = Qp + Qm -> dim 2.
	dQpQm := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(Qp, 1)
		d.AddPlace(Qm, 1)
	})
	spaceQpQm := checkBothPublicAPIsAgree(t, "Qp+Qm", dQpQm, basis, 2)
	checkLDMembers(t, "Qp+Qm", spaceQpQm, dQpQm, basis, []Place{Qp, Qm}, degF)
	checkLinearlyIndependent(t, "Qp+Qm", spaceQpQm, ext.BaseVar)

	// D = 2*Qp -> dim 2, some element attains ord_Qp = -2, every element has ord_Qm >= 0
	// and ord_inf >= 0 (true space <1, (y+1)/x^2> up to basis choice).
	d2Qp := mustDivisor(ext, func(d *Divisor) { d.AddPlace(Qp, 2) })
	space2Qp := checkBothPublicAPIsAgree(t, "2Qp", d2Qp, basis, 2)
	checkLDMembers(t, "2Qp", space2Qp, d2Qp, basis, []Place{Qp, Qm}, degF)
	checkLinearlyIndependent(t, "2Qp", space2Qp, ext.BaseVar)
	{
		found := false
		for _, F := range space2Qp {
			v, err := valuationAtFinitePlaceIndependent(F, Qp, basis, ext.BaseVar)
			if err != nil {
				t.Errorf("2Qp: valuation at Qp failed: %v", err)
				continue
			}
			if v == -2 {
				found = true
			}
			vm, errm := valuationAtFinitePlaceIndependent(F, Qm, basis, ext.BaseVar)
			if errm != nil {
				t.Errorf("2Qp: valuation at Qm failed: %v", errm)
				continue
			}
			if vm < 0 {
				t.Errorf("2Qp: element has ord_Qm=%d < 0", vm)
			}
			if ordInf, ok := ordAtInfinityIndependent(t, F, degF); ok && ordInf < 0 {
				t.Errorf("2Qp: element has ord_inf=%d < 0", ordInf)
			}
		}
		if !found {
			t.Errorf("L(2Qp): no element attains ord_Qp = -2")
		}
	}

	// D = 3∞ - 2Qp -> dim 1 (deg 1).
	d3InfMinus2Qp := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf, 3)
		d.AddPlace(Qp, -2)
	})
	space3InfMinus2Qp := checkBothPublicAPIsAgree(t, "3inf-2Qp", d3InfMinus2Qp, basis, 1)
	checkLDMembers(t, "3inf-2Qp", space3InfMinus2Qp, d3InfMinus2Qp, basis, []Place{Qp, Qm}, degF)
}

// ---------------------------------------------------------------------------------------
// C. y^2 = x^5 - x (g=2).
// ---------------------------------------------------------------------------------------

func TestRiemannRochPublicAPI_XToTheFifthMinusX(t *testing.T) {
	f := polyFromCoeffs(map[int]int64{5: 1, 1: -1})
	basis := buildHyperellipticBasis(t, f)
	ext := basis.Extension
	inf := InfinitePlace(ext)
	P0 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 0), BranchIdx: 0}
	const degF = 5

	// D = ∞ - P0 -> certified empty.
	dInfMinusP0 := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(inf, 1)
		d.AddPlace(P0, -1)
	})
	checkBothPublicAPIsAgree(t, "inf-P0", dInfMinusP0, basis, 0)

	// D = k*∞ for k=0..8 -> dims 1,1,2,2,3,4,5,6,7 (Weierstrass gaps at 1 and 3 for genus 2).
	wantDims := []int{1, 1, 2, 2, 3, 4, 5, 6, 7}
	for k, want := range wantDims {
		kk := k
		d := mustDivisor(ext, func(d *Divisor) {
			if kk > 0 {
				d.AddPlace(inf, kk)
			}
		})
		space := checkBothPublicAPIsAgree(t, "k*inf", d, basis, want)
		checkLDMembers(t, "k*inf", space, d, basis, []Place{P0}, degF)
		checkLinearlyIndependent(t, "k*inf", space, ext.BaseVar)
	}
}

// ---------------------------------------------------------------------------------------
// D. Uncertified cases: the public API must refuse to certify, with an error wrapping
//    ErrRiemannRochUncertified (except for the plain nil-input usage error).
// ---------------------------------------------------------------------------------------

func TestRiemannRochPublicAPI_UncertifiedCases(t *testing.T) {
	// y^2 = x^4 + 1: even-degree radicand, two places at infinity, outside
	// hyperellipticRiemannRochExact's scope.
	fEven := polyFromCoeffs(map[int]int64{4: 1, 0: 1})
	basisEven := buildHyperellipticBasis(t, fEven)
	extEven := basisEven.Extension
	dEven := mustDivisor(extEven, func(d *Divisor) {
		d.AddPlace(InfinitePlace(extEven), 2)
	})
	if space, err := RiemannRochBasis(dEven, basisEven); err == nil || !errors.Is(err, ErrRiemannRochUncertified) {
		t.Errorf("RiemannRochBasis(even-degree, 2*inf) = (%v, %v), want (nil, error wrapping ErrRiemannRochUncertified)", space, err)
	} else if space != nil {
		t.Errorf("RiemannRochBasis(even-degree, 2*inf): expected nil basis alongside the error, got %v", space)
	}
	if space, err := RiemannRochBasisGeneral(dEven, basisEven); err == nil || !errors.Is(err, ErrRiemannRochUncertified) {
		t.Errorf("RiemannRochBasisGeneral(even-degree, 2*inf) = (%v, %v), want (nil, error wrapping ErrRiemannRochUncertified)", space, err)
	} else if space != nil {
		t.Errorf("RiemannRochBasisGeneral(even-degree, 2*inf): expected nil basis alongside the error, got %v", space)
	}

	// y^3 = x: degree 3. The internal candidate-span route reported exact=true with dimension 3
	// for D = Q0 - P1 here although a degree-0 divisor has l(D) <= 1 (Ferratica-2uww).
	// This used to be pinned as "the public API refuses to certify any degree != 2 extension".
	// Hess's exact algorithm (riemann_roch_hess.go) now certifies it: l(Q0 - P1) = 1, spanned by
	// y/(y-1)... precisely, div(f) = P1 - Q0 for f = (y-1)/y, so f is the one element of L(Q0 - P1).
	// Independent evidence: the exact oracle on y^n = x in riemann_roch_hess_test.go (genus 0, so
	// every degree-0 divisor is principal).
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	extCubic := NewAlgebraicExtension(minPoly, "x", "y")
	basisCubic, err := ComputeIntegralBasisGeneral(extCubic)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral(y^3=x) failed: %v", err)
	}
	Q0 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 0), BranchIdx: 0}
	P1 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 1), BranchIdx: 0}
	dCubic := mustDivisor(extCubic, func(d *Divisor) {
		d.AddPlace(Q0, 1)
		d.AddPlace(P1, -1)
	})
	yFn := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), extCubic)
	yInv, _ := yFn.Inv()
	yMinus1 := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))), extCubic)
	wantF := yMinus1.Mul(yInv) // (y-1)/y
	for name, fn := range map[string]func(*Divisor, *IntegralBasis) ([]*AlgebraicFunction, error){
		"RiemannRochBasis":        RiemannRochBasis,
		"RiemannRochBasisGeneral": RiemannRochBasisGeneral,
	} {
		space, err := fn(dCubic, basisCubic)
		if err != nil {
			t.Errorf("%s(y^3=x, Q0-P1) errored: %v (certified by Hess since 2uww)", name, err)
			continue
		}
		if len(space) != 1 || !hessSpansEqual(t, space, []*AlgebraicFunction{wantF}) {
			t.Errorf("%s(y^3=x, Q0-P1) = %v, want exactly the span of (y-1)/y", name, space)
		}
	}

	// A degree-3 divisor Hess declines (a named place over a RAMIFIED prime of a non-radical
	// model, y^3 + x*y + x at x = 0) stays uncertified: an error wrapping
	// ErrRiemannRochUncertified and a nil basis, never a heuristic span.
	minPolyNR := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", hessXPowRF(1, 1), 1)).
		Add(polynomial.NewPolyOverFieldConst(hessXPowRF(1, 1)))
	extNR := hessExtFromPOF(minPolyNR)
	basisNR, errNR := ComputeIntegralBasisGeneral(extNR)
	if errNR != nil {
		t.Fatalf("ComputeIntegralBasisGeneral(y^3+xy+x) failed: %v", errNR)
	}
	dNR := mustDivisor(extNR, func(d *Divisor) {
		d.AddPlace(Place{Kind: PlaceFinite, Prime: linearPrime("x", 0), BranchIdx: 0}, 1)
	})
	if space, err := RiemannRochBasis(dNR, basisNR); err == nil || !errors.Is(err, ErrRiemannRochUncertified) || space != nil {
		t.Errorf("RiemannRochBasis(y^3+xy+x, place over x=0) = (%v, %v), want (nil, error wrapping ErrRiemannRochUncertified)", space, err)
	}
	if space, err := RiemannRochBasisGeneral(dNR, basisNR); err == nil || !errors.Is(err, ErrRiemannRochUncertified) || space != nil {
		t.Errorf("RiemannRochBasisGeneral(y^3+xy+x, place over x=0) = (%v, %v), want (nil, error wrapping ErrRiemannRochUncertified)", space, err)
	}

	// nil divisor: a plain usage error, must NOT wrap ErrRiemannRochUncertified (it means "you
	// gave me nothing to compute", not "I could not certify the result").
	if _, err := RiemannRochBasis(nil, basisCubic); err == nil {
		t.Errorf("RiemannRochBasis(nil, basis): expected an error")
	} else if errors.Is(err, ErrRiemannRochUncertified) {
		t.Errorf("RiemannRochBasis(nil, basis): error must not wrap ErrRiemannRochUncertified, got: %v", err)
	}
	if _, err := RiemannRochBasisGeneral(nil, basisCubic); err == nil {
		t.Errorf("RiemannRochBasisGeneral(nil, basis): expected an error")
	} else if errors.Is(err, ErrRiemannRochUncertified) {
		t.Errorf("RiemannRochBasisGeneral(nil, basis): error must not wrap ErrRiemannRochUncertified, got: %v", err)
	}
}
