package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// ---------------------------------------------------------------------------
// Curve-construction helpers
// ---------------------------------------------------------------------------

func idlPolyConst(v int64) *polynomial.PolyOverField {
	return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(v, 1)))
}

// idlRadicalExt builds y^n - f(x) = 0 with f given as a PolyOverField in x.
func idlRadicalExt(n int, f *polynomial.PolyOverField) *AlgebraicExtension {
	yn := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n)
	fRat := rfFromPoly(f)
	min := yn.Add(polynomial.NewPolyOverFieldConst(fRat.Neg()))
	return NewAlgebraicExtension(min, "x", "y")
}

// idlY builds y^exp as an AlgebraicFunction in ext.
func idlY(ext *AlgebraicExtension, exp int) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), exp), ext)
}

// idlScaleByXPow scales f by x^exp (exp may be negative).
func idlScaleByXPow(f *AlgebraicFunction, exp int) *AlgebraicFunction {
	xPoly := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	if exp == 0 {
		return f.Scale(polynomial.NewRationalOne())
	}
	if exp > 0 {
		p := one
		for i := 0; i < exp; i++ {
			p = p.Mul(xPoly)
		}
		return f.Scale(polynomial.NewRationalFunc(p, one))
	}
	p := one
	for i := 0; i < -exp; i++ {
		p = p.Mul(xPoly)
	}
	return f.Scale(polynomial.NewRationalFunc(one, p))
}

// idlIsIntegral decides integrality of a single element directly via
// elementIsIntegralByPowerTraces (Newton's identities on the power traces),
// rather than via the basis-relative IsIntegral helper. IsIntegral solves for
// coordinates against a SPECIFIC basis and rejects any coordinate whose
// denominator is not LITERALLY 1 -- but Trager's matrix inversions routinely
// produce basis elements scaled by a harmless nonzero CONSTANT (e.g. sp(1) =
// n on the trace-form diagonal forces a 1/n-type factor through M_hat^-1), so
// an element that is genuinely integral can need a coordinate like 1/2 against
// such a basis. elementIsIntegralByPowerTraces has no such gap: it is an
// absolute (basis-independent) test.
func idlIsIntegral(t *testing.T, ext *AlgebraicExtension, g *AlgebraicFunction) bool {
	t.Helper()
	n := ext.MinimalPoly.Degree()
	sums, err := NewtonSums(ext.MinimalPoly, 2*n)
	if err != nil {
		t.Fatalf("NewtonSums failed: %v", err)
	}
	ok, err := elementIsIntegralByPowerTraces(g, sums, n, ext.BaseVar)
	if err != nil {
		t.Fatalf("integrality check errored: %v", err)
	}
	return ok
}

// idlAssertAllIntegral checks every basis element passes elementIsIntegralByPowerTraces.
func idlAssertAllIntegral(t *testing.T, ext *AlgebraicExtension, basis []*AlgebraicFunction) {
	t.Helper()
	n := ext.MinimalPoly.Degree()
	sums, err := NewtonSums(ext.MinimalPoly, 2*n)
	if err != nil {
		t.Fatalf("NewtonSums failed: %v", err)
	}
	for i, g := range basis {
		ok, err := elementIsIntegralByPowerTraces(g, sums, n, ext.BaseVar)
		if err != nil {
			t.Fatalf("integrality check for element %d errored: %v", i, err)
		}
		if !ok {
			t.Fatalf("basis element %d = %v is NOT integral", i, g)
		}
	}
}

// ---------------------------------------------------------------------------
// 1. hermitianRowReduceOverKx unit tests
// ---------------------------------------------------------------------------

func TestHermitianRowReduceOverKx_SimpleColumn(t *testing.T) {
	// A single column [x^2; x] should reduce (via Euclidean steps) to
	// [x; 0]: gcd-style reduction where the smaller-degree entry (x) becomes
	// the pivot and clears the larger one (x^2 mod x = 0).
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	M := [][]*polynomial.PolyOverField{{x2}, {x}}

	reduced, err := hermitianRowReduceOverKx(M)
	if err != nil {
		t.Fatalf("hermitianRowReduceOverKx failed: %v", err)
	}
	if len(reduced) != 2 || len(reduced[0]) != 1 {
		t.Fatalf("unexpected shape: %v", reduced)
	}
	if reduced[0][0].Degree() != 1 {
		t.Fatalf("expected pivot of degree 1 (x), got %v (degree %d)", reduced[0][0], reduced[0][0].Degree())
	}
	if !reduced[1][0].IsZero() {
		t.Fatalf("expected second row to be zero, got %v", reduced[1][0])
	}
}

func TestHermitianRowReduceOverKx_TwoByTwoUpperTriangular(t *testing.T) {
	// A generic 2x2 matrix reduces to upper triangular with the second row's
	// first entry zero.
	one := polynomial.NewRationalOne()
	x := polynomial.NewPolyOverFieldVar("x")
	a := x.Add(idlPolyConst(1)) // x+1
	b := idlPolyConst(2)
	c := x        // x
	d := x.Mul(x) // x^2
	_ = one

	M := [][]*polynomial.PolyOverField{{a, b}, {c, d}}
	reduced, err := hermitianRowReduceOverKx(M)
	if err != nil {
		t.Fatalf("hermitianRowReduceOverKx failed: %v", err)
	}
	if !reduced[1][0].IsZero() {
		t.Fatalf("expected lower-left entry zero, got %v", reduced[1][0])
	}
	if reduced[0][0].IsZero() {
		t.Fatalf("expected nonzero pivot at (0,0)")
	}
}

func TestHermitianRowReduceOverKx_RadicalShapeMatchesSolutionModule(t *testing.T) {
	// M_q for n=2, q=x, SP_w = [[2,0],[0,2]] (a diagonal trace form, as for
	// the basis {1,y} of y^2=f with f(0)!=0 up to the constant 2n): the
	// reduced first two rows must be invertible over K(x) and the columns of
	// q*M_hat^-1 should reproduce a sensible radical-basis computation
	// (checked indirectly through computeQTraceRadicalBasis elsewhere; here
	// we just confirm the shape contract: rows 2..3 collapse to zero and
	// rows 0..1 are upper triangular).
	x := polynomial.NewPolyOverFieldVar("x")
	zero := polynomial.NewPolyOverFieldZero()
	two := idlPolyConst(2)

	Mq := [][]*polynomial.PolyOverField{
		{two, zero},
		{zero, two},
		{x, zero},
		{zero, x},
	}
	reduced, err := hermitianRowReduceOverKx(Mq)
	if err != nil {
		t.Fatalf("hermitianRowReduceOverKx failed: %v", err)
	}
	for i := 2; i < 4; i++ {
		for j := 0; j < 2; j++ {
			if !reduced[i][j].IsZero() {
				t.Fatalf("expected row %d to collapse to zero, got %v", i, reduced[i])
			}
		}
	}
	if !reduced[0][1].IsZero() && !reduced[1][0].IsZero() {
		// Either upper- or lower-triangular row ordering is acceptable
		// (pivot selection may swap rows); at least one off-diagonal must be
		// zero given the diagonal input.
		t.Fatalf("expected a triangular result, got %v / %v", reduced[0], reduced[1])
	}
}

func TestHermitianRowReduceOverKx_RejectsRankDeficient(t *testing.T) {
	zero := polynomial.NewPolyOverFieldZero()
	M := [][]*polynomial.PolyOverField{{zero}, {zero}}
	if _, err := hermitianRowReduceOverKx(M); err == nil {
		t.Fatalf("expected an error for an entirely-zero column")
	}
}

// ---------------------------------------------------------------------------
// 2. Curve tests: integrality + maximality
// ---------------------------------------------------------------------------

func TestIdealizer_Cusp_Y2EqX3(t *testing.T) {
	ext := idlRadicalExt(2, polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 3))
	basis, err := computeIntegralBasis(ext, true)
	if err != nil {
		t.Fatalf("computeIntegralBasis failed: %v", err)
	}
	if basis.Degree != 2 {
		t.Fatalf("expected degree 2, got %d", basis.Degree)
	}
	idlAssertAllIntegral(t, ext, basis.Elements)

	// The closure must contain y/x.
	yOverX := idlScaleByXPow(idlY(ext, 1), -1)
	if !idlIsIntegral(t, ext, yOverX) {
		t.Fatalf("expected y/x to be integral for y^2=x^3")
	}

	// Maximality: disc(closure) must be 4x (squarefree), degree 1.
	if basis.Discriminant == nil || basis.Discriminant.Degree() != 1 {
		t.Fatalf("expected discriminant of degree 1 (4x), got %v", basis.Discriminant)
	}
}

func TestIdealizer_Node_Y2EqX2TimesXPlus1(t *testing.T) {
	// y^2 = x^2*(x+1): node at the origin, contains y/x.
	x := polynomial.NewPolyOverFieldVar("x")
	f := x.Mul(x).Mul(x.Add(idlPolyConst(1)))
	ext := idlRadicalExt(2, f)

	basis, err := computeIntegralBasis(ext, true)
	if err != nil {
		t.Fatalf("computeIntegralBasis failed: %v", err)
	}
	idlAssertAllIntegral(t, ext, basis.Elements)

	yOverX := idlScaleByXPow(idlY(ext, 1), -1)
	if !idlIsIntegral(t, ext, yOverX) {
		t.Fatalf("expected y/x to be integral for y^2=x^2(x+1)")
	}

	// disc(y^2-x^2(x+1)) = 4x^2(x+1); maximal order divides out x^2, leaving
	// a squarefree discriminant of degree 2 (4(x+1) up to the x-factor
	// removed -- concretely disc({1,y/x}) = 4(x+1), degree 1) once the
	// square factor at x=0 is eliminated. Assert it is squarefree.
	if basis.Discriminant == nil {
		t.Fatalf("expected a discriminant")
	}
	sq, err := polynomial.Squarefree(basis.Discriminant)
	if err != nil {
		t.Fatalf("Squarefree failed: %v", err)
	}
	for i := 2; i < len(sq); i++ {
		if sq[i] != nil && sq[i].Degree() > 0 {
			t.Fatalf("expected a squarefree (maximal-order) discriminant, got a factor of multiplicity %d: %v", i, basis.Discriminant)
		}
	}
}

func TestIdealizer_Y3EqX2(t *testing.T) {
	ext := idlRadicalExt(3, polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 2))
	basis, err := computeIntegralBasis(ext, true)
	if err != nil {
		t.Fatalf("computeIntegralBasis failed: %v", err)
	}
	if basis.Degree != 3 {
		t.Fatalf("expected degree 3, got %d", basis.Degree)
	}
	idlAssertAllIntegral(t, ext, basis.Elements)

	// Closure is {1, y, y^2/x}: y^2/x integral, y^2/x^2 not.
	y2OverX := idlScaleByXPow(idlY(ext, 2), -1)
	if !idlIsIntegral(t, ext, y2OverX) {
		t.Fatalf("expected y^2/x to be integral for y^3=x^2")
	}
	y2OverX2 := idlScaleByXPow(idlY(ext, 2), -2)
	if idlIsIntegral(t, ext, y2OverX2) {
		t.Fatalf("expected y^2/x^2 to NOT be integral for y^3=x^2")
	}
	yOverX := idlScaleByXPow(idlY(ext, 1), -1)
	if idlIsIntegral(t, ext, yOverX) {
		t.Fatalf("expected y/x to NOT be integral for y^3=x^2")
	}
}

// curveGenusViaFullDiscriminant computes g = d/2 - n + 1 (Trager Ch.2,
// printed p.254) using the FULL discriminant degree d = deg(disc_finite(x)) +
// ord_infinity(disc_infinity(1/x)), obtained from the finite integral basis
// and a local integral basis at infinity via the reciprocal substitution
// (both exercising computeIntegralClosureTrager).
func curveGenusViaFullDiscriminant(t *testing.T, ext *AlgebraicExtension) int {
	t.Helper()
	n := ext.MinimalPoly.Degree()

	finiteBasis, err := computeIntegralBasis(ext, true)
	if err != nil {
		t.Fatalf("computeIntegralBasis (finite) failed: %v", err)
	}
	if finiteBasis.Discriminant == nil {
		t.Fatalf("expected a finite discriminant")
	}
	dFinite := finiteBasis.Discriminant.Degree()
	if dFinite < 0 {
		dFinite = 0
	}

	recExt, err := reciprocalExtension(ext)
	if err != nil {
		t.Fatalf("reciprocalExtension failed: %v", err)
	}
	localInfBasis, err := computeIntegralBasisLocalAtZero(recExt)
	if err != nil {
		t.Fatalf("computeIntegralBasisLocalAtZero (at infinity) failed: %v", err)
	}
	dInf := 0
	if localInfBasis.Discriminant != nil {
		dInf = localInfBasis.Discriminant.Degree()
		if dInf < 0 {
			dInf = 0
		}
	}

	d := dFinite + dInf
	if d%2 != 0 {
		t.Fatalf("total discriminant degree %d is odd; genus formula requires it even (n=%d)", d, n)
	}
	return d/2 - n + 1
}

func TestIdealizer_NonRadicalCubic_Folium_GenusZero(t *testing.T) {
	// Folium of Descartes: y^3 - 3xy + x^3 = 0. Non-radical (has an x*y
	// term), nodal at the origin, a genuinely rational (genus 0) curve.
	x := polynomial.NewPolyOverFieldVar("x")
	xy := polynomial.NewPolyOverFieldMonomial("y", rfFromPoly(x.Mul(idlPolyConst(-3))), 1)
	y3 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	x3 := rfFromPoly(x.Mul(x).Mul(x))
	min := y3.Add(xy).Add(polynomial.NewPolyOverFieldConst(x3))
	ext := NewAlgebraicExtension(min, "x", "y")

	if !isNonRadicalAlgebraic(min, ext) {
		t.Fatalf("expected the folium to be detected as non-radical")
	}

	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed for the folium: %v", err)
	}
	idlAssertAllIntegral(t, ext, basis.Elements)

	g := curveGenusViaFullDiscriminant(t, ext)
	if g != 0 {
		t.Fatalf("expected genus 0 for the (rational, nodal) folium of Descartes, got %d", g)
	}
}

// ---------------------------------------------------------------------------
// 3. Old (per-kernel-vector) vs new (idealizer) comparison
// ---------------------------------------------------------------------------
//
// oldKernelVectorClosure is a faithful, test-only port of the heuristic that
// computeIntegralBasis used before this change: it enlarges the order by
// taking the kernel of the trace matrix mod each singular prime factor p and
// accepting u/p for individual kernel BASIS VECTORS u whose norm is a
// polynomial. It is kept here, unreachable from production code, purely to
// demonstrate (or rule out, on any given curve) the gap the idealizer step
// closes: an integral combination of kernel vectors whose individual halves
// are not integral.
func oldKernelVectorClosure(ext *AlgebraicExtension) (*IntegralBasis, error) {
	n := ext.MinimalPoly.Degree()
	elements := make([]*AlgebraicFunction, n)
	for i := 0; i < n; i++ {
		term := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), i)
		elements[i] = NewAlgebraicFunction(term, ext)
	}
	currentBasis := elements

	var finalDisc *polynomial.PolyOverField
	const maxOuterIterations = 48
	prevSquareMeasure := -1
	seenOuterBasis := map[string]bool{}

	for outerIter := 0; ; outerIter++ {
		if outerIter >= maxOuterIterations {
			return nil, errIdlNonConvergent
		}
		outerSig := integralBasisSignature(currentBasis)
		if seenOuterBasis[outerSig] && outerIter > 0 {
			return nil, errIdlCycled
		}
		seenOuterBasis[outerSig] = true

		newtonSums, err := NewtonSums(ext.MinimalPoly, 2*n)
		if err != nil {
			return nil, err
		}
		traceMat, err := buildTraceMatrix(currentBasis, newtonSums, n)
		if err != nil {
			return nil, err
		}
		tracePoly, lcmPoly, err := clearDenominators(traceMat, ext.BaseVar)
		if err != nil {
			return nil, err
		}
		detScaled := tracePoly.Determinant()
		lcmRat, err := polynomial.PolyOverFieldToRationalFuncMultivariate(lcmPoly)
		if err != nil {
			return nil, err
		}
		if lcmRat == nil {
			lcmRat = polynomial.NewRationalOne()
		}
		lcmPow := powRational(lcmRat, n)
		discRat := detScaled.Div(lcmPow)
		discPoly, err := rationalDiscToPoly(discRat, ext.BaseVar)
		if err != nil {
			return nil, err
		}
		sqFactors, err := polynomial.Squarefree(discPoly)
		if err != nil {
			return nil, err
		}
		squareMeasure := squareFactorMeasure(sqFactors)
		var singularFactors []*polynomial.PolyOverField
		for i := 2; i < len(sqFactors); i++ {
			if sqFactors[i].Degree() > 0 {
				singularFactors = append(singularFactors, sqFactors[i])
			}
		}
		finalDisc = discPoly
		if len(singularFactors) == 0 {
			break
		}
		if prevSquareMeasure >= 0 && squareMeasure >= prevSquareMeasure {
			return nil, errIdlNoDescent
		}
		prevSquareMeasure = squareMeasure

		changed := false
		for _, p := range singularFactors {
			const maxInnerIterations = 64
			innerSeen := map[string]bool{}
			for innerIter := 0; innerIter < maxInnerIterations; innerIter++ {
				innerSig := p.String() + "|" + integralBasisSignature(currentBasis)
				if innerSeen[innerSig] {
					break
				}
				innerSeen[innerSig] = true

				matScaled, lcmPoly, err := clearDenominators(traceMat, ext.BaseVar)
				if err != nil {
					return nil, err
				}
				detScaled := matScaled.Determinant()
				lcmRat, err := polynomial.PolyOverFieldToRationalFuncMultivariate(lcmPoly)
				if err != nil {
					return nil, err
				}
				if lcmRat == nil {
					lcmRat = polynomial.NewRationalOne()
				}
				lcmPow := powRational(lcmRat, n)
				discRat := detScaled.Div(lcmPow)
				discPoly, err := rationalDiscToPoly(discRat, ext.BaseVar)
				if err != nil {
					return nil, err
				}
				p2 := p.Mul(p)
				_, rem, err := polynomial.PolyDivide(discPoly, p2)
				if err != nil {
					return nil, err
				}
				if !rem.IsZero() {
					break
				}

				kernelBasis, err := computeKernelModP(matScaled, p)
				if err != nil {
					return nil, err
				}
				if len(kernelBasis) == 0 {
					break
				}
				changed = true

				var newElements []*AlgebraicFunction
				pMV, okP := p.ToPolyMVOK()
				if !okP {
					return nil, errIdlNonPolyFactor
				}
				pRat := polynomial.NewRationalFunc(pMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
				pInv := pRat.Inv()

				for _, vec := range kernelBasis {
					u := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
					for i, coeff := range vec {
						if !coeff.IsZero() {
							u = u.Add(currentBasis[i].Scale(coeff))
						}
					}
					uDivP := u.Scale(pInv)
					norm, err := uDivP.Norm()
					if err != nil {
						continue
					}
					if norm.Den.IsOne() || norm.Den.IsConstant() {
						newElements = append(newElements, uDivP)
					}
				}
				if len(newElements) == 0 {
					break
				}
				oldSig := integralBasisSignature(currentBasis)
				currentBasis = mergeBasis(currentBasis, newElements)
				if integralBasisSignature(currentBasis) == oldSig {
					break
				}
				traceMat, err = buildTraceMatrix(currentBasis, newtonSums, n)
				if err != nil {
					return nil, err
				}
			}
		}
		if !changed {
			break
		}
	}

	return &IntegralBasis{
		Elements:     currentBasis,
		Extension:    ext,
		Degree:       len(currentBasis),
		Discriminant: finalDisc,
	}, nil
}

var (
	errIdlNonConvergent = &idlErr{"oldKernelVectorClosure: exceeded outer iterations"}
	errIdlCycled        = &idlErr{"oldKernelVectorClosure: cycled without discriminant descent"}
	errIdlNoDescent     = &idlErr{"oldKernelVectorClosure: did not decrease discriminant square factors"}
	errIdlNonPolyFactor = &idlErr{"oldKernelVectorClosure: discriminant factor has non-polynomial coefficients"}
)

type idlErr struct{ msg string }

func (e *idlErr) Error() string { return e.msg }

// compareOldVsNew runs both algorithms on ext and reports (via t.Logf) their
// discriminant degrees and whether the modules coincide. It returns true if
// new strictly contains old (a confirmed divergence: the old heuristic
// returned a non-maximal order).
func compareOldVsNew(t *testing.T, name string, ext *AlgebraicExtension) bool {
	t.Helper()
	n := ext.MinimalPoly.Degree()

	oldBasis, oldErr := oldKernelVectorClosure(ext)
	newBasis, newErr := computeIntegralBasis(ext, true)

	if newErr != nil {
		t.Fatalf("[%s] new (idealizer) algorithm failed: %v", name, newErr)
	}
	idlAssertAllIntegral(t, ext, newBasis.Elements)

	if oldErr != nil {
		t.Logf("[%s] old algorithm errored (%v); new disc degree=%v", name, oldErr, newBasis.Discriminant)
		return false
	}

	oldRows, err := basisCoordinateRows(oldBasis.Elements, n)
	if err != nil {
		t.Logf("[%s] could not extract old basis coordinates: %v", name, err)
		return false
	}
	newRows, err := basisCoordinateRows(newBasis.Elements, n)
	if err != nil {
		t.Fatalf("[%s] could not extract new basis coordinates: %v", name, err)
	}

	oldInNew, _, err := moduleContains(newRows, oldRows, n)
	if err != nil {
		t.Logf("[%s] moduleContains(new,old) errored: %v", name, err)
		return false
	}
	newInOld, _, err := moduleContains(oldRows, newRows, n)
	if err != nil {
		t.Logf("[%s] moduleContains(old,new) errored: %v", name, err)
		return false
	}

	t.Logf("[%s] old disc=%v new disc=%v old-subset-new=%v new-subset-old=%v",
		name, oldBasis.Discriminant, newBasis.Discriminant, oldInNew, newInOld)

	return oldInNew && !newInOld
}

func TestIdealizer_OldVsNew_QuarticMultiBranch(t *testing.T) {
	// y^4 = x^2*(x-1)^3: four Puiseux branches meet at x=0 (y ~ x^{1/2}*c_i
	// for the four 4th roots c_i of -1, since (x-1)^3|_{x=0} = -1), a case
	// picked to stress the kernel-vector heuristic with several branches
	// combining at the same finite point.
	x := polynomial.NewPolyOverFieldVar("x")
	xMinus1 := x.Add(idlPolyConst(-1))
	f := x.Mul(x).Mul(xMinus1).Mul(xMinus1).Mul(xMinus1)
	ext := idlRadicalExt(4, f)

	diverged := compareOldVsNew(t, "y^4=x^2(x-1)^3", ext)
	if diverged {
		t.Logf("PINNED: old per-kernel-vector heuristic returns a non-maximal order for y^4=x^2(x-1)^3 (new strictly contains old)")
	}
}

func TestIdealizer_OldVsNew_QuarticMixed(t *testing.T) {
	// y^4 - 2*x*y^2 + x^2 - x^5 = 0, i.e. (y^2-x)^2 = x^5: non-binomial
	// (routes through the general algorithm even via the public entry
	// point), with a high-order singularity at x=0.
	x := polynomial.NewPolyOverFieldVar("x")
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	y4 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 4)
	negTwoX := polynomial.NewPolyOverFieldMonomial("y", rfFromPoly(x.Mul(idlPolyConst(-2))), 2)
	_ = y2
	x2 := x.Mul(x)
	x5 := x2.Mul(x2).Mul(x)
	constTerm := polynomial.NewPolyOverFieldConst(rfFromPoly(x2.Sub(x5)))

	min := y4.Add(negTwoX).Add(constTerm)
	ext := NewAlgebraicExtension(min, "x", "y")

	if !isNonRadicalAlgebraic(min, ext) {
		t.Logf("note: y^4-2xy^2+x^2-x^5 was NOT flagged non-radical; comparing via the lowercase entry point directly")
	}

	diverged := compareOldVsNew(t, "y^4-2xy^2+x^2-x^5", ext)
	if diverged {
		t.Logf("PINNED: old per-kernel-vector heuristic returns a non-maximal order for y^4-2xy^2+x^2-x^5 (new strictly contains old)")
	}
}

// IsIntegral tests membership in the K[x]-span, where a coordinate denominator free of x is a
// unit. The idealizer's Hermitian reduction can return constant multiples of the textbook basis
// ({1, 2y/x} for the cusp), so a coordinate 1/2 must count as polynomial; x in a denominator
// must not. Parameters are units too.
func TestIsIntegralAcceptsUnitCoordinates(t *testing.T) {
	for _, tc := range []struct {
		radicand, integral, notIntegral string
	}{
		{"x^3", "1/x", "1/x^2"},
		{"a*x^3", "1/x", "1/x^2"},
		{"x^3/4", "3/(2*x)", "1/(x^2)"},
	} {
		ext := rrmRadicalExt(t, 2, tc.radicand)
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("y^2 = %s: %v", tc.radicand, err)
		}
		if ok, err := IsIntegral(basis, rrmMonomial(ext, rrmRat(t, tc.integral), 1)); err != nil || !ok {
			t.Fatalf("y^2 = %s: (%s)*y is integral (ok=%v err=%v basis=%v)", tc.radicand, tc.integral, ok, err, basis.Elements)
		}
		if ok, err := IsIntegral(basis, rrmMonomial(ext, rrmRat(t, tc.notIntegral), 1)); err != nil || ok {
			t.Fatalf("y^2 = %s: (%s)*y is NOT integral (ok=%v err=%v)", tc.radicand, tc.notIntegral, ok, err)
		}
	}
}
