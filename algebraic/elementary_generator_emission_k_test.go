package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Phase 5I regressions: native RootSum emission of Miller generators over a common residue
// field with [K:Q] > 1.
//
// Fixture: y^3 = x^2 - 2 (direct genus-1 model, E: Y^2 = X^3 + 2 under X=y, Y=x). The residue
// polynomial R(z) = z^2 - 2 has conjugate residues ±√2 at the conjugate places (x=±√2, y=0),
// which map to (X,Y) = (0, ±√2) — exact 3-torsion points of E over K=Q(√2). The combination
// divisor C_0 = D_+ − D_− is therefore torsion, with Miller generator g = (Y−√2)/(Y+√2) and
// certified primitive (√2/3)·log(g). The emitted RootSum terms must differentiate exactly to
// the same dlog sum (the Phase 5D gate), and tampering must be rejected.

func quadraticFieldEmissionFixture(t *testing.T) (*CommonResidueLatticeCertification, *CombinationDivisorCertification, *IntegralBasis) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))

	// Extension y^3 = x^2 - 2.
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(2, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}

	// Residue polynomial R(z) = z^2 - 2 → K = Q(√2), residues ±√2, lattice rank 1.
	Rz := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	latticeBundle, status, ok, err := CertifyCommonResidueLattice(Rz, 100, 0)
	if err != nil || !ok || latticeBundle == nil {
		t.Fatalf("common residue lattice: status=%q ok=%v err=%v", status, ok, err)
	}
	if latticeBundle.Field.SF.Dim != 2 {
		t.Fatalf("field dim=%d, want 2 (Q(√2))", latticeBundle.Field.SF.Dim)
	}
	lat := latticeBundle.Lattice
	if lat.Rank != 1 {
		t.Fatalf("lattice rank=%d, want 1", lat.Rank)
	}

	// Residue place for the orbit: (x, y) = (z, 0) — on the curve since 0^3 = z^2 - 2 in K.
	factor := latticeBundle.Field.Factors[0]
	rho := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	coeffs := make([]*big.Int, len(latticeBundle.Field.Roots))
	for k := range latticeBundle.Field.Roots {
		coeffs[k] = new(big.Int).Set(lat.IntCoords[k][0])
	}
	sys := &CombinationDivisorSystem{
		Rank:         1,
		ResidueBasis: [][]*big.Rat{cloneRatVector(latticeBundle.Field.Roots[lat.BasisResidue[0]].Coords)},
		FiniteResidueCoords: func() [][]*big.Rat {
			out := make([][]*big.Rat, len(lat.Coords))
			for k := range lat.Coords {
				out[k] = cloneRatVector(lat.Coords[k])
			}
			return out
		}(),
		Places: []OrbitPlaceData{{
			OrbitIndex: 0,
			Factor:     factor,
			Rho:        rho,
			R:          polynomial.NewRationalConst(big.NewRat(0, 1)),
			Built:      true,
			OnCurve:    true,
		}},
		Combinations: []CombinationDivisor{{
			Direction:      0,
			Scale:          new(big.Int).Set(lat.Scale[0]),
			Coeffs:         coeffs,
			OrbitsInvolved: []int{0},
			CrossOrbit:     false,
		}},
		DegreeZero:        true,
		ConjugateCountsOK: true,
		AllPlacesOnCurve:  true,
	}
	divisorCert, ok, err := verifyCombinationDivisorCertificate(latticeBundle, sys)
	if err != nil || !ok {
		t.Fatalf("combination divisor certificate: ok=%v err=%v", ok, err)
	}
	return latticeBundle, &CombinationDivisorCertification{System: sys, Certificate: divisorCert}, basis
}

// TestEmitElementaryGeneratorLogTerms_QuadraticField is the end-to-end Phase 5I check on the
// certificate layer: construction → emission → exact dlog verification → tamper rejection.
func TestEmitElementaryGeneratorLogTerms_QuadraticField(t *testing.T) {
	latticeBundle, divisorBundle, basis := quadraticFieldEmissionFixture(t)

	elementaryBundle, status, ok, err := CertifyElementaryGenerators(latticeBundle, divisorBundle, basis)
	if err != nil || !ok || elementaryBundle == nil {
		t.Fatalf("elementary generator certificate: status=%q ok=%v err=%v", status, ok, err)
	}
	if len(elementaryBundle.Generators) != 1 {
		t.Fatalf("generator count=%d, want 1", len(elementaryBundle.Generators))
	}
	if elementaryBundle.Generators[0].Order.Cmp(big.NewInt(3)) != 0 {
		t.Fatalf("generator order=%v, want 3 ((0,±√2) is exact 3-torsion on Y^2=X^3+2)", elementaryBundle.Generators[0].Order)
	}
	if !elementaryBundle.Certificate.NativePrimitiveEmissionSupported {
		t.Fatalf("direct-model quadratic-field generator should support native RootSum emission")
	}

	terms, status, ok, err := EmitElementaryGeneratorLogTerms(latticeBundle, elementaryBundle, basis, nil, nil)
	if err != nil || !ok || status != ElementaryGeneratorStatusEmitted {
		t.Fatalf("emission: status=%q ok=%v err=%v", status, ok, err)
	}
	if len(terms) == 0 {
		t.Fatal("emitted no certified generator factors")
	}
	for i, term := range terms {
		if term.CoeffPoly == nil || term.CoeffPoly.Degree() != 2 {
			t.Fatalf("term %d: CoeffPoly=%v, want a degree-2 RootSum coefficient polynomial", i, term.CoeffPoly)
		}
		if term.AlgArgument == nil || term.AlgArgument.IsZero() {
			t.Fatalf("term %d: missing RootSum argument", i)
		}
	}

	// Exact soundness gate: Σ dlog(terms) must reproduce itself as h and verify (Phase 5D), and
	// dropping a term must be an exact mismatch.
	D := polynomial.CreateBaseDiffOperator("x")
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	for i := range terms {
		d, ok, derr := logTermDerivative(terms[i], basis, D)
		if derr != nil || !ok || d == nil {
			t.Fatalf("term %d dlog: ok=%v err=%v", i, ok, derr)
		}
		h = h.Add(d)
	}
	if algebraicFunctionIsZero(h) {
		t.Fatalf("emitted dlog sum is identically zero — degenerate emission")
	}
	x := polynomial.NewPolyVar("x")
	expectedCoeff := polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(4, 1)),
		x.Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(2, 1))).
			Mul(polynomial.NewPolyConst(big.NewRat(3, 1))),
	)
	expected := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(expectedCoeff), basis.Extension)
	if !algebraicFunctionIsZero(h.Add(expected.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))) {
		t.Fatalf("emitted dlog=%v, want independently derived 4/(3*(x^2-2))", h)
	}
	verifyStatus, verified, err := verifyNativeElementaryGeneratorLogTerms(h, terms, basis, D)
	if err != nil || !verified || verifyStatus != ElementaryGeneratorStatusEmitted {
		t.Fatalf("emitted RootSum terms did not verify exactly: status=%q verified=%v err=%v", verifyStatus, verified, err)
	}
	// Tamper: the same terms must NOT verify against a different differential (2h ≠ h since h ≠ 0).
	twoH := h.Scale(polynomial.NewRationalConst(big.NewRat(2, 1)))
	verifyStatus, verified, err = verifyNativeElementaryGeneratorLogTerms(twoH, terms, basis, D)
	if err != nil {
		t.Fatalf("tampered verification errored: %v", err)
	}
	if verified || verifyStatus != ElementaryGeneratorStatusMismatch {
		t.Fatalf("terms verified against a wrong differential (2h): status=%q verified=%v", verifyStatus, verified)
	}
}

// TestKPowerBasisSolver_MinimalPolynomial pins the exact linear algebra under the emission:
// the power-basis solver over Q(√2) must produce the minimal polynomial z^2 − 1/18 for the
// primitive element √2/6, express √2 as 6z, and reject a non-primitive (rational) element.
func TestKPowerBasisSolver_MinimalPolynomial(t *testing.T) {
	f, err := polynomial.ParseStandalonePolyForTest("x^2-2", "x")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, _ := polynomial.BuildSplitField(f, "x", 10)
	if !ok || sf.Dim != 2 {
		t.Fatal("build Q(√2)")
	}
	sqrt2 := sf.Roots[0]
	alpha := kVecScale(big.NewRat(1, 6), sqrt2) // √2/6, primitive

	powers, ok := kPowers(sf, alpha, sf.Dim)
	if !ok {
		t.Fatal("powers of √2/6")
	}
	express, ok := kPowerBasisSolver(sf, powers)
	if !ok {
		t.Fatal("√2/6 should be a primitive element of Q(√2)")
	}
	// Minimal polynomial: α^2 = 1/18 ⇒ coefficients (a_0, a_1) with α^2 = a_0 + a_1·α.
	aCoeffs, ok := express(powers[2])
	if !ok || len(aCoeffs) != 2 {
		t.Fatalf("min-poly solve failed: %v", aCoeffs)
	}
	if aCoeffs[0].Cmp(big.NewRat(1, 18)) != 0 || aCoeffs[1].Sign() != 0 {
		t.Fatalf("min poly of √2/6: z^2 = %v + %v·z, want z^2 = 1/18", aCoeffs[0], aCoeffs[1])
	}
	// √2 = 6·α.
	bCoeffs, ok := express(sqrt2)
	if !ok || bCoeffs[0].Sign() != 0 || bCoeffs[1].Cmp(big.NewRat(6, 1)) != 0 {
		t.Fatalf("√2 in powers of √2/6 = %v, want 6z", bCoeffs)
	}

	// A rational element is NOT primitive in a dim-2 field: the power matrix is singular.
	ratElem := kConst(sf, big.NewRat(3, 1))
	ratPowers, ok := kPowers(sf, ratElem, sf.Dim)
	if !ok {
		t.Fatal("powers of 3")
	}
	if _, ok := kPowerBasisSolver(sf, ratPowers); ok {
		t.Fatal("a rational element must be rejected as non-primitive in Q(√2)")
	}
}

func TestCubicModelMillerFactorPullback(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	x3 := x.Mul(x).Mul(x)
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			x3.Sub(polynomial.NewPolyConst(big.NewRat(1, 1))),
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	model, ok := buildGenus1WeierstrassModel(
		polynomial.NewPolyConst(big.NewRat(1, 1)).Sub(x3), "x",
	)
	if !ok || model.kind != g1ModelCubic {
		t.Fatal("build cubic Weierstrass model")
	}

	// On Y^2=X^3-432, P=(12,36) is 3-torsion and its tangent is
	// L=Y-6X+36. The cubic pullback is 72*(x+y)/(x-1), so their
	// logarithmic derivatives must agree exactly.
	factor := ecFactorK{
		Lam: []*big.Rat{big.NewRat(6, 1)},
		C:   []*big.Rat{big.NewRat(-36, 1)},
		Exp: 1,
	}
	got, ok := ecFactorToModelAlgebraicFunction(factor, model, ext)
	if !ok {
		t.Fatal("pull back cubic tangent")
	}
	expected := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial(
			"y",
			polynomial.NewRationalFunc(
				polynomial.NewPolyConst(big.NewRat(1, 1)),
				x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1))),
			),
			1,
		).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			x,
			x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1))),
		))),
		ext,
	)
	D := polynomial.CreateBaseDiffOperator("x")
	gotD, err := got.Deriv(D)
	if err != nil {
		t.Fatalf("got derivative: %v", err)
	}
	gotInv, err := got.Inv()
	if err != nil {
		t.Fatalf("got inverse: %v", err)
	}
	expectedD, err := expected.Deriv(D)
	if err != nil {
		t.Fatalf("expected derivative: %v", err)
	}
	expectedInv, err := expected.Inv()
	if err != nil {
		t.Fatalf("expected inverse: %v", err)
	}
	difference := gotD.Mul(gotInv).Add(
		expectedD.Mul(expectedInv).Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))),
	)
	if !algebraicFunctionIsZero(difference) {
		t.Fatalf("cubic tangent dlog mismatch: %v", difference)
	}
}
