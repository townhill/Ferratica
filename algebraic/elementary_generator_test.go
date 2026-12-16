package algebraic

import (
	"errors"
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// TestElementaryErrorNotNonElementary is the soundness guard for Phase G: the
// elementary-but-unconstructed error must NOT be mistaken for a non-elementary verdict — i.e. it
// must not match ErrNonElementaryLogPart (the caller reports a generic integration failure, never
// "non-elementary", for an elementary integral whose generator we cannot yet build).
func TestElementaryErrorNotNonElementary(t *testing.T) {
	cert := &ElementaryGeneratorCertificate{
		Status:                    ElementaryGeneratorStatusCertified,
		GeneratorCount:            3,
		GeneratorsDivisorVerified: true,
	}
	err := error(&ElementaryGeneratorUnsupportedError{
		Reason:      "all C_j torsion",
		Status:      ElementaryGeneratorStatusCertified,
		Certificate: cert,
	})
	if errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatal("elementary-unsupported error must NOT match ErrNonElementaryLogPart (would be a false non-elementary verdict)")
	}
	if !errors.Is(err, ErrElementaryGeneratorUnsupported) {
		t.Fatal("elementary-unsupported error must match ErrElementaryGeneratorUnsupported")
	}
	var unsupported *ElementaryGeneratorUnsupportedError
	if !errors.As(err, &unsupported) {
		t.Fatal("elementary-unsupported error should preserve the structured error type")
	}
	if unsupported.Certificate != cert {
		t.Fatal("elementary-unsupported error dropped the constructive generator certificate")
	}
	if unsupported.Status != ElementaryGeneratorStatusCertified {
		t.Fatalf("status = %q, want %q", unsupported.Status, ElementaryGeneratorStatusCertified)
	}
}

// TestECoverK validates the exact elliptic-curve arithmetic over the common field K used by the
// Phase G torsion confirmation: (2,3) is a point of order 6 on Y² = X³ + 1.
func TestECoverK(t *testing.T) {
	f, err := polynomial.ParseStandalonePolyForTest("x-1", "x") // K = ℚ (dim 1)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, _ := polynomial.BuildSplitField(f, "x", 10)
	if !ok {
		t.Fatal("build sf")
	}
	c := func(n int64) []*big.Rat { return kConst(sf, big.NewRat(n, 1)) }
	b := c(1)
	P := ecPointK{X: c(2), Y: c(3)}
	if !ecOnCurveK(sf, b, P) {
		t.Fatal("(2,3) not on Y²=X³+1")
	}
	for _, n := range []int64{1, 2, 3, 4, 5} {
		Q, ok := ecScalarK(sf, big.NewInt(n), P)
		if !ok {
			t.Fatalf("%d·P failed", n)
		}
		if Q.inf {
			t.Errorf("%d·P = O but order is 6", n)
		}
		if !ecOnCurveK(sf, b, Q) {
			t.Errorf("%d·P left the curve", n)
		}
	}
	Q6, ok := ecScalarK(sf, big.NewInt(6), P)
	if !ok || !Q6.inf {
		t.Errorf("6·P should be O (order 6), got inf=%v", Q6.inf)
	}
}

// TestECoverK_QuadraticField validates EC arithmetic when K is a genuine extension: P + (−P) = O
// and 2·P stays on the curve, over K = ℚ(√2).
func TestECoverK_QuadraticField(t *testing.T) {
	f, _ := polynomial.ParseStandalonePolyForTest("x^2-2", "x")
	sf, ok, _ := polynomial.BuildSplitField(f, "x", 10)
	if !ok {
		t.Fatal("build sf")
	}
	b := kConst(sf, big.NewRat(1, 1))
	P := ecPointK{X: kConst(sf, big.NewRat(2, 1)), Y: kConst(sf, big.NewRat(3, 1))}
	negP := ecPointK{X: P.X, Y: kVecScale(big.NewRat(-1, 1), P.Y)}
	sum, ok := ecAddK(sf, P, negP)
	if !ok || !sum.inf {
		t.Errorf("P + (−P) should be O, got inf=%v", sum.inf)
	}
	two, ok := ecScalarK(sf, big.NewInt(2), P)
	if !ok || !ecOnCurveK(sf, b, two) {
		t.Errorf("2·P should be on the curve")
	}
}

// TestMillerGeneratorOverK validates the generator construction (Miller's algorithm over K) via its
// self-verification: the line function, a torsion-point function, a negative-coefficient principal
// divisor, and rejection of a non-principal divisor.
func TestMillerGeneratorOverK(t *testing.T) {
	f, _ := polynomial.ParseStandalonePolyForTest("x-1", "x") // K = ℚ
	sf, _, _ := polynomial.BuildSplitField(f, "x", 10)
	c := func(n int64) []*big.Rat { return kConst(sf, big.NewRat(n, 1)) }
	P := ecPointK{X: c(2), Y: c(3)} // on Y²=X³+1, order 6
	Q := ecPointK{X: c(0), Y: c(1)}
	PQ, ok := ecAddK(sf, P, Q)
	if !ok {
		t.Fatal("P+Q")
	}
	// Line function (P)+(Q)-(P+Q)-(O): principal.
	if _, ok := MillerGeneratorOverK(sf, []ecPointK{P, Q, PQ}, []*big.Int{big.NewInt(1), big.NewInt(1), big.NewInt(-1)}); !ok {
		t.Error("Miller line function failed divisor verification")
	}
	// Torsion: 6·(P-O), 6P=O.
	if _, ok := MillerGeneratorOverK(sf, []ecPointK{P}, []*big.Int{big.NewInt(6)}); !ok {
		t.Error("Miller torsion-6 generator failed")
	}
	// Negative coefficients: (2P)-(2)(P) ~ O (2P-2P=O).
	twoP, _ := ecScalarK(sf, big.NewInt(2), P)
	if _, ok := MillerGeneratorOverK(sf, []ecPointK{twoP, P}, []*big.Int{big.NewInt(1), big.NewInt(-2)}); !ok {
		t.Error("Miller negative-coefficient generator failed")
	}
	// Non-principal divisor must be rejected (no false generator).
	if _, ok := MillerGeneratorOverK(sf, []ecPointK{P}, []*big.Int{big.NewInt(1)}); ok {
		t.Error("non-principal divisor (single point) must be rejected")
	}
}

// TestECPointOrderOverK: (2,3) has exact order 6 in E(K)=E(ℚ) on Y²=X³+1.
func TestECPointOrderOverK(t *testing.T) {
	f, _ := polynomial.ParseStandalonePolyForTest("x-1", "x")
	sf, _, _ := polynomial.BuildSplitField(f, "x", 10)
	c := func(n int64) []*big.Rat { return kConst(sf, big.NewRat(n, 1)) }
	P := ecPointK{X: c(2), Y: c(3)}
	ord, ok := ecPointOrderOverK(sf, P, big.NewInt(12)) // 12 is a known multiple of the order
	if !ok || ord.Cmp(big.NewInt(6)) != 0 {
		t.Errorf("order over K = %v (ok=%v), want 6", ord, ok)
	}
}

// TestCertifyElementaryGenerators_TorsionDirectModel pins the constructive elementary certificate
// on a degree-one residue lattice. On y^3=x^2+1 the direct Weierstrass map sends the place
// (x=0,y=1) to (X,Y)=(1,0), a 2-torsion point on Y^2=X^3-1. Therefore 2·(P-O) is principal, and
// Miller's generator gives a verified elementary log argument for this one-dimensional lattice.
func TestCertifyElementaryGenerators_TorsionDirectModel(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	M := xSquaredPlusOne()
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}

	Rz := polynomial.NewPolyOverFieldMonomial("z", one, 1).
		Sub(polynomial.NewPolyOverFieldConst(one))
	latticeBundle, status, ok, err := CertifyCommonResidueLattice(Rz, 100, 0)
	if err != nil || !ok || latticeBundle == nil {
		t.Fatalf("common residue lattice: status=%q ok=%v err=%v", status, ok, err)
	}

	factor := latticeBundle.Field.Factors[0]
	sys := &CombinationDivisorSystem{
		Rank:                1,
		ResidueBasis:        [][]*big.Rat{cloneRatVector(latticeBundle.Field.Roots[0].Coords)},
		FiniteResidueCoords: [][]*big.Rat{cloneRatVector(latticeBundle.Lattice.Coords[0])},
		Places: []OrbitPlaceData{{
			OrbitIndex: 0,
			Factor:     factor,
			Rho:        polynomial.NewRationalConst(big.NewRat(0, 1)),
			R:          polynomial.NewRationalConst(big.NewRat(1, 1)),
			Built:      true,
			OnCurve:    true,
		}},
		Combinations: []CombinationDivisor{{
			Direction:      0,
			Scale:          big.NewInt(1),
			Coeffs:         []*big.Int{big.NewInt(1)},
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
	divisorBundle := &CombinationDivisorCertification{System: sys, Certificate: divisorCert}

	elementaryBundle, status, ok, err := CertifyElementaryGenerators(latticeBundle, divisorBundle, basis)
	if err != nil || !ok || elementaryBundle == nil {
		t.Fatalf("elementary generator certificate: status=%q ok=%v err=%v", status, ok, err)
	}
	cert := elementaryBundle.Certificate
	if cert.Status != ElementaryGeneratorStatusCertified {
		t.Fatalf("status=%q, want %q", cert.Status, ElementaryGeneratorStatusCertified)
	}
	if cert.GeneratorCount != 1 || len(elementaryBundle.Generators) != 1 {
		t.Fatalf("generator count mismatch: cert=%d gens=%d", cert.GeneratorCount, len(elementaryBundle.Generators))
	}
	if elementaryBundle.Generators[0].Order.Cmp(big.NewInt(2)) != 0 {
		t.Fatalf("generator order=%v, want 2", elementaryBundle.Generators[0].Order)
	}
	if !cert.AllCombinationTorsionChecked || !cert.GeneratorsDivisorVerified {
		t.Fatalf("certificate did not record torsion/generator verification: %+v", cert)
	}
	if !cert.NativePrimitiveEmissionSupported {
		t.Fatalf("rational direct-model generator should support native emission")
	}

	terms, status, ok, err := EmitElementaryGeneratorLogTerms(latticeBundle, elementaryBundle, basis, nil, nil)
	if err != nil || !ok || status != ElementaryGeneratorStatusEmitted {
		t.Fatalf("elementary generator emission: status=%q ok=%v err=%v", status, ok, err)
	}
	if len(terms) != 1 {
		t.Fatalf("emitted %d terms, want 1", len(terms))
	}
	if terms[0].Coeff == nil || terms[0].Coeff.String() != "1/2" {
		t.Fatalf("emitted coefficient=%v, want 1/2", terms[0].Coeff)
	}
	if terms[0].Argument == nil || terms[0].Argument.Rep == nil {
		t.Fatalf("emitted term missing log argument")
	}
	arg := terms[0].Argument.Rep
	if arg.Const == nil || arg.Const.String() != "-1" || arg.Head == nil || arg.Head.Exp != 1 || arg.Head.Coeff.String() != "1" {
		t.Fatalf("emitted argument=%v, want y-1", arg)
	}

	D := polynomial.CreateBaseDiffOperator("x")
	h, ok, err := logTermDerivative(terms[0], basis, D)
	if err != nil || !ok || h == nil {
		t.Fatalf("failed to compute emitted dlog for verification fixture: ok=%v err=%v", ok, err)
	}
	verifyStatus, verified, err := verifyNativeElementaryGeneratorLogTerms(h, terms, basis, D)
	if err != nil || !verified || verifyStatus != ElementaryGeneratorStatusEmitted {
		t.Fatalf("emitted generator log terms did not verify exactly: status=%q verified=%v err=%v", verifyStatus, verified, err)
	}

	tampered := append([]LogTerm(nil), terms...)
	tampered[0].Coeff = tampered[0].Coeff.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))
	verifyStatus, verified, err = verifyNativeElementaryGeneratorLogTerms(h, tampered, basis, D)
	if err != nil {
		t.Fatalf("tampered emitted generator verification errored: %v", err)
	}
	if verified || verifyStatus != ElementaryGeneratorStatusMismatch {
		t.Fatalf("tampered emitted generator was not rejected: status=%q verified=%v", verifyStatus, verified)
	}
}

// TestPhaseG_CorpusUnaffected confirms the elementary-side machinery does not disturb the corpus
// verdict: the mixed pieces are non-elementary, so the exact torsion confirmation must NOT claim
// elementary, and Phase E still certifies non-elementary end to end. (Until 2026-10-21 the common
// residue field here was a refuted tower of dimension 288, beyond the exact-EC dimension cap; it
// is now the certified field of dimension 12, polynomial/tower_field_certificate.go, and the
// verdicts below hold over it.)
func TestPhaseG_CorpusUnaffected(t *testing.T) {
	caseName := "independent mixed 2x3 sum [0 1]"
	basis, _, A, DPrime, den, Rz, D := mixedPieceSetup(t, caseName)
	crf, ok, err := BuildCommonResidueField(Rz, 100000, 120*time.Second)
	if !ok || err != nil {
		t.Fatalf("common field: %v", err)
	}
	lat, _ := crf.ResidueLattice()
	sys, ok, err := BuildCombinationDivisors(crf, lat, A, DPrime, den, nil, basis, D)
	if !ok || err != nil {
		t.Fatalf("combination divisors: %v", err)
	}
	// Non-elementary: torsion confirmation must NOT assert all-torsion, whether it runs over the
	// dimension-12 field or defers.
	allTorsion, feasible := ConfirmCombinationsTorsionOverK(crf, lat, sys, basis)
	if feasible && allTorsion {
		t.Fatalf("a non-elementary corpus piece must not be confirmed all-C_j-torsion")
	}
	// End to end: Phase E still certifies non-elementary.
	cert, terms, status, okCert := TryMixedResidueLatticeCertificate(Rz, A, DPrime, den, nil, basis, D, 60*time.Second)
	if !okCert || cert == nil || status != "certified_non_elementary_mixed_residue_lattice" {
		t.Fatalf("corpus must remain certified non-elementary; got status=%q ok=%v terms=%d", status, okCert, len(terms))
	}
	if cert.ResidueLatticeCertificate == nil || cert.ResidueLatticeCertificate.Status != CommonResidueLatticeStatusCertified {
		t.Fatalf("corpus non-elementary certificate must carry a certified common residue lattice")
	}
	if cert.CombinationDivisorCertificate == nil || cert.CombinationDivisorCertificate.Status != CombinationDivisorStatusCertified {
		t.Fatalf("corpus non-elementary certificate must carry certified combination divisors")
	}
}
