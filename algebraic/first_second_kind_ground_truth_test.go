package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Phase 6B ground truth: known-answer/theorem coverage for the first/second-kind obstruction,
// as required by the plan ("non-elementarity certificates have independent known-answer/theorem
// regression coverage, not only derivative checks or internal consistency assertions").
//
// The independent theorem is CHEBYSHEV'S THEOREM ON BINOMIAL DIFFERENTIALS:
// ∫ x^p·(a+b·x^q)^r dx is elementary ⟺ r ∈ ℤ, or (p+1)/q ∈ ℤ, or (p+1)/q + r ∈ ℤ.
// On the tower y³ = x²+2 (a=2, b=1, q=2), integrands x^p/y^s are binomial differentials with
// r = −s/3, decided by the theorem INDEPENDENTLY of this repo's machinery:
//
//	∫ dx/y      = ∫ (x²+2)^(-1/3) dx : r=−1/3, (p+1)/q=1/2, sum=1/6  → NON-elementary
//	∫ x²/y² dx  = ∫ x²(x²+2)^(-2/3) dx: r=−2/3, (p+1)/q=3/2, sum=5/6 → NON-elementary
//	∫ x/y² dx   = ∫ x(x²+2)^(-2/3) dx : (p+1)/q = 1 ∈ ℤ              → ELEMENTARY = (3/2)(x²+2)^(1/3)
//
// The pipeline must agree: the non-elementary cases return PROVED verdicts carrying the
// first/second-kind obstruction certificate; the elementary case returns the closed form.

func pureKindFixture(t *testing.T) (*AlgebraicFunction, *AlgebraicFunction, *AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}
	ySqInv, err := yF.Mul(yF).Inv()
	if err != nil {
		t.Fatalf("1/y²: %v", err)
	}
	return yInv, xF.Mul(xF).Mul(ySqInv), xF.Mul(ySqInv), basis, D
}

func assertProvedNonElementary(t *testing.T, f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, name string) {
	t.Helper()
	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	if res == nil || res.IsElementary {
		t.Fatalf("%s: Chebyshev says NON-elementary, pipeline returned %+v", name, res)
	}
	if res.Certificate == nil || res.Certificate.FirstSecondKindObstruction == nil {
		t.Fatalf("%s: expected a PROVED verdict with the obstruction certificate, got descriptive decline", name)
	}
	obs := res.Certificate.FirstSecondKindObstruction
	if !obs.IdentityVerified || !obs.IndependenceVerified {
		t.Fatalf("%s: certificate not fully verified: %+v", name, obs)
	}
	nonzero := false
	for _, c := range obs.FirstKindCoefficients {
		if c != nil && c.Sign() != 0 {
			nonzero = true
		}
	}
	if obs.FirstKindCoefficient != nil && obs.FirstKindCoefficient.Sign() != 0 {
		nonzero = true
	}
	for _, b := range obs.SecondKindCoefficients {
		if b != nil && b.Sign() != 0 {
			nonzero = true
		}
	}
	if !nonzero {
		t.Fatalf("%s: obstruction class is zero — no proof", name)
	}
}

// TestChebyshevGroundTruth_NonElementaryBinomials: the two Chebyshev-non-elementary binomial
// differentials must return proved non-elementary verdicts.
func TestChebyshevGroundTruth_NonElementaryBinomials(t *testing.T) {
	yInv, x2OverY2, _, basis, D := pureKindFixture(t)
	assertProvedNonElementary(t, yInv, basis, D, "∫(x²+2)^(-1/3)dx")
	assertProvedNonElementary(t, x2OverY2, basis, D, "∫x²(x²+2)^(-2/3)dx")
}

// TestChebyshevGroundTruth_ElementaryControl: the Chebyshev-elementary member of the same family
// must integrate to (3/2)·y (no false obstruction).
func TestChebyshevGroundTruth_ElementaryControl(t *testing.T) {
	_, _, xOverY2, basis, D := pureKindFixture(t)
	res, err := IntegrateWithField(xOverY2, basis, D, nil)
	if err != nil {
		t.Fatalf("elementary control: %v", err)
	}
	if res == nil || !res.IsElementary || res.RationalPart == nil {
		t.Fatalf("Chebyshev says ELEMENTARY ((p+1)/q=1), pipeline returned %+v", res)
	}
	dRat, err := res.RationalPart.Deriv(D)
	if err != nil {
		t.Fatalf("verify: %v", err)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(dRat.Add(xOverY2.Scale(minusOne))) {
		t.Fatalf("elementary control result does not differentiate back: %s", res.RationalPart.Rep.String())
	}
}

// TestChebyshevGroundTruth_ExactControl: an exact integrand D(x·y) must stay elementary with no
// obstruction (guards against the no-log-terms site issuing false verdicts).
func TestChebyshevGroundTruth_ExactControl(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
	f, err := xF.Mul(yF).Deriv(D)
	if err != nil {
		t.Fatalf("D(xy): %v", err)
	}
	res, ierr := IntegrateWithField(f, basis, D, nil)
	if ierr != nil {
		t.Fatalf("exact control: %v", ierr)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("exact integrand must be elementary, got %+v", res)
	}
	if res.Certificate != nil && res.Certificate.FirstSecondKindObstruction != nil {
		t.Fatalf("exact integrand must not carry an obstruction certificate")
	}
}

// TestAbelianClassification_PureFirstSecondKind (Phase 6C): the proved-non-elementary binomial
// differentials must also carry the certified_abelian_integral classification — the integral is
// identified as an exact constant combination of elliptic integrals on Y² = X³ − 2, not merely
// declined.
func TestAbelianClassification_PureFirstSecondKind(t *testing.T) {
	yInv, x2OverY2, _, basis, D := pureKindFixture(t)
	for name, f := range map[string]*AlgebraicFunction{
		"∫(x²+2)^(-1/3)dx":   yInv,
		"∫x²(x²+2)^(-2/3)dx": x2OverY2,
	} {
		res, err := IntegrateWithField(f, basis, D, nil)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		if res == nil || res.Certificate == nil || res.Certificate.AbelianClassification == nil {
			t.Fatalf("%s: expected certified_abelian_integral classification", name)
		}
		cls := res.Certificate.AbelianClassification
		if cls.Kind != "elliptic_genus_1" || cls.Genus != 1 || !cls.ReconstructionVerified {
			t.Fatalf("%s: classification incomplete: %+v", name, cls)
		}
		if cls.FirstKindDifferential == nil || len(cls.SecondKindDifferentials) != len(cls.SecondKindCoefficients) {
			t.Fatalf("%s: classification missing differentials: %+v", name, cls)
		}
		if !strings.Contains(cls.CurveModel, "Y^2 = X^3 + (-2)") {
			t.Fatalf("%s: curve model = %q, want Y^2 = X^3 + (-2)", name, cls.CurveModel)
		}
	}
}

// TestAbelianClassification_WithLogPart (Phase 6C): the elliptic variant with a certified log
// part must carry the classification too — elementary log part preserved, remainder identified.
func TestAbelianClassification_WithLogPart(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	denRF := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)),
		x.Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(6, 1))))
	rep := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(2, 1)), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(4, 1)))).
		Mul(polynomial.NewPolyOverFieldConst(denRF))
	f := NewAlgebraicFunction(rep, ext)

	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || res.IsElementary || res.Certificate == nil {
		t.Fatalf("expected certified non-elementary result, got %+v", res)
	}
	if res.Certificate.AbelianClassification == nil {
		t.Fatalf("expected the Abelian classification on the log-part variant")
	}
	if len(res.LogTerms) == 0 {
		t.Fatalf("the certified log part must be preserved alongside the classification")
	}
	if !res.Certificate.AbelianClassification.ReconstructionVerified {
		t.Fatalf("classification not verified: %+v", res.Certificate.AbelianClassification)
	}
}

// Phase 6D ground truth: the quadratic hyperelliptic model y² = x³+1 — the classical
// elliptic-integral setting. Chebyshev on ∫x^p·(x³+1)^(-1/2)dx (q=3, r=−1/2):
//
//	p=0: (p+1)/q=1/3, sum=−1/6 → NON-elementary (elliptic integral of the first kind mix)
//	p=1: (p+1)/q=2/3, sum= 1/6 → NON-elementary (second-kind mix)
//	p=2: (p+1)/q=1 ∈ ℤ         → ELEMENTARY = (2/3)√(x³+1)
func quadEllipticFixture(t *testing.T) (*AlgebraicExtension, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	f := x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	return ext, basis, polynomial.CreateBaseDiffOperator("x")
}

func TestChebyshevGroundTruth_QuadraticEllipticModel(t *testing.T) {
	ext, basis, D := quadEllipticFixture(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}

	assertProvedNonElementary(t, yInv, basis, D, "∫(x³+1)^(-1/2)dx")
	assertProvedNonElementary(t, xF.Mul(yInv), basis, D, "∫x(x³+1)^(-1/2)dx")

	// The classification must identify the hyperelliptic curve itself.
	res, err := IntegrateWithField(yInv, basis, D, nil)
	if err != nil {
		t.Fatalf("classification run: %v", err)
	}
	cls := res.Certificate.AbelianClassification
	if cls == nil || cls.Kind != "elliptic_genus_1" || !cls.ReconstructionVerified {
		t.Fatalf("expected verified elliptic classification, got %+v", cls)
	}
	if !strings.Contains(cls.CurveModel, "y^2 = ") {
		t.Fatalf("curve model = %q, want the hyperelliptic form", cls.CurveModel)
	}

	// Elementary control: ∫x²(x³+1)^(-1/2)dx = (2/3)√(x³+1), verified by differentiation.
	elem, err := IntegrateWithField(xF.Mul(xF).Mul(yInv), basis, D, nil)
	if err != nil {
		t.Fatalf("elementary control: %v", err)
	}
	if elem == nil || !elem.IsElementary || elem.RationalPart == nil {
		t.Fatalf("Chebyshev says ELEMENTARY ((p+1)/q=1), got %+v", elem)
	}
	dRat, err := elem.RationalPart.Deriv(D)
	if err != nil {
		t.Fatalf("verify: %v", err)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(dRat.Add(xF.Mul(xF).Mul(yInv).Scale(minusOne))) {
		t.Fatalf("elementary control does not differentiate back: %s", elem.RationalPart.Rep.String())
	}
}

// TestChebyshevGroundTruth_Lemniscatic: ∫dx/√(1−x⁴), the lemniscatic elliptic integral —
// genus-1 with a QUARTIC radicand. Chebyshev: q=4, r=−1/2: (p+1)/q=1/4, sum=−1/4 → non-elementary.
// Accept either the proved verdict (obstruction supports the model) or an honest descriptive
// decline — but never an elementary claim.
func TestChebyshevGroundTruth_Lemniscatic(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	f := polynomial.NewPolyConst(big.NewRat(1, 1)).Sub(x.Mul(x).Mul(x).Mul(x))
	fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}
	res, ierr := IntegrateWithField(yInv, basis, D, nil)
	if ierr != nil {
		t.Fatalf("lemniscatic: %v", ierr)
	}
	if res == nil || res.IsElementary {
		t.Fatalf("∫dx/√(1−x⁴) is non-elementary by Chebyshev, got %+v", res)
	}
	if res.Certificate != nil && res.Certificate.FirstSecondKindObstruction != nil {
		obs := res.Certificate.FirstSecondKindObstruction
		if !obs.IdentityVerified || !obs.IndependenceVerified {
			t.Fatalf("lemniscatic obstruction not fully verified: %+v", obs)
		}
	} else {
		t.Logf("lemniscatic: descriptive decline (quartic-radicand obstruction not yet supported) — acceptable, not an elementary claim")
	}
}

// Genus-2 ground truth (residue-free first/second-kind obstruction with the TWO-dimensional
// holomorphic space): y² = x⁵+1 has genus 2 with Ω₁ = span{dx/y, x·dx/y}. Chebyshev on
// ∫x^p·(x⁵+1)^(-1/2)dx (q=5, r=−1/2):
//
//	p=0: (p+1)/q=1/5, sum=−3/10 → NON-elementary (pure first-kind component dx/y)
//	p=1: (p+1)/q=2/5, sum=−1/10 → NON-elementary (the second holomorphic direction x·dx/y)
//	p=4: (p+1)/q=1 ∈ ℤ          → ELEMENTARY = (2/5)√(x⁵+1)
//
// Plus the even-degree member ∫dx/√(1−x⁶) (q=6: 1/6, −1/3 ∉ ℤ → non-elementary, genus 2).
func genus2Fixture(t *testing.T, coeffs map[int]int64) (*AlgebraicExtension, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	f := polynomial.NewPolyConst(big.NewRat(0, 1))
	x := polynomial.NewPolyVar("x")
	for exp, c := range coeffs {
		term := polynomial.NewPolyConst(big.NewRat(c, 1))
		for i := 0; i < exp; i++ {
			term = term.Mul(x)
		}
		f = f.Add(term)
	}
	fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	if g := Genus(basis); g != 2 {
		t.Fatalf("genus = %d, want 2", g)
	}
	return ext, basis, polynomial.CreateBaseDiffOperator("x")
}

func TestChebyshevGroundTruth_Genus2QuinticModel(t *testing.T) {
	ext, basis, D := genus2Fixture(t, map[int]int64{5: 1, 0: 1})
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}

	assertProvedNonElementary(t, yInv, basis, D, "∫(x⁵+1)^(-1/2)dx")
	assertProvedNonElementary(t, xF.Mul(yInv), basis, D, "∫x(x⁵+1)^(-1/2)dx")

	// The genus-2 classification and TWO-dimensional first-kind data must be present.
	res, err := IntegrateWithField(xF.Mul(yInv), basis, D, nil)
	if err != nil {
		t.Fatalf("classification run: %v", err)
	}
	obs := res.Certificate.FirstSecondKindObstruction
	if obs == nil || obs.Genus != 2 || len(obs.FirstKindCoefficients) != 2 || len(obs.FirstKindDifferentials) != 2 {
		t.Fatalf("expected the 2-dimensional holomorphic data on the genus-2 certificate, got %+v", obs)
	}
	cls := res.Certificate.AbelianClassification
	if cls == nil || cls.Kind != "hyperelliptic_genus_2" || !cls.ReconstructionVerified {
		t.Fatalf("expected verified hyperelliptic_genus_2 classification, got %+v", cls)
	}

	// Elementary control: ∫x⁴(x⁵+1)^(-1/2)dx = (2/5)√(x⁵+1), verified by differentiation.
	x4 := xF.Mul(xF).Mul(xF).Mul(xF)
	elem, err := IntegrateWithField(x4.Mul(yInv), basis, D, nil)
	if err != nil {
		t.Fatalf("elementary control: %v", err)
	}
	if elem == nil || !elem.IsElementary || elem.RationalPart == nil {
		t.Fatalf("Chebyshev says ELEMENTARY ((p+1)/q=1), got %+v", elem)
	}
	dRat, err := elem.RationalPart.Deriv(D)
	if err != nil {
		t.Fatalf("verify: %v", err)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(dRat.Add(x4.Mul(yInv).Scale(minusOne))) {
		t.Fatalf("elementary control does not differentiate back: %s", elem.RationalPart.Rep.String())
	}
}

func TestChebyshevGroundTruth_Genus2SexticModel(t *testing.T) {
	ext, basis, D := genus2Fixture(t, map[int]int64{0: 1, 6: -1}) // y² = 1 − x⁶
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}
	assertProvedNonElementary(t, yInv, basis, D, "∫(1−x⁶)^(-1/2)dx")
}
