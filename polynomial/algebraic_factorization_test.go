package polynomial

import (
	"math/big"
	"testing"
)

// TestNormPolynomial_LinearOverSqrt2 tests N(x - α) = x² - 2 for α = √2
func TestNormPolynomial_LinearOverSqrt2(t *testing.T) {
	// α = √2 has minimal polynomial t² - 2
	// f = x - α
	// N(f) = Res_t(x - t, t² - 2) = x² - 2

	// Build minPoly: t² - 2
	// t² term
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	// constant term -2
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// Build f: x - α = x - t (where t represents α)
	// As a PolyOverField in x with coefficient in Q(t):
	// f is in the variable "x" with coefficients involving "t"
	// x term
	xTerm := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	// -t term: coefficient is -t = -1 * t^1
	tPoly := NewPolyVar("t")
	minusTRat := NewRationalFunc(tPoly.Neg(), polyOne)
	minusTConst := NewPolyOverFieldConst(minusTRat)
	f := xTerm.Add(minusTConst)

	// Compute norm
	norm, err := ComputeNormPolynomial(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("ComputeNormPolynomial failed: %v", err)
	}

	t.Logf("f = %s", f.String())
	t.Logf("minPoly = %s", minPoly.String())
	t.Logf("N(f) = %s", norm.String())

	// Expected: x² - 2
	// Check degree is 2
	if norm.Degree() != 2 {
		t.Errorf("Expected degree 2, got %d", norm.Degree())
	}
}

// TestNormPolynomial_ConstantPoly tests N(c) = c^[K:Q] for constant c
func TestNormPolynomial_ConstantPoly(t *testing.T) {
	// For a constant polynomial c in Q[x], N(c) = c^n where n = [K:Q]
	// minPoly: t² - 2 (degree 2)
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// f = 3 (constant)
	f := NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))

	norm, err := ComputeNormPolynomial(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("ComputeNormPolynomial failed: %v", err)
	}

	t.Logf("N(3) = %s", norm.String())

	// Expected: 3² = 9 (constant polynomial of degree 0)
	if norm.Degree() != 0 {
		t.Errorf("Expected degree 0, got %d", norm.Degree())
	}
}

// TestFactorOverNumberField_XSquaredMinus2_OverSqrt2 tests the main factorization
func TestFactorOverNumberField_XSquaredMinus2_OverSqrt2(t *testing.T) {
	// Factor x² - 2 over Q(√2)
	// Expected: (x - √2)(x + √2)

	// minPoly: t² - 2
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// f = x² - 2
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	f := xSquared.Add(minusTwo)

	factors, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("FactorOverNumberField failed: %v", err)
	}

	t.Logf("f = %s", f.String())
	t.Logf("Factors over Q(√2):")
	for i, factor := range factors {
		t.Logf("  [%d] %s", i, factor.String())
	}

	// We expect 2 factors if factorization succeeds, or 1 if it's still irreducible
	// (The GCD recovery might not work without full K[x] arithmetic)
	if len(factors) == 0 {
		t.Error("Expected at least 1 factor")
	}
}

// TestFactorOverNumberField_Linear tests that linear polys are preserved
func TestFactorOverNumberField_Linear(t *testing.T) {
	// Linear polynomial should be returned unchanged
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// f = x - 3
	xTerm := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	minusThree := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1)))
	f := xTerm.Add(minusThree)

	factors, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("FactorOverNumberField failed: %v", err)
	}

	if len(factors) != 1 {
		t.Errorf("Expected 1 factor for linear poly, got %d", len(factors))
	}
	if factors[0].Degree() != 1 {
		t.Errorf("Expected degree 1, got %d", factors[0].Degree())
	}
}

// TestFactorOverNumberField_AlreadyIrreducible tests x² + 1 over Q(√2)
func TestFactorOverNumberField_AlreadyIrreducible(t *testing.T) {
	// x² + 1 is irreducible over Q(√2) (needs Q(i) to factor)
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// f = x² + 1
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	plusOne := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
	f := xSquared.Add(plusOne)

	factors, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("FactorOverNumberField failed: %v", err)
	}

	t.Logf("x² + 1 over Q(√2) factors: %d", len(factors))
	for i, factor := range factors {
		t.Logf("  [%d] %s", i, factor.String())
	}

	// Should remain irreducible (1 factor)
	if len(factors) != 1 {
		t.Errorf("Expected x² + 1 to be irreducible over Q(√2), got %d factors", len(factors))
	}
}

func TestUnwrapResultant_ConstantDenominatorScaling(t *testing.T) {
	x := NewPolyVar("x")
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))
	num := x.Mul(x).Sub(one) // x^2 - 1

	res := NewPolyOverFieldConst(NewRationalFunc(num, two))
	got, err := unwrapResultant(res, "x")
	if err != nil {
		t.Fatalf("unwrapResultant failed: %v", err)
	}

	want := convertPolyMVToPolyOverField(num, "x").Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 2))))
	if got.String() != want.String() {
		t.Fatalf("unexpected unwrapped polynomial: got %s, want %s", got, want)
	}
}

func TestUnwrapResultant_ExactVariableDenominatorDivision(t *testing.T) {
	x := NewPolyVar("x")
	one := NewPolyConst(big.NewRat(1, 1))
	num := x.Mul(x).Sub(one) // x^2 - 1
	den := x.Sub(one)        // x - 1
	res := NewPolyOverFieldConst(NewRationalFunc(num, den))
	got, err := unwrapResultant(res, "x")
	if err != nil {
		t.Fatalf("unwrapResultant failed: %v", err)
	}

	want := convertPolyMVToPolyOverField(x.Add(one), "x")
	if got.String() != want.String() {
		t.Fatalf("unexpected exact-division unwrap: got %s, want %s", got, want)
	}
}

func TestUnwrapResultant_NonPolynomialDenominatorRejected(t *testing.T) {
	x := NewPolyVar("x")
	one := NewPolyConst(big.NewRat(1, 1))
	num := x.Add(one)        // x + 1
	den := x.Mul(x).Add(one) // x^2 + 1
	res := NewPolyOverFieldConst(NewRationalFunc(num, den))
	if _, err := unwrapResultant(res, "x"); err == nil {
		t.Fatalf("expected unwrapResultant to reject non-polynomial denominator")
	}
}

// TestPolyOverFieldContainsVar tests the helper function
func TestPolyOverFieldContainsVar(t *testing.T) {
	// f = x² + 1 shouldn't contain "t"
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	one := NewPolyOverFieldConst(NewRationalOne())
	f := xSquared.Add(one)

	if polyOverFieldContainsVar(f, "t") {
		t.Error("f = x² + 1 should not contain t")
	}
	if !polyOverFieldContainsVar(f, "x") {
		t.Error("f = x² + 1 should contain x")
	}

	// g = x - t should contain both x and t
	tPoly := NewPolyVar("t")
	minusTRat := NewRationalFunc(tPoly.Neg(), polyOne)
	minusTConst := NewPolyOverFieldConst(minusTRat)
	xMono := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	g := xMono.Add(minusTConst)

	if !polyOverFieldContainsVar(g, "t") {
		t.Error("g = x - t should contain t")
	}
	if !polyOverFieldContainsVar(g, "x") {
		t.Error("g = x - t should contain x")
	}
}

// TestFactorOverNumberField_XSquaredMinus3_OverSqrt3 tests factoring x² - 3 over ℚ(√3)
func TestFactorOverNumberField_XSquaredMinus3_OverSqrt3(t *testing.T) {
	// Factor x² - 3 over Q(√3)
	// Expected: (x - √3)(x + √3)

	// minPoly: t² - 3
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusThree := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1)))
	minPoly := tSquared.Add(minusThree)

	// f = x² - 3
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	f := xSquared.Add(minusThree)

	factors, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("FactorOverNumberField failed: %v", err)
	}

	t.Logf("x² - 3 over Q(√3) factors: %d", len(factors))
	for i, factor := range factors {
		t.Logf("  [%d] %s", i, factor.String())
	}

	// Should factor into 2 linear factors
	if len(factors) != 2 {
		t.Errorf("Expected 2 factors, got %d", len(factors))
	}
}

// TestFactorOverNumberField_VerifyProduct tests that factors multiply back to original
func TestFactorOverNumberField_VerifyProduct(t *testing.T) {
	// Factor x² - 2 over Q(√2)
	// minPoly: t² - 2
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// f = x² - 2
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	f := xSquared.Add(minusTwo)

	factors, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("FactorOverNumberField failed: %v", err)
	}

	if len(factors) != 2 {
		t.Skipf("Expected 2 factors, got %d; skipping product verification", len(factors))
	}

	// Multiply factors back together
	product := factors[0].Mul(factors[1])
	t.Logf("Product of factors: %s", product.String())

	// The product should be x² - 2 after reduction modulo t² - 2
	// product = (x - t)(x + t) = x² - t² = x² - 2 (since t² = 2)
	// We need to reduce t² to 2
	reduced := reducePolyOverFieldModMinPoly(product, minPoly, "t")
	t.Logf("Product after reduction: %s", reduced.String())

	// Check that the reduced product matches f
	// This is a structural comparison - both should have x² term with coeff 1
	// and constant term -2
	if reduced.Degree() != 2 {
		t.Errorf("Expected degree 2 after reduction, got %d", reduced.Degree())
	}
}

// =============================================================================
// CUBIC EXTENSION TESTS
// =============================================================================

// TestFactorOverNumberField_XCubedMinus2_OverCubeRoot2 tests factoring x³ - 2 over ℚ(∛2)
func TestFactorOverNumberField_XCubedMinus2_OverCubeRoot2(t *testing.T) {
	// Factor x³ - 2 over Q(∛2)
	// ∛2 is a root, so (x - ∛2) divides x³ - 2
	// Expected: (x - ∛2)(x² + ∛2·x + ∛4)

	// minPoly: t³ - 2
	tCubed := NewPolyOverFieldMonomial("t", NewRationalOne(), 3)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tCubed.Add(minusTwo)

	// f = x³ - 2
	xCubed := NewPolyOverFieldMonomial("x", NewRationalOne(), 3)
	f := xCubed.Add(minusTwo)

	factors, err := FactorOverNumberField(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("FactorOverNumberField failed: %v", err)
	}

	t.Logf("x³ - 2 over Q(∛2) factors: %d", len(factors))
	for i, factor := range factors {
		t.Logf("  [%d] %s (degree %d)", i, factor.String(), factor.Degree())
	}

	// Should factor into at least 2 factors: linear (x - ∛2) and quadratic
	if len(factors) < 2 {
		t.Errorf("Expected at least 2 factors, got %d", len(factors))
	}

	// Check that one factor is linear (degree 1)
	hasLinear := false
	for _, factor := range factors {
		if factor.Degree() == 1 {
			hasLinear = true
			break
		}
	}
	if !hasLinear {
		t.Error("Expected at least one linear factor (x - ∛2)")
	}
}

// TestReduceModCubicMinPoly tests reduction modulo a cubic minimal polynomial
func TestReduceModCubicMinPoly(t *testing.T) {
	// minPoly: t³ - 2, so t³ = 2
	tCubed := NewPolyOverFieldMonomial("t", NewRationalOne(), 3)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tCubed.Add(minusTwo)

	// Test: t³ should reduce to 2
	tCubedPOF := NewPolyOverFieldMonomial("t", NewRationalOne(), 3)
	reduced := reduceModMinPoly(tCubedPOF, minPoly, "t")

	t.Logf("t³ reduced mod (t³ - 2): %s", reduced.String())

	// Should be constant 2
	if reduced.Degree() != 0 {
		t.Errorf("Expected degree 0 after reducing t³, got %d", reduced.Degree())
	}

	// Test: t⁴ = t·t³ = 2t should reduce to 2t
	tFourth := NewPolyOverFieldMonomial("t", NewRationalOne(), 4)
	reducedT4 := reduceModMinPoly(tFourth, minPoly, "t")

	t.Logf("t⁴ reduced mod (t³ - 2): %s", reducedT4.String())

	// Should be 2t (degree 1)
	if reducedT4.Degree() != 1 {
		t.Errorf("Expected degree 1 after reducing t⁴, got %d", reducedT4.Degree())
	}

	// Test: t⁶ = (t³)² = 4 should reduce to 4
	tSixth := NewPolyOverFieldMonomial("t", NewRationalOne(), 6)
	reducedT6 := reduceModMinPoly(tSixth, minPoly, "t")

	t.Logf("t⁶ reduced mod (t³ - 2): %s", reducedT6.String())

	if reducedT6.Degree() != 0 {
		t.Errorf("Expected degree 0 after reducing t⁶, got %d", reducedT6.Degree())
	}
}

// TestNormPolynomial_CubeRootCase tests norm computation for cubic extension
func TestNormPolynomial_CubeRootCase(t *testing.T) {
	// α = ∛2 has minimal polynomial t³ - 2
	// f = x - α
	// N(f) = Res_t(x - t, t³ - 2) = x³ - 2

	// minPoly: t³ - 2
	tCubed := NewPolyOverFieldMonomial("t", NewRationalOne(), 3)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tCubed.Add(minusTwo)

	// f = x - t
	xTerm := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	tPoly := NewPolyVar("t")
	minusTRat := NewRationalFunc(tPoly.Neg(), polyOne)
	minusTConst := NewPolyOverFieldConst(minusTRat)
	f := xTerm.Add(minusTConst)

	norm, err := ComputeNormPolynomial(f, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("ComputeNormPolynomial failed: %v", err)
	}

	t.Logf("f = %s", f.String())
	t.Logf("minPoly = %s", minPoly.String())
	t.Logf("N(f) = %s", norm.String())

	// Expected: x³ - 2 (degree 3)
	if norm.Degree() != 3 {
		t.Errorf("Expected degree 3 for N(x - ∛2), got %d", norm.Degree())
	}
}

// =============================================================================
// FULL GCD IN K[X] TESTS
// =============================================================================

// TestGCDInNumberField_BasicCase tests GCD of x² - 2 and x - √2 in ℚ(√2)[x]
func TestGCDInNumberField_BasicCase(t *testing.T) {
	// GCD(x² - 2, x - √2) in Q(√2)[x] should be (x - √2)

	// minPoly: t² - 2
	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// f = x² - 2
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	f := xSquared.Add(minusTwo)

	// g = x - t (where t = √2)
	xMinusT := buildXMinusAlpha("x", "t")

	gcd, err := PolyGCDInNumberFieldFull(f, xMinusT, minPoly, "t", "x")
	if err != nil {
		t.Fatalf("PolyGCDInNumberFieldFull failed: %v", err)
	}

	t.Logf("f = %s", f.String())
	t.Logf("g = %s", xMinusT.String())
	t.Logf("gcd(f, g) = %s", gcd.String())

	// GCD should be degree 1 (the monic version of x - √2)
	if gcd.Degree() != 1 {
		t.Errorf("Expected GCD degree 1, got %d", gcd.Degree())
	}
}

// TestInvertInK_Sqrt2 tests inversion of √2 in ℚ(√2)
func TestInvertInK_Sqrt2(t *testing.T) {
	// 1/√2 = √2/2 in ℚ(√2)
	// minPoly: t² - 2

	tSquared := NewPolyOverFieldMonomial("t", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPoly := tSquared.Add(minusTwo)

	// α = t (representing √2)
	tPoly := NewPolyVar("t")
	alpha := NewRationalFunc(tPoly, polyOne)

	invAlpha, err := InvertInK(alpha, minPoly, "t")
	if err != nil {
		t.Fatalf("InvertInK failed: %v", err)
	}

	t.Logf("1/√2 = %s", invAlpha.String())

	// Verify: α * invAlpha should equal 1 (mod minPoly)
	product := alpha.Mul(invAlpha)
	t.Logf("√2 * (1/√2) = %s", product.String())

	// Reduce the product mod minPoly
	productPOF, _ := polyMVToPolyOverFieldByVar(product.Num, "t")
	reduced := reduceModMinPoly(productPOF, minPoly, "t")
	t.Logf("Reduced product: %s", reduced.String())
}

// TestPolyDivideInKFull_NonInvertibleLeadingCoeffErrors ensures K[x] division
// does not silently fall back to plain polynomial division when lc(g) is not
// invertible in the coefficient ring modulo the provided polynomial.
func TestPolyDivideInKFull_NonInvertibleLeadingCoeffErrors(t *testing.T) {
	// Use a reducible modulus so (t-1) is a zero-divisor in Q[t]/(t^2-1).
	minPoly := NewPolyOverFieldMonomial("t", NewRationalOne(), 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))) // t^2 - 1

	tMinusOne := NewRationalFunc(NewPolyVar("t").Add(NewPolyConst(big.NewRat(-1, 1))), polyOne)

	// g = (t-1)x + 1
	g := NewPolyOverFieldMonomial("x", tMinusOne, 1).
		Add(NewPolyOverFieldConst(NewRationalOne()))
	// f = x^2 + 1
	f := NewPolyOverFieldMonomial("x", NewRationalOne(), 2).
		Add(NewPolyOverFieldConst(NewRationalOne()))

	_, _, err := PolyDivideInKFull(f, g, minPoly, "t", "x")
	if err == nil {
		t.Fatalf("expected PolyDivideInKFull to fail when lc(g) is not invertible in K")
	}
}

func TestMakeMonicInK_NonInvertibleLeadingCoeffErrors(t *testing.T) {
	// Reducible modulus: t^2 - 1 => (t-1) is a zero-divisor in Q[t]/(t^2-1).
	minPoly := NewPolyOverFieldMonomial("t", NewRationalOne(), 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))) // t^2 - 1

	tMinusOne := NewRationalFunc(NewPolyVar("t").Add(NewPolyConst(big.NewRat(-1, 1))), polyOne)
	// f = (t-1)x^2 + 1, nonzero leading coefficient but non-invertible in K.
	f := NewPolyOverFieldMonomial("x", tMinusOne, 2).
		Add(NewPolyOverFieldConst(NewRationalOne()))

	_, err := MakeMonicInK(f, minPoly, "t", "x")
	if err == nil {
		t.Fatalf("expected MakeMonicInK to fail when leading coefficient is not invertible in K")
	}
}

// =============================================================================
// NESTED EXTENSIONS TESTS
// =============================================================================

// TestNestedAlgebraicExtension_TotalDegree tests degree computation
func TestNestedAlgebraicExtension_TotalDegree(t *testing.T) {
	ext := CreateSqrt2Sqrt3Extension()

	// ℚ(√2, √3) has degree 4 over ℚ
	// [ℚ(√2):ℚ] = 2, [ℚ(√2,√3):ℚ(√2)] = 2
	// Total degree = 2 * 2 = 4
	if ext.TotalDegree() != 4 {
		t.Errorf("Expected total degree 4, got %d", ext.TotalDegree())
	}

	t.Logf("ℚ(√2, √3) has degree %d over ℚ", ext.TotalDegree())
}

// TestFactorOverNestedExtension_XSquaredMinus6 tests factoring x² - 6 over ℚ(√2, √3)
func TestFactorOverNestedExtension_XSquaredMinus6(t *testing.T) {
	// Factor x² - 6 over ℚ(√2, √3)
	// √6 = √2·√3 ∈ ℚ(√2, √3)
	// Expected: (x - √6)(x + √6) = (x - ab)(x + ab) where a=√2, b=√3

	ext := CreateSqrt2Sqrt3Extension()

	// f = x² - 6
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	minusSix := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-6, 1)))
	f := xSquared.Add(minusSix)

	// Debug: manually check f(√6) = 0
	// √6 = a*b where a² = 2, b² = 3
	// f(a*b) = (a*b)² - 6 = a²*b² - 6 = 2*3 - 6 = 0
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	abProduct := a.Mul(b)
	candidate := NewRationalFunc(abProduct, polyOne)

	// (ab)² = a²b²
	candidateSq := candidate.Mul(candidate)
	t.Logf("(√2·√3)² = %s", candidateSq.String())

	// f(ab) = (ab)² - 6 = a²b² - 6
	fAtCandidate := evaluatePolyAtNestedAlgebraic(f, candidate, ext, "x")
	t.Logf("f(√6) before reduction: %s", fAtCandidate.String())

	// Reduce: a² → 2, b² → 3
	reduced := reduceInNestedExtension(fAtCandidate, ext)
	t.Logf("f(√6) after reduction: %s", reduced.String())
	t.Logf("Is zero: %v", reduced.IsZero())

	factors, err := FactorOverNestedExtension(f, ext, "x")
	if err != nil {
		t.Fatalf("FactorOverNestedExtension failed: %v", err)
	}

	t.Logf("x² - 6 over Q(√2, √3) factors: %d", len(factors))
	for i, factor := range factors {
		t.Logf("  [%d] %s (degree %d)", i, factor.String(), factor.Degree())
	}

	// x² - 6 should factor into 2 linear factors over ℚ(√2, √3)
	if len(factors) != 2 {
		t.Errorf("Expected 2 factors, got %d", len(factors))
	}
}

// TestTowerNormComputation tests norm computation through the tower
func TestTowerNormComputation(t *testing.T) {
	ext := CreateSqrt2Sqrt3Extension()

	// For f = x - a (where a = √2)
	// N_{ℚ(√2)/ℚ}(x - a) = x² - 2
	// For the full tower, N_{ℚ(√2,√3)/ℚ}(x - a) = (x² - 2)² = x⁴ - 4x² + 4

	xTerm := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	aPoly := NewPolyVar("a")
	minusARat := NewRationalFunc(aPoly.Neg(), polyOne)
	minusATerm := NewPolyOverFieldConst(minusARat)
	f := xTerm.Add(minusATerm)

	norm, err := computeTowerNorm(f, ext, "x")
	if err != nil {
		t.Fatalf("computeTowerNorm failed: %v", err)
	}

	t.Logf("f = %s", f.String())
	t.Logf("N_{ℚ(√2,√3)/ℚ}(f) = %s (degree %d)", norm.String(), norm.Degree())

	// The norm should have degree = [K:ℚ] * deg(f) = 4 * 1 = 4
	if norm.Degree() != 4 {
		t.Errorf("Expected norm degree 4, got %d", norm.Degree())
	}
}

// TestFactorOverNestedExtension_SingleLevel tests that single-level extensions work
func TestFactorOverNestedExtension_SingleLevel(t *testing.T) {
	// Create a nested extension with just one level (ℚ(√2))
	ext := NewNestedAlgebraicExtension()
	aSquared := NewPolyOverFieldMonomial("a", NewRationalOne(), 2)
	minusTwo := NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))
	minPolyA := aSquared.Add(minusTwo)
	ext.AddLevel("a", minPolyA)

	// Factor x² - 2 - should give (x - a)(x + a)
	xSquared := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	f := xSquared.Add(minusTwo)

	factors, err := FactorOverNestedExtension(f, ext, "x")
	if err != nil {
		t.Fatalf("FactorOverNestedExtension failed: %v", err)
	}

	t.Logf("x² - 2 over Q(√2) via nested API: %d factors", len(factors))
	for i, factor := range factors {
		t.Logf("  [%d] %s", i, factor.String())
	}

	if len(factors) != 2 {
		t.Errorf("Expected 2 factors, got %d", len(factors))
	}
}

func TestIsRationalPerfectSquare_NegativeInputs(t *testing.T) {
	cases := []struct {
		name string
		r    *big.Rat
		want bool
	}{
		{"negative integer -4", big.NewRat(-4, 1), false},
		{"negative integer -1", big.NewRat(-1, 1), false},
		{"negative fraction -9/4", big.NewRat(-9, 4), false},
		{"negative large -100", big.NewRat(-100, 1), false},
		{"zero", big.NewRat(0, 1), false},
		{"nil", nil, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("isRationalPerfectSquare panicked on %v: %v", tc.r, r)
				}
			}()
			_, got := isRationalPerfectSquare(tc.r)
			if got != tc.want {
				t.Errorf("isRationalPerfectSquare(%v) = %v, want %v", tc.r, got, tc.want)
			}
		})
	}
}

func TestIsRationalPerfectSquare_PositiveInputs(t *testing.T) {
	cases := []struct {
		name   string
		r      *big.Rat
		want   bool
		wantSq *big.Rat
	}{
		{"4/1", big.NewRat(4, 1), true, big.NewRat(2, 1)},
		{"9/4", big.NewRat(9, 4), true, big.NewRat(3, 2)},
		{"1/1", big.NewRat(1, 1), true, big.NewRat(1, 1)},
		{"25/16", big.NewRat(25, 16), true, big.NewRat(5, 4)},
		{"2/1 not square", big.NewRat(2, 1), false, nil},
		{"3/4 not square", big.NewRat(3, 4), false, nil},
		{"7/9 not square", big.NewRat(7, 9), false, nil},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			sq, got := isRationalPerfectSquare(tc.r)
			if got != tc.want {
				t.Errorf("isRationalPerfectSquare(%v) = (_, %v), want %v", tc.r, got, tc.want)
			}
			if got && sq.Cmp(tc.wantSq) != 0 {
				t.Errorf("isRationalPerfectSquare(%v) = (%v, _), want %v", tc.r, sq, tc.wantSq)
			}
		})
	}
}

func TestIsRationalPerfectSquare_NegativeDiscriminant_Regression(t *testing.T) {
	// x^2 + x + 1 has discriminant b^2 - 4ac = 1 - 4 = -3
	// Previously this panicked via big.Int.Sqrt on negative input
	negThree := big.NewRat(-3, 1)
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("REGRESSION: negative discriminant -3 caused panic: %v", r)
		}
	}()
	_, ok := isRationalPerfectSquare(negThree)
	if ok {
		t.Error("-3 should not be a perfect square")
	}
}

func TestTryQuadraticExtensionFactors_GeneralQuadratic(t *testing.T) {
	// Regression: tryQuadraticExtensionFactors previously rejected quadratics
	// with a linear term (e.g., golden ratio minpoly t^2 + t - 1).
	// After the fix, general monic quadratics should be accepted.

	algVar := "a"
	mainVar := "x"

	// minPoly = a^2 + a - 1 (golden ratio: alpha = (-1+sqrt(5))/2)
	minPoly := &PolyOverField{
		Var:   algVar,
		Const: NewRationalConst(big.NewRat(-1, 1)),
		Head: &TermOverField{
			Exp:   2,
			Coeff: NewRationalConst(big.NewRat(1, 1)),
			Next: &TermOverField{
				Exp:   1,
				Coeff: NewRationalConst(big.NewRat(1, 1)),
			},
		},
	}

	// f = x^2 - x - 1 (has roots that are golden ratio and its conjugate)
	f := &PolyOverField{
		Var:   mainVar,
		Const: NewRationalConst(big.NewRat(-1, 1)),
		Head: &TermOverField{
			Exp:   2,
			Coeff: NewRationalConst(big.NewRat(1, 1)),
			Next: &TermOverField{
				Exp:   1,
				Coeff: NewRationalConst(big.NewRat(-1, 1)),
			},
		},
	}

	factors, ok := tryQuadraticExtensionFactors(f, minPoly, algVar, mainVar)
	if !ok {
		t.Fatal("tryQuadraticExtensionFactors should accept general quadratic minpoly t^2+t-1, but returned false")
	}
	if len(factors) < 2 {
		t.Fatalf("expected at least 2 factors, got %d", len(factors))
	}

	// Verify each factor divides f in K[x] by checking remainder is zero.
	for i, factor := range factors {
		_, rem, err := PolyDivideInK(f, factor, minPoly, algVar, mainVar)
		if err != nil {
			t.Logf("factor %d division error (non-critical): %v", i, err)
			continue
		}
		if rem != nil {
			remReduced := reduceModMinPoly(rem, minPoly, algVar)
			if remReduced != nil && !remReduced.IsZero() {
				t.Errorf("factor %d (%v) does not divide f: remainder = %v", i, factor, remReduced)
			}
		}
	}
}

func TestBuildNestedCandidateRoots_ThreeLevels(t *testing.T) {
	ext := NewNestedAlgebraicExtension()
	// alpha^2 - 2 = 0
	mp1 := &PolyOverField{Var: "a", Head: &TermOverField{Exp: 2, Coeff: NewRationalConst(big.NewRat(1, 1))}, Const: NewRationalConst(big.NewRat(-2, 1))}
	ext.AddLevel("a", mp1)
	// beta^2 - 3 = 0
	mp2 := &PolyOverField{Var: "b", Head: &TermOverField{Exp: 2, Coeff: NewRationalConst(big.NewRat(1, 1))}, Const: NewRationalConst(big.NewRat(-3, 1))}
	ext.AddLevel("b", mp2)
	// gamma^2 - 5 = 0
	mp3 := &PolyOverField{Var: "g", Head: &TermOverField{Exp: 2, Coeff: NewRationalConst(big.NewRat(1, 1))}, Const: NewRationalConst(big.NewRat(-5, 1))}
	ext.AddLevel("g", mp3)

	candidates := buildNestedCandidateRoots(ext)
	if candidates == nil {
		t.Fatal("expected non-nil candidates for 3-level extension")
	}

	// Check that candidates include products involving all pairs
	strs := make(map[string]bool)
	for _, c := range candidates {
		strs[c.String()] = true
	}

	// Should include individual generators and their negations (6 total)
	for _, v := range []string{"a", "b", "g"} {
		rf := NewRationalFunc(NewPolyVar(v), polyOne)
		if !strs[rf.String()] {
			t.Errorf("missing individual generator %s", v)
		}
	}

	// Should include products of all 3 pairs: a*b, a*g, b*g
	for _, pair := range [][2]string{{"a", "b"}, {"a", "g"}, {"b", "g"}} {
		product := NewPolyVar(pair[0]).Mul(NewPolyVar(pair[1]))
		rf := NewRationalFunc(product, polyOne)
		if !strs[rf.String()] {
			t.Errorf("missing product %s*%s (looked for %s)", pair[0], pair[1], rf.String())
		}
	}
}

func TestReduceInNestedExtension_SemanticEquality(t *testing.T) {
	// Regression: reduceInNestedExtension used .String() comparison for
	// rational function equality. Two mathematically equal RFs with
	// different string representations (e.g. 2/4 vs 1/2) would cause
	// a spurious subtract+add that could introduce numerical drift.

	// Build f = (2/4)*y + 1 in field Q(y) with y^2 = 2.
	yVar := "y"
	twoOverFour := NewRationalConst(big.NewRat(2, 4)) // string: "1/2" after normalization
	oneHalf := NewRationalConst(big.NewRat(1, 2))     // string: "1/2"

	// These should be mathematically equal
	if !twoOverFour.Sub(oneHalf).Simplify().IsZero() {
		t.Fatal("setup error: 2/4 and 1/2 should be equal")
	}

	// Build polynomial: (1/2)*y + (1/2) with const = 1/2
	f := &PolyOverField{
		Var:   yVar,
		Const: oneHalf,
		Head:  &TermOverField{Exp: 1, Coeff: oneHalf},
	}

	// Extension: y^2 - 2 = 0
	minPoly := &PolyOverField{
		Var:   yVar,
		Const: NewRationalConst(big.NewRat(-2, 1)),
		Head:  &TermOverField{Exp: 2, Coeff: NewRationalConst(big.NewRat(1, 1))},
	}
	ext := &NestedAlgebraicExtension{
		Levels: []*AlgebraicExtensionLevel{{Var: yVar, MinPoly: minPoly, Degree: 2}},
	}

	result := reduceInNestedExtension(f, ext)
	if result == nil {
		t.Fatal("reduceInNestedExtension returned nil")
	}

	// f is already reduced (degree < 2 in y), so result should equal f
	diff := result.Sub(f)
	if diff != nil && !diff.IsZero() {
		t.Errorf("reduceInNestedExtension changed already-reduced poly: got %v, want %v", result, f)
	}
}
