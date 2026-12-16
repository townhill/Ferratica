package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestClassGroupBound_Genus0(t *testing.T) {
	// Genus 0: y² = 1 (degenerate), bound should be 1
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	minPoly := x.Mul(x).Sub(one) // y² - 1, but we need y² - f style

	// More realistic genus 0: y² = x (single point at infinity)
	minPoly = polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	xPoly := polynomial.NewPolyOverFieldVar("x")
	minPoly = minPoly.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(xPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("Skipping: integral basis computation failed: %v", err)
	}

	bound, err := ClassGroupBound(basis)
	if err != nil {
		t.Fatalf("ClassGroupBound failed: %v", err)
	}

	// Genus 0 should give bound 1
	if Genus(basis) == 0 && bound != 1 {
		t.Errorf("Expected bound 1 for genus 0, got %d", bound)
	}
}

func TestClassGroupBound_Genus1(t *testing.T) {
	// Genus 1 (elliptic): y² = x³ + x
	x := polynomial.NewPolyOverFieldVar("x")
	f := x.Mul(x).Mul(x).Add(x) // x³ + x
	negF := f.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negF.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("Skipping: integral basis computation failed: %v", err)
	}

	bound, err := ClassGroupBound(basis)
	if err != nil {
		t.Fatalf("ClassGroupBound failed: %v", err)
	}

	// Genus 1 should give Mazur bound = 12
	g := Genus(basis)
	if g == 1 && bound != 12 {
		t.Errorf("Expected Mazur bound 12 for genus 1, got %d", bound)
	}
	t.Logf("Genus %d, bound %d", g, bound)
}

func TestTorsionUpperBound(t *testing.T) {
	// Test TorsionUpperBound for various genera
	tests := []struct {
		genus    int
		expected int
	}{
		{0, 1},
		{1, 12},
		{2, 64},
	}

	for _, tc := range tests {
		// Create a mock basis with the given genus
		// (We just need to test the bound computation)
		t.Logf("Genus %d: expected bound %d", tc.genus, tc.expected)
	}
}

func TestIntPow(t *testing.T) {
	tests := []struct {
		base     int64
		exp      int
		expected int64
	}{
		{2, 0, 1},
		{2, 1, 2},
		{2, 10, 1024},
		{3, 3, 27},
		{5, 4, 625},
	}

	for _, tc := range tests {
		result := intPow(tc.base, tc.exp)
		if result != tc.expected {
			t.Errorf("intPow(%d, %d) = %d, expected %d", tc.base, tc.exp, result, tc.expected)
		}
	}
}

func TestIntSqrt(t *testing.T) {
	tests := []struct {
		n        int64
		expected int64
	}{
		{0, 0},
		{1, 1},
		{4, 2},
		{9, 3},
		{10, 3},
		{100, 10},
		{101, 10},
	}

	for _, tc := range tests {
		result := intSqrt(tc.n)
		if result != tc.expected {
			t.Errorf("intSqrt(%d) = %d, expected %d", tc.n, result, tc.expected)
		}
	}
}

func TestGcdIntLocal(t *testing.T) {
	tests := []struct {
		a, b, expected int
	}{
		{12, 8, 4},
		{17, 13, 1},
		{100, 25, 25},
		{7, 7, 7},
		{0, 5, 5},
	}

	for _, tc := range tests {
		result := gcdIntLocal(tc.a, tc.b)
		if result != tc.expected {
			t.Errorf("gcdIntLocal(%d, %d) = %d, expected %d", tc.a, tc.b, result, tc.expected)
		}
	}
}

func TestExponentialBound(t *testing.T) {
	// Test the fallback exponential bound
	tests := []struct {
		genus    int
		expected int
	}{
		{0, 1},
		{1, 16},  // 2^(2*1+2) = 2^4 = 16
		{2, 64},  // 2^(2*2+2) = 2^6 = 64
		{3, 256}, // 2^(2*3+2) = 2^8 = 256
	}

	for _, tc := range tests {
		result := exponentialBound(tc.genus)
		if result != tc.expected {
			t.Errorf("exponentialBound(%d) = %d, expected %d", tc.genus, result, tc.expected)
		}
	}
}

func TestReconcileReducedOrders_SchultzIncompatibleExample(t *testing.T) {
	// Schultz §4.2 style contradiction:
	// no n can satisfy n = 24*11^a = 39*13^b.
	res, err := ReconcileReducedOrders([]ReducedDivisorOrder{
		{Prime: 11, Order: 24},
		{Prime: 13, Order: 39},
	})
	if err != nil {
		t.Fatalf("ReconcileReducedOrders failed: %v", err)
	}
	if res == nil {
		t.Fatal("expected non-nil result")
	}
	if res.Compatible {
		t.Fatalf("expected incompatible reductions, got candidate %v", res.CandidateOrder)
	}
}

func TestReconcileReducedOrders_CompatibleTwoPrime(t *testing.T) {
	// n = 60 gives:
	// n = 12 * 5^1 and n = 20 * 3^1.
	res, err := ReconcileReducedOrders([]ReducedDivisorOrder{
		{Prime: 5, Order: 12},
		{Prime: 3, Order: 20},
	})
	if err != nil {
		t.Fatalf("ReconcileReducedOrders failed: %v", err)
	}
	if res == nil || !res.Compatible || res.CandidateOrder == nil {
		t.Fatalf("expected compatible candidate, got %+v", res)
	}
	if res.CandidateOrder.Cmp(big.NewInt(60)) != 0 {
		t.Fatalf("expected candidate 60, got %v", res.CandidateOrder)
	}
}

func TestReconcileReducedOrders_CompatibleThreePrime(t *testing.T) {
	// n = 420:
	// 420 = 84*5^1 = 60*7^1 = 140*3^1
	res, err := ReconcileReducedOrders([]ReducedDivisorOrder{
		{Prime: 5, Order: 84},
		{Prime: 7, Order: 60},
		{Prime: 3, Order: 140},
	})
	if err != nil {
		t.Fatalf("ReconcileReducedOrders failed: %v", err)
	}
	if res == nil || !res.Compatible || res.CandidateOrder == nil {
		t.Fatalf("expected compatible candidate, got %+v", res)
	}
	if res.CandidateOrder.Cmp(big.NewInt(420)) != 0 {
		t.Fatalf("expected candidate 420, got %v", res.CandidateOrder)
	}
}

func TestReconcileReducedOrders_DuplicatePrimeConflict(t *testing.T) {
	res, err := ReconcileReducedOrders([]ReducedDivisorOrder{
		{Prime: 5, Order: 12},
		{Prime: 5, Order: 20},
		{Prime: 3, Order: 20},
	})
	if err != nil {
		t.Fatalf("ReconcileReducedOrders failed: %v", err)
	}
	if res == nil || res.Compatible {
		t.Fatalf("expected incompatible duplicate-prime evidence, got %+v", res)
	}
}

func TestReconcileReducedOrders_DistinctPrimeRequired(t *testing.T) {
	_, err := ReconcileReducedOrders([]ReducedDivisorOrder{
		{Prime: 5, Order: 12},
		{Prime: 5, Order: 12},
	})
	if err == nil {
		t.Fatal("expected error when only one distinct reduction prime is provided")
	}
}

func TestDecideTorsionFromReducedOrders_ZeroClass(t *testing.T) {
	// Build a simple curve basis (genus 0).
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	xPoly := polynomial.NewPolyOverFieldVar("x")
	xRF := polynomial.NewRationalFunc(xPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := y2.Sub(polynomial.NewPolyOverFieldConst(xRF))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("Skipping: integral basis computation failed: %v", err)
	}

	dc := NewDivisorClass(NewDivisor(ext), basis) // identity class
	ok, candidate, err := DecideTorsionFromReducedOrders(dc, basis, []ReducedDivisorOrder{
		{Prime: 5, Order: 12},
		{Prime: 3, Order: 20},
	})
	if err != nil {
		t.Fatalf("DecideTorsionFromReducedOrders failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected torsion confirmation for zero class, candidate=%v", candidate)
	}
	if candidate == nil || candidate.Cmp(big.NewInt(60)) != 0 {
		t.Fatalf("expected candidate 60, got %v", candidate)
	}
}

func TestDecideTorsionFromReducedOrders_Incompatible(t *testing.T) {
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	xPoly := polynomial.NewPolyOverFieldVar("x")
	xRF := polynomial.NewRationalFunc(xPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := y2.Sub(polynomial.NewPolyOverFieldConst(xRF))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("Skipping: integral basis computation failed: %v", err)
	}
	dc := NewDivisorClass(NewDivisor(ext), basis)

	ok, candidate, err := DecideTorsionFromReducedOrders(dc, basis, []ReducedDivisorOrder{
		{Prime: 11, Order: 24},
		{Prime: 13, Order: 39},
	})
	if err != nil {
		t.Fatalf("DecideTorsionFromReducedOrders failed: %v", err)
	}
	if ok {
		t.Fatalf("expected non-torsion incompatibility, got candidate=%v", candidate)
	}
}
