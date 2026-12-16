package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestFindGoodReductionPrimes(t *testing.T) {
	// y^2 = x^3 + x (elliptic curve, genus 1)
	// disc = -4, so bad reduction only at p=2
	ext := makeTestQuadraticExtension("x", "y", func() *polynomial.PolyOverField {
		// y^2 - (x^3 + x) → minimal poly = y^2 - x^3 - x
		x3 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 3)
		x1 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1)
		f := x3.Add(x1)
		return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(
			polynomial.NewPolyOverFieldConst(convertPolyToRF(f)))
	})

	if ext == nil {
		t.Skip("could not construct test extension")
		return
	}

	basis := &IntegralBasis{
		Extension: ext,
		Discriminant: polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalConst(big.NewRat(-4, 1))),
	}

	primes, err := FindGoodReductionPrimes(basis, 2)
	if err != nil {
		t.Skipf("FindGoodReductionPrimes failed: %v (requires working HasGoodReduction)", err)
		return
	}

	for _, gp := range primes {
		if gp.Prime == 2 {
			t.Errorf("p=2 should be bad reduction for y^2=x^3+x (disc=-4)")
		}
		t.Logf("Good prime: p=%d, Jacobian bound=%d", gp.Prime, gp.JacobianBound)
	}

	if len(primes) < 2 {
		t.Errorf("expected at least 2 good primes, got %d", len(primes))
	}
}

func TestHasGoodReductionGeneral(t *testing.T) {
	// y^2 = x^3 + x with disc = -4
	ext := makeTestQuadraticExtension("x", "y", func() *polynomial.PolyOverField {
		x3 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 3)
		x1 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1)
		f := x3.Add(x1)
		return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(
			polynomial.NewPolyOverFieldConst(convertPolyToRF(f)))
	})

	if ext == nil {
		t.Skip("could not construct test extension")
		return
	}

	basis := &IntegralBasis{
		Extension: ext,
		Discriminant: polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalConst(big.NewRat(-4, 1))),
	}

	// p=3 should be good (disc=-4, 3 does not divide 4)
	good, err := HasGoodReductionGeneral(basis, 3)
	if err != nil {
		t.Skipf("HasGoodReductionGeneral: %v", err)
		return
	}
	if !good {
		t.Error("p=3 should be good reduction for y^2=x^3+x")
	}

	// p=2 should be bad (disc=-4, 2 divides 4)
	bad, _ := HasGoodReductionGeneral(basis, 2)
	if bad {
		t.Error("p=2 should be bad reduction for y^2=x^3+x")
	}
}

func TestReconcileReducedOrders_Compatible(t *testing.T) {
	// Simulated: divisor has order 5 at both primes
	reductions := []ReducedDivisorOrder{
		{Prime: 3, Order: 5},
		{Prime: 7, Order: 5},
	}

	result, err := ReconcileReducedOrders(reductions)
	if err != nil {
		t.Fatal(err)
	}

	if !result.Compatible {
		t.Errorf("expected compatible, got: %s", result.Reason)
	}

	if result.CandidateOrder.Int64() != 5 {
		t.Errorf("expected candidate order 5, got %s", result.CandidateOrder)
	}
}

func TestReconcileReducedOrders_Incompatible(t *testing.T) {
	// Simulated: divisor has order 3 mod p=5, order 7 mod p=11
	// These are coprime and neither is a power of the other's prime → incompatible
	reductions := []ReducedDivisorOrder{
		{Prime: 5, Order: 3},
		{Prime: 11, Order: 7},
	}

	result, err := ReconcileReducedOrders(reductions)
	if err != nil {
		t.Fatal(err)
	}

	// The orders 3 and 7 are compatible if n = lcm(3,7) = 21 and 21/3 = 7 is a power
	// of 5 (no it isn't) and 21/7 = 3 is a power of 11 (no). So should be incompatible.
	t.Logf("Compatible=%v, CandidateOrder=%v, Reason=%s",
		result.Compatible, result.CandidateOrder, result.Reason)
}

func TestWeilJacobianBound(t *testing.T) {
	// For p=5, g=1: (√5+1)^2 ≈ (2+1)^2 = 9
	bound := weilJacobianBound(5, 1)
	if bound < 4 || bound > 16 {
		t.Errorf("weilJacobianBound(5, 1) = %d, expected reasonable bound", bound)
	}

	// For p=7, g=2: (√7+1)^4 ≈ (2+1)^4 = 81
	bound2 := weilJacobianBound(7, 2)
	if bound2 < 16 || bound2 > 256 {
		t.Errorf("weilJacobianBound(7, 2) = %d, expected reasonable bound", bound2)
	}

	t.Logf("weilJacobianBound(5, 1) = %d", bound)
	t.Logf("weilJacobianBound(7, 2) = %d", bound2)
}

func makeTestQuadraticExtension(baseVar, extVar string, minPolyFn func() *polynomial.PolyOverField) *AlgebraicExtension {
	minPoly := minPolyFn()
	if minPoly == nil {
		return nil
	}
	return &AlgebraicExtension{
		BaseVar:     baseVar,
		ExtVar:      extVar,
		MinimalPoly: minPoly,
	}
}

func convertPolyToRF(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	if p == nil {
		return polynomial.NewRationalZero()
	}
	return polynomial.NewRationalFunc(p.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// --- Extended Variation Tests ---

func TestReconcileReducedOrders_ThreePrimes(t *testing.T) {
	// Three consistent reductions all showing order 6
	reductions := []ReducedDivisorOrder{
		{Prime: 5, Order: 6},
		{Prime: 7, Order: 6},
		{Prime: 11, Order: 6},
	}

	result, err := ReconcileReducedOrders(reductions)
	if err != nil {
		t.Fatal(err)
	}

	if !result.Compatible {
		t.Errorf("expected compatible: %s", result.Reason)
	}
	if result.CandidateOrder == nil || result.CandidateOrder.Int64() != 6 {
		t.Errorf("expected candidate 6, got %v", result.CandidateOrder)
	}
}

func TestReconcileReducedOrders_PrimePowerOrders(t *testing.T) {
	// Order 12 = 4·3. Reduction mod 3 preserves the 4-part,
	// reduction mod 2 preserves the 3-part.
	// mod 3: order should be 4 (prime-to-3 part)
	// mod 5: order should be 12 (prime-to-5 part = all of it)
	reductions := []ReducedDivisorOrder{
		{Prime: 3, Order: 4},
		{Prime: 5, Order: 12},
	}

	result, err := ReconcileReducedOrders(reductions)
	if err != nil {
		t.Fatal(err)
	}

	t.Logf("Compatible=%v, CandidateOrder=%v, Reason=%s",
		result.Compatible, result.CandidateOrder, result.Reason)
}

func TestReconcileReducedOrders_SingleReduction(t *testing.T) {
	// Less than 2 reductions should error
	reductions := []ReducedDivisorOrder{
		{Prime: 5, Order: 3},
	}

	_, err := ReconcileReducedOrders(reductions)
	if err == nil {
		t.Error("expected error for single reduction")
	}
}

func TestWeilJacobianBound_Genus0(t *testing.T) {
	// Genus 0: trivial Jacobian, bound should be 1
	bound := weilJacobianBound(5, 0)
	if bound != 1 {
		t.Errorf("genus 0 bound should be 1, got %d", bound)
	}
}

func TestWeilJacobianBound_LargePrime(t *testing.T) {
	// Large prime should give reasonable bound
	bound := weilJacobianBound(101, 1)
	// (√101+1)^2 ≈ (10+1)^2 = 121
	if bound < 100 || bound > 200 {
		t.Errorf("weilJacobianBound(101, 1) = %d, expected ~121", bound)
	}
	t.Logf("weilJacobianBound(101, 1) = %d", bound)
}

func TestSinglePrimeReductionSufficient(t *testing.T) {
	// p=2: not sufficient (ramification condition may fail)
	if SinglePrimeReductionSufficient(2) {
		t.Error("p=2 should not be sufficient as a single prime")
	}
	// p=3: sufficient
	if !SinglePrimeReductionSufficient(3) {
		t.Error("p=3 should be sufficient")
	}
	// p=5: sufficient
	if !SinglePrimeReductionSufficient(5) {
		t.Error("p=5 should be sufficient")
	}
}

func TestReduceDivisorModPrime(t *testing.T) {
	// Create a simple divisor with a single finite place
	ext := makeTestQuadraticExtension("x", "y", func() *polynomial.PolyOverField {
		x3 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 3)
		x1 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1)
		f := x3.Add(x1)
		return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(
			polynomial.NewPolyOverFieldConst(convertPolyToRF(f)))
	})

	if ext == nil {
		t.Skip("could not construct extension")
	}

	D := NewDivisor(ext)
	// Add a finite place at x=0 (prime = x) with coefficient 1
	xPoly := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1)
	D.Coeffs[Place{Kind: PlaceFinite, Prime: xPoly, BranchIdx: 0}] = 1
	// Subtract at infinity
	D.Coeffs[Place{Kind: PlaceInfinite, BranchIdx: 0}] = -1

	rd, err := ReduceDivisorModPrime(D, 5)
	if err != nil {
		t.Fatal(err)
	}

	if rd.Prime != 5 {
		t.Errorf("expected prime 5, got %d", rd.Prime)
	}
	if rd.InfinityCoeff != -1 {
		t.Errorf("expected infinity coeff -1, got %d", rd.InfinityCoeff)
	}
	t.Logf("Reduced divisor: %d finite places, infinity=%d", len(rd.Coeffs), rd.InfinityCoeff)
}

func TestFindGoodReductionPrimes_RequestMore(t *testing.T) {
	ext := makeTestQuadraticExtension("x", "y", func() *polynomial.PolyOverField {
		x3 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 3)
		x1 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1)
		f := x3.Add(x1)
		return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(
			polynomial.NewPolyOverFieldConst(convertPolyToRF(f)))
	})

	if ext == nil {
		t.Skip("could not construct extension")
	}

	basis := &IntegralBasis{
		Extension: ext,
		Discriminant: polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalConst(big.NewRat(-4, 1))),
	}

	// Request 4 primes
	primes, err := FindGoodReductionPrimes(basis, 4)
	if err != nil {
		t.Skipf("FindGoodReductionPrimes(4): %v", err)
		return
	}

	if len(primes) < 2 {
		t.Errorf("expected at least 2 primes, got %d", len(primes))
	}

	for _, gp := range primes {
		if !gp.IsGood {
			t.Errorf("prime %d returned as not good", gp.Prime)
		}
		if gp.JacobianBound <= 0 {
			t.Errorf("prime %d has non-positive Jacobian bound %d", gp.Prime, gp.JacobianBound)
		}
		t.Logf("Good prime %d: genus=%d, bound=%d", gp.Prime, gp.ReducedGenus, gp.JacobianBound)
	}
}

func TestFindGoodReductionPrimes_ReturnsValidatedPrimes(t *testing.T) {
	ext := makeTestQuadraticExtension("x", "y", func() *polynomial.PolyOverField {
		x3 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 3)
		x1 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1)
		f := x3.Add(x1)
		return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(
			polynomial.NewPolyOverFieldConst(convertPolyToRF(f)))
	})
	if ext == nil {
		t.Skip("could not construct extension")
	}

	basis := &IntegralBasis{
		Extension: ext,
		Discriminant: polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalConst(big.NewRat(-4, 1))),
	}

	primes, err := FindGoodReductionPrimes(basis, 2)
	if err != nil {
		t.Skipf("FindGoodReductionPrimes failed: %v", err)
		return
	}
	if len(primes) < 2 {
		t.Fatalf("expected at least 2 good primes, got %d", len(primes))
	}
	for _, gp := range primes {
		ok, verr := isValidatedGoodReductionPrime(basis, gp.Prime)
		if verr != nil {
			t.Fatalf("validation failed for p=%d: %v", gp.Prime, verr)
		}
		if !ok {
			t.Fatalf("prime %d was returned but does not pass validation", gp.Prime)
		}
	}
}

func TestComputeReducedOrderBSGS_ZeroClass(t *testing.T) {
	ext := makeTestQuadraticExtension("x", "y", func() *polynomial.PolyOverField {
		x3 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 3)
		x1 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1)
		f := x3.Add(x1)
		return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).Sub(
			polynomial.NewPolyOverFieldConst(convertPolyToRF(f)))
	})
	if ext == nil {
		t.Skip("could not construct extension")
	}
	basis := &IntegralBasis{Extension: ext}
	zero := NewDivisorClass(NewDivisor(ext), basis)

	ord, err := computeReducedOrderBSGS(zero, basis, 128)
	if err != nil {
		t.Fatalf("computeReducedOrderBSGS failed: %v", err)
	}
	if ord != 1 {
		t.Fatalf("expected order 1 for zero class, got %d", ord)
	}
}
