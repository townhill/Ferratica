package polynomial

import (
	"fmt"
	"math/big"
	"testing"
)

func TestFactorUnivariateQ(t *testing.T) {
	// Case 1: x^2 - 1 = (x-1)(x+1)
	p1 := NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(1, 1)), 2)
	p1 = p1.Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	factors, err := FactorUnivariateQ(p1)
	if err != nil {
		t.Fatalf("FactorUnivariateQ failed: %v", err)
	}

	fmt.Printf("Factors of x^2 - 1: %d\n", len(factors))
	for _, f := range factors {
		fmt.Printf("  %v\n", polyToString(f))
	}

	if len(factors) != 2 {
		t.Errorf("Expected 2 factors for x^2 - 1, got %d", len(factors))
	}

	// Case 2: x^2 + 1 (Irreducible over Q)
	p2 := NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(1, 1)), 2)
	p2 = p2.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	factors2, err := FactorUnivariateQ(p2)
	if err != nil {
		t.Fatalf("FactorUnivariateQ failed: %v", err)
	}

	fmt.Printf("Factors of x^2 + 1: %d\n", len(factors2))
	for _, f := range factors2 {
		fmt.Printf("  %v\n", polyToString(f))
	}

	if len(factors2) != 1 {
		t.Errorf("Expected 1 factor for x^2 + 1, got %d", len(factors2))
	}

	// Case 3: (x^2 + 1)(x - 3) = x^3 - 3x^2 + x - 3
	p3 := p2.Mul(NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(1, 1)), 1).Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))))

	factors3, err := FactorUnivariateQ(p3)
	if err != nil {
		t.Fatalf("FactorUnivariateQ failed: %v", err)
	}

	fmt.Printf("Factors of (x^2 + 1)(x - 3): %d\n", len(factors3))
	for _, f := range factors3 {
		fmt.Printf("  %v\n", polyToString(f))
	}

	if len(factors3) != 2 {
		t.Errorf("Expected 2 factors for (x^2 + 1)(x - 3), got %d", len(factors3))
	}

	// Case 4: 1/2 x^2 - 1/2 = 1/2 (x-1)(x+1)
	half := big.NewRat(1, 2)
	p4 := NewPolyOverFieldMonomial("x", NewRationalConst(half), 2)
	p4 = p4.Sub(NewPolyOverFieldConst(NewRationalConst(half)))

	factors4, err := FactorUnivariateQ(p4)
	if err != nil {
		t.Fatalf("FactorUnivariateQ failed: %v", err)
	}

	fmt.Printf("Factors of 1/2 x^2 - 1/2: %d\n", len(factors4))
	for _, f := range factors4 {
		fmt.Printf("  %v\n", polyToString(f))
	}

	if len(factors4) < 2 {
		t.Errorf("Expected at least 2 factors for 1/2 x^2 - 1/2, got %d", len(factors4))
	}

	// Case 5: Large Prime Fallback
	// Construct a polynomial where lc is product of all small primes in the list.
	// primes := []int64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
	// Product is very large.
	// Let's just pick a few to make it divisible by them, or just use a known prime not in the list as lc?
	// No, the condition is lc % p == 0. So if lc is a multiple of p, we skip p.
	// To force skipping ALL primes in the list, lc must be divisible by ALL of them.
	// That's a huge number.
	// Alternatively, we can just check if it works for a prime NOT in the list?
	// But the function iterates through the list.
	// To verify the fallback, we MUST exhaust the list.
	// Product of primes up to 53 is huge.
	// Let's construct lc as product of primes.

	primes := []int64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
	lcVal := big.NewInt(1)
	for _, p := range primes {
		lcVal.Mul(lcVal, big.NewInt(p))
	}

	// Poly: lc * x^2 - lc
	// This is lc * (x^2 - 1) = lc * (x-1)(x+1)
	// It should be factorable.
	// The chooseGoodPrime will skip all primes in the list because lc % p == 0.
	// It should find the next prime (59) or similar.

	p5 := NewPolyOverFieldMonomial("x", NewRationalConst(new(big.Rat).SetInt(lcVal)), 2)
	p5 = p5.Sub(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).SetInt(lcVal))))

	factors5, err := FactorUnivariateQ(p5)
	if err != nil {
		t.Fatalf("FactorUnivariateQ failed for large lc: %v", err)
	}

	fmt.Printf("Factors of large lc poly: %d\n", len(factors5))
	for _, f := range factors5 {
		fmt.Printf("  %v\n", polyToString(f))
	}

	if len(factors5) != 3 {
		t.Errorf("Expected 3 factors for large lc poly, got %d", len(factors5))
	}
}

func TestFactorUnivariateQ_CoefficientFieldQuadraticSplit(t *testing.T) {
	p, err := parseStandalonePoly("x^2 - a^2", "x")
	if err != nil {
		t.Fatalf("parseStandalonePoly failed: %v", err)
	}

	factors, err := FactorUnivariateQ(p)
	if err != nil {
		t.Fatalf("FactorUnivariateQ failed: %v", err)
	}
	if len(factors) != 2 {
		t.Fatalf("expected 2 linear factors for x^2-a^2, got %d", len(factors))
	}

	product := NewPolyOverFieldConst(rationalOne)
	for _, factor := range factors {
		product = product.Mul(factor)
	}
	if !product.Sub(p).IsZero() {
		t.Fatalf("factor reconstruction mismatch: got=%v want=%v", product, p)
	}
}

func polyToString(p *PolyOverField) string {
	if p.IsZero() {
		return "0"
	}
	return fmt.Sprintf("deg=%d", p.Degree())
}

func TestMaybeNormalizePerfectPowerBinomial_AllowsNegativeOddDegree(t *testing.T) {
	// Regression: odd-degree binomials with negative leading coefficient should be
	// normalized (e.g. 1 - 3^3*z^3 -> 1 - w^3 with w=3z). This shows up in
	// Rothstein–Trager resultants for ∫ 1/(x^n+1) dx when n is odd.

	coeffs := make([]*big.Int, 4)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
	}
	coeffs[0] = big.NewInt(1)
	coeffs[3] = big.NewInt(-27) // -3^3
	f := &PolyInt{Coeffs: coeffs}

	normalized, scale, ok := maybeNormalizePerfectPowerBinomial(f, NoOpTracer{})
	if !ok {
		t.Fatalf("expected normalization to succeed for 1-27*z^3")
	}
	if scale == nil || scale.Cmp(big.NewInt(3)) != 0 {
		t.Fatalf("expected scale=3, got %v", scale)
	}
	if normalized == nil || normalized.Degree() != 3 {
		t.Fatalf("expected normalized degree 3, got %v", normalized)
	}
	if normalized.Coeffs[0].Cmp(big.NewInt(1)) != 0 || normalized.Coeffs[3].Cmp(big.NewInt(-1)) != 0 {
		t.Fatalf("expected normalized poly 1 - z^3, got c0=%v lc=%v", normalized.Coeffs[0], normalized.Coeffs[3])
	}

	// Even-degree negative leading coefficient should NOT be normalized.
	coeffs2 := make([]*big.Int, 5)
	for i := range coeffs2 {
		coeffs2[i] = big.NewInt(0)
	}
	coeffs2[0] = big.NewInt(1)
	coeffs2[4] = big.NewInt(-16) // -(2^4), but 4 is even => no integer 4th root with negative sign
	f2 := &PolyInt{Coeffs: coeffs2}

	_, _, ok2 := maybeNormalizePerfectPowerBinomial(f2, NoOpTracer{})
	if ok2 {
		t.Fatalf("expected normalization to fail for 1-16*z^4 (even degree, negative lc)")
	}
}
