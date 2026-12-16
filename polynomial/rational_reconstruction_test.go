package polynomial

import (
	"testing"
)

func TestRationalFunctionReconstruction_Solvable(t *testing.T) {
	x := "x"
	m := polyFromIntCoeffs(x, 1, 5, 1, 1, 0, 0, 0, 1) // x^5 + x + 1
	rWant := polyFromIntCoeffs(x, 1, 1, 2)            // x + 2
	tWant := polyFromIntCoeffs(x, 1, 2, 1, 0, 1)      // x^2 + 1

	invT, err := modularInversePoly(tWant, m)
	if err != nil {
		t.Fatalf("modular inverse setup failed: %v", err)
	}
	_, g, err := PolyDivide(rWant.Mul(invT), m)
	if err != nil {
		t.Fatalf("mod reduction setup failed: %v", err)
	}

	res, err := RationalFunctionReconstruction(g, m, 2)
	if err != nil {
		t.Fatalf("reconstruction failed: %v", err)
	}
	if !res.Solvable {
		t.Fatalf("expected solvable reconstruction; candidate=%s/%s", res.CandidateNumerator, res.CandidateDenominator)
	}
	if res.Denominator == nil || !res.Denominator.LeadingCoeff().IsOne() {
		t.Fatalf("expected canonical monic denominator, got %v", res.Denominator)
	}
	if res.Numerator.Degree() >= 2 {
		t.Fatalf("numerator degree bound violated: deg=%d", res.Numerator.Degree())
	}
	if res.Denominator.Degree() > m.Degree()-2 {
		t.Fatalf("denominator degree bound violated: deg=%d", res.Denominator.Degree())
	}

	// Verify congruence r - t*g ≡ 0 (mod m).
	_, rem, err := PolyDivide(res.Numerator.Sub(res.Denominator.Mul(g)), m)
	if err != nil {
		t.Fatalf("congruence verification failed: %v", err)
	}
	if !rem.IsZero() {
		t.Fatalf("reconstruction congruence failed, remainder=%s", rem)
	}
}

func TestRationalFunctionReconstruction_Unsolvable(t *testing.T) {
	// For k=0 we require deg(r)<0, hence r=0. If g != 0 mod m and gcd(t,m)=1,
	// then t*g ≡ 0 (mod m) is impossible.
	x := "x"
	m := polyFromIntCoeffs(x, 1, 3, 1, 0, -1, 0) // x^3 - x
	g := polyFromIntCoeffs(x, 1, 1, 1)           // x

	res, err := RationalFunctionReconstruction(g, m, 0)
	if err != nil {
		t.Fatalf("reconstruction failed: %v", err)
	}
	if res.Solvable {
		t.Fatalf("expected unsolvable reconstruction, got %s/%s", res.Numerator, res.Denominator)
	}
	if res.CandidateNumerator == nil || res.CandidateDenominator == nil {
		t.Fatalf("expected candidate certificate for unsolvable case")
	}
}

func TestRationalFunctionReconstruction_BadK(t *testing.T) {
	x := "x"
	m := polyFromIntCoeffs(x, 1, 3, 1, 0, 1)
	g := polyFromIntCoeffs(x, 1, 1, 1)
	if _, err := RationalFunctionReconstruction(g, m, 7); err == nil {
		t.Fatalf("expected out-of-range k error")
	}
}
