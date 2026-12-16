package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestSubresultantPRS(t *testing.T) {
	// Example from the paper:
	// Let R = Z[t], A = 3tx^2 - t^3 - 4 in R[x]
	// and B = x^2 + t^3x - 9 in R[x].

	// A = (3t)x^2 + 0x + (-t^3 - 4)
	// B = (1)x^2 + (t^3)x + (-9)

	// --- Create Polynomial A ---
	// Coeff for x^2: 3t
	coeffA2 := NewRationalFunc(NewPolyVar("t").Mul(NewPolyConst(big.NewRat(3, 1))), polyOne)
	// Coeff for x^0: -t^3 - 4
	t3 := NewPolyVar("t").Mul(NewPolyVar("t")).Mul(NewPolyVar("t"))
	coeffA0 := NewRationalFunc(t3.Neg().Sub(NewPolyConst(big.NewRat(4, 1))), polyOne)

	termA2 := NewPolyOverFieldMonomial("x", coeffA2, 2)
	termA0 := NewPolyOverFieldConst(coeffA0)
	polyA := termA2.Add(termA0)

	// --- Create Polynomial B ---
	// Coeff for x^2: 1
	coeffB2 := NewRationalConst(big.NewRat(1, 1))
	// Coeff for x^1: t^3
	coeffB1 := NewRationalFunc(t3, polyOne)
	// Coeff for x^0: -9
	coeffB0 := NewRationalConst(big.NewRat(-9, 1))

	termB2 := NewPolyOverFieldMonomial("x", coeffB2, 2)
	termB1 := NewPolyOverFieldMonomial("x", coeffB1, 1)
	termB0 := NewPolyOverFieldConst(coeffB0)
	polyB := termB2.Add(termB1).Add(termB0)

	// The paper shows deg(A)=2, deg(B)=2.
	// Let's swap them to satisfy deg(A) >= deg(B) for our initial test.
	// The algorithm in the paper starts with R0=A, R1=B, and proceeds.
	// Let's trace the first step with A and B as defined.
	// δ_1 = deg(A) - deg(B) = 2 - 2 = 0.
	// β_1 = (-1)^(0+1) = -1.
	// γ_1 = -1.
	// R_2 = prem(lc(B)^(0+1) * A, B) / β_1
	// R_2 = prem(1 * A, B) / -1
	// A = (3t)B - (3t^4)x + (27t - t^3 - 4)
	// So prem(A,B) = -(3t^4)x + (27t - t^3 - 4)
	// R_2 = -(-(3t^4)x + (27t - t^3 - 4))
	// R_2 = (3t^4)x - (27t - t^3 - 4)
	// R_2 = (3t^4)x + (t^3 - 27t + 4)

	// The paper calculates S1(A,B) = (3t^4)x + t^3 - 27t + 4
	// This matches our R_2.

	prs, err := SubresultantPRS(polyA, polyB)
	if err != nil {
		t.Fatalf("SubresultantPRS failed: %v", err)
	}

	if len(prs) < 3 {
		t.Fatalf("Expected at least 3 polynomials in the PRS, got %d", len(prs))
	}

	// Expected R_2: (3t^4)x + (t^3 - 27t + 4)
	// --- Create expected R_2 ---
	// Coeff for x^1: 3t^4
	t4 := t3.Mul(NewPolyVar("t"))
	coeffR2_1 := NewRationalFunc(t4.Mul(NewPolyConst(big.NewRat(3, 1))), polyOne)
	// Coeff for x^0: t^3 - 27t + 4
	t_27 := NewPolyVar("t").Mul(NewPolyConst(big.NewRat(-27, 1)))
	constCoeff := t3.Add(t_27).Add(NewPolyConst(big.NewRat(4, 1)))
	coeffR2_0 := NewRationalFunc(constCoeff, polyOne)

	expectedR2 := NewPolyOverFieldMonomial("x", coeffR2_1, 1).Add(NewPolyOverFieldConst(coeffR2_0))

	// Compare prs[2] with expectedR2
	// A simple string comparison is not robust. We should use the Sub method.
	diff := prs[2].Sub(expectedR2)
	if !diff.IsZero() {
		t.Errorf("Subresultant PRS[2] is incorrect.\nGot: %s\nExp: %s", prs[2].String(), expectedR2.String())
	}

	// Now, let's trace the next step.
	// i = 2. R_1 = B, R_2 = (3t^4)x + (t^3 - 27t + 4)
	// δ_2 = deg(R_1) - deg(R_2) = 2 - 1 = 1.
	// γ_2 = (-lc(R_1))^δ_1 * γ_1^(1-δ_1) = (-1)^0 * (-1)^(1-0) = -1.
	// β_2 = -lc(R_1) * γ_2^δ_2 = -1 * (-1)^1 = 1.
	// R_3 = prem(lc(R_2)^(1+1) * R_1, R_2) / β_2
	// R_3 = prem((3t^4)^2 * B, R_2)
	// This calculation is getting complex. Let's check the final result from the paper.
	// S0(A,B) = resultant(A,B) = -3*t^10 - 12*t^7 + t^6 - 54*t^4 + 8*t^3 + 729*t^2 - 216*t + 16
	// Our R_3 should be proportional to this.

	// Let's check the length of the sequence. It should terminate when the remainder is 0.
	if len(prs) != 5 {
		t.Fatalf("Expected 5 polynomials in the PRS, got %d", len(prs))
	}
	if !prs[4].IsZero() {
		t.Errorf("Expected the last polynomial in the PRS to be zero, but it is %s", prs[4].String())
	}
}

func TestIntegralSubresultantPowerGuardRejectsExplosiveCoefficientPowers(t *testing.T) {
	base := NewPolyVar("a").Add(NewPolyVar("b")).Add(NewPolyVar("c")).Add(NewPolyVar("d"))
	_, err := polyMVPowIntegralLimited(base, 8, "regression")
	if err == nil {
		t.Fatalf("expected coefficient-growth guard for high-term polynomial power")
	}
	if !strings.Contains(err.Error(), "coefficient-growth guard") {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestIntegralSubresultantPowerGuardAllowsSmallPowers(t *testing.T) {
	base := NewPolyVar("a").Add(NewPolyConst(big.NewRat(1, 1)))
	got, err := polyMVPowIntegralLimited(base, 3, "small regression")
	if err != nil {
		t.Fatalf("small bounded power failed: %v", err)
	}
	want := polyMVPow(base, 3)
	if diff := got.Sub(want); !diff.IsZero() {
		t.Fatalf("bounded power = %s, want %s (diff %s)", got, want, diff)
	}
}

func TestResultantAppliesFinalSubresultantCorrection(t *testing.T) {
	A := mustParametricPOF(t, "x^2 + 1", "x")
	B := mustParametricPOF(t, "x^2 - 1", "x")

	got, err := Resultant(A, B)
	if err != nil {
		t.Fatalf("Resultant failed: %v", err)
	}
	want := NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1)))
	if diff := got.Sub(want); !diff.IsZero() {
		t.Fatalf("Resultant(x^2+1, x^2-1) = %s, want %s", got, want)
	}
}

func TestResultantParametricCubicResiduePolynomial(t *testing.T) {
	den := mustParametricPOF(t, "a*x^3 - b", "x")
	residuePoly := mustParametricPOF(t, "1 - 3*a*z*x^2", "x")

	got, err := Resultant(den, residuePoly)
	if err != nil {
		t.Fatalf("Resultant failed: %v", err)
	}
	gotZ, err := convertToZPoly(got, "z")
	if err != nil {
		t.Fatalf("convertToZPoly(%s) failed: %v", got, err)
	}
	want := mustParametricPOF(t, "a^2 - 27*a^3*b^2*z^3", "z")
	if diff := gotZ.Sub(want); !diff.IsZero() {
		t.Fatalf("parametric cubic resultant = %s, want %s (diff %s)", gotZ, want, diff)
	}
}
