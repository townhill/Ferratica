package polynomial

import "testing"

// TestPolyDivideClassicalDense_RationalFunctionCoefficients pins the representation-level
// repair for Ferratica-0e20. Classical division used to convert fieldPoly ->
// PolyOverField -> fieldPoly on every quotient step. With nonconstant coefficient
// denominators, each conversion rebuilt every RationalFunc through a multivariate GCD; the
// Welz target consequently recomputed the same coefficient GCDs thousands of times.
//
// These cases exercise several quotient steps, a nonzero remainder, and both monic and
// nonmonic divisors. They assert exact Euclidean identities, not timing: the end-to-end Welz
// regression covers termination, while this test localizes any arithmetic error in the dense
// loop itself.
func TestPolyDivideClassicalDense_RationalFunctionCoefficients(t *testing.T) {
	tests := []struct {
		name      string
		divisor   string
		quotient  string
		remainder string
	}{
		{
			name:      "monic with unrelated coefficient denominators",
			divisor:   "t^3 + (1/(x+1))*t^2 + (x/(x^2+1))*t + 1/(x+2)",
			quotient:  "(1/(x+3))*t^5 + ((x+1)/(x^2+2))*t^3 + 1/(x+4)",
			remainder: "(x/(x^2+5))*t^2 + (1/(x+6))*t + 1/(x+7)",
		},
		{
			name:      "nonmonic rational leading coefficient",
			divisor:   "((x+2)/(x^2+1))*t^2 + (1/(x+1))*t + x/(x+3)",
			quotient:  "((x^2+1)/(x+4))*t^4 + (1/(x^2+2))*t^2 + (x+1)/(x+5)",
			remainder: "(1/(x^2+3))*t + x/(x+6)",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			B := mustParametricPOF(t, tc.divisor, "t")
			wantQ := mustParametricPOF(t, tc.quotient, "t")
			wantR := mustParametricPOF(t, tc.remainder, "t")
			A := B.Mul(wantQ).Add(wantR)

			gotQ, gotR, ok := polyDivideClassicalDense(A, B, "t")
			if !ok {
				t.Fatal("dense classical division declined")
			}
			if diff := gotQ.Sub(wantQ); !diff.IsZero() {
				t.Fatalf("quotient mismatch:\n got  %s\n want %s\n diff %s", gotQ, wantQ, diff)
			}
			if diff := gotR.Sub(wantR); !diff.IsZero() {
				t.Fatalf("remainder mismatch:\n got  %s\n want %s\n diff %s", gotR, wantR, diff)
			}
			if gotR.Degree() >= B.Degree() {
				t.Fatalf("remainder degree %d is not below divisor degree %d", gotR.Degree(), B.Degree())
			}
			if diff := B.Mul(gotQ).Add(gotR).Sub(A); !diff.IsZero() {
				t.Fatalf("division identity B*Q+R=A failed: %s", diff)
			}

			publicQ, publicR, err := PolyDivide(A, B)
			if err != nil {
				t.Fatalf("PolyDivide failed: %v", err)
			}
			if !publicQ.Sub(gotQ).IsZero() || !publicR.Sub(gotR).IsZero() {
				t.Fatalf("PolyDivide did not use the dense result: Q=%s R=%s", publicQ, publicR)
			}
		})
	}
}
