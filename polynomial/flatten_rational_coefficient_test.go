package polynomial

import (
	"math/big"
	"testing"
)

// flattenPolyOverField must preserve EXACT rational coefficients (Ferratica-tbv5).
//
// extractVarPower, decomposeMonomialPolyMV and decomposePolyMVTerms each returned the
// coefficient as a *big.Int filled from big.Rat.Num(), silently discarding the denominator. A
// coefficient of 1/2 came back as 1, so flattening rescaled the polynomial.
//
// The consequence was not cosmetic. RewriteHyperbolicToExponential produces halves by
// construction -- sinh(u) = (E^2n - 1)/(2E^n) -- so every hyperbolic rewrite that flattened a
// half was silently multiplied by 2. int e^x*sinh(x) dx rewrote to t1^2 - 1 instead of
// (t1^2 - 1)/2 and the integrator returned e^(2x)/2 - x, twice the true e^(2x)/4 - x/2.
//
// It is tested here directly, not only through integration, because the truncation is an
// arithmetic defect with a much wider reach than the one integrand that exposed it: ANY
// flattened term with a fractional coefficient is affected, and a wrong ANSWER is a far worse
// failure than the wrong VERDICT it happened to surface as.
func TestFlattenPolyOverFieldPreservesRationalCoefficients(t *testing.T) {
	half := NewRationalConst(big.NewRat(1, 2))
	third := NewRationalConst(big.NewRat(1, 3))

	// p = (1/2)*E^2 + (1/3)*E - 1/2
	p := NewPolyOverFieldMonomial("E", half, 2)
	p = p.Add(NewPolyOverFieldMonomial("E", third, 1))
	p = p.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 2))))

	got := flattenPolyOverField(p, "E")
	if got == nil {
		t.Fatal("flattenPolyOverField returned nil")
	}

	want := map[int]*big.Rat{
		2: big.NewRat(1, 2),
		1: big.NewRat(1, 3),
		0: big.NewRat(-1, 2),
	}
	for exp, wantCoeff := range want {
		var gotCoeff *big.Rat
		if exp == 0 {
			if got.Const != nil && got.Const.Num != nil && got.Const.Num.Const != nil {
				gotCoeff = got.Const.Num.Const
			}
		} else {
			for term := got.Head; term != nil; term = term.Next {
				if term.Exp == exp && term.Coeff != nil && term.Coeff.Num != nil && term.Coeff.Num.Const != nil {
					gotCoeff = term.Coeff.Num.Const
				}
			}
		}
		if gotCoeff == nil {
			t.Errorf("E^%d: coefficient missing after flatten, want %s", exp, wantCoeff)
			continue
		}
		if gotCoeff.Cmp(wantCoeff) != 0 {
			t.Errorf("E^%d: coefficient %s after flatten, want %s (rational part truncated)",
				exp, gotCoeff, wantCoeff)
		}
	}
}

// TestExtractVarPowerKeepsDenominator pins the helper itself: a bare rational constant must come
// back whole, not as its numerator.
func TestExtractVarPowerKeepsDenominator(t *testing.T) {
	cases := []struct {
		name string
		in   *PolyMV
		want *big.Rat
	}{
		{"one half", NewPolyConst(big.NewRat(1, 2)), big.NewRat(1, 2)},
		{"two thirds", NewPolyConst(big.NewRat(2, 3)), big.NewRat(2, 3)},
		{"negative half", NewPolyConst(big.NewRat(-1, 2)), big.NewRat(-1, 2)},
		{"integer", NewPolyConst(big.NewRat(3, 1)), big.NewRat(3, 1)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			pow, coeff, ok := extractVarPower(tc.in, "E")
			if !ok {
				t.Fatalf("extractVarPower(%s) reported failure", tc.name)
			}
			if pow != 0 {
				t.Errorf("power = %d, want 0", pow)
			}
			if coeff.Cmp(tc.want) != 0 {
				t.Errorf("coefficient = %s, want %s", coeff, tc.want)
			}
		})
	}
}
