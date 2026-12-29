package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// The Gaussian route wrote the argument of erf as (2*a*x - b)/(2*sqrt(a)) without cancelling, so
// int exp(-x^2) dx printed erf((2*x)/(2)). For a rational sqrt(a) it is a linear polynomial over Q,
// and is written in lowest terms.
func TestErfArgumentIsInLowestTerms(t *testing.T) {
	for _, tc := range []struct{ expr, arg string }{
		{"exp(-x^2)", "erf(x)"},
		{"3*exp(-x^2)", "erf(x)"},
		{"-exp(-x^2)", "(x)"},
		{"exp(5-x^2)", "erf(x)"},
		{"x^2*exp(-x^2)", "erf(x)"},
		{"exp(-x^2-2*x)", "erf(x + 1)"},
		{"exp(-(x-1)^2)", "erf(x - 1)"},
		{"exp(-x^2+x)", "erf((2*x - 1)/2)"},
		{"exp(-x^2-x/3)", "erf((6*x + 1)/6)"},
		{"exp(-x^2/4)", "erf(x/2)"},
		{"exp(-4*x^2+4*x)", "erf(2*x - 1)"},
		{"exp(-4*x^2+x)", "erf((8*x - 1)/4)"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(outcome.Formatted, tc.arg) {
				t.Errorf("answer %q does not contain %q", outcome.Formatted, tc.arg)
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verified {
				t.Errorf("answer %q is not verified", outcome.Formatted)
			}
		})
	}
}

// The argument u, the scale and the constant must satisfy -a*x^2 + b*x + c = shift - u^2 exactly.
func TestCompleteSquareForErfIsExact(t *testing.T) {
	roots := []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(1, 2), big.NewRat(3, 2), big.NewRat(5, 7)}
	linear := []*big.Rat{new(big.Rat), big.NewRat(1, 1), big.NewRat(-2, 1), big.NewRat(4, 3), big.NewRat(-15, 14)}
	c := big.NewRat(3, 5)
	for _, s := range roots {
		for _, b := range linear {
			a := new(big.Rat).Mul(s, s)
			text, _, shift, ok := completeSquareForErf(a, b, c, "x")
			if !ok {
				t.Fatalf("a = %s, b = %s: declined", a, b)
			}
			parsed, err := parseStandaloneExpr(text)
			if err != nil {
				t.Fatalf("%q: %v", text, err)
			}
			coeffs, isPoly := polyExprToCoeffs(parsed, "x")
			if !isPoly || len(coeffs) != 2 {
				t.Fatalf("a = %s, b = %s: %q is not linear", a, b, text)
			}
			u0, u1 := coeffs[0], coeffs[1]
			if u0 == nil {
				u0 = new(big.Rat)
			}
			sq := new(big.Rat).Mul(u1, u1)
			cross := new(big.Rat).Mul(big.NewRat(-2, 1), new(big.Rat).Mul(u0, u1))
			con := new(big.Rat).Sub(shift, new(big.Rat).Mul(u0, u0))
			if sq.Cmp(a) != 0 || cross.Cmp(b) != 0 || con.Cmp(c) != 0 {
				t.Errorf("a = %s, b = %s: %s - (%s)^2 is not the exponent", a, b, shift, text)
			}
		}
	}
}
