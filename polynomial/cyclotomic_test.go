package polynomial

import "testing"

func TestCyclotomicPolynomial_KnownValues(t *testing.T) {
	const x = "x"

	cases := map[int]*PolyOverField{
		1: polyFromIntCoeffs(x, -1, 1),   // x-1
		2: polyFromIntCoeffs(x, 1, 1),    // x+1
		3: polyFromIntCoeffs(x, 1, 1, 1), // x^2+x+1
		4: polyFromIntCoeffs(x, 1, 0, 1), // x^2+1
		5: polyFromIntCoeffs(x, 1, 1, 1, 1, 1),
		6: polyFromIntCoeffs(x, 1, -1, 1), // x^2-x+1
	}

	for n, want := range cases {
		got, err := CyclotomicPolynomial(n, x)
		if err != nil {
			t.Fatalf("CyclotomicPolynomial(%d) error: %v", n, err)
		}
		if got == nil {
			t.Fatalf("CyclotomicPolynomial(%d) returned nil", n)
		}
		if !got.Sub(want).IsZero() {
			t.Fatalf("Φ_%d mismatch\nwant: %s\ngot:  %s", n, want.String(), got.String())
		}
	}
}

func TestCyclotomicPolynomial_ProductIdentity(t *testing.T) {
	const x = "x"
	for n := 1; n <= 12; n++ {
		left := polyXNMinusOne(x, n)
		right := NewPolyOverFieldConst(rationalOne)
		for _, d := range divisors(n) {
			phi, err := CyclotomicPolynomial(d, x)
			if err != nil {
				t.Fatalf("CyclotomicPolynomial(%d) error: %v", d, err)
			}
			right = right.Mul(phi)
		}
		if !left.Sub(right).IsZero() {
			t.Fatalf("x^%d-1 identity failed\nleft:  %s\nright: %s", n, left.String(), right.String())
		}
	}
}

func TestCyclotomicPolynomial_InvalidIndex(t *testing.T) {
	if _, err := CyclotomicPolynomial(0, "x"); err == nil {
		t.Fatalf("expected error for n=0")
	}
	if _, err := CyclotomicPolynomial(-3, "x"); err == nil {
		t.Fatalf("expected error for n<0")
	}
}

func polyXNMinusOne(varName string, n int) *PolyOverField {
	coeffs := make([]int64, n+1)
	coeffs[0] = -1
	coeffs[n] = 1
	return polyFromIntCoeffs(varName, coeffs...)
}

func divisors(n int) []int {
	var out []int
	for d := 1; d <= n; d++ {
		if n%d == 0 {
			out = append(out, d)
		}
	}
	return out
}
