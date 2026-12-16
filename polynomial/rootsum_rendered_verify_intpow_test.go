package polynomial

import (
	"math/cmplx"
	"testing"
)

// An integer power of a real is real. The polar form exp(n*log v) gives a real power of a negative
// real an imaginary part of rounding size, which made every pure constant built from one (c/e^2
// with c < 0 and e < 0) look "near" the branch cut instead of exactly on its closed side, so the
// cut guard discarded every sample of the binding.
func TestRsPowIntegerExponentKeepsRealsReal(t *testing.T) {
	bases := []complex128{-1.1, -0.7, -2.3, -13.0 / 7, 1.9, -1e-3, -4e5}
	for _, base := range bases {
		for n := -8; n <= 8; n++ {
			got, ok := rsPow(rsDual{base, 1}, rsConst(complex(float64(n), 0)))
			if !ok {
				t.Fatalf("(%v)^%d: not evaluated", base, n)
			}
			if imag(got.v) != 0 || imag(got.d) != 0 {
				t.Fatalf("(%v)^%d = %v, derivative %v: a real power of a real must be exactly real", base, n, got.v, got.d)
			}
			want := cmplx.Pow(base, complex(float64(n), 0))
			if cmplx.Abs(got.v-want) > 1e-13*cmplx.Abs(want) {
				t.Fatalf("(%v)^%d = %v, want %v", base, n, got.v, want)
			}
			wantD := complex(float64(n), 0) * cmplx.Pow(base, complex(float64(n-1), 0))
			if cmplx.Abs(got.d-wantD) > 1e-13*cmplx.Abs(wantD) {
				t.Fatalf("d/dv (%v)^%d = %v, want %v", base, n, got.d, wantD)
			}
		}
	}
}

// Complex bases, and exponents the integer path must NOT take: a non-integer, a complex one and
// one beyond rsMaxExactIntExponent all agree with the principal power.
func TestRsPowIntegerPathAgreesWithPrincipalPower(t *testing.T) {
	cases := []struct {
		base, exp complex128
	}{
		{complex(0.3, -1.7), 5},
		{complex(-2.1, 0.4), -3},
		{complex(1.2, 0.9), 64},
		{complex(1.01, 0.02), 65},
		{complex(-1.1, 0), 0.5},
		{complex(-1.1, 0.3), complex(2, 1)},
	}
	for _, c := range cases {
		got, ok := rsPow(rsConst(c.base), rsConst(c.exp))
		if !ok {
			t.Fatalf("(%v)^(%v): not evaluated", c.base, c.exp)
		}
		want := cmplx.Pow(c.base, c.exp)
		if cmplx.Abs(got.v-want) > 1e-12*cmplx.Abs(want) {
			t.Fatalf("(%v)^(%v) = %v, want %v", c.base, c.exp, got.v, want)
		}
	}
	if _, ok := rsSmallIntExponent(65); ok {
		t.Fatal("exponent 65 must not take the multiplication path")
	}
	if _, ok := rsSmallIntExponent(complex(2, 1e-300)); ok {
		t.Fatal("a complex exponent must not take the multiplication path")
	}
	if n, ok := rsSmallIntExponent(-64); !ok || n != -64 {
		t.Fatalf("exponent -64: n=%d ok=%v", n, ok)
	}
}

// The verdict the noise changed. sqrt(c/e^2) is a pure constant, and with c < 0 its argument is a
// negative real: on the closed top of the cut, where the principal root is defined (Corless-Jeffrey
// p.28) and an antiderivative carrying it is as valid as anywhere else. The only verification
// bindings with c < 0 also have e < 0, so while e^2 came back with a rounding-size imaginary part
// no binding covered c < 0 and the sign-coverage rule declined these correct answers. This is the
// shape a parameter affine descent's push-forward x = (u-d)/e produces (K3 = c/e^2). The
// parameter is spelled ee, the alias of a declared e: a bare e is Euler's number to the evaluator.
func TestRenderedVerifierKeepsNegativeRealConstantRadicands(t *testing.T) {
	cases := []struct {
		integrand, answer string
	}{
		{"2*sqrt(c/ee^2)*x", "sqrt(c/ee^2)*x^2"},
		{"sqrt(c/ee^2)/(ee*x+d)", "sqrt(c/ee^2)*log(ee*x+d)/ee"},
		{"3*(c/ee^4)^(1/2)*(ee*x+d)^2*ee", "(c/ee^4)^(1/2)*(ee*x+d)^3"},
		{"2*sqrt(c*d^2/ee^2)*x", "sqrt(c*d^2/ee^2)*x^2"},
		{"2*sqrt(c*ee^(-2))*x", "sqrt(c*ee^(-2))*x^2"},
	}
	for _, c := range cases {
		if got := verifyRenderedAnswerNumeric(c.integrand, c.answer, "x"); got != renderedMatch {
			t.Errorf("d/dx[%s] = %s: verdict %v, want Match", c.answer, c.integrand, got)
		}
		// The bindings must be compared, not waved through: a 1% tampering is refuted.
		if got := verifyRenderedAnswerNumeric(c.integrand, "(101/100)*("+c.answer+")", "x"); got == renderedMatch {
			t.Errorf("tampered %s: verdict %v, must not Match", c.answer, got)
		}
	}
}
