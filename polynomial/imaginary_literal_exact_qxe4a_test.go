package polynomial

import (
	"regexp"
	"strings"
	"testing"
)

// Ferratica-qxe4a: a decimal imaginary literal is an EXACT rational times i.
//
// The parser used to read the mantissa of "0.1i" as a 128-bit big.Float, so the field
// builder later recovered 272225893536750770770699685945414569165/
// 5444517870735015415413993718908291383296 (the float nearest 1/10) as the coefficient and
// integrate "x*0.1i" printed that fraction times i*x^2 instead of (1/20)*i*x^2. The same
// rounding hit a decimal REAL part folded into a complex sum ("0.1+2i").

var longDigitRun = regexp.MustCompile(`[0-9]{20,}`)

func TestIntegrateString_DecimalImaginaryLiteralIsExactQxe4a(t *testing.T) {
	// Pinned exact answers.
	for _, tc := range []struct{ integrand, want string }{
		{"x*0.1i", "(1/20)*i*x^2"},
		{"x*2.5i", "(5/4)*i*x^2"},
		{"x*3i", "(3/2)*i*x^2"},
		{"x^2*0.7i", "(7/30)*i*x^3"},
		{"0.3i", "(3/10)*i*x"},
		{"x*(1/10)*i", "(1/20)*i*x^2"},
	} {
		got, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q): %v", tc.integrand, err)
		}
		if got != tc.want {
			t.Errorf("IntegrateString(%q) = %q, want %q", tc.integrand, got, tc.want)
		}
	}
}

// A literal must behave exactly like the product written out, in every position: alone,
// negated, inside a sum, as the coefficient of a higher power, and with a decimal real part.
func TestIntegrateString_DecimalImaginaryLiteralMatchesWrittenProductQxe4a(t *testing.T) {
	for _, tc := range []struct{ literal, product string }{
		{"x*0.1i", "x*(1/10)*i"},
		{"x*0.3i", "x*(3/10)*i"},
		{"x*(-0.1i)", "x*(-(1/10)*i)"},
		{"x*0.01i", "x*(1/100)*i"},
		{"x*1.1i", "x*(11/10)*i"},
		{"x^3*0.7i", "x^3*(7/10)*i"},
		{"x*(3+0.1i)", "x*(3+(1/10)*i)"},
		{"x*(0.1+2i)", "x*((1/10)+2*i)"},
		{"x*(0.1+0.2i)", "x*((1/10)+(1/5)*i)"},
		{"x*(0.3-0.7i)", "x*((3/10)-(7/10)*i)"},
		{"x+0.1i", "x+(1/10)*i"},
	} {
		got, err := IntegrateString(tc.literal, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q): %v", tc.literal, err)
		}
		want, err := IntegrateString(tc.product, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q): %v", tc.product, err)
		}
		if got != want {
			t.Errorf("IntegrateString(%q) = %q, but the written product %q gives %q", tc.literal, got, tc.product, want)
		}
		if longDigitRun.MatchString(got) {
			t.Errorf("IntegrateString(%q) = %q contains a float-rounding digit run", tc.literal, got)
		}
	}
}

// The real part of a complex sum is exact too: (0.1+2i)*x integrates to (1/20 + i)*x^2.
func TestIntegrateString_DecimalRealPartOfComplexSumIsExactQxe4a(t *testing.T) {
	got, err := IntegrateString("x*(0.1+2i)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(got, "1/20") || longDigitRun.MatchString(got) {
		t.Errorf("IntegrateString(x*(0.1+2i)) = %q, want exact 1/20 and i", got)
	}
}

// "2inf" and "2in" are the number 2 times an identifier (as "2x" is), never 2*nf*i / 2*n*i.
func TestSimplifyString_NumberTimesIdentifierStartingWithIQxe4a(t *testing.T) {
	for _, tc := range []struct{ input, want string }{
		{"2inf", "2*inf"},
		{"2in", "2*in"},
		{"2 in", "2*in"},
		{"2ix", "2*ix"},
		{"3Inf", "3*Inf"},
	} {
		got, err := SimplifyString(tc.input, "x")
		if err != nil {
			t.Fatalf("SimplifyString(%q): %v", tc.input, err)
		}
		if got != tc.want {
			t.Errorf("SimplifyString(%q) = %q, want %q", tc.input, got, tc.want)
		}
	}

	// A genuine imaginary literal followed by an operator or bracket is unchanged.
	for _, tc := range []struct{ literal, product string }{
		{"2i*x", "2*i*x"},
		{"(2i)*x", "2*i*x"},
		{"2i+1", "1+2*i"},
		{"2i^2", "(2*i)^2"},
	} {
		got, err := SimplifyString(tc.literal, "x")
		if err != nil {
			t.Fatalf("SimplifyString(%q): %v", tc.literal, err)
		}
		want, err := SimplifyString(tc.product, "x")
		if err != nil {
			t.Fatalf("SimplifyString(%q): %v", tc.product, err)
		}
		if got != want {
			t.Errorf("SimplifyString(%q) = %q, want the value of %q = %q", tc.literal, got, tc.product, want)
		}
	}
}
