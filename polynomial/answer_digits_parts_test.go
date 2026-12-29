package polynomial

import (
	"math/cmplx"
	"strconv"
	"strings"
	"testing"
)

func complexPoint(t *testing.T, re, im string) map[string]Coordinate {
	t.Helper()
	c, err := ReadCoordinate(re, im)
	if err != nil {
		t.Fatal(err)
	}
	return map[string]Coordinate{"z": c}
}

// TestDigitsParts: re, im, arg and conj with their exact zeros, in the conventions of the command call.
func TestDigitsParts(t *testing.T) {
	for _, tc := range []struct{ expr, re, im, wantRe, wantIm string }{
		{"re(z)", "1.2", "0.7", "1.2000e+00", "0.0"},
		{"im(z)", "1.2", "-0.7", "-7.0000e-01", "0.0"},
		{"Im(z)", "1.2", "0", "0.0", "0.0"},
		{"conj(z)", "1.2", "0.7", "1.2000e+00", "-7.0000e-01"},
		{"conjugate(z)", "0", "2", "0.0", "-2.0000e+00"},
		{"arg(z)", "-1", "-1", "-2.3562e+00", "0.0"},
		{"arg(z)", "-2", "0", "3.1416e+00", "0.0"},
		{"arg(z)", "-2", "-1e-60", "-3.1416e+00", "0.0"},
		{"arg(z)", "3", "0", "0.0", "0.0"},
		{"arg(z)", "0", "-3", "-1.5708e+00", "0.0"},
		// on a cut, where f(conj z) is not conj f(z)
		{"conj(sqrt(z))", "-4", "0", "0.0", "-2.0000e+00"},
		{"sqrt(conj(z))", "-4", "0", "0.0", "2.0000e+00"},
		{"conj(log(z))-log(conj(z))", "-2", "0", "0.0", "-6.2832e+00"},
		{"conj(log(z))-log(conj(z))", "-2", "1", "0.0", "0.0"},
		{"log(conj(i*z))", "0", "2", "6.9315e-01", "3.1416e+00"},
		{"re(sqrt(z))", "-2", "0", "0.0", "0.0"},
		{"im(sqrt(z))", "-2", "0", "1.4142e+00", "0.0"},
		{"i*im(sqrt(z))", "-2", "0", "0.0", "1.4142e+00"},
		// real, or imaginary, for every z
		{"sqrt(z)*conj(sqrt(z))", "1.2", "0.7", "1.3892e+00", "0.0"},
		{"sqrt(z)*conj(sqrt(z))", "-2", "0", "2.0000e+00", "0.0"},
		{"log(z)+conj(log(z))", "-2", "0", "1.3863e+00", "0.0"},
		{"log(z)-conj(log(z))", "-2", "1", "0.0", "5.3559e+00"},
		{"gamma(z)*conjugate(gamma(z))", "1.2", "0.7", "4.7821e-01", "0.0"},
		{"conj(conj(sqrt(z)))-sqrt(z)", "1.2", "0.7", "0.0", "0.0"},
		{"im(z*conj(z))", "1.2", "0.7", "0.0", "0.0"},
		{"im(sin(z)^2+cos(z)^2)", "1.2", "0.7", "0.0", "0.0"},
		{"z*conj(z)-abs(z)^2", "1.2", "0.7", "0.0", "0.0"},
		// inside the functions of a real number
		{"piecewise(1,im(z)>0,2,re(z)==1/10,3)", "0.1", "0", "2.0000e+00", "0.0"},
		{"max(re(z),im(z))", "1.2", "1.7", "1.7000e+00", "0.0"},
		{"sign(re(sqrt(z)))", "-2", "0", "0.0", "0.0"},
		{"floor(im(z))", "0.5", "-1.5", "-2.0000e+00", "0.0"},
		{"floor(z)", "1.9", "5", "1.0000e+00", "0.0"},
		{"ceil(z)", "1.9", "5", "2.0000e+00", "0.0"},
	} {
		v := digitsAt(t, tc.expr, complexPoint(t, tc.re, tc.im), 5)
		if v.Err != "" || v.Re != tc.wantRe || v.Im != tc.wantIm || v.Digits != 5 {
			t.Errorf("%s at [%s, %s]: %+v, want [%s, %s]", tc.expr, tc.re, tc.im, v, tc.wantRe, tc.wantIm)
		}
	}
	for expr, reason := range map[string]string{
		"arg(z-z)":                 "arg(0) has no value",
		"arg(sin(pi))":             "arg(0) has no value",
		"arg(sin(z)^2+cos(z)^2-1)": "arg(0) has no value",
		"1/im(z*conj(z))":          "division by zero",
		"sign(conj(z))":            "not real",
		"re(z,1)":                  "unsupported function re",
	} {
		if v := digitsAt(t, expr, complexPoint(t, "1.2", "0.7"), 5); !strings.Contains(v.Err, reason) {
			t.Errorf("%s: %+v, want the reason %q", expr, v, reason)
		}
	}
}

// TestDigitsPartsOfDifferentNumbers: the conjugates of different functions and constants are different numbers. Equal
// keys would give all of them the value of the first.
func TestDigitsPartsOfDifferentNumbers(t *testing.T) {
	operands := []string{"sqrt(2)", "sqrt(3)", "sqrt(-3)", "2^(1/3)", "z^(1/3)", "sqrt(z)", "sqrt(z+1)", "log(z)", "log(-z)", "gamma(z)", "sin(z)", "cos(z)",
		"exp(z)", "exp(i*z)", "z^z", "besselj(1,z)", "besselj(2,z)", "sin(i)", "pi", "e", "abs(z)", "z", "i", "re(sqrt(z))", "arg(z)"}
	at := complexPoint(t, "1.25", "-0.75")
	part := func(f, u string) complex128 {
		v := digitsAt(t, f+"("+u+")", at, 17) // alone in its expression
		if v.Err != "" {
			t.Fatalf("%s(%s): %s", f, u, v.Err)
		}
		return digitsComplex(t, v)
	}
	for _, f := range []string{"conj", "re", "im", "arg"} {
		values := make([]complex128, len(operands))
		for i, u := range operands {
			values[i] = part(f, u)
		}
		for i, u := range operands {
			for j, w := range operands[:i] {
				expr := f + "(" + u + ")+3*" + f + "(" + w + ")"
				v := digitsAt(t, expr, at, 17)
				if want := values[i] + 3*values[j]; v.Err != "" || cmplx.Abs(digitsComplex(t, v)-want) > 1e-14*(1+cmplx.Abs(want)) {
					t.Errorf("%s = %+v, want %v", expr, v, want)
				}
			}
		}
	}
}

func digitsComplex(t *testing.T, v DigitsValue) complex128 {
	t.Helper()
	re, errRe := strconv.ParseFloat(v.Re, 64)
	im, errIm := strconv.ParseFloat(v.Im, 64)
	if errRe != nil || errIm != nil {
		t.Fatalf("value %+v", v)
	}
	return complex(re, im)
}

// TestPartsInOtherCommands: the names mean to diff, integrate and simplify what they meant before evalf had them.
func TestPartsInOtherCommands(t *testing.T) {
	for _, name := range []string{"re", "im", "arg", "conj", "conjugate"} {
		if got, err := SimplifyAutoString(name + "(x)"); err != nil || got != name+"(x)" {
			t.Errorf("simplify %s(x): %q, %v", name, got, err)
		}
		if got, err := IntegrateString(name+"(x)", "x"); err == nil {
			t.Errorf("integrate %s(x): %v, want an error", name, got)
		}
	}
	for name, want := range map[string]string{"re": "1", "im": "0", "conj": "1", "conjugate": "1"} {
		if got, err := DiffExprString(name+"(x)", "x"); err != nil || TidyDisplayString(got) != want {
			t.Errorf("diff %s(x): %q, %v, want %s", name, got, err, want)
		}
	}
	if got, err := DiffExprString("arg(x)", "x"); err == nil {
		t.Errorf("diff arg(x): %q, want an error", got)
	}
}
