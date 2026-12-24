package parser

import (
	"testing"

	"ferratica/ast"
)

// TestExponentNumbers: digits, e and digits without a space are an exact number; any other e is a name.
func TestExponentNumbers(t *testing.T) {
	for in, want := range map[string]string{
		"1e-7":                    "1/10000000",
		"-1e-7":                   "-0.0000001",
		"2.5e3":                   "2500",
		".5e+2":                   "50",
		"0.1e1":                   "1",
		"x+1e-2":                  "x+1/100",
		"x^2e1":                   "x^20",
		"2^1e1":                   "2^10",
		"1e3x":                    "1000*x",
		"1e3(x+1)":                "1000*(x+1)",
		"2e1i":                    "20i",
		"1e1!":                    "factorial(10)",
		"[1e1, 2e-1]":             "[10, 1/5]",
		"sin(1e2)":                "sin(100)",
		"1e2-1e1":                 "100-10",
		"2e":                      "2*e",
		"2e x":                    "2*e*x",
		"2e^3":                    "2*e^3",
		"2e-x":                    "2*e-x",
		"2e - 7":                  "2*e-7",
		"2*e-7":                   "2*e-7",
		"2 e-7":                   "2*e-7",
		"3*e1+2e1_a":              "3*e1+2*e1_a",
		"piecewise(1, x<1e-2, 2)": "piecewise(1, x<1/100, 2)",
	} {
		got, errs := Parse(in)
		reference, refErrs := Parse(want)
		if len(errs) > 0 || len(refErrs) > 0 {
			t.Errorf("%s: %v, %v", in, errs, refErrs)
			continue
		}
		if g, w := ast.Format(got), ast.Format(reference); g != w {
			t.Errorf("%s: read as %s, want %s", in, g, w)
		}
	}
	if _, errs := Parse("1e1000000*1e-1000000"); len(errs) > 0 {
		t.Errorf("the largest exponents: %v", errs)
	}
	for _, bad := range []string{"1e1000001", "1e-1000001", "1e99999999999999999999", "2e1000001i"} {
		if _, errs := Parse(bad); len(errs) == 0 {
			t.Errorf("%s was read: the exponent is beyond the bound", bad)
		}
	}
}
