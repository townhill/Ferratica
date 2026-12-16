package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-mdz9k: tryIntegrateReciprocalAffineSinCos and tryIntegrateSinOverAffineSinSquare
// emitted their arctan/atanh closed forms without testing whether the discriminant of the
// tangent-half-angle quadratic vanishes identically, so 1/(a+a*cos(x)) shipped
// 2/sqrt(a^2 - a^2)*arctan(((a - a)*tan(x/2))/sqrt(a^2 - a^2)) (RUBI 4.2.1.1). In the degenerate
// case the quadratic has a double root and the primitive is rational in tan(theta/2).
func TestReciprocalAffineSinCosDegenerateDiscriminantMdz9k(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"1/(a+a*cos(x))", []string{"a"}},
		{"1/(a-a*cos(x))", []string{"a"}},
		{"1/(a+a*sin(e+f*x))", []string{"a", "e", "f"}},
		{"1/(a-a*sin(x))", []string{"a"}},
		{"1/(3+3*cos(2*x))", nil},
		{"1/(5+3*sin(x)+4*cos(x))", nil}, // b^2 + c^2 = a^2 with both b, c nonzero
		{"sin(x)/(a+a*sin(x))^2", []string{"a"}},
		{"sin(x)/(2-2*sin(x))^2", nil},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			if out, ok := tryIntegrateReciprocalAffineSinCos(parsed, "x"); ok {
				t.Fatalf("reciprocal route accepted a degenerate discriminant: %s", out)
			}
			if out, ok := tryIntegrateSinOverAffineSinSquare(parsed, "x"); ok {
				t.Fatalf("sin-over-square route accepted a degenerate discriminant: %s", out)
			}
			result, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil || IsNoElementaryAnswerOutput(result) || strings.Contains(result, "Undecided") {
				t.Fatalf("integration failed: %v %q", err, result)
			}
			if v := verifyRenderedAnswerNumeric(tc.integrand, result, "x"); v != renderedMatch {
				t.Fatalf("answer not verified (%s): %s", v, result)
			}
		})
	}
	// The non-degenerate symbolic family keeps its closed form (purely numeric denominators never
	// matched this route; they go through the numeric reciprocal routes).
	for _, integrand := range []string{"1/(a+b*cos(x))", "1/(a+b*sin(x))", "1/(a+b*sin(x)+c*cos(x))"} {
		parsed, _ := parser.Parse(integrand)
		if _, ok := tryIntegrateReciprocalAffineSinCos(parsed, "x"); !ok {
			t.Fatalf("%s: non-degenerate reciprocal no longer handled by its route", integrand)
		}
	}
}

// The squared-denominator closed form of tryIntegrateSinOverAffineSinSquare spelled B^2-C^2 with a
// bare negative number, so a negative numeric coefficient was squared with the wrong sign
// (sin(x)/(3-sin(x))^2 used 3^2+1^2 = 10 for 3^2-1^2 = 8). Every answer must verify.
func TestSinOverAffineSinSquareNegativeCoefficientMdz9k(t *testing.T) {
	for _, integrand := range []string{
		"sin(x)/(3-sin(x))^2", "sin(x)/(-3+sin(x))^2", "sin(x)/(-3-sin(x))^2", "2*sin(2*x+1)/(5-2*sin(2*x+1))^2",
		"sin(x)/(a-b*sin(x))^2", "sin(x)/(3+sin(x))^2",
	} {
		parsed, _ := parser.Parse(integrand)
		out, ok := tryIntegrateSinOverAffineSinSquare(parsed, "x")
		if !ok {
			t.Fatalf("%s: route declined", integrand)
		}
		if v := verifyRenderedAnswerNumeric(integrand, out, "x"); v != renderedMatch {
			t.Fatalf("%s: route answer not verified (%s): %s", integrand, v, out)
		}
	}
}
