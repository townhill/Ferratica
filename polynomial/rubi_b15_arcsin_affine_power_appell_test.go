package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// RUBI 5.1.4: (d+e*x)^m*(a+b*arcsin(c*x)) with a symbolic m was undecided; the by-parts remainder
// (d+e*x)^(m+1)/sqrt(1-c^2*x^2) is an Appell F1 function in t = d+e*x
// (integrate_inverse_sine_affine_power_remainder.go, Ferratica-f9379).
func TestRubiB15ArcsinAffinePowerAppell(t *testing.T) {
	for _, row := range []struct {
		integrand string
		params    []string
	}{
		{"(d+e*x)^m*(a+b*arcsin(c*x))", []string{"a", "b", "c", "d", "e", "m"}},
		{"(d+e*x)^m*(a+b*arccos(c*x))", []string{"a", "b", "c", "d", "e", "m"}},
		{"(d+e*x)^m*arcsin(c*x)", []string{"c", "d", "e", "m"}},
		{"(2+3*x)^m*arcsin(x)", []string{"m"}},
		{"(d+e*x)^m*(a+b*arcsin(c*x+f))", []string{"a", "b", "c", "d", "e", "f", "m"}},
	} {
		t.Run(row.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(answer, "AppellF1(") {
				t.Fatalf("no Appell F1 function in %q", answer)
			}
			if _, ok := inverseTrigSubstitutionCheck(row.integrand, answer, "x"); !ok {
				t.Errorf("answer is not certified: %s", answer)
			}
			if _, ok := inverseTrigSubstitutionCheck(row.integrand, "(11/10)*("+answer+")", "x"); ok {
				t.Errorf("an 11/10 copy of the answer was certified")
			}
		})
	}
}

// The remainder integrator declines outside its shape.
func TestInverseSineAffinePowerRemainderDeclines(t *testing.T) {
	for _, row := range []struct{ g, u string }{
		{"(d+e*x)^3", "c*x"},         // numeric power
		{"(d+e*x^2)^m", "c*x"},       // base not affine
		{"(d+e*x)^m", "c*x^2"},       // u not affine
		{"(d+e*x)^m*sin(x)", "c*x"},  // a sinusoid
		{"(d+e*x)^m*(f+x)^n", "c*x"}, // two powers
		{"x", "c*x"},                 // no power
	} {
		g, errsG := parser.Parse(row.g)
		u, errsU := parser.Parse(row.u)
		if len(errsG) > 0 || len(errsU) > 0 {
			t.Fatal(row)
		}
		if answer, ok := inverseSineAffinePowerRemainder(g, u, 1, "x"); ok {
			t.Errorf("%s over sqrt(1-(%s)^2): answered %s", row.g, row.u, answer)
		}
	}
}
