package polynomial

import (
	"regexp"
	"testing"

	"ferratica/parser"
)

// spsBind writes numbers for the parameters of text.
func spsBind(text string, values map[string]string) string {
	for name, value := range values {
		text = regexp.MustCompile(`\b`+name+`\b`).ReplaceAllString(text, "("+value+")")
	}
	return text
}

// The theorem of integrate_symbolic_power_sinusoid.go, checked by complex AD at two parameter bindings, with
// an 11/10 copy of the answer as the control that the check can fail.
func TestSymbolicPowerSinusoidTheorem(t *testing.T) {
	bindings := []map[string]string{
		{"n": "7/5", "a": "2", "b": "3", "c": "1/2", "k": "2"},
		{"n": "-5/3", "a": "1/3", "b": "-2", "c": "-1", "k": "3"},
	}
	for _, integrand := range []string{
		"x^n*cos(x)",
		"x^n*sin(x)",
		"x^n*sin(3*x)",
		"(a+b*x)^n*cos(x)",
		"(a+b*x)^n*sin(k*x+c)",
		"c*(a+b*x)^n*cos(k*x)/(a*3)",
		"sin(2*x+c)/(a+b*x)^n",
		"-(x^(n+1)*cos(k*x))",
	} {
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			answer, ok := symbolicPowerSinusoidAnswer(parsed, "x")
			if !ok {
				t.Fatal("declined")
			}
			for _, values := range bindings {
				f, g := spsBind(integrand, values), spsBind(answer, values)
				if !verifyHypergeometricAnswerByComplexAD(f, g, "x").Certifies() {
					t.Errorf("not certified at %v: %s", values, answer)
				}
				if verifyHypergeometricAnswerByComplexAD(f, "(11/10)*("+g+")", "x").Certifies() {
					t.Errorf("an 11/10 copy was certified at %v", values)
				}
			}
		})
	}
}

func TestSymbolicPowerSinusoidDeclines(t *testing.T) {
	for _, integrand := range []string{
		"x^3*cos(x)",         // numeric exponent: parts
		"cos(x)/x",           // Ci
		"sqrt(x)*sin(x)",     // Fresnel
		"x^n*cos(x)*sin(x)",  // not linearized
		"x^n*cos(x^2)",       // argument not affine
		"(a+b*x^2)^n*cos(x)", // base not affine
		"x^n*x^m*cos(x)",     // two powers
		"x^n*tan(x)",         // not a sinusoid
		"x^n/cos(x)",         // sinusoid in a denominator
		"x^x*cos(x)",         // exponent in the variable
		"x^n",                // no sinusoid
		"cos(x)",             // no power
	} {
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			if answer, ok := symbolicPowerSinusoidAnswer(parsed, "x"); ok {
				t.Errorf("answered %s", answer)
			}
		})
	}
}
