package polynomial

import (
	"regexp"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-mdz9k: tryIntegratePureTrigWeierstrassDirect built the integrand with a
// FieldBuilder that registers the parameter e (and pi) as the constant-field variable c1, and
// returned the rational integrator's string unmapped, so RUBI 4.2.8 answers were spelled in c1, a
// symbol the integrand does not have. The route now maps the constants back to their source spelling.
func TestPureTrigWeierstrassRestoresConstantNamesMdz9k(t *testing.T) {
	internal := regexp.MustCompile(`\bc[0-9]+\b`)
	for _, integrand := range []string{
		"(A+B*cos(d+e*x)+C*sin(d+e*x))/(a+b*cos(d+e*x))^2",
		"(A+B*cos(d+e*x)+C*sin(d+e*x))/(a+b*cos(d+e*x))",
		"sin(d+e*x)/(a+b*cos(d+e*x))^2",
		"(A+B*cos(d+f*x)+C*sin(d+f*x))/(a+b*cos(d+f*x))^2",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("%s: parse %v", integrand, errs)
		}
		out, ok := tryIntegratePureTrigWeierstrassDirect(parsed, "x")
		if !ok {
			t.Fatalf("%s: route declined", integrand)
		}
		if internal.MatchString(out) {
			t.Fatalf("%s: answer leaks an internal constant name: %s", integrand, out)
		}
		if strings.Contains(integrand, "e*x") && !strings.Contains(out, "e") {
			t.Fatalf("%s: answer lost the parameter e: %s", integrand, out)
		}
		if v := verifyRenderedAnswerNumeric(integrand, out, "x"); v != renderedMatch {
			t.Fatalf("%s: answer not verified (%s): %s", integrand, v, out)
		}
	}
	// pi is registered the same way; its answer must spell pi, not c1 (its numeric check is not
	// decisive at the sweep's far samples, so only the spelling is pinned here).
	parsed, _ := parser.Parse("(A+B*cos(pi*x)+C*sin(pi*x))/(a+b*cos(pi*x))^2")
	if out, ok := tryIntegratePureTrigWeierstrassDirect(parsed, "x"); !ok || internal.MatchString(out) || !strings.Contains(out, "pi") {
		t.Fatalf("pi-slope row: ok=%v answer %s", ok, out)
	}
}
