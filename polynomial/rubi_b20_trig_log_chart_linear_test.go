package polynomial

import (
	"strings"
	"testing"
)

// RUBI Timofeev lines 556 and 559 (Ferratica-b20d5): an exponential times a quotient of trig sums.
// The trig-log chart reads products; a sum factor in the numerator is split by linearity and the total is
// certified against the original integrand. `e` is a declared parameter in the corpus rows.
func TestTrigLogChartLinearSplitB20(t *testing.T) {
	for _, r := range []struct {
		integrand string
		params    []string
	}{
		{"e^x*(1+sin(x))/(1-cos(x))", []string{"e"}},
		{"e^x*(1-cos(x))/(1-sin(x))", []string{"e"}},
		{"exp(2*x)*(3+2*sin(x))/(1+cos(x))", nil},
		{"a^x*(1+cos(x))/(1-cos(x))", []string{"a"}},
	} {
		got := b20Certified(t, r.integrand, r.params)
		if !strings.Contains(got, "Hypergeometric2F1") {
			t.Fatalf("%s: expected a 2F1 answer, got %s", r.integrand, got)
		}
	}
}

// A term the charts cannot read makes the whole split decline (no partial answer).
func TestTrigLogChartLinearSplitDeclinesB20(t *testing.T) {
	parsed := mustParseForTest(t, "exp(x)*(1+sin(x^2))/(1-cos(x))")
	if a, ok := integrateByLinearTerms(parsed, "x", func(term string) (string, bool) {
		return trigLogChartTermAnswer(term, "x", nil)
	}); ok {
		t.Fatalf("expected a decline, got %s", a)
	}
}
