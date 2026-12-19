package polynomial

import "testing"

func TestRewriteLnAsLog(t *testing.T) {
	for _, tc := range []struct {
		in, want string
		ok       bool
	}{
		{"ln(x)", "log(x)", true},
		{"Ln(x)/(1+x)", "log(x)/(1 + x)", true},
		{"(a+b*ln(c*(d+e*x)^n))/(f+g*x)", "(a + b*log(c*(d + e*x)^n))/(f + g*x)", true},
		{"ln(ln(x))", "log(log(x))", true},
		{"-ln(x)^2", "-(log(x)^2)", true},
		{"log(x)/x", "", false},
		{"sin(x)", "", false},
		{"ln(x, 2)", "", false}, // not the one-argument logarithm
	} {
		got, ok := rewriteLnAsLog(tc.in)
		if ok != tc.ok || (ok && got != tc.want) {
			t.Errorf("rewriteLnAsLog(%q) = %q, %v; want %q, %v", tc.in, got, ok, tc.want, tc.ok)
		}
	}
}

// TestLnSpellingReachesDilogarithmRoutes: the OpenSymbolicRules integrands of casbench bench H write ln, and
// ln(d+e*x)/(f+g*x) was undecided where log(d+e*x)/(f+g*x) is answered in polylog(2, ...).
func TestLnSpellingReachesDilogarithmRoutes(t *testing.T) {
	set1 := map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "n": 1.5}
	set2 := map[string]float64{"a": 0.9, "b": 2.2, "c": 0.5, "d": 1.5, "par_e": 2.0, "f": 1.3, "g": 1.6, "n": 1.5}
	for _, integrand := range []string{
		"ln(d+par_e*x)/(f+g*x)",
		"(a+b*ln(c*(d+par_e*x)^n))/(f+g*x)",
		"ln(c*(d+par_e*x)^n)/x",
		"ln(x)*ln(d+par_e*x)/x",
		"Ln(d+par_e*x)^2/x",
	} {
		benchStyleVerified(t, integrand, set1, set2)
	}
}
