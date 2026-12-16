package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestExecuteStandaloneCommandRepl_AsymptoticSpecialCommands(t *testing.T) {
	cases := []struct {
		input string
		want  []string
	}{
		{"watson_lemma(exp(-x), x, 1, 0, z, 2)", []string{"watson_lemma(exp(-x), x, 1, 0, z, 2) =", "1/z", "remainder = O("}},
		{"steepest_descent(1, -t^2, t, 0, z)", []string{"steepest_descent(1, -t^2, t, 0, z) =", "method = steepest descent", "h''(point) = -2"}},
		{"stationary_phase(1, t^2, t, 0, x)", []string{"stationary_phase(1, t^2, t, 0, x) =", "method = stationary phase", "exp(i*pi/4)"}},
		{"besselj_stationary_phase(n, x)", []string{"besselj_stationary_phase(n, x) =", "function = BesselJ(n, x)", "sqrt(2/(pi*(x)))"}},
		{"airy_ai(x, 1)", []string{"airy_ai(x, 1) =", "function = AiryAi(x)", "asymptotic = exp("}},
		{"airy_bi(x, 1)", []string{"airy_bi(x, 1) =", "function = AiryBi(x)", "exp((2/3)"}},
		{"fresnel_c(x, 1)", []string{"fresnel_c(x, 1) =", "function = FresnelC(x)", "sqrt(pi/8)"}},
		{"fresnel_s(x, 1)", []string{"fresnel_s(x, 1) =", "function = FresnelS(x)", "sqrt(pi/8)"}},
	}

	for _, tc := range cases {
		out, handled, err := executeStandaloneCommandRepl(tc.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s returned error: %v", tc.input, err)
		}
		if !handled {
			t.Fatalf("expected %s to be handled", tc.input)
		}
		for _, want := range tc.want {
			if !strings.Contains(out, want) {
				t.Fatalf("expected output for %s to contain %q, got %q", tc.input, want, out)
			}
		}
	}
}
