package polynomial

import (
	"strings"
	"testing"
)

// RUBI batch 22, 3.3 rows log(x)*log(a+b*x)^2/x and log(f*x^m)*(a+b*log(c*(d+e*x)^n))^2/x
// (Ferratica-1y6g9 item 1): the weight-4 two-letter integral int u1*u2^2/(x-beta), beta the letter of u1
// (integrate_log_polylog_weight4.go). Rule (c) alone cycled between it and its mirror image until the depth limit.

// Every answer is certified against the original integrand by complex AD and accepted on the real axis, which
// includes the intervals beyond both branch points (the closed form uses no functional equation).
func TestLogPolylogWeightFourTwoLetters(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		params []string
	}{
		{"numeric letters 0 and 1", "log(x)*log(1-x)^2/x", nil},
		{"corpus row, parametric letter", "log(x)*log(a+b*x)^2/x", []string{"a", "b"}},
		{"corpus row, constants inside both logs", "log(f*x^m)*(a+b*log(c*(d+e*x)^n))^2/x", []string{"a", "b", "c", "d", "e", "f", "m", "n"}},
		{"non-unit residue", "log(x^3)*log(a+b*x)^2/x", []string{"a", "b"}},
		{"shifted pole", "log(x-1)*log(a+b*x)^2/(x-1)", []string{"a", "b"}},
		{"numeric letters 2 and -3", "log(x-2)*log(x+3)^2/(x-2)", nil},
		{"mirror image through rule (c)", "log(x)^2*log(a+b*x)/(a+b*x)", []string{"a", "b"}},
		{"with a lower-weight companion", "(1+log(x))*log(a+b*x)^2/x", []string{"a", "b"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			answer := lpRoundThreeAnswer(t, tc.expr, tc.params)
			if !strings.Contains(answer, "polylog(4") {
				t.Fatalf("%s: expected a weight-4 term, got %s", tc.expr, answer)
			}
		})
	}
}

// The neighbours that passed before keep their route: the new rule reads only (1, 2) over the letter of the
// first-power symbol, so none of them gains the C = log(1/(1-z)) term of the closed form. The first, second and
// fourth have weight 3 and no Li_4.
func TestLogPolylogWeightFourLeavesNeighboursAlone(t *testing.T) {
	cases := []struct {
		expr       string
		weightFour bool
	}{
		{"log(x)*log(a+b*x)/x", false},
		{"log(a+b*x)^2/x", false},
		{"log(x)^2*log(a+b*x)/x", true},
		{"log(x)*log(a+b*x)^2/x^2", false},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			answer := lpRoundThreeAnswer(t, tc.expr, []string{"a", "b"})
			if strings.Contains(answer, "log(1/") {
				t.Fatalf("%s: answer went through the weight-4 closed form: %s", tc.expr, answer)
			}
			if got := strings.Contains(answer, "polylog(4"); got != tc.weightFour {
				t.Fatalf("%s: polylog(4, .) present = %v, want %v: %s", tc.expr, got, tc.weightFour, answer)
			}
		})
	}
}

// Weight 5 and above over two letters is outside classical polylogarithms in general: the route declines, and
// the public result is undecided, never a verdict.
func TestLogPolylogWeightFiveStillDeclines(t *testing.T) {
	for _, expr := range []string{
		"log(x)*log(a+b*x)^3/x",
		"log(x)^2*log(a+b*x)^2/x",
	} {
		t.Run(expr, func(t *testing.T) {
			if answer, ok := lpRun(t, expr, []string{"a", "b"}); ok {
				t.Fatalf("%s: expected a decline, got %s", expr, answer)
			}
			got, err := IntegrateStringWithParams(expr, "x", []string{"a", "b"})
			if err != nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if !strings.Contains(got, UndecidedIntegralText) {
				t.Fatalf("%s: want undecided, got %s", expr, got)
			}
		})
	}
}

// The two corpus rows through the public pipeline.
func TestLogPolylogWeightFourCorpusRows(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"log(x)*log(a+b*x)^2/x", []string{"a", "b"}},
		{"log(f*x^m)*(a+b*log(c*(d+e*x)^n))^2/x", []string{"a", "b", "c", "d", "e", "f", "m", "n"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if strings.Contains(got, UndecidedIntegralText) || strings.Contains(got, "Non-elementary") {
				t.Fatalf("%s: no answer: %s", tc.expr, got)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, "") {
				t.Fatalf("%s: answer does not certify against the integrand: %s", tc.expr, got)
			}
			if CertifiesSpecialFunctionAntiderivative(tc.expr, "(11/10)*("+got+")", "x") {
				t.Fatalf("%s: the certificate accepted an 11/10-scaled answer", tc.expr)
			}
		})
	}
}
