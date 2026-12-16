package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-w6zws. The algebraic core hands a conic integrand back to this cascade when
// SqrtQuadraticDecompositionHandles says the decomposition will answer, and for an UNBOUNDED
// radicand (a > 0) the only cascade route that does is the last resort,
// tryIntegrateSqrtQuadraticLastResort, which saw only explicit sqrt spellings. So
// (3+2*x^2)^(3/2)/(5+7*x)^2 ended undecided while (3+2*x^2)*sqrt(3+2*x^2)/(5+7*x)^2 was answered,
// one function field in two spellings (Ferratica-yhg4's invariant). The last resort now
// retries on the normalized odd-half-integer spelling, as the preempt wrapper already did.
func TestSqrtQuadraticLastResortSeesOddHalfIntegerPowers(t *testing.T) {
	// Members the decomposition answers in the sqrt spelling (it declines higher pole
	// multiplicities on its own, Ferratica-ni5p, in either spelling).
	cases := []struct{ power, sqrt string }{
		{"(3+2*x^2)^(3/2)/(5+7*x)^2", "(3+2*x^2)*sqrt(3+2*x^2)/(5+7*x)^2"},
		{"(3+2*x^2)^(3/2)/(5+7*x)", "(3+2*x^2)*sqrt(3+2*x^2)/(5+7*x)"},
		{"(x^2+1)^(3/2)/(x-2)^2", "(x^2+1)*sqrt(x^2+1)/(x-2)^2"},
		{"x*(2*x^2+5)^(3/2)/(3*x-1)", "x*(2*x^2+5)*sqrt(2*x^2+5)/(3*x-1)"},
	}
	for _, tc := range cases {
		t.Run(tc.power, func(t *testing.T) {
			parse := func(s string) ast.Expr {
				p, errs := parser.Parse(s)
				if len(errs) != 0 {
					t.Fatal(errs)
				}
				return p
			}
			fromPower, okP := tryIntegrateSqrtQuadraticLastResort(parse(tc.power), "x")
			fromSqrt, okS := tryIntegrateSqrtQuadraticLastResort(parse(tc.sqrt), "x")
			if !okS {
				t.Fatalf("the sqrt spelling %s is not answered by the last resort", tc.sqrt)
			}
			if !okP {
				t.Fatalf("the power spelling %s is not answered by the last resort", tc.power)
			}
			if fromPower != fromSqrt {
				t.Fatalf("the two spellings get different answers:\n power: %s\n sqrt:  %s", fromPower, fromSqrt)
			}
			assertRadicalPullbackDerivative(t, tc.power, fromPower, map[string]float64{})
		})
	}
}

// End to end: both spellings of each unbounded member are answered (which route answers first
// depends on the options; the reported member reached the last resort through the string API),
// every answer verifies by complex differentiation, and bounded members keep their preempt route.
func TestUnboundedConicPowerSpellingIsAnswered(t *testing.T) {
	run := func(input string) *IntegrationOutcome {
		t.Helper()
		out, err := IntegrateExpr(input, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: AlgebraicLogDisplayExplicit})
		if err != nil || out == nil {
			t.Fatalf("%s: %+v, %v", input, out, err)
		}
		return out
	}
	for _, tc := range []struct{ power, sqrt string }{
		{"(3+2*x^2)^(3/2)/(5+7*x)^2", "(3+2*x^2)*sqrt(3+2*x^2)/(5+7*x)^2"},
		{"(3+2*x^2)^(3/2)/(5+7*x)^5", "(3+2*x^2)*sqrt(3+2*x^2)/(5+7*x)^5"},
		{"(x^2+1)^(3/2)/(x-2)^2", "(x^2+1)*sqrt(x^2+1)/(x-2)^2"},
	} {
		t.Run(tc.power, func(t *testing.T) {
			for _, input := range []string{tc.power, tc.sqrt} {
				out := run(input)
				if out.Status != IntegrationStatusSuccess && out.Status != IntegrationStatusUnsupported {
					t.Fatalf("%s: no answer: status=%v %s", input, out.Status, out.Formatted)
				}
				if strings.TrimSpace(out.Formatted) == "" || strings.Contains(out.Formatted, "Undecided") || strings.Contains(out.Formatted, "Non-elementary") {
					t.Fatalf("%s: no answer: status=%v %s", input, out.Status, out.Formatted)
				}
				assertRadicalPullbackDerivative(t, input, out.Formatted, map[string]float64{})
			}
			// The string API is what the RUBI harness and the CLI use.
			s, err := IntegrateStringWithParams(tc.power, "x", nil)
			if err != nil || strings.Contains(s, "Undecided") || IsNoElementaryAnswerOutput(s) {
				t.Fatalf("string API: %q, %v", s, err)
			}
		})
	}
	for _, input := range []string{"sqrt(1-x^2)/(x-2)^2", "sqrt(3-x-10*x^2)/(3*x+2)"} {
		t.Run(input, func(t *testing.T) {
			out := run(input)
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != "bounded-rational-sqrt-quadratic-decomposition" {
				t.Fatalf("bounded control changed route: %+v", out.Certificate)
			}
			assertRadicalPullbackDerivative(t, input, out.Formatted, map[string]float64{})
		})
	}
}
