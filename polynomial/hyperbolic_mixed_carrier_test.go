package polynomial

import (
	"fmt"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-23vv (final round, item 5b; follow-up bead cllv): the cosh(...)*(-cosh(2*...)+tanh(...))
// rows are pinned to "no refuted answer ships". The hyperbolic carrier route's answer can no longer be
// accepted without an exact certificate (the builder reads hyperbolic calls as opaque constants, the cllv
// exclusion), and the exp-rewrite fallback refuses these integrands with the core error
// "hyperbolic trig rewrite via exp is only supported with no existing extensions", which is an
// acceptable decline here. A Success must still differentiate back to the integrand.
func TestHyperbolicMixedCarrierReported(t *testing.T) {
	inputs := []string{
		"sinh(x)^2*sinh(2*x)/(1-sinh(x)^2)^(3/2)",
		"cosh(x)*(-cosh(2*x)+tanh(x))/((sinh(x)^2+sinh(2*x))*sqrt(sinh(2*x)))",
	}
	for _, theta := range []string{"x", "x/2", "-x"} {
		for _, p := range []int{1, 3, 5} {
			inputs = append(inputs, fmt.Sprintf("sinh(%s)^2*sinh(2*(%s))/(1-sinh(%s)^2)^(%d/2)", theta, theta, theta, p))
		}
		inputs = append(inputs, fmt.Sprintf("cosh(%s)*(-cosh(2*(%s))+tanh(%s))/((sinh(%s)^2+sinh(2*(%s)))*sqrt(sinh(2*(%s))))", theta, theta, theta, theta, theta, theta))
	}
	for _, input := range inputs {
		t.Run(input, func(t *testing.T) {
			// The theta = x/2 row still passes strictly and stays strict.
			if strings.HasPrefix(input, "cosh(") && !strings.HasPrefix(input, "cosh(x/2)") {
				noRefutedAnswerShips23vv(t, input, nil, func(out string) string {
					assertRadicalPullbackDerivative(t, input, out, nil)
					return ""
				}, "hyperbolic trig rewrite via exp is only supported with no existing extensions")
				return
			}
			out, err := IntegrateString(input, "x")
			if err != nil || out == "" || IsNoElementaryAnswerOutput(out) {
				t.Fatalf("%s: %v", out, err)
			}
			assertRadicalPullbackDerivative(t, input, out, nil)
		})
	}
}

func TestHyperbolicMultipleAngleIdentities(t *testing.T) {
	for _, input := range []string{
		"sinh(x)+sinh(2*x)+cosh(3*x)",
		"sinh(x/2)+cosh(3*x/2)",
		"sinh(-x)+sinh(-3*x)+cosh(-2*x)",
		"sinh(x)+cosh(13*x)",
	} {
		t.Run(input, func(t *testing.T) {
			e, _ := parser.Parse(input)
			out, changed := expandHyperbolicMultipleAngles(e, "x")
			if !changed {
				t.Fatal("multiple angle not expanded")
			}
			if _, ok := commonHyperbolicArgument(out); !ok {
				t.Fatal("arguments did not unify")
			}
			for _, x := range []complex128{0.13 + 0.2i, -0.31 + 0.1i} {
				a, err := cdEval(e, "x", map[string]complex128{"x": x})
				if err != nil {
					t.Fatal(err)
				}
				b, err := cdEval(out, "x", map[string]complex128{"x": x})
				if err != nil {
					t.Fatal(err)
				}
				if cmplx.Abs(a.v-b.v) > 1e-8*(1+cmplx.Abs(a.v)) || cmplx.Abs(a.d-b.d) > 1e-8*(1+cmplx.Abs(a.d)) {
					t.Fatalf("wrong expansion at %v: %s", x, formatExpr(out))
				}
			}
		})
	}
}
