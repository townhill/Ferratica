package algebraic_test

// Commensurable exponentials must share one primitive generator (plan item 1.2).
//
// SOURCE. Bronstein Ch. 5, printed p.130 (Bronstein/Chapter 5/page_146.png), Def. 5.1.1 and
// Thm 5.1.2: t = exp(f) is a monomial when Dt/t is not a logarithmic derivative of a k-radical.
// For t = exp(c*x), Dt/t = c, so exp(c1*x) and exp(c2*x) with rational c1, c2 are ALWAYS
// algebraically dependent -- exp(2x) = (exp(x/2))^4 -- and the tower contains exactly one
// monomial, exp(g*x) with g the rational gcd of the exponents.
//
// THE DEFECT. CheckExpDependency detected the dependency correctly but ConstructElementaryExtension
// could only reject it ("exp((1/2)*x) is algebraically dependent on existing extension"), so
// e^(2*x)/(3-e^(1/2*x))^(3/4) failed with a hard conversion error. Detecting a dependency and
// having no way to act on it was the gap.
//
// Each case checks the VALUE: the printed answer is re-parsed by the verifier in
// rootsum_rendered_verification_test.go -- which shares no code with the integrator -- and
// differentiated by the chain rule.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func TestExponentialsShareAPrimitiveGenerator(t *testing.T) {
	cases := []struct {
		integrand string
		samples   []float64
	}{
		// The reported failure: exponents 2 and 1/2, generator exp(x/2), and a fractional power
		// on top. 3 - e^(x/2) > 0 needs x < 2*ln(3) ~ 2.197, so samples stay below it.
		{"e^(2*x)/(3-e^(1/2*x))^(3/4)", []float64{-1.5, -0.7, 0.2, 0.9, 1.4, 1.8}},
		// Controls: cases that already worked must be unaffected by the rewrite.
		{"e^(2*x)/(1+e^x)", []float64{-1.2, -0.4, 0.5, 1.3, 2.1, 3.0}},
		{"e^x + e^(2*x)", []float64{-1.2, -0.4, 0.5, 1.3, 2.1, 3.0}},
		{"1/(1+e^x)", []float64{-1.2, -0.4, 0.5, 1.3, 2.1, 3.0}},
		{"x*e^x", []float64{-1.2, -0.4, 0.5, 1.3, 2.1, 3.0}},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			res, err := polynomial.IntegrateString(c.integrand, "x")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if polynomial.IsNoElementaryAnswerOutput(res) || strings.TrimSpace(res) == "" {
				t.Fatalf("expected an elementary primitive, got %q", res)
			}
			worst := 0.0
			for _, xv := range c.samples {
				x := complex(xv, 0)
				got, e1 := derivativeOfRendered(res, x)
				want, e2 := evalIntegrandComplex(c.integrand, x)
				if e1 != nil || e2 != nil {
					t.Fatalf("x=%v: %v / %v\nrendered: %s", xv, e1, e2, res)
				}
				if r := cmplx.Abs(got-want) / (1 + cmplx.Abs(want)); r > worst {
					worst = r
				}
			}
			if worst > 1e-8 {
				t.Fatalf("the PRINTED answer does not differentiate to the integrand "+
					"(worst relative difference %.3e)\n%s", worst, res)
			}
			t.Logf("verified at %d points, worst %.3e", len(c.samples), worst)
		})
	}
}

// TestIndependentExponentialsKeepSeparateGenerators pins that the rewrite does NOT collapse
// exponentials whose exponents are incommensurable. exp(x) and exp(pi*x) have irrational ratio,
// so they are genuinely independent monomials and must stay that way; collapsing them would be
// unsound. The integrand need not integrate -- what matters is that it is not mangled into a
// false claim.
func TestIndependentExponentialsKeepSeparateGenerators(t *testing.T) {
	const in = "e^x*e^(pi*x)"
	res, err := polynomial.IntegrateString(in, "x")
	if err != nil {
		t.Logf("%s declined: %v (acceptable: the point is that it is not collapsed unsoundly)", in, err)
		return
	}
	if polynomial.IsNoElementaryAnswerOutput(res) {
		t.Logf("%s: non-elementary (acceptable)", in)
		return
	}
	worst := 0.0
	for _, xv := range []float64{-0.6, -0.2, 0.3, 0.7} {
		x := complex(xv, 0)
		got, e1 := derivativeOfRendered(res, x)
		want, e2 := evalIntegrandComplex(in, x)
		if e1 != nil || e2 != nil {
			t.Fatalf("x=%v: %v / %v", xv, e1, e2)
		}
		if r := cmplx.Abs(got-want) / (1 + cmplx.Abs(want)); r > worst {
			worst = r
		}
	}
	if worst > 1e-8 {
		t.Fatalf("incommensurable exponentials produced a WRONG answer (worst %.3e): %s", worst, res)
	}
	t.Logf("verified, worst %.3e", worst)
}
