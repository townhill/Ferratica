package algebraic_test

import (
	"math/cmplx"
	"testing"

	"ferratica/polynomial"
)

// Independent verification of the RENDERED gpe6 answer (Ferratica-gpe6).
//
// The relation-aware route has its own in-pipeline certificates, but those judge INTERNAL
// objects. This re-parses the printed string with the gaqc verifier -- which shares no code with
// the integrator -- and differentiates it by the chain rule with the parameter a bound to
// concrete values. Same reasoning as gaqc: this repo has shipped answers whose internal
// verification passed, and the RootSum rendering path is not covered by the exact gate.
func TestGpe6RenderedAnswerDifferentiatesToIntegrand(t *testing.T) {
	const integrand = "(-a+x-sqrt(1+a^2))/((-a+x+sqrt(1+a^2))*sqrt((-a+x)*(1+x^2)))"
	rendered, err := polynomial.IntegrateStringWithParams(integrand, "x", []string{"a"})
	if err != nil {
		t.Fatalf("integration failed: %v", err)
	}
	t.Logf("rendered: %s", rendered)

	for _, aVal := range []float64{0.3, 1.0, 2.5, -0.7} {
		aBind := curveBinding{name: "a", f: func(complex128) cdual { return cdConst(complex(aVal, 0)) }}
		// x > a keeps (x-a)(1+x^2) > 0, i.e. on the real branch.
		for _, xv := range []float64{aVal + 0.9, aVal + 1.7, aVal + 3.1, aVal + 5.4,
			aVal + 8.2, aVal + 12.5} {
			x := complex(xv, 0)
			got, e1 := derivativeOfRendered(rendered, x, aBind)
			want, e2 := evalIntegrandComplex(integrand, x, aBind)
			if e1 != nil || e2 != nil {
				t.Fatalf("a=%v x=%v: %v / %v", aVal, xv, e1, e2)
			}
			if d := cmplx.Abs(got - want); d > 1e-7*(1+cmplx.Abs(want)) {
				t.Fatalf("a=%v x=%v: d/dx(rendered)=%v integrand=%v |diff|=%.3e",
					aVal, xv, got, want, d)
			}
		}
		t.Logf("a=%-5v verified at 6 points", aVal)
	}
}
