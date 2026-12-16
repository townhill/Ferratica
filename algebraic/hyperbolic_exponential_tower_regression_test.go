package algebraic_test

// Mixed hyperbolic/exponential integrands: the verification target must be the integrand
// (Ferratica-tbv5).
//
// Every case below was reported "non-elementary" although the integrator had already produced
// the right primitive. The defect was in the REPRESENTATION, not in the integration and not in
// the gate.
//
// Risch requires a tower in which each generator is transcendental over the field below it. The
// parser cannot know that when it meets cosh(x), so hyperbolic calls are built as opaque symbols
// and RewriteHyperbolicToExponential later substitutes cosh(u) = (E + E^-1)/2 over E = exp(u).
// But cosh(u) is RATIONAL over Q(x)(E), so before that rewrite the pair (fNum,fDen) carries
// "cosh(x)" as an INDEPENDENT variable alongside E and therefore does not denote the integrand at
// all -- it denotes a function of two unrelated variables. IntegrateString captured that
// pre-rewrite pair as its verification target, so differentiating a correct answer and comparing
// it against that object reported a mismatch, and the correct primitive was discarded:
//
//	D(result) = (-2*t1^3 + 2*t1^2)/(t1^3 - 3*t1^2 + 3*t1 - 1)   [= -2t1^2/(t1-1)^2, correct]
//	expected  = (-t1)/(cosh(x) - 1)                             [cosh(x) still symbolic]
//
// The fix records the integrand the integrator actually worked on (IntegrationResult.WorkingNum)
// and verifies against that. It is NOT a relaxation of the gate: the rewrite is an identity, so
// the comparison is against the same function, expressed in the only field where both sides mean
// anything. The gate still runs at full strength on every case here -- these answers are returned
// precisely because they now pass it.
//
// The checks below are independent of that gate: they re-parse the PRINTED answer with the gaqc
// complex-AD harness, which shares no code with the integrator, and differentiate it by the chain
// rule. Samples avoid the real axis and stay clear of x = 0 and x = 2*pi*i*k, where e^x - 1 and
// 1 - cosh(x) vanish.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

var hyperbolicSamples = []complex128{
	complex(0.9, 0.4), complex(1.7, -0.35), complex(-1.2, 0.55),
	complex(2.3, 0.28), complex(-0.75, -0.62), complex(3.1, 0.47),
	complex(1.35, -0.83),
}

// assertHyperbolicPrimitive integrates and then checks the PRINTED answer differentiates back to
// the integrand at every usable sample.
func assertHyperbolicPrimitive(t *testing.T, integrand string, params ...string) string {
	t.Helper()
	var rendered string
	var err error
	if len(params) > 0 {
		rendered, err = polynomial.IntegrateStringWithParams(integrand, "x", params)
	} else {
		rendered, err = polynomial.IntegrateString(integrand, "x")
	}
	if err != nil {
		t.Fatalf("%s: integration failed: %v", integrand, err)
	}
	if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
		t.Fatalf("%s: expected an elementary primitive, got %q", integrand, rendered)
	}
	t.Logf("%s\n  = %s", integrand, rendered)

	// Bind any symbolic parameters to constants. Values avoid a = b and a = -b, where
	// 1/(a + b*tanh(x)) degenerates.
	paramValues := map[string]complex128{"a": complex(2.4, 0), "b": complex(0.7, 0)}
	bindings := make([]curveBinding, 0, len(params))
	for _, name := range params {
		v, ok := paramValues[name]
		if !ok {
			t.Fatalf("%s: no value for parameter %q", integrand, name)
		}
		bindings = append(bindings, constBinding(name, v))
	}

	checked := 0
	for _, x := range hyperbolicSamples {
		got, e1 := derivativeOfRendered(rendered, x, bindings...)
		if e1 != nil {
			t.Fatalf("%s: differentiating printed answer at x=%v: %v\nrendered: %s",
				integrand, x, e1, rendered)
		}
		want, e2 := evalIntegrandComplex(integrand, x, bindings...)
		if e2 != nil {
			t.Fatalf("%s: evaluating integrand at x=%v: %v", integrand, x, e2)
		}
		if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
			continue
		}
		if d := cmplx.Abs(got - want); d > 1e-7*(1+cmplx.Abs(want)) {
			t.Fatalf("%s: PRINTED answer does not differentiate to the integrand\n"+
				"  x=%v\n  d/dx(printed) = %v\n  integrand     = %v\n  |difference|  = %.3e\n"+
				"  rendered: %s", integrand, x, got, want, d, rendered)
		}
		checked++
	}
	if checked < 5 {
		t.Fatalf("%s: only %d usable samples; need at least 5", integrand, checked)
	}
	return rendered
}

// TestHyperbolicExponentialTowerReportedFailures covers exactly the integrands reported as
// non-elementary by the Timofeev parametric suite.
func TestHyperbolicExponentialTowerReportedFailures(t *testing.T) {
	t.Run("1/(a+b*tanh(x))", func(t *testing.T) {
		assertHyperbolicPrimitive(t, "1/(a+b*tanh(x))", "a", "b")
	})
	for _, integrand := range []string{
		"1/(e^(2*x)*cosh(x)^4)",
		"e^x/(1-cosh(x))",
		"e^x*(1+sinh(x))/(1+cosh(x))",
		"e^x*(1-sinh(x))/(1-cosh(x))",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertHyperbolicPrimitive(t, integrand)
		})
	}
}

// TestHyperbolicExponentialTowerVariations sweeps the surrounding family rather than only the
// reported points. Each mixes an explicit e^x with a hyperbolic call, which is what forces the
// dependent-generator rewrite; a case whose only generator is hyperbolic never exercises it.
func TestHyperbolicExponentialTowerVariations(t *testing.T) {
	for _, integrand := range []string{
		"e^x/(1+cosh(x))",
		"e^x*sinh(x)",
		"e^x*cosh(x)",
		"e^(2*x)/(1+cosh(x))",
		"sinh(x)/(e^x+cosh(x))",
		"1/(e^x*cosh(x)^2)",
		"tanh(x)*e^x",
		"e^x/(1+tanh(x))",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertHyperbolicPrimitive(t, integrand)
		})
	}
}

// TestHyperbolicOnlyIntegrandsUnaffected pins the neighbouring behaviour the fix must not move:
// integrands with no explicit exponential still go through the direct hyperbolic route, which the
// change deliberately leaves ahead of the rewrite in Integrate's phase order.
func TestHyperbolicOnlyIntegrandsUnaffected(t *testing.T) {
	for _, integrand := range []string{
		"sinh(x)",
		"cosh(x)",
		"tanh(x)",
		"sinh(x)*cosh(x)",
		"1/cosh(x)^2",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertHyperbolicPrimitive(t, integrand)
		})
	}
}
