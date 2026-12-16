package algebraic_test

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-s3bey, end to end. On a conic w^2 = m(x) over Q(params) a Hermite remainder
// whose poles sit over a prime irreducible over K of degree 2 has a quadratic residue orbit
// z^2 + p0 with PARAMETRIC p0. The log part now builds Trager's secant block y - z*T(x)
// (algebraic/quadratic_secant_branch.go) and the answer is a RootSum of z*log(y - z*T(x)).
//
// Independent check, as in the gaqc tests: the PRINTED answer is re-parsed from scratch and
// differentiated by the forward-mode chain rule (rootsum_rendered_verification_test.go), at points
// OFF the real axis and for several parameter sets including a NEGATIVE a, because sqrt(a) branches.

func s3beyConst(name string, v complex128) curveBinding {
	return curveBinding{name: name, f: func(complex128) cdual { return cdConst(v) }}
}

// s3beyBindings builds constant bindings from name/value pairs.
func s3beyBindings(vals map[string]complex128) []curveBinding {
	out := make([]curveBinding, 0, len(vals))
	for name, v := range vals {
		out = append(out, s3beyConst(name, v))
	}
	return out
}

// s3beySamples are off the real axis and inside the unit disc (away from the branch cuts of
// sqrt((1-x^2)/(1+x^2)) and sqrt(a(x-1)(x+2)) alike).
var s3beySamples = []complex128{
	complex(0.3, 0.2), complex(0.4, -0.15), complex(-0.35, 0.25), complex(0.6, 0.3),
	complex(-0.5, -0.2), complex(0.15, 0.4), complex(-0.2, -0.35), complex(0.7, -0.1),
}

// s3beySamplesAwayFromMidline are for m = a(x-1)(x+2): for a > 0 the radicand a(x^2+x-2) is
// negative real on the whole line Re x = -1/2, a branch cut of sqrt, and a sample ON it is
// decided by rounding (the printed y and the integrand's y can land on opposite sides, which
// reads as "the derivative is minus the integrand"). Keep every sample >= 0.1 away from it.
var s3beySamplesAwayFromMidline = []complex128{
	complex(0.3, 0.2), complex(0.4, -0.15), complex(-0.35, 0.25), complex(0.6, 0.3),
	complex(-0.8, -0.2), complex(0.15, 0.4), complex(-0.2, -0.35), complex(0.7, -0.1),
}

// s3beyCheck runs assertRenderedPrimitive for every parameter set and logs the worst relative
// difference between the derivative of the printed answer and the integrand (the log is what a
// reviewer reads; assertRenderedPrimitive is what fails the test).
func s3beyCheck(t *testing.T, integrand, rendered string, samples []complex128) {
	t.Helper()
	worst := 0.0
	for _, params := range s3beyParamSets {
		bindings := s3beyBindings(params)
		assertRenderedPrimitive(t, integrand, rendered, samples, 1e-8, bindings...)
		for _, x := range samples {
			got, err := derivativeOfRendered(rendered, x, bindings...)
			if err != nil {
				t.Fatalf("derivative at %v: %v", x, err)
			}
			want, err := evalIntegrandComplex(integrand, x, bindings...)
			if err != nil {
				t.Fatalf("integrand at %v: %v", x, err)
			}
			if r := cmplx.Abs(got-want) / (1 + cmplx.Abs(want)); r > worst {
				worst = r
			}
		}
	}
	t.Logf("verified at %d parameter sets x %d sample points (a>0 and a<0): worst |d/dx(printed) - integrand|/(1+|integrand|) = %.3g",
		len(s3beyParamSets), len(samples), worst)
}

func s3beyIntegrate(t *testing.T, integrand string, params ...string) *polynomial.IntegrationOutcome {
	t.Helper()
	out, err := polynomial.IntegrateExpr(integrand, "x", &polynomial.IntegrateOptions{
		Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true,
		DisplayMode: polynomial.AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr(%q): %v", integrand, err)
	}
	return out
}

// s3beyRequireCoreLogPart asserts the exact core produced an elementary result carrying a
// logarithmic part, i.e. the secant route was actually reached (and not a string-level fallback).
func s3beyRequireCoreLogPart(t *testing.T, out *polynomial.IntegrationOutcome) {
	t.Helper()
	if strings.Contains(out.Formatted, "Non-elementary") {
		t.Fatalf("reported non-elementary: status %v, %q", out.Status, out.Formatted)
	}
	if out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.ExactResult.LogParts) == 0 {
		t.Fatalf("the exact core produced no elementary result with a log part: status %v, %q, exact %+v",
			out.Status, out.Formatted, out.ExactResult)
	}
}

var s3beyParamSets = []map[string]complex128{
	{"A": 1.3, "B": 0.7, "C": 2.1, "a": 1.7, "d": 0.9, "k": 1.4},
	{"A": 1.3, "B": 0.7, "C": 2.1, "a": -1.3, "d": 0.9, "k": 1.4},
	{"A": -0.8, "B": 1.9, "C": -1.1, "a": 2.6, "d": -1.2, "k": -0.6},
	{"A": 0.9, "B": -1.6, "C": 0.5, "a": -0.7, "d": 1.8, "k": 2.2},
}

// The reproduction of the plan, in the variable x (the u-space integrand of the tan substitution):
// the descended curve is y3^2 = 2a(1-x^2), the Hermite remainder A1/(8d(x^4-1))*y3 with
// A1 = 8A+6B+5C, and the residues over x^2+1 form the orbit z^2 = -a*A1^2/(256 d^2).
func TestSecantEndToEnd_Reproduction(t *testing.T) {
	integrand := "(((1-x^2)/(1+x^2)))^(1/2)*(A+B*((1-x^2)/(1+x^2))+C*((1-x^2)/(1+x^2))^2)*sqrt(a+a*((1-x^2)/(1+x^2)))*2/(d*(1+x^2))"
	out := s3beyIntegrate(t, integrand, "A", "B", "C", "a", "c", "d", "k")
	t.Logf("status=%v semantics=%v\nanswer: %s", out.Status, out.Semantics, out.Formatted)
	s3beyRequireCoreLogPart(t, out)
	s3beyCheck(t, integrand, out.Formatted, s3beySamples)
}

// Variations of the same family: other constants under the radical and a lone A (B = C = 0).
func TestSecantEndToEnd_ReproductionVariations(t *testing.T) {
	cases := []string{
		"sqrt((1-x^2)/(1+x^2))*(A+B*(1-x^2)/(1+x^2))*sqrt(3*a+3*a*(1-x^2)/(1+x^2))*2/(d*(1+x^2))",
		"sqrt((1-x^2)/(1+x^2))*A*sqrt(a+a*(1-x^2)/(1+x^2))*2/(d*(1+x^2))",
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			out := s3beyIntegrate(t, integrand, "A", "B", "C", "a", "c", "d", "k")
			t.Logf("answer: %s", out.Formatted)
			s3beyRequireCoreLogPart(t, out)
			s3beyCheck(t, integrand, out.Formatted, s3beySamples)
		})
	}
}

// A different conic and a different pole prime: m = a(x-1)(x+2) is the constant -3a modulo
// x^2+x+1, so the residues over that prime form the orbit z^2 = a*k^2/9. The branch points x = 1,
// -2 carry residue 0. Before the secant this was reported as non-elementary.
func TestSecantEndToEnd_OtherConicOtherPrime(t *testing.T) {
	integrand := "k*sqrt(a*(x-1)*(x+2))/((x-1)*(x+2)*(x^2+x+1))"
	out := s3beyIntegrate(t, integrand, "a", "k")
	t.Logf("answer: %s", out.Formatted)
	s3beyRequireCoreLogPart(t, out)
	s3beyCheck(t, integrand, out.Formatted, s3beySamplesAwayFromMidline)
}

// The same family with NUMERIC parameters keeps its established genus-0 completion (arctan/log
// forms); the secant is only used for parametric orbits.
func TestSecantEndToEnd_NumericOrbitKeepsGenusZeroCompletion(t *testing.T) {
	integrand := "(((1-x^2)/(1+x^2)))^(1/2)*(1+2*((1-x^2)/(1+x^2))+3*((1-x^2)/(1+x^2))^2)*sqrt(1+1*((1-x^2)/(1+x^2)))*2/(1*(1+x^2))"
	out := s3beyIntegrate(t, integrand)
	t.Logf("answer: %s", out.Formatted)
	if strings.Contains(out.Formatted, "Non-elementary") {
		t.Fatalf("reported non-elementary: %q", out.Formatted)
	}
	if strings.Contains(out.Formatted, "Σ") {
		t.Fatalf("a numeric orbit must keep its arctan/log rendering, got a RootSum: %s", out.Formatted)
	}
	assertRenderedPrimitive(t, integrand, out.Formatted, s3beySamples, 1e-8)
}

// Negative: the genus-1 curve w^2 = (x-a)(x^2+1) with a pole at x^2+2. The lucky-norm test
// (degree 3 > 2) would refuse a secant, and a parametric orbit on a cubic radicand is not admitted
// to the branch-aware construction at all. The outcome must be what it was before: never an
// elementary primitive (these integrals are not elementary, and the integrator must not claim so).
func TestSecantEndToEnd_GenusOneIsNotFalselyElementary(t *testing.T) {
	for _, integrand := range []string{
		"1/((x^2+2)*sqrt((x-a)*(x^2+1)))",
		"(x^2+3)/((x^2+2)*sqrt((x-a)*(x^2+1)))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			out := s3beyIntegrate(t, integrand, "a")
			t.Logf("status=%v semantics=%v answer: %s", out.Status, out.Semantics, out.Formatted)
			if out.Status == polynomial.IntegrationStatusSuccess {
				t.Fatalf("a genus-1 integral was reported as a success: %q", out.Formatted)
			}
			if strings.Contains(out.Formatted, "log(") || strings.Contains(out.Formatted, "Σ") {
				t.Fatalf("a genus-1 integral was printed with a logarithmic part: %q", out.Formatted)
			}
			if out.ExactResult != nil && out.ExactResult.IsElementary {
				t.Fatalf("the exact core claims an elementary result: %+v", out.ExactResult)
			}
		})
	}
}

// Negative control for the harness itself: changing the first logarithm's argument
// must invalidate the derivative, independently of the choice of secant or chart.
func TestSecantEndToEnd_HarnessRejectsTamperedAnswer(t *testing.T) {
	integrand := "k*sqrt(a*(x-1)*(x+2))/((x-1)*(x+2)*(x^2+x+1))"
	out := s3beyIntegrate(t, integrand, "a", "k")
	bindings := s3beyBindings(s3beyParamSets[0])
	assertRenderedPrimitive(t, integrand, out.Formatted, s3beySamplesAwayFromMidline, 1e-8, bindings...)
	tampered := strings.Replace(out.Formatted, "log(", "log(1 + ", 1)
	if tampered == out.Formatted {
		t.Fatalf("expected a logarithm to tamper with: %s", out.Formatted)
	}
	bad := 0
	for _, x := range s3beySamplesAwayFromMidline {
		got, err := derivativeOfRendered(tampered, x, bindings...)
		if err != nil {
			t.Fatalf("derivative of the tampered answer at %v: %v", x, err)
		}
		want, err := evalIntegrandComplex(integrand, x, bindings...)
		if err != nil {
			t.Fatalf("integrand at %v: %v", x, err)
		}
		if cmplx.Abs(got-want) > 1e-6*(1+cmplx.Abs(want)) {
			bad++
		}
	}
	if bad < len(s3beySamplesAwayFromMidline)-1 {
		t.Fatalf("the tampered answer matched the integrand at %d of %d samples; the harness is not discriminating",
			len(s3beySamplesAwayFromMidline)-bad, len(s3beySamplesAwayFromMidline))
	}
}
