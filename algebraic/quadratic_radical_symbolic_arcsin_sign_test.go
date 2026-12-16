package algebraic_test

// Symbolic parameters must not take the real arcsin closed form of a quadratic radical.
//
// For y^2 = A*x^2 + B*x + C with A = -s^2, the form (coeff/s)*arcsin(-(2*A*x + B)/R) has
// derivative sign(s*y/R) * coeff/y, because sqrt(1 - w^2) = 2*|s*y/R|. With A, B, C rational
// numbers s and R are the positive roots and the sign is +1. With a symbol in A, B or C the
// "roots" are formal elements of the coefficient field (s = b and R = 2*a for
// y^2 = a^2 - b^2*x^2), the parameters range over both signs, and the form is wrong for a < 0:
//
//	d/dx arcsin(b*x/a) = sign(a) * b / sqrt(a^2 - b^2*x^2)   for real a, b.
//
// The principal-branch complex-AD veto refused that answer at a = -1.3, b = -2.7, so the three
// RUBI rows below were reported Undecided rather than answered. The arctan form
//
//	INT coeff*dx/y = -(coeff/s) * arctan((2*A*x + B)/(2*s*y))
//
// uses s only through s^2 = -A and is invariant under s -> -s, so it holds for every parameter
// value. The tests here check the PRINTED answer at parameter bindings of BOTH signs: a test
// sampling only positive parameters cannot see this bug.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// signSafeSamples are off the real axis, so no sample sits on a sqrt branch cut, and they avoid
// the poles and branch points of every integrand below for every binding in signSafeBindings.
var signSafeSamples = []complex128{
	complex(0.31, 0.27), complex(-0.43, 0.19), complex(0.57, -0.33), complex(0.12, 0.41),
	complex(-0.28, -0.22), complex(0.46, 0.08), complex(-0.52, 0.36), complex(0.21, -0.47),
}

// signSafeBindings carries the parameters in four sign combinations. Two of them have the first
// parameter negative (a < 0, resp. d < 0), the case the arcsin form gets wrong; the third
// parameter, when there is one, is a shift and takes both signs too.
func signSafeBindings(names ...string) []map[string]complex128 {
	values := [][]float64{
		{2, 3, 1.5},
		{-3, -2, 0.7},
		{-2, 3, -1.2},
		{3, -2, 0.9},
	}
	out := make([]map[string]complex128, 0, len(values))
	for _, row := range values {
		b := map[string]complex128{}
		for i, name := range names {
			b[name] = complex(row[i], 0)
		}
		out = append(out, b)
	}
	return out
}

// renderedMatchesIntegrand reports the worst relative error of d/dx(rendered) against the
// integrand over signSafeSamples at one parameter binding, and how many samples were usable.
func renderedMatchesIntegrand(t *testing.T, integrand, rendered string, binding map[string]complex128) (worst float64, used int) {
	t.Helper()
	var bs []curveBinding
	for name, v := range binding {
		bs = append(bs, constBinding(name, v))
	}
	for _, x := range signSafeSamples {
		got, err := derivativeOfRendered(rendered, x, bs...)
		if err != nil {
			t.Fatalf("%s: differentiating %q at x=%v: %v", integrand, rendered, x, err)
		}
		want, err := evalIntegrandComplex(integrand, x, bs...)
		if err != nil {
			t.Fatalf("%s: evaluating the integrand at x=%v: %v", integrand, x, err)
		}
		if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
			continue
		}
		if d := cmplx.Abs(got-want) / (1 + cmplx.Abs(want)); d > worst {
			worst = d
		}
		used++
	}
	return worst, used
}

// TestSymbolicQuadraticRadicalArcsinTailIsSignSafe integrates the family y^2 = d^2 - e^2*x^2 (and
// its a,b twin) with symbolic parameters and checks the printed answer at every sign combination.
// The first three rows are the RUBI rows that were Undecided; the rest sweep the surrounding
// family: the bare 1/y, a polynomial numerator, and an origin pole, so the arctan tail is
// produced by the same constructor from different Hermite remainders.
func TestSymbolicQuadraticRadicalArcsinTailIsSignSafe(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
	}{
		{"sqrt(a^2-b^2*x^2)/(a+b*x)^2", []string{"a", "b"}},
		{"(a^2-b^2*x^2)^(3/2)/(a+b*x)^4", []string{"a", "b"}},
		{"(d^2-e^2*x^2)^(7/2)/(d+e*x)^8", []string{"d", "e"}},
		{"1/sqrt(a^2-b^2*x^2)", []string{"a", "b"}},
		{"x^2/sqrt(a^2-b^2*x^2)", []string{"a", "b"}},
		{"sqrt(a^2-b^2*x^2)/x^2", []string{"a", "b"}},
		{"(a^2-b^2*x^2)^(5/2)/(a+b*x)^6", []string{"a", "b"}},
		{"sqrt(d^2-e^2*x^2)/(d+e*x)^3", []string{"d", "e"}},
		// A coefficient with a symbol only in C (A = -9 is a rational number, R = 12*a is in k).
		{"1/sqrt(4*a^2-9*x^2)", []string{"a"}},
		{"sqrt(4*a^2-9*x^2)/x^2", []string{"a"}},
		// A and C both carry the parameter and -A = 2*a is not a square in k: the constructor
		// declines and another route answers; the printed answer is still checked at both signs.
		{"1/sqrt(3-2*a*x^2)", []string{"a"}},
		{"x^2/sqrt(a^2-x^2)", []string{"a"}},
		// A shifted family: A = -b^2, B = -2*b*c, C = a^2-c^2, R = 2*a*b, so the arcsin argument
		// exists in k and only the sign makes it wrong.
		{"1/sqrt(a^2-(b*x+c)^2)", []string{"a", "b", "c"}},
		{"(b*x+c)/sqrt(a^2-(b*x+c)^2)", []string{"a", "b", "c"}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Fatalf("expected an elementary primitive (this is a genus-0 integral), got %q", rendered)
			}
			t.Logf("%s = %s", tc.integrand, rendered)
			for _, binding := range signSafeBindings(tc.params...) {
				worst, used := renderedMatchesIntegrand(t, tc.integrand, rendered, binding)
				if used < 6 {
					t.Fatalf("binding %v: only %d usable samples", binding, used)
				}
				if worst > 1e-7 {
					t.Fatalf("PRINTED answer does not differentiate to the integrand at %v: worst relative error %.3e\nrendered: %s",
						binding, worst, rendered)
				}
			}
		})
	}
}

// TestSignHarnessSeparatesTheOldArcsinTailFromTheNewOne gives the sign test teeth: the old
// answer to INT dx/sqrt(a^2-b^2*x^2), (1/b)*arcsin(b*x/a), is exact for a > 0 and wrong for
// a < 0, and the harness must say so. Without this control a verifier that accepted everything
// would make the family test above vacuous. The 1.01x copy of the correct answer is the second
// control: it must fail at every binding.
func TestSignHarnessSeparatesTheOldArcsinTailFromTheNewOne(t *testing.T) {
	const integrand = "1/sqrt(a^2-b^2*x^2)"
	const oldArcsin = "(1/b)*arcsin(b*x/a)"

	positive := map[string]complex128{"a": complex(2, 0), "b": complex(3, 0)}
	if worst, used := renderedMatchesIntegrand(t, integrand, oldArcsin, positive); used < 6 || worst > 1e-7 {
		t.Fatalf("a=2,b=3: the arcsin form should differentiate correctly (worst %.3e, %d samples)", worst, used)
	}
	for _, negative := range []map[string]complex128{
		{"a": complex(-3, 0), "b": complex(-2, 0)},
		{"a": complex(-2, 0), "b": complex(3, 0)},
	} {
		worst, used := renderedMatchesIntegrand(t, integrand, oldArcsin, negative)
		if used < 6 || worst < 0.1 {
			t.Fatalf("%v: the arcsin form must be refuted for a < 0 (worst %.3e, %d samples)", negative, worst, used)
		}
	}

	rendered, err := polynomial.IntegrateStringWithParams(integrand, "x", []string{"a", "b"})
	if err != nil {
		t.Fatalf("integration failed: %v", err)
	}
	tampered := "(101/100)*(" + rendered + ")"
	for _, binding := range signSafeBindings("a", "b") {
		if worst, used := renderedMatchesIntegrand(t, integrand, tampered, binding); used < 6 || worst < 1e-3 {
			t.Fatalf("%v: the 1.01x copy of %q must be rejected (worst %.3e, %d samples)", binding, rendered, worst, used)
		}
	}
}

// TestNumericQuadraticRadicalsKeepTheArcsinTail pins that rational-number coefficients are
// untouched: there s and R are positive rational roots, the sign is decided, and the arcsin
// form is exact.
func TestNumericQuadraticRadicalsKeepTheArcsinTail(t *testing.T) {
	cases := []struct{ integrand, want string }{
		{"1/sqrt(4-9*x^2)", "(1/3)*arcsin((3*x)/2)"},
		{"1/sqrt(1-x^2)", "arcsin(x)"},
	}
	for _, tc := range cases {
		got, err := polynomial.IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if strings.TrimSpace(got) != tc.want {
			t.Errorf("%s:\n got  %s\n want %s", tc.integrand, got, tc.want)
		}
	}
}
