package polynomial

// Ferratica-tgqac: the inverse-x quadratic-radical route
// (tryIntegrateInvVarSqrtSymbolicQuadratic) integrates K/(x*sqrt(A*x^2+B*x+C)) as
//
//	-K/sqrt(C) * log(g),  g = (2*sqrt(C)*sqrt(R) + B*x + 2*C)/x,
//
// and the pipeline accepts it as a theorem certificate. With y = sqrt(R) and its conjugate
// gbar = (-2*sqrt(C)*y + B*x + 2*C)/x, g*gbar = (B^2 - 4*A*C)/x^2. When the discriminant vanishes,
// R = C*(x - r)^2 and y/(x - r) is a constant (its square is C), so K(x)[y]/(y^2 - R) has the two
// components y = +-sqrt(C)*(x - r) (Schultz, Lemma 7.4, p.28), and g is identically 0 on one of
// them. An integral must hold on every component (Schultz §7.2, pp.28-29), so the route must
// decline there.
//
// RUBI batch 05 row 1/(x*sqrt(-4+12*x-9*x^2)): the route printed
// -log((2*sqrt(-4)*sqrt(-4+12*x-9*x^2)+12*x-8)/x)/sqrt(-4). On the real line sqrt(R) = i*|3x-2|,
// so g = 0 for every x > 2/3: the answer is log(0) at x = 1 and has the wrong derivative there.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// The route declines a radicand whose discriminant is zero in the coefficient field, numeric or
// parametric, whatever the sign of the constant term; it still accepts a nonzero discriminant.
func TestInverseXRouteDeclinesVanishingDiscriminantTgqac(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		accept    bool
	}{
		// B^2 - 4AC = 0: R is a constant times a square.
		{"1/(x*sqrt(-4+12*x-9*x^2))", false},
		{"1/(x*sqrt(-1+2*x-x^2))", false},
		{"1/(x*sqrt(-4-12*x-9*x^2))", false},
		{"1/(x*sqrt(4-12*x+9*x^2))", false},
		{"1/(x*sqrt(-2+4*x-2*x^2))", false},
		{"3/(x*sqrt(-4+12*x-9*x^2))", false},
		{"1/(x*sqrt(-a^2+2*a*b*x-b^2*x^2))", false},
		{"1/(x*sqrt(c*x^2-2*c*d*x+c*d^2))", false},
		{"1/(x*sqrt((a+b)^2*x^2-2*(a+b)*x+1))", false},
		// B^2 - 4AC != 0: the logarithm is never zero, the route applies.
		{"1/(x*sqrt(-4+12*x-8*x^2))", true},
		{"1/(x*sqrt(-4+12*x-10*x^2))", true},
		{"1/(x*sqrt(4-12*x+10*x^2))", true},
		{"1/(x*sqrt(a+b*x+c*x^2))", true},
		{"1/(x*sqrt(-a^2+2*a*b*x-b^2*x^2+1))", true},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", tc.integrand, errs)
			}
			got, ok := tryIntegrateInvVarSqrtSymbolicQuadratic(parsed, "x")
			if ok != tc.accept {
				t.Fatalf("route accepted=%v (answer %q), want accepted=%v", ok, got, tc.accept)
			}
		})
	}
}

// End to end, the double-root family integrates to an answer whose derivative equals the
// integrand at every real sample on both sides of the double root (variables are real,
// sqrt takes its principal value with sqrt(-1) = +i), and at complex samples of both signs.
func TestInverseXDoubleRootRadicandRealLineTgqac(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		xs        []float64
	}{
		// The reported row: double root 2/3, C = -4.
		{"1/(x*sqrt(-4+12*x-9*x^2))", []float64{-1.3, -0.4, 0.3, 0.6, 0.8, 1, 1.5, 3}},
		{"1/(x*sqrt(-1+2*x-x^2))", []float64{-2, -0.5, 0.4, 0.9, 1.2, 2, 5}},
		{"1/(x*sqrt(-4-12*x-9*x^2))", []float64{-3, -1, -0.8, -0.5, -0.2, 0.4, 2}},
		{"3/(x*sqrt(-4+12*x-9*x^2))", []float64{-0.5, 0.2, 0.5, 0.9, 2}},
		{"1/(2*x*sqrt(-9+6*x-x^2))", []float64{-1, 1, 2.5, 3.5, 6}},
		{"1/(x*sqrt(-2+4*x-2*x^2))", []float64{-1, 0.5, 0.9, 1.1, 3}},
		// C > 0: sqrt(R) = sqrt(C)*|x - r| on the real line; the same degeneracy.
		{"1/(x*sqrt(4-12*x+9*x^2))", []float64{-1, 0.3, 0.6, 0.8, 2}},
		{"1/(x*sqrt(1-2*x+x^2))", []float64{-1, 0.5, 0.9, 1.1, 4}},
		// The quartic image u = x^2 reaches the route through the reciprocal-quartic field route.
		{"1/(x*sqrt(-4+12*x^2-9*x^4))", []float64{-2, -0.7, -0.3, 0.3, 0.7, 0.9, 2}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", tc.integrand, err)
			}
			t.Logf("answer: %s", got)
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", tc.integrand, got)
			}
			if bad := ve7d1Mismatches(t, tc.integrand, got, ve7d1Reals(tc.xs...)); len(bad) > 0 {
				t.Fatalf("%q: the answer is wrong on the real line:\n  %s\nanswer: %s", tc.integrand, strings.Join(bad, "\n  "), got)
			}
			if v := verifyRenderedAnswerNumeric(tc.integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%q: complex-sample verdict %v, want Match\nanswer: %s", tc.integrand, v, got)
			}
		})
	}
}

// The parametric double-root family: the route declines, and the answer that ships instead
// matches the integrand at complex samples of both signs.
func TestInverseXDoubleRootRadicandParametricTgqac(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"1/(x*sqrt(-a^2+2*a*b*x-b^2*x^2))", []string{"a", "b"}},
		{"1/(x*sqrt(c*x^2-2*c*d*x+c*d^2))", []string{"c", "d"}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", tc.integrand, err)
			}
			t.Logf("answer: %s", got)
			if isNonElementaryOutputString(got) {
				// A decline is sound; a wrong answer is not. Only a shipped formula is checked.
				t.Skipf("%q declined (%q); the route-level test covers the decline", tc.integrand, got)
			}
			if v := verifyRenderedAnswerNumeric(tc.integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%q: complex-sample verdict %v, want Match\nanswer: %s", tc.integrand, v, got)
			}
		})
	}
}
