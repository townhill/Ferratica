package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression: differentiating an antiderivative that contains a quotient of two radicals
// (e.g. u = sqrt(1+x)/sqrt(x)) and the square u² used to HANG in the exact-field
// differentiation simplifier and produced a WRONG derivative.
//
// Root cause: buildSqrt cached `radicand → variable` whenever ensureSqrtOfRational returned
// a value with unit denominator and a non-empty leading PolyMV.Var — but for a radicand that
// is a PRODUCT of existing quadratic radicals (sqrt(x²+x) = sqrt(x)·sqrt(x+1) = y2·y1) the
// leading var is y1 while the value is the product y2·y1, NOT y1. Caching sqrt(x²+x) → y1
// falsely equated sqrt(x²+x) with sqrt(x+1), so a later sqrt(1+x)/sqrt(x) collapsed to
// sqrt(x+1); the log operand lost the sqrt(x) factor and the derivative was wrong, while the
// unreduced y2²·y1² terms made Simplify crawl. The fix caches only a SINGLE generator (1·v).
//
// This is the Apostol Rubi case TestRubiIndependentTestSuitesApostolProblemsNumeric/sqrt(x+x^2)/x.

// differentiateMatchesNumeric differentiates `antideriv` and checks the derivative evaluates
// to `integrand` at several points (and does not hang or leak internal tower variables).
func differentiateMatchesNumeric(t *testing.T, antideriv string, integrand func(float64) float64) {
	t.Helper()
	done := make(chan string, 1)
	go func() {
		out, err := DifferentiateString(antideriv, "x")
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- out
	}()
	var out string
	select {
	case out = <-done:
	case <-time.After(parallelLoadTimeout(30 * time.Second)):
		t.Fatalf("DifferentiateString(%q) hung (>30s)", antideriv)
	}
	if strings.HasPrefix(out, "ERR:") || out == "" {
		t.Fatalf("%q: differentiation failed: %q", antideriv, out)
	}
	if strings.Contains(out, "y1") || strings.Contains(out, "y2") || strings.Contains(out, "t3") {
		t.Fatalf("%q: derivative leaked an internal tower variable: %s", antideriv, out)
	}
	ra, errs := parser.Parse(out)
	if len(errs) > 0 || ra == nil {
		t.Fatalf("%q: derivative did not parse: %s", antideriv, out)
	}
	checked := 0
	for _, x0 := range []float64{0.2, 0.5, 0.9, 1.5, 2.7, 4.0} {
		got, ok := circEval(ra, x0)
		if !ok {
			continue
		}
		want := integrand(x0)
		if math.Abs(got-want) > 1e-5*(1+math.Abs(want)) {
			t.Fatalf("%q: d/dx WRONG at x=%g: got %g, want %g\n  derivative=%s", antideriv, x0, got, want, out)
		}
		checked++
	}
	if checked < 3 {
		t.Fatalf("%q: could not evaluate the derivative at enough points (%d)", antideriv, checked)
	}
}

// TestSqrtQuotientRadicalDiff_ApostolCase is the exact antiderivative the Apostol Numeric
// suite differentiates for ∫sqrt(x+x^2)/x dx; d/dx must recover sqrt(x+x^2)/x = sqrt((1+x)/x).
func TestSqrtQuotientRadicalDiff_ApostolCase(t *testing.T) {
	anti := "(-2)*((((-1/2)*sqrt(1 + x))/sqrt(x))/((sqrt(1 + x)/sqrt(x))^2 - 1) + (1/4)*log((sqrt(1 + x)/sqrt(x) - 1)/(sqrt(1 + x)/sqrt(x) + 1)))"
	differentiateMatchesNumeric(t, anti, func(x float64) float64 { return math.Sqrt(x+x*x) / x })
}

// TestSqrtQuotientRadicalDiff_Family covers the underlying defect directly: differentiating
// expressions built from a quotient/square of two distinct radicals must stay correct.
func TestSqrtQuotientRadicalDiff_Family(t *testing.T) {
	cases := []struct {
		anti string
		d    func(float64) float64
	}{
		// d/dx (sqrt(1+x)/sqrt(x)) handled via field tower with y1=sqrt(x+1), y2=sqrt(x).
		{"(sqrt(1+x)/sqrt(x))^2", func(x float64) float64 { return -1 / (x * x) }},                   // u² = (1+x)/x, d = -1/x²
		{"sqrt(x)*sqrt(1+x)", func(x float64) float64 { return (2*x + 1) / (2 * math.Sqrt(x*x+x)) }}, // d sqrt(x²+x)
	}
	for _, c := range cases {
		c := c
		t.Run(c.anti, func(t *testing.T) { differentiateMatchesNumeric(t, c.anti, c.d) })
	}
}

// TestSqrtProductRadicandNotCachedAsSingleVar guards the precise fix: sqrt(x²+x) must build
// as the product of the existing y1=sqrt(x+1), y2=sqrt(x) (not be cached to a single var),
// so that a subsequently built sqrt(1+x)/sqrt(x) is NOT collapsed to sqrt(x+1). Building the
// square (sqrt(1+x)/sqrt(x))² is the poisoning trigger that the old cache mishandled.
func TestSqrtProductRadicandNotCachedAsSingleVar(t *testing.T) {
	b := NewFieldBuilder("x")
	mustBuildIn(t, b, "sqrt(1+x)")
	mustBuildIn(t, b, "sqrt(x)")
	mustBuildIn(t, b, "(sqrt(1+x)/sqrt(x))^2")
	u := mustBuildIn(t, b, "sqrt(1+x)/sqrt(x)").Simplify().String()
	if !strings.Contains(u, "y2") {
		t.Fatalf("sqrt(1+x)/sqrt(x) collapsed to sqrt(x+1) (lost the sqrt(x)=y2 factor): %s", u)
	}
}

func mustBuildIn(t *testing.T, b *FieldBuilder, s string) *RationalFunc {
	t.Helper()
	p, err := parseStandaloneExpr(s)
	if err != nil {
		t.Fatalf("parse %q: %v", s, err)
	}
	p = normalizeStandaloneExpr(p, "x")
	r, err := b.Build(p)
	if err != nil {
		t.Fatalf("build %q: %v", s, err)
	}
	return r
}
