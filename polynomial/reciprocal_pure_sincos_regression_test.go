package polynomial

import (
	"math"
	"strings"
	"testing"

	"ferratica/parser"
)

// Regression for Ferratica-pi8b: ∫dx/(b·sin θ + c·cos θ) used to come back as a
// tangent-half-angle log whose argument is NEGATIVE on part of the real line, so a real evaluation
// returned NaN there.
//
// The fix emits the rectified primitive (1/(θ'·R))·atanh((c·sin θ − b·cos θ)/R), R = √(b²+c²) —
// see integrate_reciprocal_pure_sincos.go for the derivation and for why no choice of sign could
// have repaired the log form.
//
// WHAT THESE TESTS ARE REALLY GUARDING IS THE SAMPLE POINTS. pi8b recorded 1/(cos+sin) and
// 1/(2cos+sin) as CORRECT and only the other two as broken. They were all broken; the two that
// looked fine were sampled exclusively on the middle branch between the integrand's two poles,
// the one stretch where the old log argument was positive. Every case below is therefore sampled
// on BOTH sides of a pole, and outerBranchPoints exists to make that explicit rather than
// accidental.

// pi8bCase is an integrand together with sample points chosen to straddle its poles.
type pi8bCase struct {
	expr string
	// cosCoeff/sinCoeff describe the denominator c·cos(x) + b·sin(x), used to locate the poles.
	cosCoeff, sinCoeff float64
}

// outerBranchPoints returns sample points on BOTH sides of the pole nearest the origin. The poles
// of 1/(c·cos x + b·sin x) sit where cos(x−φ)=0, i.e. x = φ ± π/2 with φ = atan2(b, c).
func (c pi8bCase) outerBranchPoints() []float64 {
	phi := math.Atan2(c.sinCoeff, c.cosCoeff)
	lo, hi := phi-math.Pi/2, phi+math.Pi/2 // consecutive poles; (lo,hi) is the middle branch
	return []float64{
		lo - 0.35, // outside, below
		lo + 0.35, // inside
		hi - 0.35, // inside
		hi + 0.35, // outside, above
	}
}

func TestReciprocalPureSinCosIsRealOnEveryBranch_pi8b(t *testing.T) {
	cases := []pi8bCase{
		{"1/(cos(x)-sin(x))", 1, -1},
		{"1/(cos(x)+sin(x))", 1, 1},
		{"1/(sin(x)-cos(x))", -1, 1},
		{"1/(sin(x)+3*cos(x))", 3, 1},
		{"1/(sin(x)-3*cos(x))", -3, 1},
		{"1/(3*sin(x)-cos(x))", -1, 3},
		{"1/(2*cos(x)+sin(x))", 2, 1},
		{"1/(2*cos(x)-sin(x))", 2, -1},
		{"1/(5*cos(x)-2*sin(x))", 5, -2},
		{"1/(cos(x)-2*sin(x))", 1, -2},
		{"1/(4*sin(x)+cos(x))", 1, 4},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("this family is elementary, got %q", got)
			}
			// The rectified form is the point of the fix. A tan(x/2) answer here means the
			// generic half-angle route took it back over, which reintroduces both the negative
			// log argument and the spurious pole at x=pi.
			if !strings.Contains(got, "atanh") {
				t.Fatalf("expected the rectified atanh primitive, got %q", got)
			}
			// Real-valued on BOTH sides of a pole. This is the assertion pi8b's own reproducer
			// was missing: sampling only the middle branch hid the defect in two of four cases.
			pts := tc.outerBranchPoints()
			if !trigFDmatchesAtPoints(t, got, tc.expr, pts) {
				t.Fatalf("primitive is not real-valued / does not differentiate back at %v: %q",
					pts, got)
			}
		})
	}
}

// TestReciprocalPureSinCosHasNoSpuriousPole_pi8b covers the second defect of any tan(θ/2) form,
// independent of the sign problem: tan(θ/2) blows up at θ=π, where this integrand is perfectly
// smooth. Bronstein names exactly this — reversing u=tan(x/2) can introduce new singularities,
// which rectifying transformations remove (pdf/done/Bronstein.md, Exercise 2.8).
//
// 1/(cos x − sin x) at x=π is −1, entirely regular; the old primitive was unevaluable there.
func TestReciprocalPureSinCosHasNoSpuriousPole_pi8b(t *testing.T) {
	const expr = "1/(cos(x)-sin(x))"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	// x=pi is a regular point of the integrand and must be a regular point of the primitive.
	if !trigFDmatchesAtPoints(t, got, expr, []float64{math.Pi - 0.2, math.Pi, math.Pi + 0.2}) {
		t.Fatalf("primitive has a spurious singularity near x=pi, where the integrand is regular: %q", got)
	}
}

// TestReciprocalPureSinCosDeclinesOtherShapes_pi8b pins the handler's scope. It sits ahead of the
// general affine sin/cos route, so anything it wrongly claims is silently taken away from a
// handler that was integrating it correctly.
func TestReciprocalPureSinCosDeclinesOtherShapes_pi8b(t *testing.T) {
	for _, expr := range []string{
		"1/(3*sin(x))",         // single trig term: log(tan(x/2)) family
		"1/(3*cos(x))",         // single trig term
		"1/(1+sin(x)+cos(x))",  // has a constant term: the general affine family
		"1/(x*sin(x)+cos(x))",  // non-constant coefficient
		"1/(sin(x)+cos(2*x))",  // mismatched arguments
		"1/(sin(x)+cos(x)+ x)", // trailing non-trig term
	} {
		t.Run(expr, func(t *testing.T) {
			parsed, perrs := parser.Parse(expr)
			if len(perrs) > 0 || parsed == nil {
				t.Fatalf("parse %s: %v", expr, perrs)
			}
			if _, ok := tryIntegrateReciprocalPureSinCos(parsed, "x"); ok {
				t.Fatalf("handler must decline %s — it belongs to another route", expr)
			}
		})
	}
}
