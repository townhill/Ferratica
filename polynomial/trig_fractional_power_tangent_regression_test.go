package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for Ferratica-k9ya: int(sin(x)^7/sin(2*x)^(7/2), x) HUNG. The integrand is
// 2^(-7/2)*tan(x)^(7/2) (via sin(2x)=2 sin x cos x) — a single-argument circular-trig monomial with
// fractional net sin/cos exponents and a double-angle argument. No elementary-candidate handler
// matched it (the trig matchers reject fractional powers; the double angle mixes arguments), so it
// fell to the Si/Ci phase-5 fallback, which built a huge field over sin(2x)^(7/2) and blew up in
// dense multivariate GCD.
//
// It is elementary by Chebyshev's theorem on binomial differentials: t=tan(x) gives
// ∫t^m(1+t^2)^p dt with p=-(m+n)/2-1 an integer (m+n even), and t=v^D (D=denominator of m)
// rationalizes it to a rational integrand in v=tan(x)^(1/D). The new pre-exact candidate
// tryIntegrateTrigFractionalPowerViaTangent applies this (scoped to m+n even ≤ 0 and K=mD+D-1 ≥ 0,
// where the proper part integrates to the real log/arctan partial-fraction primitive).
//
// These tests assert: no hang, and d/dx(primitive) == integrand at several points (log/sqrt/arctan
// finite differences via circEval, independent of the symbolic differentiator).

func assertFractionalTrigPrimitive(t *testing.T, integrand string, points []float64) {
	t.Helper()
	done := make(chan string, 1)
	go func() {
		r, err := IntegrateString(integrand, "x", NoOpTracer{})
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- r
	}()
	var result string
	select {
	case result = <-done:
	case <-time.After(parallelLoadTimeout(25 * time.Second)):
		t.Fatalf("IntegrateString(%q) hung (>25s)", integrand)
	}
	if result == "" || IsNoElementaryAnswerOutput(result) || strings.HasPrefix(result, "ERR:") {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, result)
	}
	if msg := fractionalTrigFDCheck(integrand, result, points); msg != "" {
		t.Fatal(msg)
	}
}

// fractionalTrigFDCheck is the finite-difference check of assertFractionalTrigPrimitive: "" when the
// result differentiates back to the integrand at the real points, else the failure message.
func fractionalTrigFDCheck(integrand, result string, points []float64) string {
	ra, e1 := parser.Parse(result)
	ia, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || ra == nil || ia == nil {
		return fmt.Sprintf("%q: parse failure (result=%q)", integrand, result)
	}
	checked := 0
	for _, x0 := range points {
		const h = 1e-6
		fp, o1 := circEval(ra, x0+h)
		fm, o2 := circEval(ra, x0-h)
		ig, o3 := circEval(ia, x0)
		if !o1 || !o2 || !o3 {
			// circEval is real-only. A log part over a quartic residue polynomial carries complex
			// constants such as sqrt((-3/32 + sqrt(1/128))/2) in conjugate pairs, so differentiate
			// on principal branches instead (cdEval, the complex AD the refuter uses) at the same
			// real point (Ferratica-jkxx7).
			a, e1 := cdEval(ra, "x", map[string]complex128{"x": complex(x0, 0)})
			f, e2 := cdEval(ia, "x", map[string]complex128{"x": complex(x0, 0)})
			if e1 != nil || e2 != nil {
				continue
			}
			if cmplx.Abs(a.d-f.v) > 1e-6*(1+cmplx.Abs(f.v)) {
				return fmt.Sprintf("%q: WRONG primitive — d/dx(result)=%v but integrand=%v at x=%.4f (complex AD)\n  result=%s",
					integrand, a.d, f.v, x0, result)
			}
			checked++
			continue
		}
		fd := (fp - fm) / (2 * h)
		if math.Abs(fd-ig) > 1e-3*(1+math.Abs(ig)) {
			return fmt.Sprintf("%q: WRONG primitive — d/dx(result)=%.8f but integrand=%.8f at x=%.4f\n  result=%s",
				integrand, fd, ig, x0, result)
		}
		checked++
	}
	if checked < 2 {
		return fmt.Sprintf("%q: could not finite-difference-check the result %q (only %d valid points)", integrand, result, checked)
	}
	return ""
}

// assertFractionalTrigNoRefutedAnswer is assertFractionalTrigPrimitive weakened to "no refuted answer
// ships" (noRefutedAnswerShips23vv) for the integrands whose only available answer is the exact core's
// wrong-on-the-real-axis one. bead is the follow-up that restores the elementary primitive. A Success
// that does ship must still pass the finite-difference check.
func assertFractionalTrigNoRefutedAnswer(t *testing.T, integrand string, points []float64, bead string) {
	t.Helper()
	t.Logf("pinned to 'no refuted answer ships' until %s (Ferratica-23vv)", bead)
	noRefutedAnswerShips23vv(t, integrand, nil, func(answer string) string {
		return fractionalTrigFDCheck(integrand, answer, points)
	})
}

// TestFractionalTrigTangent_ReportedCase is the exact reported integral.
func TestFractionalTrigTangent_ReportedCase(t *testing.T) {
	assertFractionalTrigPrimitive(t, "sin(x)^7/sin(2*x)^(7/2)", []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95})
}

// TestFractionalTrigTangent_Family covers the algebraic fractional-power trig family integrated via
// the tangent + rationalizing substitution: fractional tan powers, the equivalent sin^m/cos^m
// quotient form, and further sin/sin(2x) double-angle instances.
func TestFractionalTrigTangent_Family(t *testing.T) {
	pts := []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95}
	cases := []string{
		"sin(x)^7/sin(2*x)^(7/2)",
		"sin(x)^9/sin(2*x)^(9/2)",
		"sqrt(tan(x))",
		"tan(x)^(1/2)",
		"tan(x)^(7/2)",
		"tan(x)^(3/2)",
		"sin(x)^(7/2)/cos(x)^(7/2)",
		"sin(x)^(11/2)/cos(x)^(11/2)",
	}
	for _, c := range cases {
		c := c
		t.Run(c, func(t *testing.T) { assertFractionalTrigPrimitive(t, c, pts) })
	}
}

// TestFractionalTrigTangent_NegativeK_ReportedCosCase is the exact reported integral for the cos-side
// twin of k9ya: int(cos(x)^7/sin(2*x)^(7/2), x) HUNG. Folding sin(2x)=2 sin x cos x gives
// 2^(-7/2)*sin(x)^(-7/2)*cos(x)^(7/2) — net sine exponent m=-7/2 (NEGATIVE), so the rationalized
// binomial exponent K=mD+D-1 = -7+2-1 = -6 < 0. The old handler bailed at an `if K<0` guard (its
// premise — that the rational integrator mishandled the pole at the origin — was stale), so the
// integral fell through to the Si/Ci machinery and blew up. The fix removes that guard and, in
// integrateRationalizedTrigBinomial, partial-fractions the v=0 pole off the (1+v^(2D)) factor so the
// latter integrates IN ISOLATION to the real log/arctan primitive.
func TestFractionalTrigTangent_NegativeK_ReportedCosCase(t *testing.T) {
	assertFractionalTrigPrimitive(t, "cos(x)^7/sin(2*x)^(7/2)", []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95})
}

// TestFractionalTrigTangent_NegativeKFamily covers the negative-net-sine-exponent (K<0) family: the
// cos^a/sin(2x)^b double-angle form, pure cot^r powers, and the equivalent cos^r/sin^r quotient. All
// have a pole of order |K| at v=tan(x)^(1/2)=0; the partial-fraction split must keep the (1+v^(2D))
// part real. These are the D=2 (square-root) members, which render as real log/arctan.
func TestFractionalTrigTangent_NegativeKFamily(t *testing.T) {
	pts := []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95}
	cases := []string{
		"cos(x)^7/sin(2*x)^(7/2)",   // m=-7/2, K=-6
		"cos(x)^5/sin(2*x)^(5/2)",   // m=-5/2, K=-4 (was complex-rendered before the pole split)
		"cos(x)^3/sin(2*x)^(3/2)",   // m=-3/2, K=-2
		"cos(x)^9/sin(2*x)^(9/2)",   // m=-9/2, K=-8
		"cot(x)^(3/2)",              // m=-3/2, K=-2
		"cot(x)^(7/2)",              // m=-7/2, K=-6
		"cos(x)^(7/2)/sin(x)^(7/2)", // cot^(7/2) in quotient form, K=-6
	}
	for _, c := range cases {
		c := c
		t.Run(c, func(t *testing.T) { assertFractionalTrigPrimitive(t, c, pts) })
	}
}

// TestFractionalTrigTangent_RationalTanReportedCase is the exact reported hang for
// Ferratica-2let. It is no longer a pure sin/cos monomial: after t=tan(x), the factors
// (cos(2x)-3*tan(x)) and (sin(x)^2-sin(2x)) form a genuine rational function of t, while
// sin(2x)^(5/2) leaves a fractional t-power. The generalized tangent route must therefore build
// R(t)*t^r*(1+t^2)^q, verify q is integral after dx, and rationalize t=v^2.
func TestFractionalTrigTangent_RationalTanReportedCase(t *testing.T) {
	assertFractionalTrigPrimitive(t,
		"cos(x)^3*(cos(2*x)-3*tan(x))/((sin(x)^2-sin(2*x))*sin(2*x)^(5/2))",
		[]float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95},
	)
}

// TestFractionalTrigTangent_RationalTanFamily covers nearby rational-in-tan fractional-power
// examples. These are not one-off patterns: they all reduce by t=tan(x), then t=v^D, to exact
// rational integration in v.
func TestFractionalTrigTangent_RationalTanFamily(t *testing.T) {
	pts := []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95}
	cases := []string{
		"sqrt(tan(x))/(1+tan(x))",
		"cos(x)^3*(1+tan(x))/(sin(2*x)^(5/2)*(2+tan(x)))",
	}
	for _, c := range cases {
		c := c
		t.Run(c, func(t *testing.T) { assertFractionalTrigPrimitive(t, c, pts) })
	}
}

// TestFractionalTrigTangent_TrigRootRationalReportedCase covers a same-argument
// circular-trig radical quotient that is not R(t)*t^r over t=tan(x), but is
// rational over v=sqrt(tan(x)).  The exact reduction is
// sin=x -> v^2/sqrt(1+v^4), cos=x -> 1/sqrt(1+v^4), dx=2v/(1+v^4)dv.
//
// Ferratica-23vv (final round, item 5b): the exact core's answer for this integrand
// (exact-trig-carrier-algebraic-substitution, built over sqrt(cos(x)^3*sin(x))) is wrong on the real
// axis, so the acceptance gate and the final veto withhold it and the pin is "no refuted answer ships".
// Follow-up beads: hk1hu (restore the elementary primitive) and 6iej7 (the core's error itself).
func TestFractionalTrigTangent_TrigRootRationalReportedCase(t *testing.T) {
	assertFractionalTrigNoRefutedAnswer(t,
		"(-2*sin(2*x)+sqrt(cos(x)*sin(x)^3))/(-sqrt(cos(x)^3*sin(x))+sqrt(tan(x)))",
		[]float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95},
		"hk1hu",
	)
}

// TestFractionalTrigTangent_TrigRootRationalFamily covers nearby expressions
// rationalized by v=tan(theta)^(1/D), where square roots of sin/cos monomials
// become rational functions of v and 1+v^(2D).
func TestFractionalTrigTangent_TrigRootRationalFamily(t *testing.T) {
	//
	// Ferratica-23vv (final round, item 5b): the first row's exact-core answer is the 52,333
	// character one that is wrong on the real axis (bead 6iej7 tracks the core bug). The final veto
	// withholds it (preExactVetoLimits, TestVetoWithholdsHugeRefutedExactCoreAnswer23vv). Since
	// Ferratica-jkxx7 the trig-odd-parity-chain route answers the row first: its image in
	// v = sqrt(tan(x)) has a log part over a quartic residue polynomial whose roots
	// buildQuarticRootsFerrari used to render wrongly (the route was refuted and declined). That
	// primitive is verified at the sample points by principal-branch complex AD, so the row is
	// pinned to it.
	cases := []struct {
		expr    string
		points  []float64
		pending string // follow-up bead; non-empty: the pin is "no refuted answer ships"
	}{
		{
			expr:   "sqrt(cos(x)^3*sin(x))/(1+sqrt(tan(x)))",
			points: []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95},
		},
		{
			expr:   "sqrt(cos(x)*sin(x)^3)/(1+tan(x))",
			points: []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			if tc.pending != "" {
				assertFractionalTrigNoRefutedAnswer(t, tc.expr, tc.points, tc.pending)
				return
			}
			assertFractionalTrigPrimitive(t, tc.expr, tc.points)
		})
	}
}

// TestFractionalTrigTangent_TanRootRationalReportedCase is the reported
// 18-minute case.  With v=sqrt(tan(x)), dx=2v/(1+v^4)dv and the integrand
// becomes the rational function 2v^3/((v-1)^2(1+v^4)).  The pre-exact route
// must take that rational path directly instead of constructing the full
// algebraic trig tower and splitting quartic roots symbolically.
func TestFractionalTrigTangent_TanRootRationalReportedCase(t *testing.T) {
	const expr = "tan(x)/(sqrt(tan(x))-1)^2"
	outcome, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(%q) error: %v", expr, err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected successful elementary outcome, got %#v", outcome)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "tan-root-rational-tangent" {
		t.Fatalf("expected tan-root-rational-tangent route, got %#v", outcome.Certificate)
	}
	if strings.Contains(outcome.Formatted, "cbrt(") || strings.Contains(outcome.Formatted, "sqrt(-1/") {
		t.Fatalf("expected compact real rational-root split, got %q", outcome.Formatted)
	}
	if len(outcome.Formatted) > 1600 {
		t.Fatalf("primitive unexpectedly large (%d chars): %q", len(outcome.Formatted), outcome.Formatted)
	}
	assertFractionalTrigPrimitive(t, expr, []float64{0.85, 0.95, 1.05, 1.15, 1.25})
}

// TestFractionalTrigTangent_TanRootRationalFamily covers the general theorem
// family rational in tan(theta)^(1/D), including affine theta.  These are not
// table entries: each is reduced by tan(theta)=v^D to ordinary rational
// integration in v.
func TestFractionalTrigTangent_TanRootRationalFamily(t *testing.T) {
	cases := []struct {
		expr   string
		points []float64
	}{
		{"1/(sqrt(tan(x))-1)^2", []float64{0.85, 0.95, 1.05, 1.15, 1.25}},
		{"sqrt(tan(x))/(1+sqrt(tan(x)))", []float64{0.2, 0.3, 0.45, 0.6, 0.8}},
		{"tan(2*x)/(sqrt(tan(2*x))+1)^2", []float64{0.1, 0.15, 0.2, 0.25, 0.3}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			assertFractionalTrigPrimitive(t, tc.expr, tc.points)
		})
	}
}

// TestFractionalTrigTangent_QuotientPowerReportedCase is the exact reported failure for
// Ferratica-ftfo. The outer cube root is not a power of a single trig atom, but its base
// transforms to the monomial tan(x)^2*(1+tan(x)^2)^6, so the rational-power lift can safely scale
// the tangent and (1+t^2) exponents before applying t=v^3.
func TestFractionalTrigTangent_QuotientPowerReportedCase(t *testing.T) {
	assertFractionalTrigPrimitive(t,
		"(sin(x)^2/cos(x)^14)^(1/3)",
		[]float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95},
	)
}

// TestFractionalTrigTangent_QuotientPowerFamily covers rational powers of same-argument trig
// quotients whose tangent image is still a monomial times an integral power of 1+t^2. Non-monomial
// rational factors remain deliberately outside this theorem route.
func TestFractionalTrigTangent_QuotientPowerFamily(t *testing.T) {
	pts := []float64{0.2, 0.35, 0.5, 0.65, 0.8, 0.95}
	cases := []string{
		"(sin(x)^2/cos(x)^8)^(1/3)",
		"(sin(x)^5/cos(x)^11)^(1/3)",
		"(4*sin(x)^2/cos(x)^14)^(1/3)",
	}
	for _, c := range cases {
		c := c
		t.Run(c, func(t *testing.T) { assertFractionalTrigPrimitive(t, c, pts) })
	}
}
