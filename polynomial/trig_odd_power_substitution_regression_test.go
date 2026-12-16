package polynomial

import (
	"math"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for Ferratica-ytke: int(sec(x)^(3/2)*tan(x)^5, x) HUNG. The integrand is a
// single-argument circular-trig monomial with a fractional net cosine exponent and an odd sine
// power (sec(x)^(3/2)*tan(x)^5 = sin(x)^5*cos(x)^(-13/2)) — an algebraic function of trig that no
// elementary-candidate handler matched (the trig-power matcher only accepts integer exponents), so
// it fell to the general parallel-Risch pipeline, which built a sqrt-of-trig algebraic tower and
// blew up in dense multivariate GCD. It is elementary via the classic odd-power substitution
// (u=cos for an odd sine power, u=sin for an odd cosine power), which the new pre-exact candidate
// tryIntegrateOddPowerTrigSubstitution now applies (scoped to the algebraic case where the
// complementary exponent is non-integer, leaving integer-power trig to the existing handlers).
//
// These tests assert: no hang, and d/dx(primitive) == integrand at several points (log/sec-aware
// float64 finite differences via circEval, independent of the symbolic differentiator).

// oddPowerTrigCase is one integrand plus the abscissae its finite-difference check uses.
type oddPowerTrigCase struct {
	expr   string
	points []float64
}

// oddPowerTrigCases is shared by the registration and both tests, so a row cannot drift between
// them. The reported case is row 0, and TestOddPowerTrigSubstitution_ReportedCase bounds that
// same registered key rather than registering a duplicate.
var oddPowerTrigCases = []oddPowerTrigCase{
	{"sec(x)^(3/2)*tan(x)^5", []float64{0.2, 0.4, 0.6, 0.8, 1.0, 1.2}},
	{"sec(x)^(1/2)*tan(x)^3", []float64{0.2, 0.4, 0.6, 0.8, 1.0, 1.2}},
	{"tan(x)^3/sec(x)^(1/2)", []float64{0.2, 0.4, 0.6, 0.8, 1.0, 1.2}},
	{"csc(x)^(1/2)*cot(x)^3", []float64{0.3, 0.5, 0.7, 0.9, 1.1, 1.3}},
	{"sin(x)^3*cos(x)^(1/2)", []float64{0.2, 0.4, 0.6, 0.8, 1.0, 1.2}},
	{"sin(x)^5/cos(x)^(5/2)", []float64{0.2, 0.4, 0.6, 0.8, 1.0, 1.2}},
	// affine argument: phase + scale, exercises the 1/b chain-rule factor and symbolic offset.
	{"sec(1/4*pi+2*x)^(3/2)*tan(1/4*pi+2*x)^5", []float64{-0.2, -0.1, 0.0, 0.05, 0.1, 0.15}},
}

// assertOddPowerTrigPrimitive runs INSIDE the child process, so it calls the integrator directly.
// Ferratica-2hdo/xfts: the previous version raced an unjoined goroutine against
// time.After, and on expiry the worker was neither cancelled nor joined -- IntegrateString's
// TimeLimit is cooperative and cannot interrupt a single exact operation -- so it kept consuming
// CPU beside every later subtest. The bound now lives in BLRunBounded, which kills the process.
func assertOddPowerTrigPrimitive(t *testing.T, integrand string, points []float64) {
	t.Helper()
	result, err := IntegrateString(integrand, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
	}
	if result == "" || IsNoElementaryAnswerOutput(result) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, result)
	}
	ra, e1 := parser.Parse(result)
	ia, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || ra == nil || ia == nil {
		t.Fatalf("%q: parse failure (result=%q)", integrand, result)
	}
	checked := 0
	for _, x0 := range points {
		const h = 1e-6
		fp, o1 := circEval(ra, x0+h)
		fm, o2 := circEval(ra, x0-h)
		ig, o3 := circEval(ia, x0)
		if !o1 || !o2 || !o3 {
			continue
		}
		fd := (fp - fm) / (2 * h)
		if math.Abs(fd-ig) > 1e-3*(1+math.Abs(ig)) {
			t.Fatalf("%q: WRONG primitive — d/dx(result)=%.8f but integrand=%.8f at x=%.4f\n  result=%s",
				integrand, fd, ig, x0, result)
		}
		checked++
	}
	if checked < 2 {
		t.Fatalf("%q: could not finite-difference-check the result %q (only %d valid points)", integrand, result, checked)
	}
}

func init() {
	for _, c := range oddPowerTrigCases {
		c := c
		BLRegisterSubprocCase(blPolySubprocKey("odd-power-trig-substitution", c.expr), func(t *testing.T) {
			assertOddPowerTrigPrimitive(t, c.expr, c.points)
		})
	}
}

// TestOddPowerTrigSubstitution_ReportedCase is the exact reported integral.
func TestOddPowerTrigSubstitution_ReportedCase(t *testing.T) {
	BLRunBounded(t, blPolySubprocKey("odd-power-trig-substitution", oddPowerTrigCases[0].expr),
		parallelLoadTimeout(120*time.Second))
}

// TestOddPowerTrigSubstitution_Family covers algebraic odd-power trig monomials: fractional
// sec/csc powers with odd tan/cot/sin/cos powers, in product and quotient form, including an
// affine (phase + scale) argument.
func TestOddPowerTrigSubstitution_Family(t *testing.T) {
	for _, c := range oddPowerTrigCases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("odd-power-trig-substitution", c.expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
