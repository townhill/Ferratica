package polynomial

import (
	"testing"
	"time"
)

// Reciprocal-substitution pseudo-elliptic integrals ∫R(x)/√g dx, g a (skew-)palindromic
// quartic. These are elementary by the classical Abel/Chebyshev reciprocal substitution
// t=x±1/x (√g=x·√Q(t)), reducing to a √-quadratic-rational integral in t — but the
// generic algebraic pipeline returns them as non-elementary / hypergeometric. The
// reported case is ∫(1−x²)/((1+x²)√(1+x⁴)) dx = arctan(x√2/√(1+x⁴))/√2 (here surfaced as
// the branch-equivalent −arctan((√(1+x⁴)/x)/√2)/√2).
//
// Each test asserts: an elementary primitive is returned (no hang), and it is a sound
// antiderivative — d/dx(result) = integrand by branch-safe numeric finite differences
// over the whole real line (verifyAntiderivativeNumeric), so a wrong branch/sign (the
// x<0 trap of the substitution) is rejected.

// Ferratica-2hdo/xfts: this helper runs INSIDE the child process, so it calls the
// integrator directly. The previous version raced an unjoined goroutine against time.After, and
// on expiry the worker was neither cancelled nor joined -- IntegrateString's TimeLimit is
// cooperative and cannot interrupt a single exact operation -- so it kept consuming CPU beside
// every later subtest. The bound now lives in BLRunBounded, which kills the process.
func assertReciprocalQuarticPrimitive(t *testing.T, integrand string) {
	t.Helper()
	result, err := IntegrateString(integrand, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
	}
	if result == "" || IsNoElementaryAnswerOutput(result) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, result)
	}
	if !verifyAntiderivativeNumeric(integrand, result, "x", nil) {
		t.Fatalf("%q: result %q failed numeric derivative check", integrand, result)
	}
}

// reciprocalQuarticPalindromic and reciprocalQuarticSkew are shared by the registrations and the
// tests, so a row cannot drift between them. The reported case is palindromic row 0.
var reciprocalQuarticPalindromic = []string{
	"(1-x^2)/((1+x^2)*sqrt(1+x^4))",
	"(x^2-1)/((x^2+1)*sqrt(x^4+1))",     // overall sign flip
	"(1-x^2)/((1+x^2)*sqrt(1+x^2+x^4))", // x^2 term in the radical
	"(1-x^2)/((1+x^2)*sqrt(1+3*x^2+x^4))",
}

var reciprocalQuarticSkew = []string{
	"(1+x^2)/((1-x^2)*sqrt(1+x^2+x^4))",
	"(1+x^2)/((1-x^2)*sqrt(1+x^4))",
}

func init() {
	for _, group := range [][]string{reciprocalQuarticPalindromic, reciprocalQuarticSkew} {
		for _, expr := range group {
			expr := expr
			BLRegisterSubprocCase(blPolySubprocKey("reciprocal-quartic-radical", expr), func(t *testing.T) {
				assertReciprocalQuarticPrimitive(t, expr)
			})
		}
	}
}

func reciprocalQuarticBounded(t *testing.T, expr string) {
	t.Helper()
	BLRunBounded(t, blPolySubprocKey("reciprocal-quartic-radical", expr),
		parallelLoadTimeout(120*time.Second))
}

// TestReciprocalQuartic_ReportedCase is the exact reported integral.
func TestReciprocalQuartic_ReportedCase(t *testing.T) {
	reciprocalQuarticBounded(t, reciprocalQuarticPalindromic[0])
}

// TestReciprocalQuartic_PalindromicFamily covers t=x+1/x members: the radicand sqrt(1+x^4)
// and sqrt(1+x^2+x^4), the sign variant, and an extra lambda in the radical -- all fast (delta=+1).
func TestReciprocalQuartic_PalindromicFamily(t *testing.T) {
	for _, c := range reciprocalQuarticPalindromic {
		c := c
		t.Run(c, func(t *testing.T) { reciprocalQuarticBounded(t, c) })
	}
}

// TestReciprocalQuartic_SkewFamily covers t=x-1/x members (delta=-1), whose primitive is a
// log/atanh rather than an arctan. For the even radical sqrt(1+x^4) both substitutions reduce;
// the delta=+1 reduction yields a t-form outside F(t^2)/t which the bounded log-monomial handler
// cleanly declines, so these resolve via the delta=-1 branch (no hang, no fallback timeout).
func TestReciprocalQuartic_SkewFamily(t *testing.T) {
	for _, c := range reciprocalQuarticSkew {
		c := c
		t.Run(c, func(t *testing.T) { reciprocalQuarticBounded(t, c) })
	}
}
