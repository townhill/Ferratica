package polynomial

import (
	"os"
	"strings"
	"testing"
	"time"
)

// Ferratica-47d15: three RUBI parametric rows that ran unbounded (1h54m and 5.1 TB for
// the first, 16m30s and 774 GB for the second, hours for the third) because PolyMVGCD shipped
// a PRS bailout as gcd 1 and the unreduced fractions compounded through Hermite reduction and
// the residue step. Each case runs in a child process that is KILLED on expiry, so a
// recurrence fails the gate instead of hanging it. The bounds are hang bounds, far above the
// observed cost (23 s, 1m55s and 8m43s under the RUBI harness), not performance assertions.
var parametricHang47d15Cases = []struct {
	key     string
	expr    string
	params  []string
	bound   time.Duration
	slow    bool
	success bool // the public status must be success (the exact core or a certified route answers)
}{
	{"47d15-rational-quintic-quadratic", "1/((d+e*x)*(a+b*x+c*x^2)^5)", []string{"a", "b", "c", "d", "e"}, 5 * time.Minute, false, false},
	{"47d15-derivative-sqrt-quadratic-over-linear-5", "(b+2*c*x)*sqrt(a+b*x+c*x^2)/(d+e*x)^5", []string{"a", "b", "c", "d", "e"}, 8 * time.Minute, false, true},
	{"47d15-quadratic-sqrt-even-over-linear-6", "(d+e*x+f*x^2)*sqrt(a+c*x^2)/(g+h*x)^6", []string{"a", "c", "d", "e", "f", "g", "h"}, 25 * time.Minute, true, false},
}

func init() {
	for _, c := range parametricHang47d15Cases {
		c := c
		BLRegisterSubprocCase(c.key, func(t *testing.T) {
			start := time.Now()
			out, err := IntegrateExpr(c.expr, "x", &IntegrateOptions{
				Params: c.params, AllowSplit: true, AllowHeuristics: true, Verify: true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			})
			if err != nil {
				t.Fatalf("%s: %v", c.expr, err)
			}
			if out == nil || strings.TrimSpace(out.Formatted) == "" || strings.Contains(out.Formatted, "Non-elementary") {
				t.Fatalf("%s: no antiderivative shipped (status %v, %q)", c.expr, out.Status, out.Formatted)
			}
			if c.success && out.Status != IntegrationStatusSuccess {
				t.Fatalf("%s: status %v, want success (certificate %+v)", c.expr, out.Status, out.Certificate)
			}
			t.Logf("%s: status %v in %v", c.expr, out.Status, time.Since(start))
		})
	}
}

func TestParametricHang47d15Terminates(t *testing.T) {
	for _, c := range parametricHang47d15Cases {
		c := c
		t.Run(c.key, func(t *testing.T) {
			if c.slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("set BL_SLOW_TESTS=1: this row takes minutes")
			}
			BLRunBounded(t, c.key, parallelLoadTimeout(c.bound))
		})
	}
}

// Ferratica-47d15, second family: RUBI 4.1.7 rows sec(c+d*x)^k/(a+b*sin(c+d*x)^3)^2
// ran unbounded on main (row 397, k = 3: 4h12m and 20 TB under the RUBI harness; row 402,
// k = 4, likewise). The pure-trig Weierstrass route maps them to a rational function of
// t = tan((c+d*x)/2) with a degree-18 denominator over Q(a,b,d), and HermiteReduce's
// Diophantine step (PolyExtendedDiophantine -> polyDivideClassicalDense -> denseRationalAdd)
// never finished. The argument scale d alone triggers it: the same t-image runs in 8.5 s over
// Q(a,b) and hangs once multiplied by the constant 1/d, although Hermite reduction is K-linear
// (Bronstein, Symbolic Integration I, §2.2 p.41). With the PolyMVGCD bailout and Henrici fixes
// each row takes 1-4 s.
//
// Correctness is decided by RubiResultEquivalent exactly as the RUBI harness decides it: it
// differentiates the shipped answer (a Σ root sum is checked numerically by
// verifyRenderedRootSumNumeric, and only a match counts). The reference only short-circuits an
// identical display. The cos-mirror reference is exact: with u = c+d*x and φ = π/2 - u, the row
// 397 primitive F(x) = G(sin u)/d, G'(s) = 1/((1-s^2)^2 (a+b s^3)^2), gives
// d/dx[-G(cos u)/d] = csc(u)^3/(a+b*cos(u)^3)^2. The no-phase reference is row 397 at c = 0.
const (
	sineCubeSec3Reference = "-1/4*(a+7*b)*log(1-sin(c+d*x))/((a+b)^3*d)+1/4*(a-7*b)*log(1+sin(c+d*x))/((a-b)^3*d)+1/9*b^(5/3)*(4*a^2+3*a^(4/3)*b^(2/3)+2*b^2)*log(a^(1/3)+b^(1/3)*sin(c+d*x))/(a^(5/3)*(a^2-b^2)^2*d)+1/3*b^(5/3)*(3*b^(2/3)*(3*a^2+b^2)+4*a^(2/3)*(a^2+2*b^2))*log(a^(1/3)+b^(1/3)*sin(c+d*x))/(a^(1/3)*(a^2-b^2)^3*d)-1/18*b^(5/3)*(4*a^2+3*a^(4/3)*b^(2/3)+2*b^2)*log(a^(2/3)-a^(1/3)*b^(1/3)*sin(c+d*x)+b^(2/3)*sin(c+d*x)^2)/(a^(5/3)*(a^2-b^2)^2*d)-1/6*b^(5/3)*(3*b^(2/3)*(3*a^2+b^2)+4*a^(2/3)*(a^2+2*b^2))*log(a^(2/3)-a^(1/3)*b^(1/3)*sin(c+d*x)+b^(2/3)*sin(c+d*x)^2)/(a^(1/3)*(a^2-b^2)^3*d)+2/3*a*b*(a^2+5*b^2)*log(a+b*sin(c+d*x)^3)/((a^2-b^2)^3*d)+1/4/((a+b)^2*d*(1-sin(c+d*x)))+(-1/4)/((a-b)^2*d*(1+sin(c+d*x)))-1/3*b*(a*(a^2+2*b^2)-b*sin(c+d*x)*(2*a^2+b^2-3*a*b*sin(c+d*x)))/(a*(a^2-b^2)^2*d*(a+b*sin(c+d*x)^3))-1/3*b^(5/3)*(4*a^2-3*a^(4/3)*b^(2/3)+2*b^2)*arctan((a^(1/3)-2*b^(1/3)*sin(c+d*x))/(a^(1/3)*sqrt(3)))/(a^(5/3)*(a^2-b^2)^2*d*sqrt(3))-b^(5/3)*(4*a^(8/3)-9*a^2*b^(2/3)+8*a^(2/3)*b^2-3*b^(8/3))*arctan((a^(1/3)-2*b^(1/3)*sin(c+d*x))/(a^(1/3)*sqrt(3)))/(a^(1/3)*(a^2-b^2)^3*d*sqrt(3))"
)

var sineCubeSquared47d15Cases = []struct {
	key       string
	expr      string
	params    []string
	reference string
	success   bool // the public status must be success
}{
	{"47d15-sec3-over-sine-cube-squared", "sec(c+d*x)^3/(a+b*sin(c+d*x)^3)^2", []string{"a", "b", "c", "d"}, sineCubeSec3Reference, true},
	// RUBI's own reference for row 402 is Unintegrable(...), so the derivative check is the only
	// evidence for this row.
	{"47d15-sec4-over-sine-cube-squared", "sec(c+d*x)^4/(a+b*sin(c+d*x)^3)^2", []string{"a", "b", "c", "d"}, "", true},
	{"47d15-sec3-over-sine-cube-squared-no-phase", "sec(d*x)^3/(a+b*sin(d*x)^3)^2", []string{"a", "b", "d"},
		strings.ReplaceAll(sineCubeSec3Reference, "c+d*x", "d*x"), true},
	{"47d15-csc3-over-cosine-cube-squared", "csc(c+d*x)^3/(a+b*cos(c+d*x)^3)^2", []string{"a", "b", "c", "d"},
		"-(" + strings.ReplaceAll(sineCubeSec3Reference, "sin(c+d*x)", "cos(c+d*x)") + ")", true},
	// The Weierstrass image of row 397 itself, as a plain rational integrand: the exact core's
	// HermiteReduce over Q(a,b,d) hung on it. Its answer is the pole-root-sum form, whose public
	// status is unsupported (Ferratica-2f7pa); the derivative check still decides it.
	{"47d15-weierstrass-image-constant-scale", "2*(1+x^2)^8/(d*(1-x^2)^3*(a*(1+x^2)^3+8*b*x^3)^2)", []string{"a", "b", "d"}, "", false},
}

func init() {
	for _, c := range sineCubeSquared47d15Cases {
		c := c
		BLRegisterSubprocCase(c.key, func(t *testing.T) {
			start := time.Now()
			out, err := IntegrateExpr(c.expr, "x", &IntegrateOptions{
				Params: c.params, AllowSplit: true, AllowHeuristics: true, Verify: true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			})
			if err != nil {
				t.Fatalf("%s: %v", c.expr, err)
			}
			if out == nil || strings.TrimSpace(out.Formatted) == "" || strings.Contains(out.Formatted, "Non-elementary") {
				t.Fatalf("%s: no antiderivative shipped (status %v)", c.expr, out.Status)
			}
			if c.success && out.Status != IntegrationStatusSuccess {
				t.Fatalf("%s: status %v, want success (certificate %+v)", c.expr, out.Status, out.Certificate)
			}
			if !RubiResultEquivalent(c.expr, "x", out.Formatted, c.reference) {
				t.Fatalf("%s: the answer does not differentiate back to the integrand:\n%s", c.expr, out.Formatted)
			}
			t.Logf("%s: status %v in %v", c.expr, out.Status, time.Since(start))
		})
	}
}

// TestSineCubeSquared47d15Terminates runs each row in a child process that is KILLED on expiry.
// The 3-minute bound is a hang bound, about 45x the observed cost, not a performance assertion.
func TestSineCubeSquared47d15Terminates(t *testing.T) {
	for _, c := range sineCubeSquared47d15Cases {
		c := c
		t.Run(c.key, func(t *testing.T) {
			BLRunBounded(t, c.key, parallelLoadTimeout(3*time.Minute))
		})
	}
}
