package polynomial

// RUBI 6.1.1 rows 115-116 and their conjugates (Ferratica-c6zc8):
//
//	1/((c+d*x)^m*(a+-i*a*sinh(e+f*x))^2), m = 1, 2.
//
// RUBI returns Unintegrable for both rows, and so does this integrator (a decline, not a proof). Row
// 115 ran 11m35s (76 GB) under the RUBI harness and 48 s / 73 GB alone; row 116 2m13s alone. Inside
// the hyperbolic-radical-collapse image 1/((c+d*x)*(a*T^2)^2), T = cosh(v) + i*sinh(v), the
// derivative-divides route tried g = the whole denominator, so f = 1/g left kappa = 1/(g*g') as its
// unit. kappa^2 is about 1e-8 at every sample point, the absolute prescreen |D(kappa^2)| > 1e-2*(1 +
// |kappa^2|) never fired, and the exact zero test ran on a 1.9 MB derivative. The prescreen now reads
// the logarithmic derivative (derivative_divides_unit_prescreen.go); the rows take 3 s / 3.6 GB and
// 12-17 s / 14 GB.
//
// Each row runs in a killed-on-expiry child (BLRunBounded) and pins its ALLOCATION, which the
// machine's load does not change: the wall clock here is a last-resort hang bound only.

import (
	"runtime"
	"testing"
	"time"
)

var hyperbolicSquareReciprocalRowsC6zc8 = []struct {
	integrand   string
	maxAllocGiB float64
	hangBound   time.Duration
}{
	{"1/((c+d*x)*(a+i*a*sinh(e+f*x))^2)", 20, 120 * time.Second},
	{"1/((c+d*x)*(a-i*a*sinh(e+f*x))^2)", 20, 120 * time.Second},
	{"1/((c+d*x)^2*(a+i*a*sinh(e+f*x))^2)", 60, 300 * time.Second},
	{"1/((c+d*x)^2*(a-i*a*sinh(e+f*x))^2)", 60, 300 * time.Second},
}

func init() {
	for _, row := range hyperbolicSquareReciprocalRowsC6zc8 {
		row := row
		BLRegisterSubprocCase(blPolySubprocKey("hyperbolic-square-reciprocal-c6zc8", row.integrand), func(t *testing.T) {
			runtime.GC()
			var before, after runtime.MemStats
			runtime.ReadMemStats(&before)
			start := time.Now()
			res, err := IntegrateStringWithParams(row.integrand, "x", []string{"a", "c", "d", "e", "f"})
			runtime.ReadMemStats(&after)
			allocGiB := float64(after.TotalAlloc-before.TotalAlloc) / (1 << 30)
			t.Logf("%s: %v, %.2f GiB allocated, result %q", row.integrand, time.Since(start).Round(time.Millisecond), allocGiB, res)
			if err != nil {
				t.Fatalf("%s: %v", row.integrand, err)
			}
			// RUBI's answer is Unintegrable; an elementary claim here would be news that must verify.
			if !IsNoElementaryAnswerOutput(res) && !verifyAntiderivativeNumeric(row.integrand, res, "x", []string{"a", "c", "d", "e", "f"}) {
				t.Fatalf("%s: elementary claim failed the numeric derivative check: %q", row.integrand, res)
			}
			if allocGiB > row.maxAllocGiB {
				t.Fatalf("%s allocated %.1f GiB, above the %.0f GiB bound: the derivative-divides unit "+
					"prescreen let a varying kappa^2 through to the exact zero test again", row.integrand, allocGiB, row.maxAllocGiB)
			}
		})
	}
}

func TestHyperbolicSquareReciprocalRowsStayCheapC6zc8(t *testing.T) {
	for _, row := range hyperbolicSquareReciprocalRowsC6zc8 {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("hyperbolic-square-reciprocal-c6zc8", row.integrand), parallelLoadTimeout(row.hangBound))
		})
	}
}
