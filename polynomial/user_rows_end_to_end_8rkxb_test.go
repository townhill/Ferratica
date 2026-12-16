package polynomial

import (
	"os"
	"runtime"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-8rkxb: the integrands the user reported for four earlier fixes, end to end. Those fixes
// were pinned by unit tests or by sibling rows only, and the RUBI rows under test_suites are not part of the
// gate. Each family is the reported integrand and variations of it, every row in a child process.
//
// What fails without the fix is the ALLOCATION ceiling where the fix was about cost (loadbudget stretches a
// wall clock 8x under the shard gate, TotalAlloc does not depend on the load), and the outcome where it was
// about a verdict. "before" in the row comments is the figure with that one fix reversed in this tree
// (go test -overlay, 2026-12-03, on the merge of PR 410). Rows without a figure are outcome pins. To see a
// row's figures, run its child alone: BL_POLY_SUBPROC_CASE='8rkxb/<integrand>' with -run TestBLSubprocessWorker -v.

type pin8rkxbRow struct {
	name      string
	integrand string
	params    []string
	slow      bool // opt-in: BL_SLOW_TESTS=1
	undecided bool
	maxGiB    float64                 // allocation ceiling; 0 = outcome pin only
	values    []map[string]complex128 // parameter values for the derivative check
	points    []complex128
}

const (
	// pin8rkxbBound and pin8rkxbSlowBound are last-resort hang bounds, not speed assertions: the rows take
	// 1-10 s, the opt-in ones about 35 s.
	pin8rkxbBound     = 90 * time.Second
	pin8rkxbSlowBound = 150 * time.Second
	// pin8rkxbTolerance is the relative error allowed between the answer's derivative and the integrand.
	pin8rkxbTolerance = 1e-6
)

// The points are off the real axis, where no radicand, logarithm or 2F1/F1 argument sits on a branch cut. The
// second set of each family has a negative parameter: a radical of a symbolic parameter has no sign.
// verifyByComplexADAt binds a parameter by its exact name, so e below is the parameter and not Euler's number.
var (
	pin8rkxbPoints = []complex128{0.45 + 0.12i, 0.7 - 0.1i, 0.9 + 0.2i}

	pin8rkxbImproperValues = []map[string]complex128{
		{"a": 0.7, "b": 1.3, "c": 1.2, "j": 1.4, "n": 2.3},
		{"a": -1.1, "b": 0.4, "c": 0.5, "j": 0.6, "n": -0.9},
	}
	pin8rkxbCubicValues = []map[string]complex128{
		{"c": 1.7, "d": 0.6},
		{"c": -1.4, "d": 0.8},
	}
	pin8rkxbQuadraticPowerValues = []map[string]complex128{
		{"a": 1.3, "b": 0.6, "c": 0.8, "d": 1.9, "e": 0.7, "n": 1.6},
		{"a": -1.2, "b": 1.7, "c": 0.9, "d": 1.4, "e": -0.5, "n": 0.8},
	}
)

// 5md6u: derivative-divides took u = c/x although it made no kernel argument polynomial, and re-posed the same
// integral to the core once per spelling. RUBI's answer to the first two rows is Unintegrable. They allocate
// 45 GiB, so they are opt-in and pin the outcome only. Without the fix the outcome is the same (the first row
// takes 282 s and 280 GiB) and what fails is the 150 s hang bound of a focused run. The shard gate would
// stretch that bound 8x, so run them alone. The c = e = 1 rows are cheap enough for the gate and carry the
// ceiling there.
var pin8rkxbAcscRows = []pin8rkxbRow{
	{name: "acsc, exponent 2.5", integrand: "(a+b*acsc(c*x))/(x*(d+e*x)^(5/2))",
		params: []string{"a", "b", "c", "d", "e"}, slow: true, undecided: true},
	{name: "acsc, exponent 1.5", integrand: "(a+b*acsc(c*x))/(x*(d+e*x)^(3/2))",
		params: []string{"a", "b", "c", "d", "e"}, slow: true, undecided: true},
	{name: "acsc, c = e = 1", integrand: "(a+b*acsc(x))/(x*(d+x)^(3/2))",
		params: []string{"a", "b", "d"}, undecided: true, maxGiB: 8}, // 5.6; 10.5 before
	{name: "asec, c = e = 1", integrand: "(a+b*asec(x))/(x*(d+x)^(3/2))",
		params: []string{"a", "b", "d"}, undecided: true, maxGiB: 8}, // 5.6; 10.5 before
}

// jcaur: the phase-4 extactic Darboux search built its 6x6 matrix with one multivariate gcd per term and
// expanded the determinant without sharing minors.
var pin8rkxbImproperRows = []pin8rkxbRow{
	{name: "power 1.5", integrand: "(c*x)^(-1-3/2*j)*(a*x^j+b*x^n)^(3/2)", params: []string{"a", "b", "c", "j", "n"},
		maxGiB: 5, values: pin8rkxbImproperValues, points: pin8rkxbPoints}, // 2.7; 8.8 before
	{name: "power 1.5, minus sign", integrand: "(c*x)^(-1-3/2*j)*(a*x^j-b*x^n)^(3/2)", params: []string{"a", "b", "c", "j", "n"},
		maxGiB: 5, values: pin8rkxbImproperValues, points: pin8rkxbPoints}, // 2.7; 8.8 before
	{name: "power 2.5", integrand: "(c*x)^(-1-5/2*j)*(a*x^j+b*x^n)^(5/2)", params: []string{"a", "b", "c", "j", "n"},
		maxGiB: 4, values: pin8rkxbImproperValues, points: pin8rkxbPoints}, // 1.6; 7.7 before
	{name: "power 0.5", integrand: "(c*x)^(-1-1/2*j)*(a*x^j+b*x^n)^(1/2)", params: []string{"a", "b", "c", "j", "n"},
		maxGiB: 4, values: pin8rkxbImproperValues, points: pin8rkxbPoints}, // 1.2; 7.3 before
	{name: "power -1.5", integrand: "(c*x)^(-1+3/2*j)/(a*x^j+b*x^n)^(3/2)", params: []string{"a", "b", "c", "j", "n"},
		maxGiB: 5, values: pin8rkxbImproperValues, points: pin8rkxbPoints}, // 2.1; 8.2 before
}

// gmasx: the algebraic core differentiated the same log terms up to eight times, one compositum solve each,
// before the AppellF1 fallback answered.
var pin8rkxbCubicRows = []pin8rkxbRow{
	{name: "x*sqrt over 4c+d*x^3", integrand: "x*sqrt(c+d*x^3)/(4*c+d*x^3)", params: []string{"c", "d"},
		maxGiB: 15, values: pin8rkxbCubicValues, points: pin8rkxbPoints}, // 5.8; 40.6 before
	{name: "x*sqrt over 8c-d*x^3", integrand: "x*sqrt(c+d*x^3)/(8*c-d*x^3)", params: []string{"c", "d"},
		maxGiB: 15, values: pin8rkxbCubicValues, points: pin8rkxbPoints}, // 5.9; 43.0 before
	{name: "sqrt over x^2*(4c+d*x^3)", integrand: "sqrt(c+d*x^3)/(x^2*(4*c+d*x^3))", params: []string{"c", "d"},
		maxGiB: 20, values: pin8rkxbCubicValues, points: pin8rkxbPoints}, // 8.0; 52.9 before
}

// 7j1i5: the real-axis gate refused a certified 2F1 answer on float64 rounding, and the integration ended with
// the core's ResidueReduce budget error. The fix changed a verdict, not a cost: allocation does not separate
// old from new, so these rows have no ceiling. Without the fix the second row (RUBI 1.2.3.3 line 82) lost its
// answer in every run (20 on arm64, 4 as an amd64 binary under Rosetta). The first row (line 56) kept its
// answer in every one of as many runs: it failed only on the user's server, where other samples straddled the
// gate's bound. It is here as the reported integrand. The third row, a variation, keeps its answer too, so the
// second row alone guards the fix.
var pin8rkxbQuadraticPowerRows = []pin8rkxbRow{
	{name: "line 56", integrand: "1/((d+e*x^n)^2*(a+c*x^(2*n))^3)", params: []string{"a", "c", "d", "e", "n"},
		values: pin8rkxbQuadraticPowerValues, points: pin8rkxbPoints},
	{name: "line 82", integrand: "1/((d+e*x^n)*(a+b*x^n+c*x^(2*n))^3)", params: []string{"a", "b", "c", "d", "e", "n"},
		values: pin8rkxbQuadraticPowerValues, points: pin8rkxbPoints},
	{name: "both factors squared", integrand: "1/((d+e*x^n)^2*(a+b*x^n+c*x^(2*n))^2)", params: []string{"a", "b", "c", "d", "e", "n"},
		values: pin8rkxbQuadraticPowerValues, points: pin8rkxbPoints},
}

func init() {
	for _, rows := range [][]pin8rkxbRow{pin8rkxbAcscRows, pin8rkxbImproperRows, pin8rkxbCubicRows, pin8rkxbQuadraticPowerRows} {
		for _, row := range rows {
			BLRegisterSubprocCase(blPolySubprocKey("8rkxb", row.integrand), func(t *testing.T) { checkPin8rkxbRow(t, row) })
		}
	}
}

func checkPin8rkxbRow(t *testing.T, row pin8rkxbRow) {
	t.Helper()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	got, err := IntegrateStringWithParams(row.integrand, "x", row.params)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	gib := float64(after.TotalAlloc-before.TotalAlloc) / (1 << 30)
	t.Logf("%s: %.2f GiB allocated", row.integrand, gib)
	if row.maxGiB > 0 && gib > row.maxGiB {
		t.Fatalf("%s allocated %.1f GiB, above the %.0f GiB ceiling: the cost its fix removed is back", row.integrand, gib, row.maxGiB)
	}
	if row.undecided {
		if got != UndecidedIntegralText {
			t.Fatalf("%s: got %q, want the undecided text (a decline is neither an answer nor a proof)", row.integrand, got)
		}
		return
	}
	if got == UndecidedIntegralText || isNonElementaryOutputString(got) {
		t.Fatalf("%s lost its answer: %q", row.integrand, got)
	}
	for _, values := range row.values {
		verdict, err := verifyByComplexADAt(got, row.integrand, "x", values, row.points)
		if err != nil {
			t.Fatalf("%s at %v: %v", row.integrand, values, err)
		}
		t.Logf("%s at %v: worst relative error %.2g", row.integrand, values, verdict.worst)
		if verdict.checked != len(row.points) || verdict.worst > pin8rkxbTolerance {
			t.Fatalf("%s at %v: the answer %q does not differentiate back: %+v", row.integrand, values, got, verdict)
		}
	}
}

func runPin8rkxbRows(t *testing.T, rows []pin8rkxbRow) {
	t.Helper()
	for _, row := range rows {
		t.Run(row.name, func(t *testing.T) {
			bound := pin8rkxbBound
			if row.slow {
				if os.Getenv("BL_SLOW_TESTS") != "1" {
					t.Skip("set BL_SLOW_TESTS=1: this row takes about 35 s and allocates 45 GiB")
				}
				bound = pin8rkxbSlowBound
			}
			BLRunBounded(t, blPolySubprocKey("8rkxb", row.integrand), loadbudget.Scale(bound))
		})
	}
}

func TestUserRows8rkxb_AcscReciprocalSubstitution(t *testing.T) { runPin8rkxbRows(t, pin8rkxbAcscRows) }

func TestUserRows8rkxb_ImproperBinomialExtacticSearch(t *testing.T) {
	runPin8rkxbRows(t, pin8rkxbImproperRows)
}

func TestUserRows8rkxb_CubicLogTermDerivatives(t *testing.T) { runPin8rkxbRows(t, pin8rkxbCubicRows) }

func TestUserRows8rkxb_QuadraticPowerRealAxisGate(t *testing.T) {
	runPin8rkxbRows(t, pin8rkxbQuadraticPowerRows)
}
