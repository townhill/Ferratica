package polynomial

import (
	"runtime"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-zpoqi and Ferratica-tsh66, end to end. Each row reaches the algebraic log
// part with a second, non-constant radical in Trager's coefficient field (his D(x) has constant
// coefficients, Ch.5 §5.2, printed p.275). The core used to build the residue resultant of that
// malformed pole denominator and throw it away: 99 s and 103 GiB of allocation on the cubic row. The
// outcome must stay what it was, an undecided text or the special-function answer of a later route.
// The ALLOCATION ceiling is what fails without the fix, because machine load does not change it.

type zpoqiRow struct {
	name      string
	integrand string
	params    []string
	undecided bool
	maxGiB    float64                 // allocation ceiling; 0 = outcome pin only
	values    []map[string]complex128 // parameter values for the derivative check
	points    []complex128
}

// Points keep 0 < c+d*x < 1, where every power and the arcsin are on their principal real branch; the
// small imaginary part keeps the samples off the branch cuts.
var (
	zpoqiArcsinValues = []map[string]complex128{
		{"a": 0.7, "b": 1.3, "c": 0.2, "d": 0.5, "e": 1.7},
		{"a": -1.1, "b": 0.4, "c": 0.15, "d": 0.8, "e": 0.8},
	}
	zpoqiArcsinPoints = []complex128{0.3 + 0.01i, 0.45 + 0.02i, 0.6 + 0.01i}
	zpoqiPowerValues  = []map[string]complex128{
		{"a": 0.7, "b": 1.3, "c": 1.2, "d": 0.5, "n": 1.7},
		{"a": 1.1, "b": 0.4, "c": 0.3, "d": 1.5, "n": 0.6},
	}
	zpoqiPowerPoints = []complex128{0.4 + 0.01i, 0.9 + 0.02i, 1.6 + 0.01i}
)

var zpoqiRows = []zpoqiRow{
	{name: "arcsin cubed, exponent 5/2", integrand: "(a+b*arcsin(c+d*x))^3/(c*e+d*e*x)^(5/2)",
		params: []string{"a", "b", "c", "d", "e"}, undecided: true, maxGiB: 20}, // 3.7; 103 before
	{name: "arcsin cubed, factored base", integrand: "(a+b*arcsin(c+d*x))^3/(e*(c+d*x))^(5/2)",
		params: []string{"a", "b", "c", "d", "e"}, undecided: true, maxGiB: 20}, // 2.8; 102 before
	{name: "arcsin cubed, e = 1", integrand: "(a+b*arcsin(c+d*x))^3/(c+d*x)^(5/2)",
		params: []string{"a", "b", "c", "d"}, undecided: true, maxGiB: 10}, // 1.4; 25 before
	{name: "arcsin cubed, exponent 3/2", integrand: "(a+b*arcsin(c+d*x))^3/(c*e+d*e*x)^(3/2)",
		params: []string{"a", "b", "c", "d", "e"}, undecided: true},
	{name: "arcsin, exponent 5/2", integrand: "(a+b*arcsin(c+d*x))/(c*e+d*e*x)^(5/2)",
		maxGiB: 8, // 0.8; 19 before
		params: []string{"a", "b", "c", "d", "e"}, values: zpoqiArcsinValues, points: zpoqiArcsinPoints},
	{name: "arcsin squared, exponent 5/2", integrand: "(a+b*arcsin(c+d*x))^2/(c*e+d*e*x)^(5/2)",
		maxGiB: 8, // 1.3; 19 before
		params: []string{"a", "b", "c", "d", "e"}, values: zpoqiArcsinValues, points: zpoqiArcsinPoints},
	{name: "arcsin, exponent 9/2", integrand: "(a+b*arcsin(c+d*x))/(c*e+d*e*x)^(9/2)",
		maxGiB: 8, // 1.0; past 40 s before
		params: []string{"a", "b", "c", "d", "e"}, values: zpoqiArcsinValues, points: zpoqiArcsinPoints},
	{name: "arcsin, d = e = 1", integrand: "(a+b*arcsin(c+x))/(c+x)^(5/2)",
		maxGiB: 5, // 0.7; 10 before
		params: []string{"a", "b", "c"}, values: zpoqiArcsinValues, points: zpoqiArcsinPoints},
	{name: "two radicals over x^n, m = -1+2n", integrand: "x^(-1+2*n)/((a+b*x^n)^(5/2)*sqrt(c+d*x^n))",
		maxGiB: 4, // 1.6; 6.5 before
		params: []string{"a", "b", "c", "d", "n"}, values: zpoqiPowerValues, points: zpoqiPowerPoints},
	{name: "two radicals over x^n, m = -1+3n", integrand: "x^(-1+3*n)/((a+b*x^n)^(5/2)*sqrt(c+d*x^n))",
		maxGiB: 4, // 1.8; 7.2 before
		params: []string{"a", "b", "c", "d", "n"}, values: zpoqiPowerValues, points: zpoqiPowerPoints},
}

const (
	// zpoqiBound is a last-resort hang bound, not a speed assertion: the rows take 0.4-4 s.
	zpoqiBound = 45 * time.Second
	// zpoqiTolerance is the relative error allowed between the answer's derivative and the integrand.
	zpoqiTolerance = 1e-6
)

func init() {
	for _, row := range zpoqiRows {
		BLRegisterSubprocCase(blPolySubprocKey("zpoqi", row.name), func(t *testing.T) { checkZpoqiRow(t, row) })
	}
}

func checkZpoqiRow(t *testing.T, row zpoqiRow) {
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
		t.Fatalf("%s allocated %.1f GiB, above the %.0f GiB ceiling: the log part built a residue resultant "+
			"over a pole denominator with non-constant coefficients again", row.integrand, gib, row.maxGiB)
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
		if verdict.checked != len(row.points) || verdict.worst > zpoqiTolerance {
			t.Fatalf("%s at %v: the answer %q does not differentiate back: %+v", row.integrand, values, got, verdict)
		}
	}
}

func TestPoleDenominatorConstants_RowsFinishWithTheSameOutcome(t *testing.T) {
	for _, row := range zpoqiRows {
		t.Run(row.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("zpoqi", row.name), loadbudget.Scale(zpoqiBound))
		})
	}
}
