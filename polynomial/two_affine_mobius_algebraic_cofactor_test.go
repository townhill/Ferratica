package polynomial

import (
	"runtime"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// The pre-exact two-affine Mobius route (tryIntegrateTwoAffinePowerMobiusSymbolic) rationalizes the
// two affine powers it collects, and its theorem needs the rest of the integrand to be rational in x.
// twoAffinePowerCofactorIsAlgebraic makes it decline when that rest carries a radical of x. Before
// the decline, the route sent the still-algebraic image in v to a nested request, which spent most of
// the time on RUBI 1.2.1.4 lines 711-759 and then declined. Line 735 took 21.6 s at 8a7868fa0 against
// 3.4 s at a7536647e. The exact core answers the same rows on the original curve.

// mobiusAlgebraicCofactorRows hold a radical of x outside the two collected affine powers. Q is
// a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2 = (d+e*x)*(a*e+c*d*x), as in RUBI 1.2.1.4.
var mobiusAlgebraicCofactorRows = []string{
	"sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)/((f+g*x)^(1/2)*sqrt(d+e*x))",     // 1.2.1.4 line 735
	"sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)/((f+g*x)^(3/2)*sqrt(d+e*x))",     // line 736
	"(f+g*x)^(3/2)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^(3/2)/(d+e*x)^(3/2)",   // line 741
	"(f+g*x)^(3/2)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^(5/2)/(d+e*x)^(5/2)",   // line 750
	"sqrt(d+e*x)/((f+g*x)^(9/2)*sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2))",     // line 718
	"(d+e*x)^(5/2)/((f+g*x)^(3/2)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^(5/2))", // line 730
	"sqrt(1-a^2*x^2)/(sqrt(x)*sqrt(1+a*x))",                                 // line 220
	"1/(sqrt(d+e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))",                             // line 654
	"(d+e*x)^(1/2)/(sqrt(f+g*x)*sqrt(a+b*x+c*x^2))",                         // line 917
	// Variations: a cube root, a numeric fractional power, and a radical inside a rational cofactor.
	"cbrt(1+x^2)*sqrt(a+b*x)/sqrt(c+d*x)",
	"(1+x^2)^(1/3)*(a+b*x)^(1/2)/(c+d*x)^(3/2)",
	"sqrt(a+b*x)/((c+d*x)^(3/2)*(1+sqrt(1+x^2)))",
}

func TestTwoAffineMobiusDeclinesAlgebraicCofactor(t *testing.T) {
	for _, expr := range mobiusAlgebraicCofactorRows {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			if _, powers, ok := decomposeTwoAffinePowerIntegrand(parsed, "x"); !ok || len(powers) != 2 {
				t.Fatalf("the row must reach the cofactor check: it should split into two affine powers and a rest (ok=%v, %d powers)", ok, len(powers))
			}
			start := time.Now()
			out, ok := tryIntegrateTwoAffinePowerMobiusSymbolic(parsed, "x")
			if ok {
				t.Fatalf("a radical cofactor puts the v-image outside the route's theorem; the route must decline, got %q", out)
			}
			// The decline comes before any nested request, so it is immediate. This is a hang bound.
			if d := time.Since(start); d > loadbudget.Scale(2*time.Second) {
				t.Errorf("declined after %v: the decline must come before the nested request", d)
			}
		})
	}
}

// The check is about radicals only. A rational cofactor and a symbolic exponent keep the route.
func TestTwoAffineMobiusKeepsNonAlgebraicCofactor(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params map[string]float64
	}{
		{"x*sqrt((-a+x)/(b-x))", map[string]float64{"a": 2, "b": 5}},
		{"(1+x^3)*sqrt(a+b*x)/(c+d*x)^(5/2)", map[string]float64{"a": 2, "b": 3, "c": 1, "d": -2}},
		{"sqrt(a+b*x)/((c+d*x)^(3/2)*(1+x^2))", map[string]float64{"a": 2, "b": 3, "c": 1, "d": -2}},
		{"(a+b*x)^(1/3)/((c+d*x)^(4/3)*(x+2))", map[string]float64{"a": 2, "b": 3, "c": 1, "d": -2}},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			answer, ok := tryIntegrateTwoAffinePowerMobiusSymbolic(parsed, "x")
			if !ok {
				t.Fatal("a cofactor rational in x is inside the route's theorem; the route must still answer")
			}
			assertRadicalPullbackDerivative(t, tc.expr, answer, tc.params)
		})
	}
	// A symbolic exponent is not a radical: the cofactor check does not reject it.
	for _, expr := range []string{"(e+f*x)^n*sqrt(a+b*x)/sqrt(c+d*x)", "(e+f*x)^n/((c+d*x)^(3/2)*sqrt(a+b*x))"} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		rest, powers, ok := decomposeTwoAffinePowerIntegrand(parsed, "x")
		if !ok || len(powers) != 2 || len(rest) == 0 {
			t.Fatalf("%s: want two affine powers and a rest, got ok=%v powers=%d rest=%d", expr, ok, len(powers), len(rest))
		}
		if twoAffinePowerCofactorIsAlgebraic(rest, "x") {
			t.Errorf("%s: (e+f*x)^n is not a radical of x", expr)
		}
	}
}

// End to end, in a child process. The ALLOCATION ceiling is what fails without the decline, because it
// does not depend on machine load. loadbudget stretches a wall clock 8x under the shard gate. "before"
// is the figure with the route accepting the row's nested request, at 8a7868fa0.
type mobiusCofactorE2ERow struct {
	integrand string
	params    []string
	maxGiB    float64
}

var mobiusCofactorE2ERows = []mobiusCofactorE2ERow{
	{"sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)/((f+g*x)^(1/2)*sqrt(d+e*x))", []string{"a", "c", "d", "e", "f", "g"}, 3},   // line 735: 0.80 GiB, 1.4 s; 10.3 GiB, 21.5 s before
	{"sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)/((f+g*x)^(3/2)*sqrt(d+e*x))", []string{"a", "c", "d", "e", "f", "g"}, 3},   // line 736: 0.94 GiB, 1.7 s; 9.6 GiB, 20.1 s before
	{"(f+g*x)^(3/2)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^(3/2)/(d+e*x)^(3/2)", []string{"a", "c", "d", "e", "f", "g"}, 5}, // line 741: 1.53 GiB, 2.7 s; 17.6 GiB, 28.8 s before
}

const mobiusCofactorE2EBound = 120 * time.Second // last-resort hang bound

var mobiusCofactorE2EPoints = []complex128{0.37 + 0.21i, 1.3 - 0.4i, -0.6 + 0.35i}

var mobiusCofactorE2EParams = map[string]complex128{"a": 2, "c": 3, "d": 1.5, "e": 0.7, "f": 1.2, "g": 0.5}

func init() {
	for _, row := range mobiusCofactorE2ERows {
		BLRegisterSubprocCase(blPolySubprocKey("mobius-cofactor", row.integrand), func(t *testing.T) { checkMobiusCofactorE2ERow(t, row) })
	}
}

func checkMobiusCofactorE2ERow(t *testing.T, row mobiusCofactorE2ERow) {
	t.Helper()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	start := time.Now()
	got, err := IntegrateStringWithParams(row.integrand, "x", row.params)
	elapsed := time.Since(start)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	gib := float64(after.TotalAlloc-before.TotalAlloc) / (1 << 30)
	t.Logf("%s: %.2f GiB allocated in %v", row.integrand, gib, elapsed)
	if gib > row.maxGiB {
		t.Errorf("%s allocated %.1f GiB, above the %.1f GiB ceiling: the futile nested Mobius request is back", row.integrand, gib, row.maxGiB)
	}
	if got == "" || got == UndecidedIntegralText || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("%s lost its answer: %q", row.integrand, got)
	}
	verdict, err := verifyByComplexADAt(got, row.integrand, "x", mobiusCofactorE2EParams, mobiusCofactorE2EPoints)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	if verdict.checked != len(mobiusCofactorE2EPoints) || verdict.worst > 1e-6 {
		t.Errorf("%s: the answer %q does not differentiate back: %+v", row.integrand, got, verdict)
	}
}

func TestTwoAffineMobiusAlgebraicCofactorRowsEndToEnd(t *testing.T) {
	for _, row := range mobiusCofactorE2ERows {
		t.Run(row.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("mobius-cofactor", row.integrand), loadbudget.Scale(mobiusCofactorE2EBound))
		})
	}
}
