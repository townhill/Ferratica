package cmd

import (
	"fmt"
	"math"
	"strings"
	"testing"
)

// The casbench integration benchmarks (benches F and H) check an answer as these tests do: the program's own
// numeric values of the answer (--eval-points) at x -+ h give a central difference, which must match the integrand
// to 2e-4 relative at x = 0.21, 0.31, 0.43, 0.57, 0.71 and 0.83, with the benchmark's parameter values.

var casbenchParams = map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "m": 2.5, "p": 0.8}

var casbenchPoints = []float64{0.21, 0.31, 0.43, 0.57, 0.71, 0.83}

// casbenchRun integrates expr as `integrate -- expr x --output json --eval-points FILE` does and returns the decoded
// object, with the points x -+ h for every x of casbenchPoints.
func casbenchRun(t *testing.T, expr string, h float64) evalTestOutput {
	t.Helper()
	var points []string
	for _, x := range casbenchPoints {
		for _, at := range []float64{x - h, x + h} {
			fields := []string{fmt.Sprintf(`"x":%.17g`, at)}
			for name, value := range casbenchParams {
				fields = append(fields, fmt.Sprintf(`%q:%.17g`, name, value))
			}
			points = append(points, "{"+strings.Join(fields, ",")+"}")
		}
	}
	outputSyntaxFlag, evalPointsFlag = "json", writeEvalPoints(t, "["+strings.Join(points, ",")+"]")
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{expr, "x"}) })
	got := decodeEvalOutput(t, out)
	if runErr != nil || got.Status == "error" {
		t.Fatalf("%s: a valid integrand ended with status %q (%v): %s", expr, got.Status, runErr, got.Error)
	}
	return got
}

// casbenchCheckDerivative compares the central differences of got's values with the integrand.
func casbenchCheckDerivative(t *testing.T, expr string, got evalTestOutput, h float64, integrand func(x float64) float64) {
	t.Helper()
	if len(got.Values) != 2*len(casbenchPoints) {
		t.Fatalf("%s: %d values for %d points", expr, len(got.Values), 2*len(casbenchPoints))
	}
	for i, x := range casbenchPoints {
		lo, hi := got.Values[2*i], got.Values[2*i+1]
		if lo.Error != "" || hi.Error != "" {
			t.Errorf("%s: no value at x = %v: %s %s", expr, x, lo.Error, hi.Error)
			continue
		}
		diff := (evalTestValue(t, hi.Re, hi.Im) - evalTestValue(t, lo.Re, lo.Im)) / complex(2*h, 0)
		want := integrand(x)
		if math.Abs(real(diff)-want) > 2e-4*math.Abs(want) || math.Abs(imag(diff)) > 2e-4*math.Abs(want) {
			t.Errorf("%s: at x = %v the central difference of the answer is %v, the integrand is %v", expr, x, diff, want)
		}
	}
}

// TestCasbenchSquaredPoleOverQuarticRadical is casbench H 268 and the other spellings of its integrand and of the
// sibling with the radical in the denominator. Revision 9329ff39e answered the first spelling with an expression
// that divides by 0 identically; its values gave F'(0.21) = 1.1449 for f(0.21) = 1.0209.
func TestCasbenchSquaredPoleOverQuarticRadical(t *testing.T) {
	if testing.Short() {
		t.Skip("eight integrations of one to twenty seconds each")
	}
	evalTestFlags(t)
	const h = 1e-5
	a, c, d, e := casbenchParams["a"], casbenchParams["c"], casbenchParams["d"], casbenchParams["par_e"]
	numerator := func(x float64) float64 { return math.Sqrt(a+c*math.Pow(x, 4)) / math.Pow(d+e*x*x, 2) }
	denominator := func(x float64) float64 { return 1 / (math.Sqrt(a+c*math.Pow(x, 4)) * math.Pow(d+e*x*x, 2)) }
	b := casbenchParams["b"]
	trinomial := func(x float64) float64 { return math.Sqrt(a+b*x*x+c*math.Pow(x, 4)) / math.Pow(d+e*x*x, 2) }
	for _, tc := range []struct {
		expr      string
		integrand func(float64) float64
	}{
		{"(a+c*x^4)^(1/2)*((d+par_e*x^2)^2)^(-1)", numerator}, // the benchmark's spelling
		{"(((a+(c*(x)^(4))))^(1/2)*(((d+(par_e*(x)^(2))))^(2))^((-1)))", numerator},
		{"(a+c*x^4)^(1/2)/(d+par_e*x^2)^2", numerator},
		{"sqrt(a+c*x^4)*((d+par_e*x^2)^(-1))^2", numerator},
		{"((d+par_e*x^2)^2)^(-1)/sqrt(a+c*x^4)", denominator},
		{"1/((d+par_e*x^2)^2*sqrt(a+c*x^4))", denominator},
		// casbench H 475, the sibling with a b*x^2 term: it ran past 300 s on the same generic quartic.
		{"(a+b*x^2+c*x^4)^(1/2)*((d+par_e*x^2)^2)^(-1)", trinomial},
		{"((((a+(b*(x)^(2)))+(c*(x)^(4))))^(1/2)*(((d+(par_e*(x)^(2))))^(2))^((-1)))", trinomial},
	} {
		got := casbenchRun(t, tc.expr, h)
		switch got.Status {
		case "antiderivative":
			casbenchCheckDerivative(t, tc.expr, got, h, tc.integrand)
		case "undecided":
			// No answer is no wrong answer; the spellings above are all answered at the time of writing.
			t.Logf("%s: undecided", tc.expr)
		default:
			t.Errorf("%s: status %q, answer %.80s", tc.expr, got.Status, got.Answer)
		}
	}
}

// TestCasbenchSymbolicPowerTrigProductIsNotAnError is casbench H 417 and 419: status "error" with
// "IntegrateHyperexponential: the term ... was not decided" for a valid integrand.
func TestCasbenchSymbolicPowerTrigProductIsNotAnError(t *testing.T) {
	if testing.Short() {
		t.Skip("two integrations of about seven seconds each")
	}
	evalTestFlags(t)
	const h = 1e-5
	a, b, c, d, m, p := casbenchParams["a"], casbenchParams["b"], casbenchParams["c"], casbenchParams["d"], casbenchParams["m"], casbenchParams["p"]
	for _, tc := range []struct {
		expr      string
		integrand func(float64) float64
	}{
		{"(c+d*x)^m*sec(a+b*x)*tan(a+b*x)^p", func(x float64) float64 {
			return math.Pow(c+d*x, m) / math.Cos(a+b*x) * math.Pow(math.Tan(a+b*x), p)
		}},
		{"(c+d*x)^m*csc(a+b*x)*cot(a+b*x)^p", func(x float64) float64 {
			return math.Pow(c+d*x, m) / math.Sin(a+b*x) * math.Pow(1/math.Tan(a+b*x), p)
		}},
	} {
		got := casbenchRun(t, tc.expr, h) // fails on status "error"
		switch got.Status {
		case "antiderivative":
			casbenchCheckDerivative(t, tc.expr, got, h, tc.integrand)
		case "undecided":
			if got.Answer != "Undecided: no elementary antiderivative found" {
				t.Errorf("%s: undecided with the answer text %q", tc.expr, got.Answer)
			}
		default:
			t.Errorf("%s: status %q, answer %.80s", tc.expr, got.Status, got.Answer)
		}
	}
}
