package cmd

import (
	"math"
	"math/cmplx"
	"strconv"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-82v4w: trigsimp and the REPL's expand answer with an identity on the real
// line with principal roots. sqrt(1-cos(x)^2) is |sin x|, so the root may not be dropped; each
// output is compared with its input at real points on both sides of every sign change.

func points82v4w() []map[string]complex128 {
	xs := []float64{-2.65, -0.45, 0.3, 1.2, 2.9, 4.4}
	out := make([]map[string]complex128, len(xs))
	for i, x := range xs {
		out[i] = map[string]complex128{"x": complex(x, 0), "y": 0.7}
	}
	return out
}

func values82v4w(t *testing.T, expr string) []complex128 {
	t.Helper()
	vals := evalAnswerAt(expr, "x", floatPoints(t, points82v4w()), evalValueDigits)
	out := make([]complex128, len(vals))
	for i, v := range vals {
		if v.Error != "" {
			t.Fatalf("evalf %q at point %d: %s", expr, i, v.Error)
		}
		re, errRe := strconv.ParseFloat(v.Re, 64)
		im, errIm := strconv.ParseFloat(v.Im, 64)
		if errRe != nil || errIm != nil {
			t.Fatalf("evalf %q at point %d: unreadable value %q, %q", expr, i, v.Re, v.Im)
		}
		out[i] = complex(re, im)
	}
	return out
}

func assertSameValues82v4w(t *testing.T, input, output string) {
	t.Helper()
	want, got := values82v4w(t, input), values82v4w(t, output)
	for i := range want {
		if cmplx.Abs(want[i]-got[i]) > 1e-10*math.Max(1, cmplx.Abs(want[i])) {
			t.Errorf("%q -> %q differs at point %d: input %v, output %v", input, output, i, want[i], got[i])
		}
	}
}

func TestTrigSimplifyKeepsPrincipalRoots82v4w(t *testing.T) {
	inputs := []string{
		// the reported rows
		"sqrt(1-cos(x)^2)", "sqrt(1-sin(x)^2)", "sqrt(1+cos(2*x))", "sqrt(1-cos(2*x))",
		"sqrt(1+sin(2*x))", "sqrt(1-sin(2*x))", "(sin(x)^2)^(1/2)*cos(x)", "1/sqrt(1-sin(x)^2)",
		"sin(x)/sqrt(1-cos(x)^2)", "(cos(x)^2)^(1/4)", "log(sqrt(1-cos(x)^2))",
		// the same family: other arguments, half angles, higher even roots, odd roots, no trig
		"sqrt(1-cos(3*x)^2)", "sqrt(1+cos(x))", "sqrt(1-cos(x))", "sqrt(1+sin(x))", "sqrt(1-sin(x))",
		"(sin(x)^4)^(1/4)", "(sin(x)^6)^(1/3)", "(1-cos(x)^2)^(3/2)", "sqrt(2-2*cos(x)^2)",
		"(x^2)^(1/4)", "(x^3)^(1/3)", "(x^2)^(3/2)", "sqrt(x^2)", "sqrt((x-1)^2)", "sqrt(exp(x)^2)",
		"sqrt(sin(x))*sqrt(cos(x))", "sqrt(sin(x))/sqrt(cos(x))", "exp(sqrt(1-sin(x)^2))",
		// controls that were right before
		"sqrt(sin(x)^2)", "sqrt(cos(x)^2)", "sqrt(tan(x)^2)", "sqrt(1+tan(x)^2)", "sqrt(sec(x)^2-1)",
		"sin(x)^2+cos(x)^2", "2*sin(x)*cos(x)", "cos(x)^2-sin(x)^2", "1+tan(x)^2",
		"sin(x)*cos(y)+cos(x)*sin(y)", "(1-cos(2*x))/2", "(sin(x)^(1/2))^2", "(sin(x)^2)^3",
	}
	for _, input := range inputs {
		got, err := polynomial.TrigSimplifyString(input, "x")
		if err != nil {
			t.Errorf("TrigSimplifyString(%q): %v", input, err)
			continue
		}
		assertSameValues82v4w(t, input, got)
	}
}

func TestTrigSimplifyRootFreeIdentitiesUnchanged82v4w(t *testing.T) {
	cases := map[string]string{
		"sin(x)^2+cos(x)^2":           "1",
		"2*sin(x)*cos(x)":             "sin(2*x)",
		"cos(x)^2-sin(x)^2":           "cos(2*x)",
		"1+tan(x)^2":                  "sec(x)^2",
		"sec(x)^2-tan(x)^2":           "1",
		"sin(x)*cos(y)+cos(x)*sin(y)": "sin(x + y)",
		"1-2*sin(x)^2":                "cos(2*x)",
		"sqrt(1+tan(x)^2)":            "sqrt(sec(x)^2)",
		"sqrt(sin(x)^2)":              "sqrt(sin(x)^2)",
		"(sin(x)^(1/2))^2":            "sin(x)",
		"(sin(x)^2)^3":                "sin(x)^6",
	}
	for input, want := range cases {
		got, err := polynomial.TrigSimplifyString(input, "x")
		if err != nil || got != want {
			t.Errorf("TrigSimplifyString(%q) = %q, %v; want %q", input, got, err, want)
		}
	}
}

func TestReplExpandKeepsPrincipalRoots82v4w(t *testing.T) {
	inputs := []string{
		"sqrt(1-cos(x)^2)", "sqrt(1+cos(x))", "(x^3)^(1/3)", "sqrt(x)*sqrt(x+1)", "sqrt(x^2)*(x+1)",
		"(x^2)^(3/2)", "(x^2)^(1/4)*(x+1)", "sqrt(x^2+1)*sqrt(x^2+2)", "sqrt((x-1)^2)*(x+2)",
		// controls
		"(x+1)^3", "(x+y)*(x-y)", "(sqrt(x)+1)^2", "sqrt(2)*sqrt(3)*(x+1)", "exp(x)*(exp(x)+1)",
		"sin(x)*(sin(x)+cos(x))",
	}
	for _, input := range inputs {
		out, handled, err := executeStandaloneCommandRepl("expand("+input+", x)", polynomial.OutputSyntaxText)
		if err != nil || !handled {
			t.Errorf("expand(%q): handled %v, error %v", input, handled, err)
			continue
		}
		prefix := "expand(" + input + ", x) = "
		if len(out) < len(prefix) || out[:len(prefix)] != prefix {
			t.Errorf("expand(%q): unexpected output %q", input, out)
			continue
		}
		assertSameValues82v4w(t, input, out[len(prefix):])
	}
	for input, want := range map[string]string{"(x+1)^3": "x^3 + 3*x^2 + 3*x + 1", "(sqrt(x)+1)^2": "x + 2*sqrt(x) + 1"} {
		if got, err := polynomial.ExpandStringBranchSafe(input, "x"); err != nil || got != want {
			t.Errorf("ExpandStringBranchSafe(%q) = %q, %v; want %q", input, got, err, want)
		}
	}
}
