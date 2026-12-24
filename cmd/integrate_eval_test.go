package cmd

import (
	"encoding/json"
	"math"
	"math/cmplx"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Command-level tests of numeric evaluation of answers: `integrate --eval-points`
// in JSON and text form, flags after "--", the `evalf` subcommand, and `--version`.

// evalTestFlags saves every flag the tests below set and restores it when the test ends.
func evalTestFlags(t *testing.T) {
	t.Helper()
	syntax, mode, trace, steps, points := outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag, evalPointsFlag
	evalfPoints, evalfVariable, limit := evalfPointsFlag, evalfVariableFlag, timeLimitFlag
	t.Cleanup(func() {
		outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag, evalPointsFlag = syntax, mode, trace, steps, points
		evalfPointsFlag, evalfVariableFlag, timeLimitFlag = evalfPoints, evalfVariable, limit
	})
	outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag, evalPointsFlag = "text", "explicit", "", false, ""
	evalfPointsFlag, evalfVariableFlag = "", ""
}

func writeEvalPoints(t *testing.T, content string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), "points.json")
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
	return path
}

type evalTestOutput struct {
	Input   string `json:"input"`
	Var     string `json:"variable"`
	Status  string `json:"status"`
	Answer  string `json:"answer"`
	Note    string `json:"note"`
	Error   string `json:"error"`
	Version string `json:"version"`
	Values  []struct {
		Re    string `json:"re"`
		Im    string `json:"im"`
		Error string `json:"error"`
	} `json:"values"`
}

func decodeEvalOutput(t *testing.T, out string) evalTestOutput {
	t.Helper()
	if strings.Count(strings.TrimSpace(out), "\n") != 0 {
		t.Fatalf("expected one JSON object on one line, got %q", out)
	}
	var raw map[string]json.RawMessage
	if err := json.Unmarshal([]byte(out), &raw); err != nil {
		t.Fatalf("not JSON: %v\n%s", err, out)
	}
	for _, key := range []string{"input", "status", "values", "elapsed_seconds", "version"} {
		if _, ok := raw[key]; !ok && !(key == "values" && raw["error"] != nil) {
			t.Errorf("the object has no %q: %s", key, out)
		}
	}
	var decoded evalTestOutput
	if err := json.Unmarshal([]byte(out), &decoded); err != nil {
		t.Fatalf("not the expected shape: %v\n%s", err, out)
	}
	return decoded
}

func evalTestValue(t *testing.T, re, im string) complex128 {
	t.Helper()
	r, err1 := strconv.ParseFloat(re, 64)
	i, err2 := strconv.ParseFloat(im, 64)
	if err1 != nil || err2 != nil {
		t.Fatalf("value %q + %q i does not parse", re, im)
	}
	return complex(r, i)
}

// TestIntegrateEvalPointsJSON: one object, the answer, and a value per point whose central difference is
// the integrand, on the real axis and at a complex point.
func TestIntegrateEvalPointsJSON(t *testing.T) {
	evalTestFlags(t)
	const h = 1e-5
	cases := []struct {
		expr      string
		integrand func(x complex128) complex128
	}{
		{"1/(x^3+1)", func(x complex128) complex128 { return 1 / (x*x*x + 1) }},
		{"1/(x^5-x-1)", func(x complex128) complex128 { return 1 / (x*x*x*x*x - x - 1) }},
		{"x*exp(x)", func(x complex128) complex128 { return x * cmplx.Exp(x) }},
	}
	path := writeEvalPoints(t, `[{"x":[0.56999,0]},{"x":[0.57001,0]},{"x":[0.56999,0.125]},{"x":[0.57001,0.125]},
		{"x":[0.57,0.12499]},{"x":[0.57,0.12501]}]`)
	for _, tc := range cases {
		outputSyntaxFlag, evalPointsFlag = "json", path
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{tc.expr, "x"}) })
		if runErr != nil {
			t.Errorf("%s: %v", tc.expr, runErr)
			continue
		}
		got := decodeEvalOutput(t, out)
		if got.Input != tc.expr || got.Var != "x" || got.Status != "antiderivative" || got.Answer == "" || got.Version == "" {
			t.Errorf("%s: unexpected header %+v", tc.expr, got)
		}
		if len(got.Values) != 6 {
			t.Fatalf("%s: %d values for 6 points", tc.expr, len(got.Values))
		}
		v := make([]complex128, 6)
		for i, val := range got.Values {
			if val.Error != "" {
				t.Fatalf("%s: point %d: %s", tc.expr, i, val.Error)
			}
			if digits := len(strings.SplitN(strings.TrimPrefix(val.Re, "-"), "e", 2)[0]) - 1; val.Re != "0.0" && digits < 17 {
				t.Errorf("%s: point %d prints %d significant digits, want at least 17: %s", tc.expr, i, digits, val.Re)
			}
			v[i] = evalTestValue(t, val.Re, val.Im)
		}
		checks := []struct {
			name string
			diff complex128
			at   complex128
		}{
			{"real axis", (v[1] - v[0]) / complex(2*h, 0), complex(0.57, 0)},
			{"complex point, real direction", (v[3] - v[2]) / complex(2*h, 0), complex(0.57, 0.125)},
			{"complex point, imaginary direction", (v[5] - v[4]) / complex(0, 2*h), complex(0.57, 0.125)},
		}
		for _, c := range checks {
			want := tc.integrand(c.at)
			if cmplx.Abs(c.diff-want) > 2e-4*cmplx.Abs(want) {
				t.Errorf("%s, %s: central difference %v, integrand %v", tc.expr, c.name, c.diff, want)
			}
		}
	}
}

// TestIntegrateEvalPointsErrorsPerPoint: a singular point is an error for that point alone, and the
// command still succeeds; so does a run whose integral has no antiderivative to evaluate.
func TestIntegrateEvalPointsErrorsPerPoint(t *testing.T) {
	evalTestFlags(t)
	path := writeEvalPoints(t, `[{"x":[0,0]},{"x":[0.5,0]},{"x":0.25},{"x":[-0.5,0]}]`)
	outputSyntaxFlag, evalPointsFlag = "json", path
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"1/x", "x"}) })
	if runErr != nil {
		t.Fatalf("1/x: %v", runErr)
	}
	got := decodeEvalOutput(t, out)
	if len(got.Values) != 4 || got.Values[0].Error == "" || got.Values[1].Error != "" || got.Values[2].Error != "" {
		t.Fatalf("1/x: want an error at the first point only, got %+v", got.Values)
	}
	if v := evalTestValue(t, got.Values[1].Re, got.Values[1].Im); cmplx.Abs(v-complex(math.Log(0.5), 0)) > 1e-15 {
		t.Errorf("log(0.5) = %v", v)
	}
	// A complex value at a real point is a value, not an error: log(-1/2) = log(1/2) + i*pi.
	if v := evalTestValue(t, got.Values[3].Re, got.Values[3].Im); cmplx.Abs(v-complex(math.Log(0.5), math.Pi)) > 1e-15 {
		t.Errorf("log(-0.5) = %v, want the principal value", v)
	}

	out = captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"RootOf(y^2-x^3-1,y)", "x"}) })
	if runErr != nil {
		t.Fatalf("a non-elementary integral must not fail the command: %v", runErr)
	}
	got = decodeEvalOutput(t, out)
	if got.Status != "non_elementary" || len(got.Values) != 4 {
		t.Fatalf("want status non_elementary and one entry per point, got %+v", got)
	}
	for i, v := range got.Values {
		if v.Error == "" {
			t.Errorf("point %d of a non-elementary integral has a value", i)
		}
	}
}

// TestIntegrateTextOutputIsTheAnswer: the text output is the antiderivative alone, one line that reads
// back as an expression (Ferratica-w7ilj), and with --eval-points the values follow it.
func TestIntegrateTextOutputIsTheAnswer(t *testing.T) {
	evalTestFlags(t)
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"1/x", "x"}) })
	if runErr != nil || out != "log(x)\n" {
		t.Fatalf("plain output: %q, %v; want the antiderivative alone", out, runErr)
	}
	evalPointsFlag = writeEvalPoints(t, `[{"x":0},{"x":0.5}]`)
	out = captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"1/x", "x"}) })
	want := "log(x)\nvalue 0: error: log at zero\nvalue 1: -6.931471805599453094172321e-01 + 0.0*i\n"
	if runErr != nil || out != want {
		t.Fatalf("text output with --eval-points: %q, %v", out, runErr)
	}

	// Other variables and answer shapes: one line, no "∫ ... =" prefix, readable as an expression.
	evalPointsFlag = ""
	for _, tc := range []struct{ expr, variable string }{
		{"x*exp(x)", "x"},
		{"1/sqrt(t^2+1)", "t"},
		{"cos(u)^2", "u"},
		{"1/(x^2+1)", "x"},
	} {
		out = captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{tc.expr, tc.variable}) })
		answer := strings.TrimSuffix(out, "\n")
		if runErr != nil || strings.Contains(answer, "\n") || strings.Contains(answer, "∫") {
			t.Errorf("%s d%s: output %q (%v); want one line with the antiderivative alone", tc.expr, tc.variable, out, runErr)
			continue
		}
		if err := polynomial.CheckExpressionString(answer); err != nil {
			t.Errorf("%s d%s: the output %q does not read back as an expression: %v", tc.expr, tc.variable, answer, err)
		}
	}
}

// TestIntegrateLaTeXOutputKeepsTheEquation: --output latex still typesets the whole equation.
func TestIntegrateLaTeXOutputKeepsTheEquation(t *testing.T) {
	evalTestFlags(t)
	outputSyntaxFlag = "latex"
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"1/x", "x"}) })
	if want := "$\\int \\frac{1}{x}\\,dx = \\log\\left(x\\right)$\n"; runErr != nil || out != want {
		t.Fatalf("latex output %q (%v), want %q", out, runErr, want)
	}
}

// TestIntegrateIntAlias: "int" is short for "integrate", with separate arguments, the int(expr, var)
// form and flags.
func TestIntegrateIntAlias(t *testing.T) {
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	if c, _, err := rootCmd.Find([]string{"int"}); err != nil || c != integrateCmd {
		t.Fatalf("int does not name the integrate command: %v, %v", c, err)
	}
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"int", "1/x", "x"}, "log(x)\n"},
		{[]string{"int", "int(1/t, t)"}, "log(t)\n"},
		{[]string{"int", "--", "-1/x", "x"}, "-log(x)\n"},
		{[]string{"int", "1/x", "x", "--output", "latex"}, "$\\int \\frac{1}{x}\\,dx = \\log\\left(x\\right)$\n"},
	} {
		evalTestFlags(t)
		rootCmd.SetArgs(tc.args)
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = rootCmd.Execute() })
		rootCmd.SetArgs(nil)
		if runErr != nil || out != tc.want {
			t.Errorf("%q: output %q (%v), want %q", tc.args, out, runErr, tc.want)
		}
	}
}

// TestIntegrateFlagsAfterDash: an integrand that starts with a minus sign needs "--", and the flags may
// follow it.
func TestIntegrateFlagsAfterDash(t *testing.T) {
	evalTestFlags(t)
	path := writeEvalPoints(t, `[{"x":[0.5,0]}]`)
	rootCmd.SetArgs([]string{"integrate", "--", "-x*sin(x)", "x", "--eval-points", path, "--output", "json"})
	t.Cleanup(func() { rootCmd.SetArgs(nil) })
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = rootCmd.Execute() })
	if runErr != nil {
		t.Fatal(runErr)
	}
	got := decodeEvalOutput(t, out)
	if got.Input != "-x*sin(x)" || got.Status != "antiderivative" || len(got.Values) != 1 {
		t.Fatalf("unexpected output %+v", got)
	}
	want := complex(0.5*math.Cos(0.5)-math.Sin(0.5), 0)
	if v := evalTestValue(t, got.Values[0].Re, got.Values[0].Im); cmplx.Abs(v-want) > 1e-15 {
		t.Errorf("value %v, want %v", v, want)
	}
}

// TestIntegrateJSONUnsupportedInput: an input the integrator cannot read is one JSON object with status
// "error" and an error return, without the usage text.
func TestIntegrateJSONUnsupportedInput(t *testing.T) {
	evalTestFlags(t)
	outputSyntaxFlag = "json"
	var runErr error
	// Maple's Zeta(1, s, a) is the derivative in s of the Hurwitz zeta function, which nothing reads; Zeta(0, s, a)
	// is the Hurwitz function itself and is read (polynomial/maple_zeta_spelling.go).
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"Zeta(1,2,x)", "x"}) })
	if runErr == nil {
		t.Fatal("an unsupported function must fail the command")
	}
	got := decodeEvalOutput(t, out)
	if got.Status != "error" || !strings.Contains(got.Error, "unsupported function Zeta") {
		t.Fatalf("unexpected output %+v", got)
	}
	if !integrateCmd.SilenceUsage {
		t.Error("the usage text would be printed after the error")
	}
}

// evalfTestValues decodes the values of an evalf object, failing on a per-point error.
func evalfTestValues(t *testing.T, out string) []complex128 {
	t.Helper()
	var got evalTestOutput // an evalf object has no status: only input, values, elapsed_seconds, version
	if err := json.Unmarshal([]byte(out), &got); err != nil {
		t.Fatalf("not JSON: %v\n%s", err, out)
	}
	if got.Input == "" || got.Version == "" {
		t.Errorf("the object lacks its input or version: %s", out)
	}
	vals := make([]complex128, len(got.Values))
	for i, v := range got.Values {
		if v.Error != "" {
			t.Fatalf("point %d: %s", i, v.Error)
		}
		vals[i] = evalTestValue(t, v.Re, v.Im)
	}
	return vals
}

// TestEvalfCommand: evalf takes what integrate prints, a sum over roots included, and a line of the
// REPL's output with its "∫ f dx = " prefix.
func TestEvalfCommand(t *testing.T) {
	evalTestFlags(t)
	evalfPointsFlag = writeEvalPoints(t, `[{"x":[0.5,0]},{"x":[0.5,0.25]}]`)
	// The sum over z^2 + 1 = 0 of z*log(x - z) is i*log(x - i) - i*log(x + i).
	want := func(x complex128) complex128 {
		return complex(0, 1)*cmplx.Log(x-complex(0, 1)) - complex(0, 1)*cmplx.Log(x+complex(0, 1))
	}
	for _, input := range []string{
		"Σ_{z: z^2 + 1 = 0} z*log(x - z)",
		"∫ 2/(x^2+1) dx = Σ_{z: z^2 + 1 = 0} z*log(x - z)",
	} {
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = evalfCmd.RunE(evalfCmd, []string{input}) })
		if runErr != nil {
			t.Fatalf("%s: %v", input, runErr)
		}
		got := evalfTestValues(t, out)
		if len(got) != 2 {
			t.Fatalf("%s: %d values", input, len(got))
		}
		for i, x := range []complex128{0.5, complex(0.5, 0.25)} {
			if cmplx.Abs(got[i]-want(x)) > 1e-14 {
				t.Errorf("%s at %v: got %v, want %v", input, x, got[i], want(x))
			}
		}
	}
}

func TestStripIntegralPrefix(t *testing.T) {
	cases := []struct{ in, expr, variable string }{
		{"log(x)", "log(x)", ""},
		{"∫ 1/x dx = log(x)", "log(x)", "x"},
		{"∫ 1/(t^5-t-1) dt = Σ_{z: z^5 - z - 1 = 0} z*log(t - z)", "Σ_{z: z^5 - z - 1 = 0} z*log(t - z)", "t"},
		{"Σ_{z: z^2 + 1 = 0} z*log(x - z)", "Σ_{z: z^2 + 1 = 0} z*log(x - z)", ""},
	}
	for _, tc := range cases {
		if expr, variable := stripIntegralPrefix(tc.in); expr != tc.expr || variable != tc.variable {
			t.Errorf("%q: got (%q, %q), want (%q, %q)", tc.in, expr, variable, tc.expr, tc.variable)
		}
	}
}

// floatPoints are points whose coordinates are float64 numbers.
func floatPoints(t *testing.T, points []map[string]complex128) []evalPoint {
	t.Helper()
	out := make([]evalPoint, len(points))
	for i, point := range points {
		out[i].at = map[string]polynomial.Coordinate{}
		for name, z := range point {
			c, err := polynomial.FloatCoordinate(z)
			if err != nil {
				t.Fatal(err)
			}
			out[i].at[name] = c
		}
	}
	return out
}

// TestReadEvalPointsForms: a coordinate is [re, im], a bare number, or either as strings.
func TestReadEvalPointsForms(t *testing.T) {
	path := writeEvalPoints(t, `[{"x":[0.5,-0.25],"a":1.7},{"x":"0.5","a":["1.7","0"]}]`)
	points, err := readEvalPoints(path)
	if err != nil {
		t.Fatal(err)
	}
	if len(points) != 2 {
		t.Fatalf("%d points", len(points))
	}
	// 1.7 is the float64 next to it, and "1.7" is 17/10.
	for expr, want := range map[string][2][2]string{
		"x":       {{"5.000000000000000000000000e-01", "-2.500000000000000000000000e-01"}, {"5.000000000000000000000000e-01", "0.0"}},
		"a":       {{"1.699999999999999955591079e+00", "0.0"}, {"1.700000000000000000000000e+00", "0.0"}},
		"10*a-17": {{"-4.440892098500626161694527e-16", "0.0"}, {"0.0", "0.0"}},
	} {
		for i, v := range evalAnswerAt(expr, "x", points, evalValueDigits) {
			if v.Re != want[i][0] || v.Im != want[i][1] {
				t.Errorf("%s at point %d: %+v, want %v", expr, i, v, want[i])
			}
		}
	}
	for _, bad := range []string{`{"x":1}`, `[{"x":[1,2,3]}]`, `[{"x":"one"}]`, `[`} {
		if _, err := readEvalPoints(writeEvalPoints(t, bad)); err == nil {
			t.Errorf("%s was accepted", bad)
		}
	}
}

func TestVersionFlag(t *testing.T) {
	if rootCmd.Version == "" || buildVersion() == "" {
		t.Fatal("--version has nothing to print")
	}
}

// A release build stamps its version with -ldflags -X; that version must win
// over the VCS revision, and an unstamped build must fall back to it as before.
func TestBuildVersionPrefersReleaseStamp(t *testing.T) {
	saved := releaseVersion
	t.Cleanup(func() { releaseVersion = saved })

	releaseVersion = ""
	unstamped := buildVersion()
	if unstamped == "" {
		t.Fatal("unstamped build reports an empty version")
	}
	for _, stamp := range []string{"v0.1.0", "v1.2.3-rc1", "v0.0.0-SNAPSHOT-abc1234"} {
		releaseVersion = stamp
		if got := buildVersion(); got != stamp {
			t.Errorf("stamped %q, buildVersion() = %q", stamp, got)
		}
	}
	releaseVersion = ""
	if got := buildVersion(); got != unstamped {
		t.Errorf("after clearing the stamp, buildVersion() = %q, want %q", got, unstamped)
	}
}
