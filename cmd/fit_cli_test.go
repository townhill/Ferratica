package cmd

import (
	"encoding/json"
	"math"
	"math/rand"
	"strings"
	"testing"
)

// The fit subcommand at the command line. The solver has its tests in internal/curvefit.

// fitOutput is the JSON object of fit as a client reads it.
type fitOutput struct {
	Command    string `json:"command"`
	Input      string `json:"input"`
	Status     string `json:"status"`
	Result     string `json:"result"`
	Error      string `json:"error"`
	Version    string `json:"version"`
	Parameters []struct {
		Name          string   `json:"name"`
		Value         float64  `json:"value"`
		StandardError *float64 `json:"standard_error"`
		Exact         string   `json:"exact"`
	} `json:"parameters"`
	SumOfSquares      *float64           `json:"sum_of_squares"`
	SumOfSquaresExact string             `json:"sum_of_squares_exact"`
	RSquared          *float64           `json:"r_squared"`
	DegreesOfFreedom  *int               `json:"degrees_of_freedom"`
	Covariance        [][]float64        `json:"covariance"`
	Linear            *bool              `json:"linear"`
	Converged         *bool              `json:"converged"`
	Method            string             `json:"method"`
	Iterations        *int               `json:"iterations"`
	Start             map[string]float64 `json:"start"`
	EndedAt           map[string]float64 `json:"ended_at"`
	Alternatives      []struct {
		Parameters   map[string]float64 `json:"parameters"`
		SumOfSquares float64            `json:"sum_of_squares"`
		Better       bool               `json:"better"`
	} `json:"alternatives"`
	Note        string `json:"note"`
	ResultLaTeX string `json:"result_latex"`
}

func runFit(t *testing.T, args ...string) (fitOutput, string) {
	t.Helper()
	resetCommandFlags()
	t.Cleanup(func() { rootCmd.SetArgs(nil); resetCommandFlags() })
	rootCmd.SetArgs(append(append([]string{"fit"}, args...), "--output", "json"))
	var err error
	raw := captureStdoutRepl(t, func() { err = rootCmd.Execute() })
	var out fitOutput
	if jsonErr := json.Unmarshal([]byte(raw), &out); jsonErr != nil {
		t.Fatalf("%v: %v\n%s", args, jsonErr, raw)
	}
	if out.Command != "fit" || out.Version == "" || !strings.Contains(raw, `"elapsed_seconds":`) || !strings.Contains(raw, `"input":`) {
		t.Errorf("%v: fields that every subcommand has are missing: %s", args, raw)
	}
	if (err != nil) != (out.Status == "error") {
		t.Errorf("%v: status %s, but the program returns %v", args, out.Status, err)
	}
	return out, raw
}

func fitDecay() string {
	rng := rand.New(rand.NewSource(1))
	points := make([][]float64, 20)
	for i := range points {
		x := float64(i) / 5
		points[i] = []float64{x, 3*math.Exp(-0.7*x) + 0.02*rng.NormFloat64()}
	}
	data, _ := json.Marshal(points)
	return string(data)
}

const fitLine = "[[0, 0.1], [1, 0.2], [2, 0.6]]"

func TestFitCLINonlinear(t *testing.T) {
	data := writeTempText(t, "points.json", fitDecay())
	args := []string{"a*exp(-k*x)", "--vars", "x", "--parameters", "a,k", "--data", data}
	given, raw := runFit(t, append(args, "--start", "a=2,k=1/2+1/2")...)
	if given.Status != "ok" || *given.Linear || !*given.Converged || given.Method != "levenberg-marquardt" || *given.Iterations < 1 ||
		*given.DegreesOfFreedom != 18 || len(given.Start) != 2 || given.Start["a"] != 2 || given.Start["k"] != 1 {
		t.Fatalf("%s", raw)
	}
	a, k := given.Parameters[0], given.Parameters[1]
	if a.Name != "a" || k.Name != "k" || math.Abs(a.Value-3) > 5**a.StandardError || math.Abs(k.Value-0.7) > 5**k.StandardError {
		t.Errorf("parameters: %s", raw)
	}
	if len(given.Covariance) != 2 || math.Abs(math.Sqrt(given.Covariance[1][1])/(*k.StandardError)-1) > 1e-12 || given.Covariance[0][1] != given.Covariance[1][0] {
		t.Errorf("covariance: %s", raw)
	}
	if *given.RSquared < 0.99 || *given.RSquared > 1 || *given.SumOfSquares <= 0 || given.Note != "" {
		t.Errorf("%s", raw)
	}
	// The result can be read back, and has the full values to the digits it shows.
	at := algebraValue(t, given.Result, map[string]complex128{"x": 1.5})
	if want := a.Value * math.Exp(-1.5*k.Value); math.Abs(real(at)-want) > 1e-8 {
		t.Errorf("%s at 1.5 is %v, want %v", given.Result, at, want)
	}
	// "start" is in the order of --parameters, which may be any.
	if !strings.Contains(raw, `"start":{"a":2,"k":1}`) {
		t.Errorf("start: %s", raw)
	}
	free, raw := runFit(t, "a*exp(-k*x)", "--vars", "x", "--parameters", "k,a", "--data", data)
	if free.Status != "ok" || free.Parameters[0].Name != "k" || math.Abs(free.Parameters[0].Value-k.Value) > 1e-12 || len(free.Start) != 2 {
		t.Errorf("without --start: %s", raw)
	}
	if free.Result != given.Result {
		t.Errorf("result %s and %s", free.Result, given.Result)
	}
}

func TestFitCLIAlternatives(t *testing.T) {
	points := make([][]float64, 60)
	rng := rand.New(rand.NewSource(1))
	for i := range points {
		x := float64(i) / 5.9
		points[i] = []float64{x, 2.5*math.Sin(1.7*x+0.6) + 0.1*rng.NormFloat64()}
	}
	text, _ := json.Marshal(points)
	args := []string{"a*sin(w*x+p)", "--vars", "x", "--parameters", "a,w,p", "--data", writeTempText(t, "wave.json", string(text))}
	out, raw := runFit(t, append(args, "--start", "a=2,w=4,p=0")...)
	if out.Status != "ok" || len(out.Alternatives) == 0 || !out.Alternatives[0].Better || out.Alternatives[0].SumOfSquares >= *out.SumOfSquares ||
		math.Abs(math.Abs(out.Alternatives[0].Parameters["w"])-1.7) > 0.05 || !strings.Contains(out.Note, "better fit") {
		t.Errorf("%s", raw)
	}
	out, raw = runFit(t, args...)
	if out.Status != "ok" || math.Abs(math.Abs(out.Parameters[1].Value)-1.7) > 0.05 || !strings.Contains(out.Note, "equally good") {
		t.Errorf("%s", raw)
	}
}

func TestFitCLILinear(t *testing.T) {
	data := writeTempText(t, "line.json", fitLine)
	args := []string{"a+b*x", "--vars", "x", "--parameters", "a,b", "--data", data}
	out, raw := runFit(t, args...)
	if out.Status != "ok" || !*out.Linear || out.Method != "qr" || !*out.Converged || out.Iterations != nil || out.Start != nil || out.SumOfSquaresExact != "" ||
		math.Abs(out.Parameters[0].Value-0.05) > 1e-15 || math.Abs(out.Parameters[1].Value-0.25) > 1e-15 || out.Parameters[0].Exact != "" || out.ResultLaTeX != "" {
		t.Errorf("%s", raw)
	}
	out, raw = runFit(t, append(args, "--exact")...)
	if out.Status != "ok" || out.Method != "exact" || out.Parameters[0].Exact != "1/20" || out.Parameters[1].Exact != "1/4" || out.Parameters[1].Value != 0.25 ||
		out.SumOfSquaresExact != "3/200" || !strings.Contains(out.ResultLaTeX, `\frac{1}{20}`) {
		t.Errorf("%s", raw)
	}
	algebraAgrees(t, out.Result, "1/20+x/4")

	weights := writeTempText(t, "weights.json", "[1, 1, 0]")
	out, raw = runFit(t, append(args, "--weights", weights)...)
	if out.Status != "ok" || *out.DegreesOfFreedom != 0 || out.Covariance != nil || out.Parameters[0].StandardError != nil || math.Abs(out.Parameters[1].Value-0.1) > 1e-15 {
		t.Errorf("two points of weight 1: %s", raw)
	}
	flat := writeTempText(t, "flat.json", "[[0, 5], [1, 5], [2, 5]]")
	if out, raw = runFit(t, "a+b*x", "--vars", "x", "--parameters", "a,b", "--data", flat); out.Status != "ok" || out.RSquared != nil {
		t.Errorf("equal values have no r_squared: %s", raw)
	}
}

func TestFitCLISeveralVariables(t *testing.T) {
	data := writeTempText(t, "plane.json", "[[0,0,1],[1,0,3],[0,1,-2],[1,1,0],[2,1,2]]")
	out, raw := runFit(t, "a + b*x + c*y", "--vars", "x,y", "--parameters", "a,b,c", "--data", data, "--exact")
	if out.Status != "ok" || out.SumOfSquaresExact != "0" {
		t.Fatalf("%s", raw)
	}
	algebraAgrees(t, out.Result, "1+2*x-3*y")
}

// TestFitCLIInputs: @path and @- for the model, and functions by cases.
func TestFitCLIInputs(t *testing.T) {
	data := writeTempText(t, "line.json", fitLine)
	rest := []string{"--vars", "x", "--parameters", "a,b", "--data", data}
	direct, _ := runFit(t, append([]string{"a+b*x"}, rest...)...)
	file, raw := runFit(t, append([]string{"@" + writeTempText(t, "model.txt", "a+b*x\n")}, rest...)...)
	if file.Status != "ok" || file.Result != direct.Result {
		t.Errorf("@path: %s", raw)
	}
	t.Cleanup(func() { rootCmd.SetIn(nil) })
	rootCmd.SetIn(strings.NewReader("a+b*x"))
	if stdin, raw := runFit(t, append([]string{"@-"}, rest...)...); stdin.Status != "ok" || stdin.Result != direct.Result {
		t.Errorf("@-: %s", raw)
	}
	cases, raw := runFit(t, append([]string{"piecewise(a, x < 1/2, b)"}, rest...)...)
	if cases.Status != "ok" || math.Abs(cases.Parameters[1].Value-0.4) > 1e-15 {
		t.Errorf("a model by cases: %s", raw)
	}
}

func TestFitCLIText(t *testing.T) {
	data := writeTempText(t, "line.json", fitLine)
	text := runNumericText(t, "fit", "a+b*x", "--vars", "x", "--parameters", "a,b", "--data", data, "--exact")
	lines := strings.Split(text, "\n")
	if len(lines) != 3 || !strings.HasPrefix(lines[1], "a = 1/20 (standard error ") || !strings.HasPrefix(lines[2], "b = 1/4 (standard error ") {
		t.Errorf("%s", text)
	}
}

func TestFitCLIUnsupported(t *testing.T) {
	line := writeTempText(t, "line.json", fitLine)
	growth := make([][]float64, 30)
	for i := range growth {
		growth[i] = []float64{float64(i) / 6, math.Exp(float64(i)/12) + 0.01*math.Sin(float64(7*i))}
	}
	text, _ := json.Marshal(growth)
	for _, tc := range []struct {
		reason string
		args   []string
	}{
		{"do not determine a and b", []string{"a*x+b*x", "--parameters", "a,b", "--data", line}},
		{"3 points cannot determine 4 parameters", []string{"a+b*x+c*x^2+d*x^3", "--parameters", "a,b,c,d", "--data", line}},
		{"no finite real value at the point x = 0", []string{"a+b*log(x)", "--parameters", "a,b", "--data", line}},
		{"foo", []string{"a*foo(b*x)", "--parameters", "a,b", "--data", line}},
		{"not linear", []string{"a*exp(b*x)", "--parameters", "a,b", "--data", line, "--exact"}},
		{"did not settle", []string{"L/(1+exp(-k*(x-m)))", "--parameters", "L,k,m", "--data", writeTempText(t, "growth.json", string(text))}},
	} {
		out, raw := runFit(t, append(tc.args, "--vars", "x")...)
		if out.Status != "unsupported" || out.Result != "" || !strings.Contains(out.Error, tc.reason) {
			t.Errorf("%v: want unsupported with %q: %s", tc.args, tc.reason, raw)
		}
		if ended := tc.reason == "did not settle"; ended != (out.Converged != nil) || ended && (*out.Converged || len(out.EndedAt) != 3 || len(out.Start) != 3 || out.Iterations == nil) {
			t.Errorf("%v: where the search ended: %s", tc.args, raw)
		}
	}
}

func TestFitCLIErrors(t *testing.T) {
	line := writeTempText(t, "line.json", fitLine)
	valid := map[string]string{"--vars": "x", "--parameters": "a,b", "--data": line}
	for _, tc := range []struct {
		reason, model, flag, value string
	}{
		{"the symbol q is neither", "a*x+b*q", "", ""},
		{"", "a*(x+b", "", ""},
		{"--parameters is required", "a+b*x", "--parameters", ""},
		{"--data is required", "a+b*x", "--data", ""},
		{"--data: ", "a+b*x", "--data", line + ".missing"},
		{"is not a JSON list of lists of numbers", "a+b*x", "--data", writeTempText(t, "d1.json", "[[1,2],")},
		{"is not a JSON list of lists of numbers", "a+b*x", "--data", writeTempText(t, "d2.json", `[[1,"2"]]`)},
		{"point 1 has 3 numbers", "a+b*x", "--data", writeTempText(t, "d3.json", "[[1,2],[1,2,3]]")},
		{"point 0, number 1 is null", "a+b*x", "--data", writeTempText(t, "d4.json", "[[1,null]]")},
		{"no points", "a+b*x", "--data", writeTempText(t, "d5.json", "[]")},
		{"2 weights for 3 points", "a+b*x", "--weights", writeTempText(t, "w1.json", "[1,2]")},
		{"weight of point 2", "a+b*x", "--weights", writeTempText(t, "w2.json", "[1,2,-1]")},
		{"no such parameter", "a*exp(b*x)", "--start", "c=1"},
		{"--start", "a*exp(b*x)", "--start", "a=log(0),b=1"},
		{"--start", "a*exp(b*x)", "--start", "1,2"},
	} {
		args := []string{tc.model}
		for _, name := range []string{"--vars", "--parameters", "--data", "--weights", "--start"} {
			value, ok := valid[name]
			if name == tc.flag {
				value, ok = tc.value, true
			}
			if ok {
				args = append(args, name, value)
			}
		}
		if out, raw := runFit(t, args...); out.Status != "error" || !strings.Contains(out.Error, tc.reason) {
			t.Errorf("%v: want an error with %q: %s", args, tc.reason, raw)
		}
	}
}

func TestFitCLIHelp(t *testing.T) {
	c, _, err := rootCmd.Find([]string{"fit"})
	if err != nil {
		t.Fatal(err)
	}
	for _, flag := range []string{"vars", "parameters", "data", "weights", "start", "exact", "time-limit", "output"} {
		if c.Flags().Lookup(flag) == nil {
			t.Errorf("no flag --%s", flag)
		}
	}
	for _, field := range []string{"sum_of_squares", "r_squared", "covariance", "converged", "ended_at", "alternatives"} {
		if !strings.Contains(c.Long, field) {
			t.Errorf("the help does not explain %q", field)
		}
	}
}
