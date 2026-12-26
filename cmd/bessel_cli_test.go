package cmd

import (
	"encoding/json"
	"fmt"
	"math"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/internal/f64eval"
	"ferratica/internal/loadbudget"
)

// The Bessel functions J, Y, I, K and their zeros at the command line. The accuracy of the values of compile is
// measured by TestCompileAgreesWithEvalf.

// compileAt is the values of an expression at values of x, NaN for null.
func compileAt(t *testing.T, expr string, xs ...float64) []float64 {
	t.Helper()
	points := make([][]float64, len(xs))
	for i, x := range xs {
		points[i] = []float64{x}
	}
	data, _ := json.Marshal(points)
	got, run := runCompile(t, expr, "--vars", "x", "--points", writeTempText(t, "points.json", string(data)))
	if run.err != nil || got.Status != "ok" || len(got.Values) != len(xs) {
		t.Fatalf("compile %s: %.300s", expr, run.raw)
	}
	values := make([]float64, len(xs))
	for i, raw := range got.Values {
		if string(raw) == "null" {
			values[i] = math.NaN()
		} else {
			values[i] = parseFloatText(t, string(raw))
		}
	}
	return values
}

func near(got, want, tolerance float64) bool { return math.Abs(got-want) <= tolerance*math.Abs(want) }

// besselCompileTolerance is the relative error allowed at x: more for the long recurrences of the large orders.
func besselCompileTolerance(x float64) float64 {
	if x > 100 {
		return 1e-12
	}
	return 2e-15
}

func TestBesselCompileCLI(t *testing.T) {
	// NIST Handbook 10.2.2, 10.25.2 at 0, and evalf's digits at 1.
	for _, tc := range []struct {
		expr string
		x    float64
		want float64 // NaN for null
	}{
		{"besselj(0,x)", 0, 1},
		{"besselj(0,x)", 1, 0.76519768655796655},
		{"BESSELJ(0,x)", 1, 0.76519768655796655},
		{"bessel_j(0,x)", 1, 0.76519768655796655},
		{"BesselJ(1,x)", -1, -0.44005058574493352},
		{"besselj(3,x)", 0, 0},
		{"besselj(-2,x)", 0, 0},
		{"besselj(1/2,x)", 0, 0},
		{"besselj(-1/2,x)", 0, math.NaN()},
		{"besselj(1/2,x)", -1, math.NaN()},
		{"bessely(0,x)", 1, 0.088256964215676958},
		{"bessely(0,x)", 0, math.NaN()},
		{"bessely(0,x)", -1, math.NaN()},
		{"besseli(0,x)", 0, 1},
		{"besseli(0,x)", 1, 1.2660658777520084},
		{"besseli(1,x)", -1, -0.56515910399248503},
		{"besseli(0,x)", 1000, math.NaN()}, // above the range of float64
		{"besselk(0,x)", 1, 0.42102443824070833},
		{"besselk(0,x)", 0, math.NaN()},
		// Large orders: a recurrence overflows on the way to a value that does not.
		{"besselk(1000,x)", 600, 4.365273708560282773722922e+49},
		{"besselk(1999,x)", 1400, 2.638784203634880028141168e-60},
		{"besselk(1000,x)", 3, math.NaN()}, // above the range of float64
		{"besselj(1000,x)", 330, 0},        // below it: 8e-363
		{"besselj(1999,x)", 300, 0},        // 8e-1388
		{"besselk(0,x)", -1, math.NaN()},
		{"besselj(0,x)+besselj_zero(0,1)", 0, 3.404825557695773},
	} {
		got := compileAt(t, tc.expr, tc.x)[0]
		if math.IsNaN(tc.want) != math.IsNaN(got) || !math.IsNaN(got) && got != tc.want && !near(got, tc.want, besselCompileTolerance(tc.x)) {
			t.Errorf("%s at %v: %v, want %v", tc.expr, tc.x, got, tc.want)
		}
	}
	points := writeTempText(t, "points.json", "[[1]]")
	if run := runAlgebraJSON(t, "compile", "HankelH1(0,x)", "--vars", "x", "--points", points, "--output", "json"); run.obj.Status != "unsupported" {
		t.Errorf("HankelH1: %s", run.raw)
	}
	for _, args := range [][]string{{"besselj(x)"}, {"besselj(0,1,x)"}} {
		if run := runAlgebraJSON(t, "compile", args[0], "--vars", "x", "--points", points, "--output", "json"); run.obj.Status != "unsupported" {
			t.Errorf("%s: %s", args[0], run.raw)
		}
	}
}

// TestBesselDrumSpeed: the 40,000 values of one figure of a drum.
func TestBesselDrumSpeed(t *testing.T) {
	for _, expr := range []string{"besselj(3,17.0053*r)*sin(3*theta)", "bessely(3,17.0053*r)*sin(3*theta)", "besselj(5/2,40*r)*sin(3*theta)"} {
		p, err := f64eval.CompileStringWith(expr, []string{"r", "theta"}, compileElsewhere)
		if err != nil {
			t.Fatal(err)
		}
		started := time.Now()
		for i := range 40000 {
			p.Eval([]float64{(float64(i%200) + 0.5) / 200, 2 * math.Pi * float64(i/200) / 200})
		}
		elapsed := time.Since(started)
		t.Logf("%s: %v", expr, elapsed)
		if elapsed > loadbudget.Scale(500*time.Millisecond) {
			t.Errorf("%s: 40,000 values take %v", expr, elapsed)
		}
	}
}

func TestBesselNSolveCLI(t *testing.T) {
	plate := "besseli(0,x)*(-besselj(1,x))-besselj(0,x)*besseli(1,x)"
	for _, tc := range []struct {
		expr, flag, value string
		want              float64
	}{
		{"besselj(0,x)", "--interval", "2,3", 2.404825557695773},
		{"besselj(0,x)", "--interval", "14,16", 14.930917708487786},
		{"besselj(0,x)", "--start", "2.4", 2.404825557695773},
		{"bessely(0,x)", "--interval", "0.5,1", 0.89357696627916752},
		{plate, "--start", "3.04", 3.1962206165825413},
		{"besselj(0,x)-besselj_zero(0,1)/10", "--interval", "1,2", 0}, // checked by its residual
	} {
		out, run := runNumericJSON(t, "nsolve", tc.expr, "x", tc.flag, tc.value)
		if out.Status != "ok" || len(out.Solutions) != 1 {
			t.Errorf("%s: %s", tc.expr, run.raw)
			continue
		}
		root := parseFloatText(t, out.Solutions[0])
		if tc.want != 0 && !near(root, tc.want, 4e-16) || out.Residual == nil || math.Abs(*out.Residual) > 1e-14 {
			t.Errorf("%s: %s", tc.expr, run.raw)
		}
	}
}

func TestBesselNIntegrateCLI(t *testing.T) {
	for _, tc := range []struct {
		expr, v string
		want    float64
	}{
		{"besselj(0,x)", "x", 0.91973041008976024},
		{"r*besselj(1,3.831705970207513*r)^2", "r", 0.0811075654133428}, // J_0(j_11)^2/2
		{"besseli(0,x)", "x", 1.0865210970235892},
	} {
		out, run := runNumericJSON(t, "nintegrate", tc.expr, tc.v, "0", "1")
		if out.Status != "ok" || out.Value == nil || !near(*out.Value, tc.want, 1e-13) {
			t.Errorf("%s: %s", tc.expr, run.raw)
		}
	}
}

func TestBesselNDSolveCLI(t *testing.T) {
	out, run := runNDSolve(t, "y' = besselj(0,t)", "y", "t", "0", "1", "--ic", "y(0)=0", "--at", "1")
	if out.Status != "ok" || len(out.At) != 1 || !near(out.At[0].Values["y"], 0.91973041008976024, 1e-9) {
		t.Errorf("%s", run.raw)
	}
}

// TestBesselFitCLI recovers the parameters of a*J_1(b*x) from its values.
func TestBesselFitCLI(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	points := make([][]float64, 25)
	for i := range points {
		x := float64(i) / 4
		points[i] = []float64{x, 2.5*math.J1(1.3*x) + 1e-3*rng.NormFloat64()}
	}
	data, _ := json.Marshal(points)
	out, raw := runFit(t, "a*besselj(1,b*x)", "--vars", "x", "--parameters", "a,b", "--data", writeTempText(t, "data.json", string(data)), "--start", "a=2,b=1.2")
	if out.Status != "ok" || len(out.Parameters) != 2 {
		t.Fatalf("%s", raw)
	}
	for i, want := range []float64{2.5, 1.3} {
		if p := out.Parameters[i]; math.Abs(p.Value-want) > 3e-3 || p.StandardError == nil {
			t.Errorf("%s", raw)
		}
	}
}

// besselZeroTable holds the first zeros of J_0 to J_3 to double precision, as the request for these functions gave
// them. TestBesselZeroIndex of internal/ball counts sign changes, which is independent of the method.
var besselZeroTable = [][]float64{
	{2.404825557695773, 5.520078110286311, 8.653727912911012, 11.791534439014282, 14.930917708487786},
	{3.831705970207512, 7.015586669815619, 10.173468135062722, 13.323691936314223, 16.470630050877633},
	{5.135622301840683, 8.417244140399865, 11.619841172149059, 14.795951782351261, 17.959819494987826},
	{6.380161895923984, 9.761023129981670, 13.015200721698434, 16.223466160318768, 19.409415226435012},
}

func TestBesselZeroTable(t *testing.T) {
	for n, row := range besselZeroTable {
		for i, want := range row {
			call := fmt.Sprintf("besselj_zero(%d,%d)", n, i+1)
			if got := compileAt(t, call, 1)[0]; !near(got, want, 3e-16) {
				t.Errorf("compile %s: %v, want %v", call, got, want)
			}
			if got, _ := runEvalf(t, call, []map[string]float64{{}}); !near(got[0], want, 3e-16) {
				t.Errorf("evalf %s: %v, want %v", call, got[0], want)
			}
		}
	}
	for _, name := range []string{"besselj", "bessely"} {
		for _, args := range []string{"0,1", "1/3,4", "5/2,3", "50,1", "50,7", "-3/2,2"} {
			call := name + "_zero(" + args + ")"
			zero := compileAt(t, call, 1)[0]
			evalf, _ := runEvalf(t, call, []map[string]float64{{}})
			residual, _ := runEvalf(t, name+"("+strings.Split(args, ",")[0]+",x)", []map[string]float64{{"x": zero}})
			if !near(zero, evalf[0], 3e-16) || math.Abs(residual[0]) > 1e-14 {
				t.Errorf("%s: compile %v, evalf %v, value there %v", call, zero, evalf[0], residual[0])
			}
		}
	}
}

func TestBesselZeroEvalfCLI(t *testing.T) {
	for _, tc := range []struct{ expr, digits, want string }{
		{"besselj_zero(0,1)", "50", "2.40482555769577276862163187932645464312424490914"},
		{"BesselJ_zero(0,1)", "25", "2.404825557695772768621632"},
		// the first coefficient of the Fourier-Bessel series of 1
		{"2/(besselj_zero(0,1)*besselj(1,besselj_zero(0,1)))", "25", "1.601974696928046626648"},
	} {
		if got := runAlgebraOK(t, "evalf", tc.expr, "--digits", tc.digits, "--output", "json").Result; !strings.HasPrefix(got, tc.want) {
			t.Errorf("evalf %s: %s, want %s", tc.expr, got, tc.want)
		}
	}
	for _, call := range []string{"besselj_zero(0,1/2)", "besselj_zero(0,0)", "besselj_zero(0,-1)", "bessely_zero(0,3/2)", "besselj_zero(i,1)"} {
		run := runAlgebraJSON(t, "evalf", call, "--output", "json")
		if run.obj.Status != "unsupported" || run.obj.Error == "" {
			t.Errorf("evalf %s: %s", call, run.raw)
		}
	}
	points := writeTempText(t, "points.json", "[[1]]")
	for _, call := range []string{"besselj_zero(0,1/2)", "besselj_zero(0,x)", "besselj_zero(x,1)", "besselj_zero(1)"} {
		run := runAlgebraJSON(t, "compile", call, "--vars", "x", "--points", points, "--output", "json")
		if run.obj.Status != "unsupported" || run.obj.Error == "" {
			t.Errorf("compile %s: %s", call, run.raw)
		}
	}
}
