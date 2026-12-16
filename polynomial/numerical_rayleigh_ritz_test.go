package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestPiecewiseLinearRayleighRitz_SourceIllustration(t *testing.T) {
	p, err := compileNumericFunction1D("1", "x")
	if err != nil {
		t.Fatalf("compile p: %v", err)
	}
	q, err := compileNumericFunction1D("pi^2", "x")
	if err != nil {
		t.Fatalf("compile q: %v", err)
	}
	f, err := compileNumericFunction1D("2*pi^2*sin(pi*x)", "x")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	nodes := []float64{0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1}
	res, err := piecewiseLinearRayleighRitz(p, q, f, nodes)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := []float64{
		0.3102866742, 0.5902003271, 0.8123410598,
		0.9549641893, 1.0041087710, 0.9549641893,
		0.8123410598, 0.5902003271, 0.3102866742,
	}
	if len(res.Coefficients) != len(want) {
		t.Fatalf("unexpected coefficient length: got %d want %d", len(res.Coefficients), len(want))
	}
	for i := range want {
		if math.Abs(res.Coefficients[i]-want[i]) > 5e-8 {
			t.Fatalf("coefficient mismatch at i=%d: got %.10f want %.10f", i, res.Coefficients[i], want[i])
		}
	}
}

func TestRayleighRitzLinearString_SourceIllustration(t *testing.T) {
	out, err := RayleighRitzLinearString("1", "pi^2", "2*pi^2*sin(pi*x)", "[0,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,1]", 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "0.31028667") || !strings.Contains(compact, "1.00410877") {
		t.Fatalf("expected illustration coefficients in output: %q", out)
	}
	if !strings.Contains(compact, "values=[0,0.31028667") {
		t.Fatalf("expected nodal values in output: %q", out)
	}
}

func TestPiecewiseLinearRayleighRitz_RejectsBadNodes(t *testing.T) {
	p, _ := compileNumericFunction1D("1", "x")
	q, _ := compileNumericFunction1D("1", "x")
	f, _ := compileNumericFunction1D("1", "x")
	_, err := piecewiseLinearRayleighRitz(p, q, f, []float64{0.1, 0.5, 1})
	if err == nil || !strings.Contains(err.Error(), "start at 0 and end at 1") {
		t.Fatalf("expected node endpoint error, got %v", err)
	}
}

func TestCubicSplineRayleighRitz_SourceIllustration(t *testing.T) {
	p, err := compileNumericFunction1D("1", "x")
	if err != nil {
		t.Fatalf("compile p: %v", err)
	}
	q, err := compileNumericFunction1D("pi^2", "x")
	if err != nil {
		t.Fatalf("compile q: %v", err)
	}
	f, err := compileNumericFunction1D("2*pi^2*sin(pi*x)", "x")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := cubicSplineRayleighRitz(p, q, f, 9)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wantC := []float64{
		0.0000050964, 0.20942608, 0.39835678, 0.54828946, 0.64455358,
		0.67772340, 0.64455370, 0.54828951, 0.39835730, 0.20942593, 0.0000074931,
	}
	wantVals := []float64{
		0, 0.30901644, 0.58778549, 0.80901687, 0.95105667,
		1.00000002, 0.95105713, 0.80901773, 0.58778690, 0.30901810, 0,
	}
	for i := range wantC {
		if math.Abs(res.Coefficients[i]-wantC[i]) > 2e-5 {
			t.Fatalf("coefficient mismatch at i=%d: got %.8f want %.8f", i, res.Coefficients[i], wantC[i])
		}
		if math.Abs(res.Values[i]-wantVals[i]) > 3e-5 {
			t.Fatalf("value mismatch at i=%d: got %.8f want %.8f", i, res.Values[i], wantVals[i])
		}
	}
}

func TestRayleighRitzCubicSplineString_SourceIllustration(t *testing.T) {
	out, err := RayleighRitzCubicSplineString("1", "pi^2", "2*pi^2*sin(pi*x)", "9", 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "0.20942") || !strings.Contains(compact, "1.0000") {
		t.Fatalf("expected illustration values in output: %q", out)
	}
}
