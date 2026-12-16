package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestLinearFiniteDifferenceBVP_SourceExample(t *testing.T) {
	p, err := compileNumericFunction1D("-2/x", "x")
	if err != nil {
		t.Fatalf("compile p: %v", err)
	}
	q, err := compileNumericFunction1D("2/x^2", "x")
	if err != nil {
		t.Fatalf("compile q: %v", err)
	}
	r, err := compileNumericFunction1D("sin(log(x))/x^2", "x")
	if err != nil {
		t.Fatalf("compile r: %v", err)
	}
	res, err := linearFiniteDifferenceBVP(p, q, r, 1, 2, 1, 2, 9)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := []float64{1.00000000, 1.09260052, 1.18704313, 1.28333687, 1.38140205, 1.48112026, 1.58235990, 1.68498902, 1.78888175, 1.89392110, 2.00000000}
	if len(res.W) != len(want) {
		t.Fatalf("unexpected solution length: got %d want %d", len(res.W), len(want))
	}
	for i := range want {
		if math.Abs(res.W[i]-want[i]) > 5e-8 {
			t.Fatalf("solution mismatch at i=%d: got %.8f want %.8f", i, res.W[i], want[i])
		}
	}
}

func TestLinearBVPFDString_SourceExample(t *testing.T) {
	out, err := LinearBVPFDString("-2/x", "2/x^2", "sin(log(x))/x^2", "1", "2", "1", "2", "9", 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "h=0.1") {
		t.Fatalf("unexpected h output: %q", out)
	}
	if !strings.Contains(compact, "1.09260052") || !strings.Contains(compact, "1.8939211") {
		t.Fatalf("expected source example values in output: %q", out)
	}
}

func TestLinearFiniteDifferenceBVP_RejectsSmallN(t *testing.T) {
	p, _ := compileNumericFunction1D("0", "x")
	q, _ := compileNumericFunction1D("0", "x")
	r, _ := compileNumericFunction1D("0", "x")
	_, err := linearFiniteDifferenceBVP(p, q, r, 0, 1, 0, 1, 1)
	if err == nil || !strings.Contains(err.Error(), "at least 2") {
		t.Fatalf("expected N bound error, got %v", err)
	}
}

func TestNonlinearFiniteDifferenceBVP_SourceExample(t *testing.T) {
	f, err := compileNumericFunction3D("(32 + 2*x^3 - y*yp)/8", "x", "y", "yp")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	fy, err := compileNumericFunction3D("-yp/8", "x", "y", "yp")
	if err != nil {
		t.Fatalf("compile fy: %v", err)
	}
	fyp, err := compileNumericFunction3D("-y/8", "x", "y", "yp")
	if err != nil {
		t.Fatalf("compile fyp: %v", err)
	}
	res, err := nonlinearFiniteDifferenceBVP(f, fy, fyp, 1, 3, 17, 43.0/3.0, 19, 1e-8, 20)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res.Iterations != 4 {
		t.Fatalf("unexpected iteration count: got %d want 4", res.Iterations)
	}
	want := []float64{
		17.000000, 15.754503, 14.771740, 13.995677, 13.386297,
		12.914252, 12.557538, 12.299326, 12.126529, 12.028814,
		11.997915, 12.027142, 12.111020, 12.245025, 12.425388,
		12.648944, 12.913013, 13.215312, 13.553885, 13.927046, 14.333333,
	}
	if len(res.W) != len(want) {
		t.Fatalf("unexpected solution length: got %d want %d", len(res.W), len(want))
	}
	for i := range want {
		if math.Abs(res.W[i]-want[i]) > 1.5e-6 {
			t.Fatalf("solution mismatch at i=%d: got %.6f want %.6f", i, res.W[i], want[i])
		}
	}
}

func TestNonlinearBVPFDString_SourceExample(t *testing.T) {
	out, err := NonlinearBVPFDString("(32 + 2*x^3 - y*yp)/8", "-yp/8", "-y/8", "1", "3", "17", "43/3", "19", "1e-8", "20", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "iterations=4") {
		t.Fatalf("unexpected iteration output: %q", out)
	}
	if !strings.Contains(compact, "15.754503") || !strings.Contains(compact, "13.927046") {
		t.Fatalf("expected source example values in output: %q", out)
	}
}

func TestNonlinearFiniteDifferenceBVP_RejectsExceededIterations(t *testing.T) {
	f, _ := compileNumericFunction3D("0", "x", "y", "yp")
	fy, _ := compileNumericFunction3D("0", "x", "y", "yp")
	fyp, _ := compileNumericFunction3D("0", "x", "y", "yp")
	_, err := nonlinearFiniteDifferenceBVP(f, fy, fyp, 0, 1, 0, 1, 4, 1e-30, 0)
	if err == nil || !strings.Contains(err.Error(), "at least 1") {
		t.Fatalf("expected max-iteration bound error, got %v", err)
	}
}

func TestLinearShootingBVP_SourceExample(t *testing.T) {
	p, err := compileNumericFunction1D("-2/x", "x")
	if err != nil {
		t.Fatalf("compile p: %v", err)
	}
	q, err := compileNumericFunction1D("2/x^2", "x")
	if err != nil {
		t.Fatalf("compile q: %v", err)
	}
	r, err := compileNumericFunction1D("sin(log(x))/x^2", "x")
	if err != nil {
		t.Fatalf("compile r: %v", err)
	}
	res, err := linearShootingBVP(p, q, r, 1, 2, 1, 2, 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := []float64{
		1.00000000, 1.09262917, 1.18708471, 1.28338227, 1.38144589,
		1.48115939, 1.58239245, 1.68501396, 1.78889854, 1.89392951, 2.00000000,
	}
	if len(res.W) != len(want) {
		t.Fatalf("unexpected solution length: got %d want %d", len(res.W), len(want))
	}
	for i := range want {
		if math.Abs(res.W[i]-want[i]) > 2e-7 {
			t.Fatalf("solution mismatch at i=%d: got %.8f want %.8f", i, res.W[i], want[i])
		}
	}
	if len(res.WP) != len(res.W) {
		t.Fatalf("expected derivative track, got len(wp)=%d len(w)=%d", len(res.WP), len(res.W))
	}
}

func TestLinearShootingString_SourceExample(t *testing.T) {
	out, err := LinearShootingString("-2/x", "2/x^2", "sin(log(x))/x^2", "1", "2", "1", "2", "10", 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "h=0.1") {
		t.Fatalf("unexpected h output: %q", out)
	}
	if !strings.Contains(compact, "1.09262916") || !strings.Contains(compact, "1.89392951") || !strings.Contains(compact, "wp=") {
		t.Fatalf("expected source example values and derivative output: %q", out)
	}
}

func TestNonlinearShootingBVP_SourceExample(t *testing.T) {
	f, err := compileNumericFunction3D("(32 + 2*x^3 - y*yp)/8", "x", "y", "yp")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	fy, err := compileNumericFunction3D("-yp/8", "x", "y", "yp")
	if err != nil {
		t.Fatalf("compile fy: %v", err)
	}
	fyp, err := compileNumericFunction3D("-y/8", "x", "y", "yp")
	if err != nil {
		t.Fatalf("compile fyp: %v", err)
	}
	res, err := nonlinearShootingBVP(f, fy, fyp, 1, 3, 17, 43.0/3.0, 20, 1e-5, 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res.Iterations != 4 {
		t.Fatalf("unexpected iteration count: got %d want 4", res.Iterations)
	}
	want := []float64{
		17.000000, 15.755495, 14.773389, 13.997752, 13.388629,
		12.916719, 12.560046, 12.301805, 12.128923, 12.031081,
		12.000023, 12.029066, 12.112741, 12.246532, 12.426673,
		12.650004, 12.913847, 13.215924, 13.554282, 13.927236, 14.333327,
	}
	for i := range want {
		if math.Abs(res.W[i]-want[i]) > 8e-5 {
			t.Fatalf("solution mismatch at i=%d: got %.6f want %.6f", i, res.W[i], want[i])
		}
	}
}

func TestNonlinearShootingString_SourceExample(t *testing.T) {
	out, err := NonlinearShootingString("(32 + 2*x^3 - y*yp)/8", "-yp/8", "-y/8", "1", "3", "17", "43/3", "20", "1e-5", "10", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "iterations=4") {
		t.Fatalf("unexpected iteration output: %q", out)
	}
	if !strings.Contains(compact, "15.755495") || !strings.Contains(compact, "14.333327") || !strings.Contains(compact, "wp=") {
		t.Fatalf("expected source example values and derivative output: %q", out)
	}
}
