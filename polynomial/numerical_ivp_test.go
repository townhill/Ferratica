package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestEulerIVP_SourceExample(t *testing.T) {
	f, err := compileNumericFunction2D("y-t^2+1", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := eulerIVP(f, 0, 2, 0.5, 10)
	if err != nil {
		t.Fatalf("eulerIVP: %v", err)
	}
	got := res.W[len(res.W)-1]
	if math.Abs(got-4.8657845) > 1e-7 {
		t.Fatalf("final Euler value %.10f, want %.10f", got, 4.8657845)
	}
}

func TestTaylorIVP_SourceExamples(t *testing.T) {
	second, err := buildTaylorDerivativeFunctions("y-t^2+1", "t", "y", 2)
	if err != nil {
		t.Fatalf("buildTaylorDerivativeFunctions order 2: %v", err)
	}
	secondRes, err := taylorIVP(second, 0, 2, 0.5, 10)
	if err != nil {
		t.Fatalf("taylorIVP order 2: %v", err)
	}
	if got := secondRes.W[len(secondRes.W)-1]; math.Abs(got-5.347684) > 1e-6 {
		t.Fatalf("order-2 Taylor final %.10f, want %.10f", got, 5.347684)
	}

	fourth, err := buildTaylorDerivativeFunctions("y-t^2+1", "t", "y", 4)
	if err != nil {
		t.Fatalf("buildTaylorDerivativeFunctions order 4: %v", err)
	}
	fourthRes, err := taylorIVP(fourth, 0, 2, 0.5, 10)
	if err != nil {
		t.Fatalf("taylorIVP order 4: %v", err)
	}
	if got := fourthRes.W[len(fourthRes.W)-1]; math.Abs(got-5.305555) > 1e-6 {
		t.Fatalf("order-4 Taylor final %.10f, want %.10f", got, 5.305555)
	}
}

func TestMidpointAndModifiedEulerIVP_SourceExamples(t *testing.T) {
	f, err := compileNumericFunction2D("y-t^2+1", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	midpointRes, err := midpointIVP(f, 0, 2, 0.5, 10)
	if err != nil {
		t.Fatalf("midpointIVP: %v", err)
	}
	if got := midpointRes.W[len(midpointRes.W)-1]; math.Abs(got-5.2903695) > 1e-7 {
		t.Fatalf("midpoint final %.10f, want %.10f", got, 5.2903695)
	}

	modifiedRes, err := modifiedEulerIVP(f, 0, 2, 0.5, 10)
	if err != nil {
		t.Fatalf("modifiedEulerIVP: %v", err)
	}
	if got := modifiedRes.W[len(modifiedRes.W)-1]; math.Abs(got-5.2330546) > 1e-7 {
		t.Fatalf("modified Euler final %.10f, want %.10f", got, 5.2330546)
	}
}

func TestRK4IVP_SourceExample(t *testing.T) {
	f, err := compileNumericFunction2D("y-t^2+1", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := rk4IVP(f, 0, 2, 0.5, 10)
	if err != nil {
		t.Fatalf("rk4IVP: %v", err)
	}
	if got := res.W[len(res.W)-1]; math.Abs(got-5.3053630) > 1e-7 {
		t.Fatalf("RK4 final %.10f, want %.10f", got, 5.3053630)
	}
}

func TestRKF45IVP_ExactPolynomialFamily(t *testing.T) {
	f, err := compileNumericFunction2D("t^2", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := rkf45IVP(f, 0, 2, 0, 1e-4, 0.5, 0.02)
	if err != nil {
		t.Fatalf("rkf45IVP: %v", err)
	}
	if res.T[len(res.T)-1] != 2 {
		t.Fatalf("final time %.12f, want 2", res.T[len(res.T)-1])
	}
	got := res.W[len(res.W)-1]
	if math.Abs(got-8.0/3.0) > 1e-10 {
		t.Fatalf("RKF45 final %.10f, want %.10f", got, 8.0/3.0)
	}
	if len(res.HUsed) != len(res.T) || len(res.ErrorEst) != len(res.T) {
		t.Fatalf("adaptive logs length mismatch: len(t)=%d len(h)=%d len(err)=%d", len(res.T), len(res.HUsed), len(res.ErrorEst))
	}
}

func TestAdamsPredictorCorrectorIVP_SourceExample(t *testing.T) {
	f, err := compileNumericFunction2D("y-t^2+1", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := adamsPredictorCorrectorIVP(f, 0, 2, 0.5, 10)
	if err != nil {
		t.Fatalf("adamsPredictorCorrectorIVP: %v", err)
	}
	if got := res.W[len(res.W)-1]; math.Abs(got-5.3053707) > 1e-7 {
		t.Fatalf("Adams PC final %.10f, want %.10f", got, 5.3053707)
	}
}

func TestAdamsVariablePCIVP_SourceFamily(t *testing.T) {
	f, err := compileNumericFunction2D("y-t^2+1", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := adamsVariablePCIVP(f, 0, 2, 0.5, 1e-5, 0.2, 0.01)
	if err != nil {
		t.Fatalf("adamsVariablePCIVP: %v", err)
	}
	if math.Abs(res.T[len(res.T)-1]-2) > 1e-12 {
		t.Fatalf("final time %.12f, want 2", res.T[len(res.T)-1])
	}
	if got := res.W[len(res.W)-1]; math.Abs(got-5.30545159) > 5e-5 {
		t.Fatalf("variable Adams final %.10f, want %.10f", got, 5.30545159)
	}
	if len(res.HUsed) != len(res.T) || len(res.ErrorEst) != len(res.T) {
		t.Fatalf("adaptive logs length mismatch")
	}
}

func TestExtrapolationIVP_SourceFamily(t *testing.T) {
	f, err := compileNumericFunction2D("y-t^2+1", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := extrapolationIVP(f, 0, 2, 0.5, 1e-5, 0.1, 0.0125)
	if err != nil {
		t.Fatalf("extrapolationIVP: %v", err)
	}
	if math.Abs(res.T[len(res.T)-1]-2) > 1e-12 {
		t.Fatalf("final time %.12f, want 2", res.T[len(res.T)-1])
	}
	if got := res.W[len(res.W)-1]; math.Abs(got-5.305471944) > 2e-6 {
		t.Fatalf("extrapolation final %.10f, want %.10f", got, 5.305471944)
	}
	if len(res.Levels) != len(res.T) {
		t.Fatalf("level log length mismatch")
	}
}

func TestImplicitTrapezoidIVP_StiffDecay(t *testing.T) {
	f, err := compileNumericFunction2D("-30*y", "t", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	fy, err := compileNumericFunction2D("-30", "t", "y")
	if err != nil {
		t.Fatalf("compile fy: %v", err)
	}
	res, err := implicitTrapezoidIVP(f, fy, 0, 1, 1.0/3.0, 10, 1e-10, 20)
	if err != nil {
		t.Fatalf("implicitTrapezoidIVP: %v", err)
	}
	if res.W[len(res.W)-1] <= 0 || res.W[len(res.W)-1] >= 1e-3 {
		t.Fatalf("unexpected stiff final value %.10g", res.W[len(res.W)-1])
	}
	if len(res.Iterations) != len(res.T) {
		t.Fatalf("iteration log length mismatch")
	}
}

func TestIVPStringWrappersAndVariables(t *testing.T) {
	out, err := RK4IVPString("v-s^2+1", "0", "2", "1/2", "10", 7, "s", "v")
	if err != nil {
		t.Fatalf("RK4IVPString: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "h=0.2") || !strings.Contains(compact, "5.305363") {
		t.Fatalf("unexpected RK4 wrapper output: %q", out)
	}

	out, err = ImplicitTrapezoidIVPString("-30*y", "0", "1", "1/3", "10", "1e-10", "20", 8)
	if err != nil {
		t.Fatalf("ImplicitTrapezoidIVPString: %v", err)
	}
	if !strings.Contains(out, "iterations = [") {
		t.Fatalf("unexpected implicit trapezoid output: %q", out)
	}
}
