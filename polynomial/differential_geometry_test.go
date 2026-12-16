package polynomial

import (
	"strings"
	"testing"
)

func TestDifferentialFormsExteriorWedgeInterior(t *testing.T) {
	d0, err := ExteriorDerivativeString("x^2 + y^2", "0", "[x,y]")
	if err != nil {
		t.Fatalf("ExteriorDerivativeString 0-form failed: %v", err)
	}
	if !strings.Contains(d0, "coefficients = [2*x, 2*y]") {
		t.Fatalf("unexpected exterior derivative: %s", d0)
	}

	wedge, err := WedgeProductString("[0,1]", "1", "[1,0]", "1", "[x,y]")
	if err != nil {
		t.Fatalf("WedgeProductString failed: %v", err)
	}
	if !strings.Contains(wedge, "coefficients = [-1]") {
		t.Fatalf("dy wedge dx should be -dx wedge dy, got: %s", wedge)
	}

	contracted, err := InteriorProductString("[x,y]", "[1]", "2", "[x,y]")
	if err != nil {
		t.Fatalf("InteriorProductString failed: %v", err)
	}
	if !strings.Contains(contracted, "coefficients = [-y, x]") {
		t.Fatalf("unexpected contraction i_X(dx wedge dy): %s", contracted)
	}
}

func TestLieBracketAndMetricData(t *testing.T) {
	bracket, err := LieBracketString("[1,0]", "[0,x]", "[x,y]")
	if err != nil {
		t.Fatalf("LieBracketString failed: %v", err)
	}
	if bracket != "[0, 1]" {
		t.Fatalf("unexpected Lie bracket: %s", bracket)
	}

	data, err := MetricTensorDataString("[[1,0],[0,r^2]]", "[r,theta]")
	if err != nil {
		t.Fatalf("MetricTensorDataString failed: %v", err)
	}
	if !strings.Contains(data, "determinant = r^2") || !strings.Contains(data, "inverse_metric = [[1, 0], [0, 1/r^2]]") {
		t.Fatalf("unexpected polar metric data: %s", data)
	}
}

func TestChristoffelAndCurvature(t *testing.T) {
	christoffel, err := ChristoffelSymbolsString("[[1,0],[0,r^2]]", "[r,theta]")
	if err != nil {
		t.Fatalf("ChristoffelSymbolsString failed: %v", err)
	}
	for _, want := range []string{
		"Gamma^r_thetatheta = -r",
		"Gamma^theta_rtheta = 1 / r",
		"Gamma^theta_thetar = 1 / r",
	} {
		if !strings.Contains(christoffel, want) {
			t.Fatalf("missing %q in Christoffel data: %s", want, christoffel)
		}
	}

	scalar, err := ScalarCurvatureString("[[1,0],[0,r^2]]", "[r,theta]")
	if err != nil {
		t.Fatalf("ScalarCurvatureString polar failed: %v", err)
	}
	if scalar != "0" {
		t.Fatalf("polar Euclidean metric should be flat, got scalar curvature %s", scalar)
	}

	diagnostics, err := CurvatureDiagnosticsString("[[1,0],[0,sin(theta)^2]]", "[theta,phi]")
	if err != nil {
		t.Fatalf("CurvatureDiagnosticsString sphere failed: %v", err)
	}
	if !strings.Contains(diagnostics, "flat = false") || !strings.Contains(diagnostics, "scalar_curvature = 2") {
		t.Fatalf("unit sphere should have nonzero scalar curvature 2, got: %s", diagnostics)
	}
}
