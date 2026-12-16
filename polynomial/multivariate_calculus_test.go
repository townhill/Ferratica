package polynomial

import (
	"strings"
	"testing"
)

func TestMultivariateCalculusDifferentialOperators(t *testing.T) {
	partial, err := PartialString("x^2*y + y^3", "x")
	if err != nil {
		t.Fatalf("PartialString failed: %v", err)
	}
	if partial != "2*x*y" && partial != "2*y*x" {
		t.Fatalf("partial = %q, want 2*x*y", partial)
	}

	gradient, err := GradientString("x^2*y + y^3", "[x,y]")
	if err != nil {
		t.Fatalf("GradientString failed: %v", err)
	}
	if gradient != "[2*x*y, x^2 + 3*y^2]" && gradient != "[2*x*y, 3*y^2 + x^2]" &&
		gradient != "[2*y*x, x^2 + 3*y^2]" && gradient != "[2*y*x, 3*y^2 + x^2]" {
		t.Fatalf("gradient = %q", gradient)
	}

	hessian, err := HessianString("x^2*y + y^3", "[x,y]")
	if err != nil {
		t.Fatalf("HessianString failed: %v", err)
	}
	if hessian != "[[2*y, 2*x], [2*x, 6*y]]" {
		t.Fatalf("hessian = %q", hessian)
	}

	jacobian, err := JacobianString("[x*y, x^2+y]", "[x,y]")
	if err != nil {
		t.Fatalf("JacobianString failed: %v", err)
	}
	if jacobian != "[[y, x], [2*x, 1]]" {
		t.Fatalf("jacobian = %q", jacobian)
	}

	laplacian, err := LaplacianString("x^2 + y^2 + z^2", "[x,y,z]")
	if err != nil {
		t.Fatalf("LaplacianString failed: %v", err)
	}
	if laplacian != "6" {
		t.Fatalf("laplacian = %q, want 6", laplacian)
	}
}

func TestMultivariateCalculusVectorOperators(t *testing.T) {
	divergence, err := DivergenceString("[x^2*y, x*y^2]", "[x,y]")
	if err != nil {
		t.Fatalf("DivergenceString failed: %v", err)
	}
	if divergence != "4*x*y" && divergence != "4*y*x" {
		t.Fatalf("divergence = %q, want 4*x*y", divergence)
	}

	curl2, err := CurlString("[-y, x]", "[x,y]")
	if err != nil {
		t.Fatalf("CurlString 2D failed: %v", err)
	}
	if curl2 != "2" {
		t.Fatalf("2D curl = %q, want 2", curl2)
	}

	curl3, err := CurlString("[y*z, x*z, x*y]", "[x,y,z]")
	if err != nil {
		t.Fatalf("CurlString 3D failed: %v", err)
	}
	if curl3 != "[0, 0, 0]" {
		t.Fatalf("3D curl = %q, want [0, 0, 0]", curl3)
	}

	cert, err := ConservativeFieldString("[2*x*y, x^2+2*y]", "[x,y]")
	if err != nil {
		t.Fatalf("ConservativeFieldString failed: %v", err)
	}
	if !strings.Contains(cert, "conservative = true") || !strings.Contains(cert, "curl = 0") {
		t.Fatalf("unexpected conservative certificate: %q", cert)
	}
}

func TestMultivariateCalculusIntegralWrappers(t *testing.T) {
	iterated, err := IteratedIntegralString("x*y", "x", "0", "1", "y", "0", "2")
	if err != nil {
		t.Fatalf("IteratedIntegralString failed: %v", err)
	}
	if iterated != "1" && iterated != "(2*gamma(2)*gamma(1))/gamma(3)" {
		t.Fatalf("iterated integral = %q, want 1", iterated)
	}

	scalarLine, err := LineIntegralScalarString("1", "[x,y]", "[t,0]", "t", "0", "2")
	if err != nil {
		t.Fatalf("LineIntegralScalarString failed: %v", err)
	}
	if !strings.Contains(scalarLine, "value = 2") {
		t.Fatalf("unexpected scalar line integral: %q", scalarLine)
	}

	vectorLine, err := LineIntegralVectorString("[y,x]", "[x,y]", "[t,t]", "t", "0", "1")
	if err != nil {
		t.Fatalf("LineIntegralVectorString failed: %v", err)
	}
	if !strings.Contains(vectorLine, "value = 1") {
		t.Fatalf("unexpected vector line integral: %q", vectorLine)
	}
}
