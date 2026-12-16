package polynomial

import (
	"strings"
	"testing"
)

func TestFixedPointSystemString_SourceExercise(t *testing.T) {
	out, err := FixedPointSystemString("[(x1^2+x2^2+8)/10,(x1*x2^2+x1+8)/10]", "[x1,x2]", "[0,0]", 8, "1e-5", "100")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=[0.99999") {
		t.Fatalf("unexpected fixed_point_system output: %q", out)
	}
	if !strings.Contains(compact, "G(p)-p=[0.000004") {
		t.Fatalf("unexpected fixed_point_system residual output: %q", out)
	}
}

func TestNewtonSystemString_SourceExample(t *testing.T) {
	out, err := NewtonSystemString("[3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3]", "[x1,x2,x3]", "[0.1,0.1,-0.1]", 7, "1e-6", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "x=[0.5") {
		t.Fatalf("unexpected newton_system output: %q", out)
	}
	if !strings.Contains(compact, "iterations=5") && !strings.Contains(compact, "iterations=4") {
		t.Fatalf("unexpected newton_system iteration count: %q", out)
	}
}

func TestBroydenSystemString_SourceExample(t *testing.T) {
	out, err := BroydenSystemString("[3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3]", "[x1,x2,x3]", "[0.1,0.1,-0.1]", 7, "1e-6", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "x=[0.5") {
		t.Fatalf("unexpected broyden output: %q", out)
	}
	if !strings.Contains(compact, "iterations=6") {
		t.Fatalf("unexpected broyden iteration count: %q", out)
	}
}

func TestSteepestDescentSystemString_SourceExample(t *testing.T) {
	out, err := SteepestDescentSystemString("[3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3]", "[x1,x2,x3]", "[0,0,0]", 6, "0.05", "100")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "g=") {
		t.Fatalf("unexpected steepest_descent_system output: %q", out)
	}
	if !strings.Contains(compact, "x=[0.") {
		t.Fatalf("unexpected steepest_descent_system point output: %q", out)
	}
}

func TestContinuationSystemString_SourceExample(t *testing.T) {
	out, err := ContinuationSystemString("[3*x1-cos(x2*x3)-1/2,x1^2-81*(x2+0.1)^2+sin(x3)+1.06,exp(-x1*x2)+20*x3+(10*pi-3)/3]", "[x1,x2,x3]", "[0,0,0]", "4", 7)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "x=[0.5,0,-0.5235988]") {
		t.Fatalf("unexpected continuation_system output: %q", out)
	}
	if !strings.Contains(compact, "iterations=4") {
		t.Fatalf("unexpected continuation_system iteration count: %q", out)
	}
}
