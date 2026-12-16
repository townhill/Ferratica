package polynomial

import (
	"strings"
	"testing"
)

func TestLaplaceSolveODEString_FirstOrderStep(t *testing.T) {
	got, err := LaplaceSolveODEString("[1,1]", "1", "[0]", "t", "s", "y")
	if err != nil {
		t.Fatalf("LaplaceSolveODEString returned error: %v", err)
	}
	for _, want := range []string{
		"equation = diff(y(t), t) + y(t) = 1",
		"forcing_transform = (1)/(s)",
		"transform_solution =",
		"impulse_kernel = exp((-1)*t)",
		"solution =",
		"exp((-1)*t)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected first-order Laplace ODE output to contain %q, got %q", want, got)
		}
	}
}

func TestTransferFunctionString_Direct(t *testing.T) {
	got, err := TransferFunctionString("s", "[1]", "[1,3,2]")
	if err != nil {
		t.Fatalf("TransferFunctionString direct returned error: %v", err)
	}
	for _, want := range []string{
		"numerator = 1",
		"denominator =",
		"transfer_function =",
		"s^2",
		"3*s",
		"2",
		"characteristic =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected direct transfer-function output to contain %q, got %q", want, got)
		}
	}
}

func TestTransferFunctionString_Feedback(t *testing.T) {
	got, err := TransferFunctionString("s", "[1]", "[1,1]", "[1]", "[1]")
	if err != nil {
		t.Fatalf("TransferFunctionString feedback returned error: %v", err)
	}
	for _, want := range []string{
		"forward_path =",
		"feedback_path =",
		"transfer_function =",
		"characteristic =",
		"s + 2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected feedback transfer-function output to contain %q, got %q", want, got)
		}
	}
}
