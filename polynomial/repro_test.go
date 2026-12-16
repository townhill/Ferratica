package polynomial

import (
	"fmt"
	"testing"
)

func TestReproHang(t *testing.T) {
	tracer := NewConsoleTracer()
	opts := DefaultIntegrateOptions()
	core, err := integrateExprExactCore("sqrt(1+exp(-x))/sinh(x)", "x", opts, tracer)
	if err != nil {
		t.Fatalf("Error: %v", err)
	}
	fmt.Printf("Core Result: %+v\n", core)
}
