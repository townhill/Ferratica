package polynomial

import (
	"strings"
	"testing"
)

func TestRound6_PrimitiveIntegrationGuard_MaxCallBudget(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": rationalOne,
		},
	}
	p := NewPolyOverFieldMonomial("t", rationalOne, 1)

	guard := &primitiveIntegrationGuard{
		maxCalls: 0,
		active:   make(map[string]int),
	}

	_, err := integratePrimitivePolynomialWithFieldGuarded(p, D, nil, "t", guard)
	if err == nil {
		t.Fatalf("expected guard error, got nil")
	}
	if !strings.Contains(err.Error(), "guard") {
		t.Fatalf("expected guard-related error, got: %v", err)
	}
}

func TestRound6_PrimitiveIntegrationGuard_CycleDetection(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": rationalOne,
		},
	}
	p := NewPolyOverFieldMonomial("t", rationalOne, 1)

	sig := primitivePolySignature(p, "t")
	guard := &primitiveIntegrationGuard{
		maxCalls: 32,
		active: map[string]int{
			sig: 1,
		},
	}

	_, err := integratePrimitivePolynomialWithFieldGuarded(p, D, nil, "t", guard)
	if err == nil {
		t.Fatalf("expected cycle-detection error, got nil")
	}
	if !strings.Contains(err.Error(), "cycle") {
		t.Fatalf("expected cycle-related error, got: %v", err)
	}
}
