package polynomial

import (
	"testing"
	"time"
)

func TestSpecialFunctionsPhase8_NonElementaryPolicy_NoSpecialMatch(t *testing.T) {
	// Phase 8 policy: when no verified special-function candidate matches,
	// keep the output explicitly non-elementary.
	// exp(sin(x)): arctan(x)^2, the former example, has had a certified dilogarithm answer since batch 22.
	const expr = "exp(sin(x))"
	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%s) error: %v", expr, err)
	}
	if !IsNoElementaryAnswerOutput(res) { // proved by laurent_exponent_rde.go
		t.Fatalf("IntegrateString(%s) = %q, want no elementary antiderivative", expr, res)
	}
}

func TestSpecialFunctionsPhase8_NonElementaryPolicy_IndependentOfSplitToggle(t *testing.T) {
	// Internal policy check through package-visible helper: allowSplit should not
	// change non-elementary outcome when there is no verified special-function match.
	const expr = "arctan(x)^2"
	withSplit, err := integrateStringInternal(expr, "x", nil, true, AlgebraicLogDisplayExplicit, time.Time{})
	if err != nil {
		t.Fatalf("integrateStringInternal(..., allowSplit=true) error: %v", err)
	}
	withoutSplit, err := integrateStringInternal(expr, "x", nil, false, AlgebraicLogDisplayExplicit, time.Time{})
	if err != nil {
		t.Fatalf("integrateStringInternal(..., allowSplit=false) error: %v", err)
	}
	if withSplit != "Non-elementary integral" || withoutSplit != "Non-elementary integral" {
		t.Fatalf("unexpected outputs: allowSplit=true -> %q, allowSplit=false -> %q", withSplit, withoutSplit)
	}
}
