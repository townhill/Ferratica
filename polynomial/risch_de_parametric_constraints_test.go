package polynomial

import "testing"

func TestMergeFixedParamAssignments_AddsNewValues(t *testing.T) {
	current := []*RationalFunc{nil, nil}
	fixed := []*RationalFunc{NewRationalFuncFromInt(3), nil}

	newlyFixed, ok := mergeFixedParamAssignments(current, fixed)
	if !ok {
		t.Fatalf("expected successful merge")
	}
	if len(newlyFixed) != 2 {
		t.Fatalf("unexpected newlyFixed length: %d", len(newlyFixed))
	}
	if current[0] == nil || !current[0].Sub(NewRationalFuncFromInt(3)).Simplify().IsZero() {
		t.Fatalf("expected current[0]=3, got %v", current[0])
	}
	if newlyFixed[0] == nil || !newlyFixed[0].Sub(NewRationalFuncFromInt(3)).Simplify().IsZero() {
		t.Fatalf("expected newlyFixed[0]=3, got %v", newlyFixed[0])
	}
	if newlyFixed[1] != nil {
		t.Fatalf("expected newlyFixed[1]=nil, got %v", newlyFixed[1])
	}
}

func TestMergeFixedParamAssignments_DetectsConflicts(t *testing.T) {
	current := []*RationalFunc{NewRationalFuncFromInt(1)}
	fixed := []*RationalFunc{NewRationalFuncFromInt(2)}

	_, ok := mergeFixedParamAssignments(current, fixed)
	if ok {
		t.Fatalf("expected conflicting assignments to be rejected")
	}
}
