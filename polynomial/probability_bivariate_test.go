package polynomial

import (
	"strings"
	"testing"
)

const maryJointPMF = "[[1/10, 2/5, 1/10], [0, 1/5, 1/5]]"

func TestJointDiscreteDataMarginalsAndIndependence(t *testing.T) {
	out, err := JointDiscreteDataString("[0, 3]", "[0, 1, 2]", maryJointPMF)
	if err != nil {
		t.Fatalf("JointDiscreteDataString returned error: %v", err)
	}
	for _, want := range []string{
		"p_X = [3/5, 2/5]",
		"p_Y = [1/10, 3/5, 3/10]",
		"total = 1",
		"independent = false",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}

func TestJointDiscreteConditionalsAndExpectations(t *testing.T) {
	yGivenX, err := ConditionalYGivenXString("[0,3]", "[0,1,2]", maryJointPMF, "3")
	if err != nil {
		t.Fatalf("ConditionalYGivenXString returned error: %v", err)
	}
	if yGivenX != "[0, 1/2, 1/2]" {
		t.Fatalf("Y|X=3 = %q, want [0, 1/2, 1/2]", yGivenX)
	}

	xGivenY, err := ConditionalXGivenYString("[0,3]", "[0,1,2]", maryJointPMF, "1")
	if err != nil {
		t.Fatalf("ConditionalXGivenYString returned error: %v", err)
	}
	if xGivenY != "[2/3, 1/3]" {
		t.Fatalf("X|Y=1 = %q, want [2/3, 1/3]", xGivenY)
	}

	eY, err := ConditionalExpectationYGivenXString("[0,3]", "[0,1,2]", maryJointPMF, "3")
	if err != nil {
		t.Fatalf("ConditionalExpectationYGivenXString returned error: %v", err)
	}
	if eY != "3/2" {
		t.Fatalf("E(Y|X=3) = %q, want 3/2", eY)
	}

	eX, err := ConditionalExpectationXGivenYString("[0,3]", "[0,1,2]", maryJointPMF, "1")
	if err != nil {
		t.Fatalf("ConditionalExpectationXGivenYString returned error: %v", err)
	}
	if eX != "1" {
		t.Fatalf("E(X|Y=1) = %q, want 1", eX)
	}
}

func TestJointIndependentAndTotalExpectation(t *testing.T) {
	independent, err := JointIndependentString("[0,1]", "[0,1,2]", "[[1/5,2/5,1/5],[1/20,1/10,1/20]]")
	if err != nil {
		t.Fatalf("JointIndependentString returned error: %v", err)
	}
	if independent != "true" {
		t.Fatalf("independent = %q, want true", independent)
	}

	total, err := TotalExpectationString("[1, 3/2]", "[3/5, 2/5]")
	if err != nil {
		t.Fatalf("TotalExpectationString returned error: %v", err)
	}
	if total != "6/5" {
		t.Fatalf("total expectation = %q, want 6/5", total)
	}

	out, err := JointExpectationDataString("[0,3]", "[0,1,2]", maryJointPMF)
	if err != nil {
		t.Fatalf("JointExpectationDataString returned error: %v", err)
	}
	for _, want := range []string{
		"E(X) = 6/5",
		"E(Y) = 6/5",
		"E(Y|X) = [1, 3/2]",
		"E(X|Y) = [0, 1, 2]",
		"E(Y)_by_total_expectation = 6/5",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}

func TestBivariateContinuousFormulas(t *testing.T) {
	out, err := BivariateContinuousFormulasString("x+y", "x", "y")
	if err != nil {
		t.Fatalf("BivariateContinuousFormulasString returned error: %v", err)
	}
	for _, want := range []string{
		"f_x(x) = int(x+y, y, -inf, inf)",
		"f_y(y) = int(x+y, x, -inf, inf)",
		"f(y|x) = (x+y)/f_x(x)",
		"E(y|x) = int(y*((x+y)/f_x(x)), y, -inf, inf)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in %q", want, out)
		}
	}
}
