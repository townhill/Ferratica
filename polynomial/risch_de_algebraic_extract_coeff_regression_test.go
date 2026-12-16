package polynomial

import "testing"

func TestExtractCoefficient_NonFieldVarKeepsAllTermsAtK0(t *testing.T) {
	y := NewPolyOverFieldVar("y")
	one := NewPolyOverFieldConst(rationalOne)
	p := y.Add(one) // p(y) = y + 1, constant w.r.t. theta

	got, err := extractCoefficient(p, "theta", 0)
	if err != nil {
		t.Fatalf("extractCoefficient returned error: %v", err)
	}
	want, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		t.Fatalf("failed to build expected coefficient: %v", err)
	}
	if got == nil || !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected full coefficient %v, got %v", want, got)
	}
}

func TestExtractCoefficient_NonFieldVarWithRationalCoeff_IsExact(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	coeff := NewRationalFunc(x, x.Add(polyOne)) // x/(x+1)
	p := NewPolyOverFieldMonomial("y", coeff, 1).Add(NewPolyOverFieldConst(rationalOne))

	got, err := extractCoefficient(p, "theta", 0)
	if err != nil {
		t.Fatalf("extractCoefficient returned error: %v", err)
	}
	want, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		t.Fatalf("failed to build expected coefficient: %v", err)
	}
	if got == nil || !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected exact coefficient %v, got %v", want, got)
	}

	gotK1, err := extractCoefficient(p, "theta", 1)
	if err != nil {
		t.Fatalf("extractCoefficient(k=1) returned error: %v", err)
	}
	if gotK1 == nil || !gotK1.IsZero() {
		t.Fatalf("expected zero for k>0 when polynomial var != field var, got %v", gotK1)
	}

	// Ensure result still contains y-term (regression: previously dropped).
	if !rationalFuncDependsOnVar(got, y.Var) {
		t.Fatalf("expected coefficient to retain dependence on y")
	}
}
