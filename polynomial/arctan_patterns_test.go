package polynomial

import "testing"

func TestRecognizeArctanFromLogs_ZeroConstArgPoly(t *testing.T) {
	// Regression: ArgPoly with zero constant term should not be treated as constant 0.
	logCoeff := NewPolyOverFieldVar("z").Sub(NewPolyOverFieldConst(rationalOne)) // z - 1
	argPoly := NewPolyOverFieldVar("x")                                          // x with zero constant term

	logs := []LogPart{{
		CoeffPoly: logCoeff,
		ArgPoly:   argPoly,
	}}

	terms := RecognizeArctanFromLogs(logs, "x")
	if len(terms) != 1 {
		t.Fatalf("expected 1 term, got %d", len(terms))
	}
	term := terms[0]
	if term == nil {
		t.Fatal("term is nil")
	}
	if term.Coeff == nil || !term.Coeff.IsOne() {
		t.Fatalf("expected coeff 1, got %v", term.Coeff)
	}
	if term.Arg == nil || term.Arg.String() != "x" {
		t.Fatalf("expected arg x, got %v", term.Arg)
	}
	if term.IsArctan {
		t.Fatal("expected log term, got arctan")
	}
}
