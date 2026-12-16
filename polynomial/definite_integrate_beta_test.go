package polynomial

import "testing"

func TestDefiniteIntegrateString_BetaFamily_Complete(t *testing.T) {
	got, err := DefiniteIntegrateString("x^(-1/2)*(1-x)^(-1/3)", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := "Gamma(1/2)*Gamma(2/3)*(Gamma((1/2)+(2/3)))^(-1)"
	if got != want {
		t.Fatalf("unexpected result:\n got: %s\nwant: %s", got, want)
	}
}

func TestDefiniteIntegrateString_BetaFamily_Incomplete(t *testing.T) {
	got, err := DefiniteIntegrateString("2*x^(-1/2)*(1-x)^(-1/3)", "x", "0", "1/3")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := "2*IncompleteBeta(1/2,2/3,1/3)"
	if got != want {
		t.Fatalf("unexpected result:\n got: %s\nwant: %s", got, want)
	}
}

func TestDefiniteIntegrateString_BetaFamily_AssumedSymbolicParameter(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := AssumeString("a", "positive"); err != nil {
		t.Fatalf("failed to set a assumption: %v", err)
	}

	got, err := DefiniteIntegrateString("x^(a-1)*(1-x)^(-1/3)", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error for assumed-positive symbolic beta parameter: %v", err)
	}
	want := "Gamma(a)*Gamma(2/3)*(Gamma((a)+(2/3)))^(-1)"
	if got != want {
		t.Fatalf("unexpected result:\n got: %s\nwant: %s", got, want)
	}
}

func TestDefiniteIntegrateString_BetaFamily_Guards(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := DefiniteIntegrateString("x^(-1)*(1-x)^(-1/3)", "x", "0", "1"); err == nil {
		t.Fatalf("expected endpoint divergence rejection for alpha <= 0")
	}
	if _, err := DefiniteIntegrateString("x^(a-1)*(1-x)^(-1/3)", "x", "0", "1"); err == nil {
		t.Fatalf("expected symbolic alpha rejection without positivity assumptions")
	}
	if _, err := DefiniteIntegrateString("x^(-1/2)*(1-x)^(-1/3)", "x", "0", "2"); err == nil {
		t.Fatalf("expected out-of-range upper bound rejection")
	}
	if _, err := DefiniteIntegrateString("x^(-1/2)*(1-x)^(-1/3)", "x", "0", "u"); err == nil {
		t.Fatalf("expected symbolic incomplete-beta upper bound rejection without unit-interval assumptions")
	}
}
