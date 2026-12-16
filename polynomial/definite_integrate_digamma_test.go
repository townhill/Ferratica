package polynomial

import "testing"

func TestDefiniteIntegrateString_DigammaDifference_UnitInterval(t *testing.T) {
	got, err := DefiniteIntegrateString("(x^(2-1)-x^(5-1))/(1-x)", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "Digamma(5)-Digamma(2)" {
		t.Fatalf("unexpected result: %q", got)
	}

	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := AssumeString("a", "positive"); err != nil {
		t.Fatalf("failed to set a assumption: %v", err)
	}
	if _, err := AssumeString("b", "positive"); err != nil {
		t.Fatalf("failed to set b assumption: %v", err)
	}

	got, err = DefiniteIntegrateString("(x^(a-1)-x^(b-1))/(1-x)", "x", "0", "1")
	if err != nil {
		t.Fatalf("unexpected error for assumed-positive symbolic parameters: %v", err)
	}
	if got != "Digamma(b)-Digamma(a)" {
		t.Fatalf("unexpected symbolic result: %q", got)
	}
}

func TestDefiniteIntegrateString_DigammaDifference_Halfline(t *testing.T) {
	got, err := DefiniteIntegrateString("(exp(-2*x)-exp(-5*x))/(1-exp(-x))", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "Digamma(5)-Digamma(2)" {
		t.Fatalf("unexpected result: %q", got)
	}

	got, err = DefiniteIntegrateString("(exp(-2*x)-exp(-5*x))/(1-exp(-2*x))", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error for q=2 scaling: %v", err)
	}
	if got != "1/2*(Digamma(5/2)-Digamma(1))" {
		t.Fatalf("unexpected scaled result: %q", got)
	}

	ClearAssumptions()
	defer ClearAssumptions()
	for _, sym := range []string{"a", "b", "q"} {
		if _, err := AssumeString(sym, "positive"); err != nil {
			t.Fatalf("failed to set %s assumption: %v", sym, err)
		}
	}

	got, err = DefiniteIntegrateString("(exp(-a*x)-exp(-b*x))/(1-exp(-q*x))", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected assumed-positive symbolic scaling error: %v", err)
	}
	if got != "(1/(q))*(Digamma((b)/(q))-Digamma((a)/(q)))" {
		t.Fatalf("unexpected symbolic scaled result: %q", got)
	}
}

func TestDefiniteIntegrateString_DigammaDifference_Guards(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := DefiniteIntegrateString("(x^(0-1)-x^(2-1))/(1-x)", "x", "0", "1"); err == nil {
		t.Fatalf("expected divergence guard rejection for non-positive parameter")
	}
	if _, err := DefiniteIntegrateString("(x^(a-1)-x^(b-1))/(1-x)", "x", "0", "1"); err == nil {
		t.Fatalf("expected symbolic unit-interval digamma rejection without positivity assumptions")
	}
	if _, err := DefiniteIntegrateString("(exp(-2*x)-exp(-5*x))/(1-exp(2*x))", "x", "0", "inf"); err == nil {
		t.Fatalf("expected rejection for non-decaying denominator kernel")
	}
	if _, err := DefiniteIntegrateString("(exp(-a*x)-exp(-b*x))/(1-exp(-q*x))", "x", "0", "inf"); err == nil {
		t.Fatalf("expected symbolic halfline digamma rejection without positivity assumptions")
	}
	if _, err := DefiniteIntegrateString("(exp(-2*x)-exp(-5*x))/(1-exp(-(-q)*x))", "x", "0", "inf"); err == nil {
		t.Fatalf("expected rejection for explicit sign-flipped denominator scale")
	}
	if _, err := DefiniteIntegrateString("(exp(2*x)-exp(-5*x))/(1-exp(-x))", "x", "0", "inf"); err == nil {
		t.Fatalf("expected rejection for non-decaying numerator term")
	}
}
