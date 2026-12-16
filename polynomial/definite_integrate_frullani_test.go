package polynomial

import "testing"

func TestDefiniteIntegrateString_FrullaniExp(t *testing.T) {
	got, err := DefiniteIntegrateString("(exp(-2*x)-exp(-5*x))/x", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "log(5/2)" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniReciprocalPower(t *testing.T) {
	got, err := DefiniteIntegrateString("((1+2*x)^(-3)-(1+7*x)^(-3))/x", "x", "0", "oo")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "log(7/2)" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniHyperbolic(t *testing.T) {
	got, err := DefiniteIntegrateString("(sech(2*x)-sech(5*x))/x", "x", "0", "infinity")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "log(5/2)" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniTanhSign(t *testing.T) {
	got, err := DefiniteIntegrateString("(tanh(2*x)-tanh(5*x))/x", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "-(log(5/2))" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniGuards(t *testing.T) {
	if _, err := DefiniteIntegrateString("(exp(2*x)-exp(5*x))/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected guarded rejection for divergent Frullani family")
	}
	if _, err := DefiniteIntegrateString("(exp(-2*x)-sech(5*x))/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected family-mismatch rejection")
	}
	if _, err := DefiniteIntegrateString("(exp(-2*x)-exp(-5*x))/x", "x", "1", "inf"); err == nil {
		t.Fatalf("expected lower-bound rejection")
	}
	if _, err := DefiniteIntegrateString("(exp(-2*x)-exp(-5*x))/x", "x", "0", "1"); err == nil {
		t.Fatalf("expected upper-bound rejection")
	}
}

func TestDefiniteIntegrateString_FrullaniScaledLinearArguments(t *testing.T) {
	got, err := DefiniteIntegrateString("(exp(-x/2)-exp(-3*x))/x", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "log(6)" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniPoweredArctan(t *testing.T) {
	got, err := DefiniteIntegrateString("(arctan(2*x)^2-arctan(5*x)^2)/x", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "(pi/2)^(2)*log(2/5)" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniPoweredSech(t *testing.T) {
	got, err := DefiniteIntegrateString("(sech(2*x)^3-sech(5*x)^3)/x", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "log(5/2)" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniExpPowerFamily(t *testing.T) {
	got, err := DefiniteIntegrateString("(exp(-2*x^2)-exp(-5*x^2))/x", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "(1/2)*(log(5/2))" {
		t.Fatalf("unexpected result: %q", got)
	}

	got, err = DefiniteIntegrateString("(exp(-2*x^(1/2))-exp(-5*x^(1/2)))/x", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "(2)*(log(5/2))" {
		t.Fatalf("unexpected fractional-power result: %q", got)
	}
}

func TestDefiniteIntegrateString_FrullaniPowerGuards(t *testing.T) {
	if _, err := DefiniteIntegrateString("(exp(-2*x^2)-exp(-5*x^3))/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected mismatched-power rejection for exp-power Frullani family")
	}
	if _, err := DefiniteIntegrateString("(arctan(2*x)^0-arctan(5*x)^0)/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected non-positive arctan power rejection")
	}
	if _, err := DefiniteIntegrateString("(sech(2*x)^(-1)-sech(5*x)^(-1))/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected negative sech power rejection")
	}
}
