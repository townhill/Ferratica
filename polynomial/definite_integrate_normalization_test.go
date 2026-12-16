package polynomial

import "testing"

func TestDefiniteIntegrateString_Normalization_SignFlippedDenominator_Digamma(t *testing.T) {
	got, err := DefiniteIntegrateString("(exp(-5*x)-exp(-2*x))/(exp(-x)-1)", "x", "0", "inf")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if got != "Digamma(5)-Digamma(2)" {
		t.Fatalf("unexpected result: %q", got)
	}
}

func TestDefiniteIntegrateString_Normalization_SignFlippedDenominator_Bose(t *testing.T) {
	got, err := DefiniteIntegrateString("(-1)*x/(exp(-x)-1)", "x", "0", "a")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := "(1/2)*(a)^2-PolyLog(2,exp(-(a)))+pi^2/6-(a)*log(1-exp(-(a)))"
	if got != want {
		t.Fatalf("unexpected result:\n got: %s\nwant: %s", got, want)
	}
}
