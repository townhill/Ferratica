package polynomial

import (
	"strings"
	"testing"
)

func TestBernoulliPolynomialString_B2(t *testing.T) {
	got, err := BernoulliPolynomialString("2")
	if err != nil {
		t.Fatalf("BernoulliPolynomialString returned error: %v", err)
	}
	if got != "x^2 - x + 1/6" {
		t.Fatalf("BernoulliPolynomialString(2) = %q, want %q", got, "x^2 - x + 1/6")
	}
}

func TestBernoulliPolynomialString_CustomVariable(t *testing.T) {
	got, err := BernoulliPolynomialString("2", "t")
	if err != nil {
		t.Fatalf("BernoulliPolynomialString returned error: %v", err)
	}
	if got != "t^2 - t + 1/6" {
		t.Fatalf("BernoulliPolynomialString(2,t) = %q, want %q", got, "t^2 - t + 1/6")
	}
}

func TestEulerMaclaurinString_FormalQuadratic(t *testing.T) {
	got, err := EulerMaclaurinString("k^2", "k", "0", "n", "1")
	if err != nil {
		t.Fatalf("EulerMaclaurinString returned error: %v", err)
	}
	want := "(1/3)*n^3 + (1/2)*n^2 + (1/6)*n + R_1"
	if got != want {
		t.Fatalf("EulerMaclaurinString(k^2,...) = %q, want %q", got, want)
	}
}

func TestEulerMaclaurinString_IntegralRemainder(t *testing.T) {
	got, err := EulerMaclaurinString("k^2", "k", "0", "n", "1", "integral")
	if err != nil {
		t.Fatalf("EulerMaclaurinString integral mode returned error: %v", err)
	}
	if !strings.Contains(got, "(1/3)*n^3 + (1/2)*n^2 + (1/6)*n") {
		t.Fatalf("missing main expansion in %q", got)
	}
	if !strings.Contains(got, "R_1 = (1/2)*defint(B_2({k})*(2), k, 0, n)") {
		t.Fatalf("missing integral remainder in %q", got)
	}
}

func TestEulerMaclaurinString_BoundRemainderAutoConstant(t *testing.T) {
	got, err := EulerMaclaurinString("k^2", "k", "0", "n", "1", "bound")
	if err != nil {
		t.Fatalf("EulerMaclaurinString bound mode returned error: %v", err)
	}
	if !strings.Contains(got, "|R_1| <= (1/12)*abs(n)*(2)") {
		t.Fatalf("missing bound remainder in %q", got)
	}
}
