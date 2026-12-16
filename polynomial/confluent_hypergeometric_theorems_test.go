package polynomial

import (
	"strings"
	"testing"
)

func TestKummerRecurrencesString(t *testing.T) {
	got, err := KummerRecurrencesString("a", "b", "x")
	if err != nil {
		t.Fatalf("KummerRecurrencesString error: %v", err)
	}
	for _, token := range []string{"eq_2_2_1", "Hypergeometric1F1(a-1,b,x)", "eq_2_2_6"} {
		if !strings.Contains(got, token) {
			t.Fatalf("missing token %q in %q", token, got)
		}
	}
}

func TestTricomiAdditionString(t *testing.T) {
	got, err := TricomiAdditionString("a", "b", "x", "y")
	if err != nil {
		t.Fatalf("TricomiAdditionString error: %v", err)
	}
	for _, token := range []string{"eq_2_3_8", "HypergeometricU(a,b,x+y)", "Sum(n=0..inf,"} {
		if !strings.Contains(got, token) {
			t.Fatalf("missing token %q in %q", token, got)
		}
	}
}

func TestWhittakerWMultiplicationString(t *testing.T) {
	got, err := WhittakerWMultiplicationString("k", "m", "x", "y")
	if err != nil {
		t.Fatalf("WhittakerWMultiplicationString error: %v", err)
	}
	for _, token := range []string{"eq_2_6_19", "WhittakerW(k,m,x*y)", "Sum(n=0..inf,"} {
		if !strings.Contains(got, token) {
			t.Fatalf("missing token %q in %q", token, got)
		}
	}
}
