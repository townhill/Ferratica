package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateString_CubeRootFamilies_Verify(t *testing.T) {
	cases := []struct {
		expr      string
		wantToken string
	}{
		{expr: "x^(5/3)", wantToken: "cbrt(x)^2"},
		{expr: "x^(-2/3)", wantToken: "cbrt(x)"},
		{expr: "1/(1+x^(2/3))", wantToken: "arctan(cbrt(x))"},
		{expr: "x^(2/3)/(1+x^(2/3))", wantToken: "arctan(cbrt(x))"},
		{expr: "1/(x^(2/3)+x^(1/3))", wantToken: "log("},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) unexpectedly returned non-elementary", tc.expr)
			}
			if !strings.Contains(got, tc.wantToken) {
				t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.expr, got, tc.wantToken)
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %#v", tc.expr, got, ver)
			}
		})
	}
}

func TestDifferentiateString_CbrtAlias_Normalizes(t *testing.T) {
	got, err := DifferentiateString("cbrt(x)/(1/3)", "x")
	if err != nil {
		t.Fatalf("DifferentiateString(cbrt alias) error: %v", err)
	}
	ver := VerifyByDifferentiation("x^(-2/3)", "cbrt(x)/(1/3)", "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("VerifyByDifferentiation(cube-root alias) failed: %#v", ver)
	}
	if got == "" {
		t.Fatalf("DifferentiateString(cube-root alias) returned empty derivative")
	}
}

func TestIntegrateString_TanOverAffinePlusTan(t *testing.T) {
	got, err := IntegrateString("tan(x)/(1+tan(x))", "x")
	if err != nil {
		t.Fatalf("IntegrateString(tan quotient) error: %v", err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(tan quotient) unexpectedly returned non-elementary")
	}
	if !strings.Contains(got, "log(cos(x) + sin(x))") {
		t.Fatalf("IntegrateString(tan quotient) = %q, want log(cos(x) + sin(x)) structure", got)
	}
	ver := VerifyByDifferentiation("tan(x)/(1+tan(x))", got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("verification failed for tan quotient: %#v", ver)
	}
}
