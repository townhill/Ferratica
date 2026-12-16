package polynomial

import (
	"strings"
	"testing"
)

func TestExpLogLaurentEiRecurrence_LargeParametricInputDoesNotEnterEiVerifierHang(t *testing.T) {
	expr := "1/384*(pi^2*(-3*mc^8+4*mc^9+24*mc^6*x-48*mc^7*x-144*mc^5*x^2-24*mc^2*x^3+176*mc^3*x^3+3*x^4+12*mc*x^4)+12*pi^2*mc^3*(3*mc-12*mc^2-8*x)*x^2*log(x/mc^2))/(e^(x/y)*x^2)"
	got, err := IntegrateString(expr, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if !strings.Contains(got, "Ei(") {
		t.Fatalf("expected Ei recurrence output, got %q", got)
	}
	if containsExposedInternalVar(got, "x") {
		t.Fatalf("output exposed internal tower variables: %q", got)
	}
}

func TestExpLogLaurentEiRecurrence_VerifiedSmallFamilies(t *testing.T) {
	cases := []string{
		"log(x/c)/e^(x/y)",
		"x*log(x/c)/e^(x/y)",
		"1/(x*e^(x/y))",
		"x/e^(x/y)",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString returned error: %v", err)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid || ver.Skipped {
				t.Fatalf("primitive failed verification: got=%q ver=%+v", got, ver)
			}
		})
	}
}

func TestLogLaurentEiSubstitution_VerifiedNegativeLogPowers(t *testing.T) {
	cases := []struct {
		name string
		expr string
		want []string
	}{
		{
			name: "ReportedXMinus2LogMinus2",
			expr: "1/(x^2*log(x)^2)",
			want: []string{"Ei(-log(x))", "1/x", "1/log(x)"},
		},
		{
			name: "XMinus2LogMinus1",
			expr: "1/(x^2*log(x))",
			want: []string{"Ei(-log(x))"},
		},
		{
			name: "XMinus3LogMinus2",
			expr: "1/(x^3*log(x)^2)",
			want: []string{"Ei(", "-2", "log(x)", "/x^2", "/log(x)"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString returned error: %v", err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected Ei/log-Laurent primitive, got %q", got)
			}
			for _, token := range tc.want {
				if !strings.Contains(got, token) {
					t.Fatalf("expected token %q in %q", token, got)
				}
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid || ver.Skipped {
				t.Fatalf("primitive failed verification: got=%q ver=%+v", got, ver)
			}
		})
	}
}
