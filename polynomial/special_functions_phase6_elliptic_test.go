package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase6_EllipticFallback(t *testing.T) {
	testCases := []struct {
		name      string
		expr      string
		wantToken string
	}{
		{name: "QuarticLegendre", expr: "1/sqrt(1-x^4)", wantToken: "EllipticF("},
		{name: "QuarticLegendreScaled", expr: "2/sqrt(1-x^4)", wantToken: "EllipticF("},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if !strings.Contains(res, tc.wantToken) {
				t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.expr, res, tc.wantToken)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", tc.expr, res, ver.Details, ver.Error)
			}
		})
	}
}

func TestSpecialFunctionsPhase6_EllipticFamiliesAreLegendreE(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{name: "SqrtSin", expr: "sqrt(sin(x))"},
		{name: "SqrtCos", expr: "sqrt(cos(x))"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			// Not elementary, but a Legendre E (integrate_trig_elliptic.go): NIST 19.2.5.
			if !strings.Contains(res, "elliptic_e(") {
				t.Fatalf("IntegrateString(%q) = %q, want an elliptic_e answer", tc.expr, res)
			}
		})
	}
}
