package polynomial

import (
	"strings"
	"testing"
	"time"
)

var arcsecQuarticIBPCases = []struct {
	name string
	expr string
}{
	{name: "asec_alias", expr: "x^3*asec(x)/sqrt(-1+x^4)"},
	{name: "arcsec_alias", expr: "x^3*arcsec(x)/sqrt(x^4-1)"},
	{name: "rational_scale", expr: "3/2*x^3*arcsec(x)/sqrt(x^4-1)"},
}

// Ferratica-2hdo: process isolation replaces an unjoined goroutine raced against
// time.After, which on expiry left the integration running beside every later subtest.
func init() {
	for _, tc := range arcsecQuarticIBPCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("arcsec-quartic-ibp", tc.name), func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected elementary result for %q, got %q", tc.expr, got)
			}
			if !strings.Contains(got, "arcsec(x)") || !strings.Contains(got, "sqrt(x^4 - 1)") {
				t.Fatalf("expected arcsec quartic IBP shape for %q, got %q", tc.expr, got)
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Fatalf("result for %q did not verify: %q (ver=%+v)", tc.expr, got, ver)
			}
		})
	}
}

func TestArcsecQuarticRootIBPDoesNotHang(t *testing.T) {
	for _, tc := range arcsecQuarticIBPCases {
		t.Run(tc.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("arcsec-quartic-ibp", tc.name),
				parallelLoadTimeout(10*time.Second))
		})
	}
}

func TestIntegrateExprArcsecQuarticRootIBPCertificate(t *testing.T) {
	outcome, err := IntegrateExpr("x^3*asec(x)/sqrt(-1+x^4)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected success outcome, got %#v", outcome)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "arcsec-quartic-root-ibp" {
		t.Fatalf("expected arcsec-quartic-root-ibp certificate, got %#v", outcome.Certificate)
	}
	if ver := VerifyByDifferentiation("x^3*asec(x)/sqrt(-1+x^4)", outcome.Formatted, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Fatalf("structured result did not verify: %q (ver=%+v)", outcome.Formatted, ver)
	}
}
