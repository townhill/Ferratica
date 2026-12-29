package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestFieldBuilder_LogOfRepresentedConstantElement_NotDropped(t *testing.T) {
	builder := NewFieldBuilder("x")

	parsed, errs := parser.Parse("log(sqrt(2)) + log(sin(x+pi/4))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	parsed = normalizeForVerification(parsed, "x")

	got, err := builder.Build(parsed)
	if err != nil {
		t.Fatalf("build failed: %v", err)
	}
	formatted := builder.FormatWithSubstitution(got.String())
	if !strings.Contains(formatted, "log(2)") && !strings.Contains(formatted, "log(sqrt(2))") {
		t.Fatalf("expected represented constant-log term to remain visible, got %q", formatted)
	}
}

// TestVerifyByDifferentiation_ClausenShiftedLogSineSimplifiedDisplay: these Clausen answers, in their simplified
// display (log(2), not log(sqrt(2))), once verified. They differentiate to log|sin(x) + cos(x)|, so they are wrong
// wherever sin(x + pi/4) < 0, and since Cl_2 is evaluated on its principal continuation the verifier's real-axis
// branch audit refutes them (Ferratica-lowhx). The control is a Clausen answer right on the whole line:
// 1 - cos(x) = 2*sin(x/2)^2 is never negative.
func TestVerifyByDifferentiation_ClausenShiftedLogSineSimplifiedDisplay(t *testing.T) {
	if ver := VerifyByDifferentiation("log(1-cos(x))", "-2*Cl_2(x) - x*log(2)", "x"); ver == nil || !ver.Valid {
		t.Fatalf("the right Clausen answer for log(1-cos(x)) did not verify: %+v", ver)
	}
	cases := []struct {
		integrand string
		integral  string
	}{
		{
			integrand: "log(sqrt(2)*sin(x+pi/4))",
			integral:  "(-1/2)*Cl_2(2*(x + pi/4)) + (-1/2)*(x + pi/4)*log(2)",
		},
		{
			integrand: "log(sin(x)+cos(x))",
			integral:  "(-1/2)*Cl_2(2*(x + pi/4)) + (-1/2)*(x + pi/4)*log(2)",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
			if ver == nil || ver.Valid || !ver.Refuted() {
				t.Fatalf("the wrong-branch Clausen answer was not refuted: integrand=%q integral=%q verdict=%+v", tc.integrand, tc.integral, ver)
			}
		})
	}
}
