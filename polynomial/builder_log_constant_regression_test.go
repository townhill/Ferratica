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

func TestVerifyByDifferentiation_ClausenShiftedLogSineSimplifiedDisplay(t *testing.T) {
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
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed: integrand=%q integral=%q details=%v err=%v", tc.integrand, tc.integral, ver.Details, ver.Error)
			}
		})
	}
}
