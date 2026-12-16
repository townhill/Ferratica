package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func TestIntegrateString_ParametricSimpleLinearFactors(t *testing.T) {
	cases := []string{
		"x/((-a+x)*(-b+x)*(-c+x))",
		"1/((x-a)*(x-b))",
		"(x+1)/((x-a)*(x-b)*(x-c))",
		"x/((2*x-a)*(x-b))",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 2*time.Second)
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want exact partial-fraction primitive", expr, got)
			}
			if !strings.Contains(got, "log(") {
				t.Fatalf("IntegrateString(%q) = %q, want logarithmic partial-fraction primitive", expr, got)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, got, ver)
			}
		})
	}
}

func TestTryIntegrateRationalOverSimpleLinearFactors_UserCase(t *testing.T) {
	parsed, errs := parser.Parse("x/((-a+x)*(-b+x)*(-c+x))")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateRationalOverSimpleLinearFactors(parsed, "x", nil)
	if !ok {
		t.Fatalf("tryIntegrateRationalOverSimpleLinearFactors did not match user case")
	}
	for _, want := range []string{"a - b", "a - c", "log(x - a)", "log(x - b)", "log(x - c)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("result %q missing expected fragment %q", got, want)
		}
	}
}
