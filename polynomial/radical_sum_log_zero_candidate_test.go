package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-yr0x: tryIntegrateRadicalSumLogDerivative takes its candidates H from
// SUBEXPRESSIONS of the denominator. When a candidate vanishes identically in the field (the two
// radical terms cancel), the cross-multiplication check num*(prod q_i*H) == H'-numerator*den is
// 0 == 0 and used to accept log(H) = log(0) with status success. D(log H) = H'/H needs H != 0.

// yr0xSamples sit off the real axis on both sides of every cut these integrands have, so a
// primitive that is right on only some regions is caught (see complex-ad-sample-off-the-branch-cut).
var yr0xSamples = []complex128{1.3 + 0.1i, 1.3 - 0.1i, -1.7 + 0.1i, -1.7 - 0.1i, 0.2 + 1.5i, -0.3 - 1.5i, 2.5 + 0.1i}

func TestRadicalSumLogDerivativeRejectsZeroCandidate(t *testing.T) {
	cases := []string{
		// The measured defect: the radical part cancels, so the integrand is 1.
		"1/(sqrt(x)*sqrt(x + 1) - sqrt(x)*sqrt(x + 1) + 1)",
		// Variations: quadratic radicands, a scaled constant, a polynomial numerator.
		"2/(sqrt(x^2+1) - sqrt(x^2+1) + 2)",
		"(x+1)/(sqrt(x^2+3) - sqrt(x^2+3) + 1)",
		"1/(-sqrt(x^2+x) + sqrt(x^2+x) + 5)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", expr, errs)
			}
			if got, ok := tryIntegrateRadicalSumLogDerivative(parsed, "x"); ok {
				t.Fatalf("radical-sum-log-derivative accepted a zero candidate for %q: %q", expr, got)
			}
			out, err := IntegrateExpr(expr, "x", nil)
			if err != nil || out == nil {
				t.Fatalf("IntegrateExpr(%q): %v", expr, err)
			}
			if strings.Contains(out.Formatted, "log(") {
				t.Fatalf("IntegrateExpr(%q) still returns a logarithm for a rational integrand: %q", expr, out.Formatted)
			}
			v, err := verifyByComplexADAt(out.Formatted, expr, "x", nil, yr0xSamples)
			if err != nil || v.checked == 0 || v.worst > 1e-9 {
				t.Fatalf("IntegrateExpr(%q) = %q is not an antiderivative (checked=%d worst=%.3e err=%v)",
					expr, out.Formatted, v.checked, v.worst, err)
			}
		})
	}
}

// A genuine radical-sum logarithmic derivative, H = 1 + sqrt(x^2-9) - sqrt(x^2-4) (nonzero),
// must still be recognized: the new H != 0 test only removes the vacuous case.
func TestRadicalSumLogDerivativeStillAcceptsNonzeroCandidate(t *testing.T) {
	expr := "x*((x^2-4)*sqrt(x^2-9)-(x^2-9)*sqrt(x^2-4))/((x^2-9)*(x^2-4)*(1+sqrt(x^2-9)-sqrt(x^2-4)))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	got, ok := tryIntegrateRadicalSumLogDerivative(parsed, "x")
	if !ok {
		t.Fatalf("radical-sum-log-derivative no longer recognizes a nonzero candidate")
	}
	if flat := strings.ReplaceAll(got, " ", ""); !strings.Contains(flat, "log(1+sqrt(x^2-9)-sqrt(x^2-4))") {
		t.Fatalf("unexpected primitive %q", got)
	}
}
