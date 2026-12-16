package polynomial

import (
	"strings"
	"testing"
)

// RUBI batch 22, 4.1.2.2 rows (g*cos(e+f*x))^(3/2)*(c-c*sin(e+f*x))^(7/2 and 9/2)/(a+a*sin(e+f*x))^(5/2)
// (Ferratica-1lz77). The exact core proves that no ELEMENTARY antiderivative exists; that proof is right
// (the Hermite remainder is (462/5), resp. (1254/5), times the second-kind differential u^2 du/sqrt(1-u^4)). The
// trig-linear-chart route then builds a correct 2F1 antiderivative, which the complex-AD certificate used to
// refute on one parameter set: e+f*x passes near sin = 1, a zero of order 15/4 (19/4) of the chart product, and
// float64 loses the comparison there (residuals 2.2e-08 to 1.3e-02; at 256 bits at most 1.2e-63).

var b22TrigChartParams = []string{"a", "c", "e", "f", "g"}

func b22TrigChartRow(p string) string {
	return "(g*cos(e+f*x))^(3/2)*(c-c*sin(e+f*x))^(" + p + ")/(a+a*sin(e+f*x))^(5/2)"
}

// The full pipeline delivers a certified special-function antiderivative, and the certificate discriminates
// (an 11/10-scaled copy is not certified). 5/2 is the neighbour that passed before.
func TestB22TrigChartSpreadRowsReturnCertifiedAnswer(t *testing.T) {
	for _, p := range []string{"5/2", "7/2", "9/2"} {
		expr := b22TrigChartRow(p)
		t.Run(p, func(t *testing.T) {
			got, err := IntegrateStringWithParams(expr, "x", b22TrigChartParams)
			if err != nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if !strings.Contains(got, "Hypergeometric2F1") {
				t.Fatalf("%s: expected a 2F1 answer, got %s", expr, got)
			}
			if !CertifiesSpecialFunctionAntiderivative(expr, got, "x") {
				t.Fatalf("%s: answer not certified: %s", expr, got)
			}
			if CertifiesSpecialFunctionAntiderivative(expr, "(11/10)*("+got+")", "x") {
				t.Fatalf("%s: the certificate accepted an 11/10-scaled answer", expr)
			}
		})
	}
}

// The proof that no elementary antiderivative exists is pinned at the core level (heuristics and special-function
// routes off), separately from the public answer.
func TestB22TrigChartSpreadRowsCoreProof(t *testing.T) {
	for _, p := range []string{"7/2", "9/2"} {
		expr := b22TrigChartRow(p)
		t.Run(p, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.AllowHeuristics = false
			opts.Params = append([]string(nil), b22TrigChartParams...)
			out, err := IntegrateExpr(expr, "x", opts)
			if err != nil || out == nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if out.ExactResult == nil || strings.TrimSpace(out.ExactResult.NonElementaryReason) == "" {
				t.Fatalf("%s: no non-elementary certificate at the core level (status %q, semantics %q)", expr, out.Status, out.Semantics)
			}
			if publicIntegrationText(out) != "Non-elementary integral" {
				t.Fatalf("%s: core-level text %q, want the proved verdict", expr, publicIntegrationText(out))
			}
		})
	}
}

// The recheck is chosen by the spread of the residuals and decided at 256 bits. A candidate that is wrong keeps
// being refuted, whatever its float64 residuals look like: a wrong 2F1 parameter, a wrong prefactor exponent, and
// a missing factor.
func TestB22SpreadRecheckStillRefutesWrongCandidates(t *testing.T) {
	const th = "ee + f*x"
	integrand := "(g*cos(" + th + "))^(3/2)*(c-c*sin(" + th + "))^(7/2)/(a+a*sin(" + th + "))^(5/2)"
	candidate := func(b, lead, scale string) string {
		return scale + "(" + integrand + ")/(f*cos(" + th + ")*(1 + sin(" + th + "))^(-(9/4))*(1 - sin(" + th + "))^(15/4))" +
			"*2^(15/4)*(1 + sin(" + th + "))^(" + lead + ")/(-(5/4))*Hypergeometric2F1(-(5/4), " + b + ", -(1/4), (1 + sin(" + th + "))/2)"
	}
	good := candidate("-15/4", "-(5/4)", "")
	if v := verifyHypergeometricAnswerByComplexAD(integrand, good, "x"); !v.Certifies() {
		t.Fatalf("the correct candidate is not certified: %s", v.Details)
	}
	for name, bad := range map[string]string{
		"wrong 2F1 parameter": candidate("-11/4", "-(5/4)", ""),
		"wrong leading power": candidate("-15/4", "-(1/4)", ""),
		"scaled by 11/10":     candidate("-15/4", "-(5/4)", "(11/10)*"),
	} {
		if v := verifyHypergeometricAnswerByComplexAD(integrand, bad, "x"); v.Certifies() {
			t.Fatalf("%s: certified a wrong candidate", name)
		}
	}
}
