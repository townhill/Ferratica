package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestTryIntegrateChebyshevDifferentialBinomial_Branches(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{
			name: "PInteger",
			expr: "3*x^2*(2+3*x^5)^2",
		},
		{
			name: "MPlusOneOverNInteger",
			expr: "x*(1+x^2)^(1/2)",
		},
		{
			name: "AffineN1Elementary",
			expr: "x*sqrt(1-x)",
		},
		{
			name: "MPlusOneOverNPlusPInteger",
			expr: "x^2*(1+x^2)^(1/2)",
		},
		{
			name: "RationalNCase3AfterMonomialFactorization",
			expr: "1/sqrt(x^2+sqrt(x))",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatalf("parse error for %q: %+v", tc.expr, errs)
			}

			anti, ok := tryIntegrateChebyshevDifferentialBinomial(parsed, "x")
			if !ok || anti == "" {
				t.Fatalf("expected Chebyshev fast-path for %q, got ok=%v anti=%q", tc.expr, ok, anti)
			}
			if strings.Contains(anti, "Non-elementary integral") {
				t.Fatalf("fast-path returned non-elementary for %q: %q", tc.expr, anti)
			}

			ver := VerifyByDifferentiation(tc.expr, anti, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", tc.expr, anti, ver)
			}
		})
	}
}

func TestIntegrateString_ChebyshevFastPathRegression(t *testing.T) {
	tests := []string{
		"3*x^2*(2+3*x^5)^2",
		"x*(1+x^2)^(1/2)",
		"x*sqrt(1-x)",
		"x^2*(1+x^2)^(1/2)",
		"x^2*(1+x^3)^(1/4)",
		"1/sqrt(x^2+sqrt(x))",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned %q", expr, got)
			}
			if expr == "x*sqrt(1-x)" && strings.Contains(got, "IncompleteBeta(") {
				t.Fatalf("expected elementary Chebyshev output for %q, got %q", expr, got)
			}

			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, got, ver)
			}
		})
	}
}

func TestIntegrateString_ChebyshevRationalExponentReductionRegression(t *testing.T) {
	got, err := IntegrateString("1/sqrt(x^2+sqrt(x))", "x")
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if got == "" || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary result, got %q", got)
	}
	// Ferratica-23vv (final round, item 5c): the correct answer now ships in the atanh spelling,
	// (4/3)*atanh(x/sqrt(x^2+sqrt(x))), so atanh is accepted alongside arcsinh and log. The answer must
	// still be elementary and verified by differentiation, and it must also survive the independent
	// refuter and complex AD at the radical-transport samples (principal branches, confirmed at 256 bits).
	if !strings.Contains(got, "arcsinh(") && !strings.Contains(got, "log(") && !strings.Contains(got, "atanh(") {
		t.Fatalf("expected inverse-hyperbolic or log output for reduced rational-exponent Chebyshev family, got %q", got)
	}
	if ver := VerifyByDifferentiation("1/sqrt(x^2+sqrt(x))", got, "x"); ver == nil || !ver.Valid {
		t.Fatalf("verification failed for rational-exponent Chebyshev regression: %q -> %q: %+v", "1/sqrt(x^2+sqrt(x))", got, ver)
	}
	if refuted, d := preExactIndependentRefutation("1/sqrt(x^2+sqrt(x))", got, "x", nil); refuted {
		t.Fatalf("the shipped answer %q is refuted: %s", got, d)
	}
	if good, why := pin23vvAnswerChecks("1/sqrt(x^2+sqrt(x))", got, "x"); !good {
		t.Fatalf("the shipped answer %q fails complex AD: %s", got, why)
	}
}

func TestTryIntegrateChebyshevDifferentialBinomial_PreservesDedicatedNestedRadicalFamilies(t *testing.T) {
	tests := []string{
		"1/sqrt(1+sqrt(x))",
		"1/sqrt(x+sqrt(x))",
		"x/sqrt(x+sqrt(x))",
		"x*sqrt(x+sqrt(x))",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse error for %q: %+v", expr, errs)
			}
			if anti, ok := tryIntegrateChebyshevDifferentialBinomial(parsed, "x"); ok {
				t.Fatalf("expected dedicated nested-radical handler to keep %q, got Chebyshev output %q", expr, anti)
			}
		})
	}
}

func TestTryIntegrateChebyshevDifferentialBinomial_PreservesPureAffinePowerHandlers(t *testing.T) {
	parsed, errs := parser.Parse("sqrt(2*x+1)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %+v", errs)
	}
	if anti, ok := tryIntegrateChebyshevDifferentialBinomial(parsed, "x"); ok {
		t.Fatalf("expected pure affine power to stay on dedicated handler, got Chebyshev output %q", anti)
	}

	got, err := IntegrateString("sqrt(2*x+1)", "x")
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if !strings.Contains(got, "sqrt") {
		t.Fatalf("expected dedicated sqrt-form output, got %q", got)
	}
}

func TestVerifyByDifferentiation_ChebyshevElementaryTheorem(t *testing.T) {
	cases := []struct {
		integrand string
		integral  string
	}{
		{
			integrand: "x^2*(1+x^3)^(1/4)",
			integral:  "(4/15)*((1+x^3)^(1/4))^5",
		},
		{
			integrand: "x*(1+x^2)^(1/3)",
			integral:  "(3/8)*((1+x^2)^(1/3))^4",
		},
	}

	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			ver := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("VerifyByDifferentiation failed for %q -> %q: %+v", tc.integrand, tc.integral, ver)
			}
		})
	}
}

func TestIntegrateString_ChebyshevCondition1NegativeMRegression(t *testing.T) {
	tests := []string{
		"5*x^-2*(3+2*x^5)^1",
		"2*x^-2*(1+x^3)^1",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse error for %q: %+v", expr, errs)
			}

			anti, ok := tryIntegrateChebyshevDifferentialBinomial(parsed, "x")
			if !ok {
				// Also acceptable: fast-path declines and lets the main pipeline handle it.
				return
			}

			ver := VerifyByDifferentiation(expr, anti, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("fast-path produced invalid antiderivative for %q -> %q: %+v", expr, anti, ver)
			}
		})
	}
}

func TestChebyshevMatcher_DivisionSqrtEquivalentForms(t *testing.T) {
	tests := []string{
		"x^2/sqrt(1+x^2)",
		"3*x^2/(2*sqrt(1+x^2))",
		"1/sqrt(1+x^2)",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse error for %q: %+v", expr, errs)
			}

			antiFastPath, ok := tryIntegrateChebyshevDifferentialBinomial(parsed, "x")
			if !ok || antiFastPath == "" {
				t.Fatalf("expected Chebyshev fast-path match for %q", expr)
			}
			verFastPath := VerifyByDifferentiation(expr, antiFastPath, "x")
			if verFastPath == nil || !verFastPath.Valid {
				t.Fatalf("fast-path verification failed for %q -> %q: %+v", expr, antiFastPath, verFastPath)
			}

			anti, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if anti == "" || IsNoElementaryAnswerOutput(anti) {
				t.Fatalf("IntegrateString(%q) returned %q", expr, anti)
			}
			ver := VerifyByDifferentiation(expr, anti, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, anti, ver)
			}
		})
	}
}

func TestTryIntegrateChebyshevDifferentialBinomial_RejectsInvalidSubstitutionCandidates(t *testing.T) {
	// These expressions previously produced incorrect fast-path antiderivatives.
	// The fast-path must now either decline (ok=false) or return a verifiably
	// correct antiderivative.
	tests := []string{
		"x^(2)*(-2+2*x^(3))^(-2/3)",
		"x^(2)*(2+2*x^(3/2))^(-1/2)",
		"x^(3/2)*(2+1*x^(-1))^(1/2)",
		"x^(-1/2)*(-1+1*x^(1/2))^(3/2)",
		"x^(1)*(2+2*x^(1/2))^(-1/2)",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse error for %q: %+v", expr, errs)
			}

			anti, ok := tryIntegrateChebyshevDifferentialBinomial(parsed, "x")
			if !ok {
				return
			}
			ver := VerifyByDifferentiation(expr, anti, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("fast-path produced invalid antiderivative for %q -> %q: %+v", expr, anti, ver)
			}
		})
	}
}
