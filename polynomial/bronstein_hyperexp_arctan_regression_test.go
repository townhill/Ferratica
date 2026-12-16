package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
	"time"
)

// Ferratica-2hdo: these regressions raced IntegrateString against time.After in a
// goroutine that expiry neither cancelled nor joined, so a timing-out case kept integrating
// beside every later test. IntegrateString's TimeLimit is cooperative and does not interrupt a
// single exact operation, so the bound has to come from process isolation.
func init() {
	const expr = "e^arctan(x)*x/(1+x^2)^(3/2)"
	const normalizedIntegrand = "exp(arctan(x))*x/(1+x^2)^(3/2)"

	BLRegisterSubprocCase("hyperexp-arctan/euler-power", func(t *testing.T) {
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) returned non-elementary: %s", expr, got)
		}
		if ver := VerifyByDifferentiation(normalizedIntegrand, got, "x"); ver == nil || !ver.Valid {
			t.Fatalf("verification failed for %q => %q: %+v", normalizedIntegrand, got, ver)
		}
	})

	BLRegisterSubprocCase("hyperexp-arctan/euler-power-traced", func(t *testing.T) {
		got, err := IntegrateString(expr, "x", NewStructuredTracer("x"))
		if err != nil {
			t.Fatalf("traced IntegrateString(%q) error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("traced IntegrateString(%q) returned non-elementary: %s", expr, got)
		}
		if ver := VerifyByDifferentiation(normalizedIntegrand, got, "x"); ver == nil || !ver.Valid {
			t.Fatalf("verification failed for traced %q => %q: %+v", normalizedIntegrand, got, ver)
		}
	})
}

func TestBronsteinHyperexponentialArctanEulerPowerDoesNotHang(t *testing.T) {
	BLRunBounded(t, "hyperexp-arctan/euler-power", parallelLoadTimeout(5*time.Second))
}

func TestBronsteinHyperexponentialArctanEulerPowerTraceDoesNotHang(t *testing.T) {
	BLRunBounded(t, "hyperexp-arctan/euler-power-traced", parallelLoadTimeout(5*time.Second))
}

var hyperexpArcsinCases = []struct {
	expr       string
	normalized string
}{
	{expr: "e^arcsin(x)*x/sqrt(1-x^2)", normalized: "exp(arcsin(x))*x/sqrt(1-x^2)"},
	{expr: "e^arcsin(x)*x^2/sqrt(1-x^2)", normalized: "exp(arcsin(x))*x^2/sqrt(1-x^2)"},
	{expr: "e^arcsin(x)*x^3/sqrt(1-x^2)", normalized: "exp(arcsin(x))*x^3/sqrt(1-x^2)"},
}

func init() {
	for _, tc := range hyperexpArcsinCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("hyperexp-arcsin", tc.expr), func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary: %s", tc.expr, got)
			}
			if ver := VerifyByDifferentiation(tc.normalized, got, "x"); ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q => %q: %+v", tc.normalized, got, ver)
			}
		})
	}
}

func TestBronsteinHyperexponentialArcsinPolynomialOverSqrtDoesNotHang(t *testing.T) {
	for _, tc := range hyperexpArcsinCases {
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("hyperexp-arcsin", tc.expr),
				parallelLoadTimeout(5*time.Second))
		})
	}
}

func TestFieldBuilderEulerPowerUsesExponentialMonomial(t *testing.T) {
	outcome, err := IntegrateExpr("e^arctan(x)/(1+x^2)", "x", &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr(e^arctan(x)/(1+x^2)) error: %v", err)
	}
	if strings.Contains(outcome.Formatted, "log(e)") {
		t.Fatalf("Euler-base exponential leaked log(e): %s", outcome.Formatted)
	}
	if ver := VerifyByDifferentiation("exp(arctan(x))/(1+x^2)", outcome.Formatted, "x"); ver == nil || !ver.Valid {
		t.Fatalf("verification failed for exp(arctan(x))/(1+x^2) => %q: %+v", outcome.Formatted, ver)
	}
}

func TestFieldBuilderKeepsIndependentRadicalInHyperexpCoefficientField(t *testing.T) {
	parsed, errs := parser.Parse("e^arctan(x)*x/(1+x^2)^(3/2)")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs)
	}
	fb := NewFieldBuilder("x")
	if _, _, err := fb.BuildFraction(parsed); err != nil {
		t.Fatalf("BuildFraction failed: %v", err)
	}
	top := fb.Field.GetTopExtension()
	if top == nil {
		t.Fatalf("expected nontrivial field tower")
	}
	if top.Type != ExtensionExp {
		t.Fatalf("top extension = %v (%s), want ExtensionExp; tower=%v", top.Type, top.Var, fb.Field.Extensions)
	}
	sub := fb.Field.GetSubField()
	if sub == nil || sub.GetTopExtension() == nil || sub.GetTopExtension().Type != ExtensionAlgebraic {
		t.Fatalf("coefficient-field top extension = %v, want algebraic radical before the exponential; tower=%v", sub.GetTopExtension(), fb.Field.Extensions)
	}
	if strings.Contains(top.Operand.String(), "log(e)") {
		t.Fatalf("Euler-base exponential operand leaked log(e): %s", top.Operand)
	}
}
