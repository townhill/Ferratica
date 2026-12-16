package polynomial

import (
	"strings"
	"testing"
)

// RUBI 6.6 row sqrt(csch(x))*(x*cosh(x)-4*sech(x)*tanh(x)) (answer 2*x/sqrt(csch(x)) -
// 4*sech(x)/csch(x)^(3/2)) is x times an exact derivative plus a cofactor only after the radical is
// distributed over the sum; the by-parts route read the product as a single x-free term and declined
// (RUBI batch 16).
func TestMonomialCofactorIBPDistributesProductB16(t *testing.T) {
	integrand := "sqrt(csch(x))*(x*cosh(x)-4*sech(x)*tanh(x))"
	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) || strings.Contains(got, UndecidedIntegralText) {
		t.Fatalf("expected an antiderivative, got %q", got)
	}
	if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
		t.Fatalf("antiderivative %q failed the numeric derivative check", got)
	}
}

// The expansion distributes every additive factor of a product and leaves other terms alone.
func TestMonomialCofactorExpandProductB16(t *testing.T) {
	for _, tc := range []struct {
		expr  string
		terms int
	}{
		{"sqrt(csch(x))*(x*cosh(x)-4*sech(x)*tanh(x))", 2},
		{"(a+b)*(c+d)*x", 4},
		{"x*cosh(x)*sqrt(csch(x))", 1},
		{"(x+1)/(x^2+1)", 2},
	} {
		parsed, err := parseStandaloneExpr(tc.expr)
		if err != nil || parsed == nil {
			t.Fatalf("parse %s: %v", tc.expr, err)
		}
		got := additiveTermsWithSigns(monomialCofactorExpandProduct(parsed))
		if len(got) != tc.terms {
			t.Errorf("%s: expanded to %d terms, want %d (%s)", tc.expr, len(got), tc.terms, formatExpr(monomialCofactorExpandProduct(parsed)))
		}
	}
}
