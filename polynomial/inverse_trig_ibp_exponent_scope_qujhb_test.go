package polynomial

import (
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-qujhb: tryIntegrateInverseTrigTimesAlgebraicIBP integrates expr = f*w by parts
// with u = w, so it needs w as a FACTOR of expr. In e^(n*arctan(a*x))*x^m/(c+a^2*c*x^2)^(5/2) the
// symbol e is renamed to a constant, so e^(...) is a power, not a call, and arctan(a*x) was taken as
// w although it occurs only in the exponent. The route then integrated expr/arctan(a*x) through the
// whole pipeline (166-322 s per nested request on RUBI 5.3.6 row 369) to find a v that can never be
// algebraic: v = int expr/w still carries e^(n*w). inverseTrigIBPNoNegativePower checked only the
// BASE of a power with a non-literal exponent; w in the exponent must decline too.

func qujhbParse(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return e
}

func TestQujhbGuardDeclinesTheGeneratorInAnExponent(t *testing.T) {
	for _, tc := range []struct{ expr, w string }{
		{"eQ^(n*arctan(a*x))*x^m/(c+a^2*c*x^2)^(5/2)", "arctan(a*x)"},
		{"x^arctan(x)/sqrt(1-x^2)", "arctan(x)"},
		{"2^arcsin(x)*x/sqrt(1-x^2)", "arcsin(x)"},
		{"eQ^(n*log(x))/sqrt(1+x^2)", "log(x)"},
		{"(1+x^2)^(arctan(x)/2)/sqrt(4-x^2)", "arctan(x)"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			if inverseTrigIBPNoNegativePower(qujhbParse(t, tc.expr), qujhbParse(t, tc.w)) {
				t.Fatalf("%s occurs in an exponent of %s: the by-parts guard must decline", tc.w, tc.expr)
			}
		})
	}
	// Controls: w is a factor (or a nonnegative integer power of one); a non-literal exponent free of
	// w is fine. These are the shapes the route exists for.
	for _, tc := range []struct{ expr, w string }{
		{"x*arctan(x)/sqrt(1-x^2)", "arctan(x)"},
		{"x^m*arctan(x)/sqrt(1+x^2)", "arctan(x)"},
		{"arctan(x)^2*x/sqrt(1-x^2)", "arctan(x)"},
		{"(a+b*arctan(c*x))/(d+eQ*x^2)^(3/2)", "arctan(c*x)"},
		{"x^3*(a+b*arctan(c*x))/(d+eQ*x^2)^(3/2)", "arctan(c*x)"},
		{"log(x)*(1+x^2)^(-3/2)", "log(x)"},
	} {
		t.Run("control "+tc.expr, func(t *testing.T) {
			if !inverseTrigIBPNoNegativePower(qujhbParse(t, tc.expr), qujhbParse(t, tc.w)) {
				t.Fatalf("%s is a factor of %s: the by-parts guard must accept", tc.w, tc.expr)
			}
		})
	}
	// Unchanged negatives: a denominator, a negative power, a call argument.
	for _, tc := range []struct{ expr, w string }{
		{"x/(arctan(x)*sqrt(1-x^2))", "arctan(x)"},
		{"arctan(x)^(-2)/sqrt(1-x^2)", "arctan(x)"},
		{"sqrt(arctan(x))/sqrt(1-x^2)", "arctan(x)"},
	} {
		t.Run("unchanged "+tc.expr, func(t *testing.T) {
			if inverseTrigIBPNoNegativePower(qujhbParse(t, tc.expr), qujhbParse(t, tc.w)) {
				t.Fatalf("%s must still be declined", tc.expr)
			}
		})
	}
}

// The route on the RUBI 5.3.6 row 369 integrand declines before any nested integration is charged.
func TestQujhbRouteDeclinesWithoutASubIntegration(t *testing.T) {
	work := newIntegrationRouteWork()
	if out, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(qujhbParse(t, "e^(n*arctan(a*x))*x^m/(c+a^2*c*x^2)^(5/2)"), "x", work); ok {
		t.Fatalf("the by-parts route answered %q", out)
	}
	if work.subintegrations != 0 {
		t.Fatalf("the route charged %d nested integrations before declining", work.subintegrations)
	}
}
