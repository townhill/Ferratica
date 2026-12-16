package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

func ceZeroResidueProved(t *testing.T, expr string) bool {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%q: parse: %v", expr, errs)
	}
	return cubicEllipticProvesNoElementaryAntiderivative(parsed, "x")
}

// TestCubicEllipticZeroResidueProves: one term, a polynomial times half-integer powers of bases whose product is a
// cubic with symbolic coefficients, not exact at a specialisation with rational roots (Ferratica-asvwl).
func TestCubicEllipticZeroResidueProves(t *testing.T) {
	for _, expr := range []string{
		"(A+B*x)/((e*x)^(7/2)*(a+c*x^2)^(5/2))", // RUBI 1.2.1.2 line 483
		"(A+B*x)/((e*x)^(5/2)*(a+c*x^2)^(3/2))",
		"(A+B*x)/((e*x)^(3/2)*(a+c*x^2)^(5/2))",
		"(A+B*x)/(sqrt(e*x)*sqrt(a+c*x^2))",
		"(A+B*x)*(e*x)^(3/2)/(a+c*x^2)^(3/2)",
		"(A+B*x)*sqrt(e*x)*sqrt(a+c*x^2)",
		"(A+B*x+C*x^2)/((e*x)^(3/2)*(a+c*x^2)^(3/2))",
		"(A+B*x)/((d+e*x)^(3/2)*(a+b*x+c*x^2)^(3/2))",
		"(A+B*x)/(sqrt(d+e*x)*sqrt(f+g*x)*sqrt(h+k*x))",
	} {
		if !ceZeroResidueProved(t, expr) {
			t.Errorf("%q: not proved", expr)
		}
	}
}

// TestCubicEllipticZeroResidueDoesNotProve: outside the theorem, or exact (the derivative of an algebraic function).
func TestCubicEllipticZeroResidueDoesNotProve(t *testing.T) {
	for _, c := range []struct{ expr, why string }{
		{"(a+3*c*x^2)/(sqrt(e*x)*sqrt(a+c*x^2))", "exact: 2*sqrt(e)*d/dx sqrt(x*(a+c*x^2)) up to a constant"},
		{"(3*a+c*x^2)/((e*x)^(5/2)*sqrt(a+c*x^2))", "exact: a constant times d/dx (sqrt(a+c*x^2)/x^(3/2))"},
		{"(A+B*x)/((d+f*x)*sqrt(e*x)*sqrt(a+c*x^2))", "a pole off the branch points"},
		{"(A+B*x)/((d+f*x^2)*sqrt(e*x)*sqrt(a+c*x^2))", "a quadratic pole off the branch points"},
		{"A/(sqrt(e*x)*sqrt(a+c*x^2))+B*x/(sqrt(e*x)*sqrt(a+c*x^2))", "two additive terms"},
		{"(1+2*x)/((3*x)^(7/2)*(1-x^2)^(5/2))", "numeric row"},
		{"(A+B*x)/sqrt(a+b*x^3)", "symbolic cubic base"},
		{"(A+B*x)/(sqrt(e*x)*sqrt(a+c*x^3))", "radicand of degree 4"},
		{"(A+B*x)/(sqrt(a)*sqrt(e*x)*sqrt(a+c*x^2))", "constant radical"},
		{"(A+B*x)/((e*x)^(1/3)*sqrt(a+c*x^2))", "not a half-integer power"},
		{"(A+B*x)/(sqrt(e*x)*sqrt(a+c*x))", "radicand of degree 2 (genus 0)"},
	} {
		if ceZeroResidueProved(t, c.expr) {
			t.Errorf("%q: proved (%s)", c.expr, c.why)
		}
	}
}

// TestCubicEllipticZeroResiduePipelineAnswers: the full pipeline answers the family with a certified
// special-function antiderivative without the last-resort affine descent (whose image core ran past ten minutes
// on the first row, RUBI 1.2.1.2 line 483), and a tampered answer is refuted.
func TestCubicEllipticZeroResiduePipelineAnswers(t *testing.T) {
	for _, c := range []b21dCase{
		{"(A+B*x)/((e*x)^(7/2)*(a+c*x^2)^(5/2))", []string{"A", "B", "a", "c", "e"}},
		{"(A+B*x)/((e*x)^(5/2)*(a+c*x^2)^(3/2))", []string{"A", "B", "a", "c", "e"}},
		{"(A+B*x)*(e*x)^(3/2)/(a+c*x^2)^(3/2)", []string{"A", "B", "a", "c", "e"}},
		{"(A+B*x)/((d+e*x)^(3/2)*(a+b*x+c*x^2)^(3/2))", []string{"A", "B", "a", "b", "c", "d", "e"}},
	} {
		start := time.Now()
		res := b21dIntegrate(t, c)
		if IsNoElementaryAnswerOutput(res) {
			t.Errorf("%q: no answer: %.200s", c.expr, res)
		}
		if verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+res+")", "x").Certifies() {
			t.Errorf("%q: tampered answer was certified", c.expr)
		}
		t.Logf("%q: %v", c.expr, time.Since(start))
	}
}

// TestCubicEllipticSpecialisedNotExact: the numeric reduction decides exactness with three rational roots, and
// declines to decide without them.
func TestCubicEllipticSpecialisedNotExact(t *testing.T) {
	for _, c := range []struct {
		expr              string
		notExact, decided bool
	}{
		{"(-1+3*x^2)/(sqrt(2*x)*sqrt(-1+x^2))", false, true}, // 2/sqrt(2) * d/dx sqrt(x*(x^2-1))
		{"(-3+x^2)/((2*x)^(5/2)*sqrt(-1+x^2))", false, true}, // a constant times d/dx (sqrt(x^2-1)/x^(3/2))
		{"(1+2*x)/((3*x)^(7/2)*(-1+x^2)^(5/2))", true, true},
		{"1/(sqrt(2*x)*sqrt(-1+x^2))", true, true},  // first kind
		{"x/(sqrt(2*x)*sqrt(-1+x^2))", true, true},  // second kind, not exact
		{"1/(sqrt(2*x)*sqrt(1+x^2))", false, false}, // roots +-i
		{"1/(sqrt(2*x)*sqrt(x^2))", false, false},   // repeated root
		{"1/((x-5)*sqrt(2*x)*sqrt(-1+x^2))", false, false},
	} {
		parsed, errs := parser.Parse(c.expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		notExact, decided := ceSpecialisedNotExact(parsed, "x", 0)
		if notExact != c.notExact || decided != c.decided {
			t.Errorf("%q: notExact=%v decided=%v, want %v %v", c.expr, notExact, decided, c.notExact, c.decided)
		}
	}
}
