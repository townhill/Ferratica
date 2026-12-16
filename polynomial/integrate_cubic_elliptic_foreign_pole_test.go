package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func ceForeignPoleProved(t *testing.T, expr string) bool {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%q: parse: %v", expr, errs)
	}
	return cubicEllipticForeignPoleProvesNoElementaryAntiderivative(parsed, "x")
}

// TestCubicEllipticForeignPoleProves: one linear pole with coefficients foreign to a parametric cubic radicand
// (Ferratica-nk4cr).
func TestCubicEllipticForeignPoleProves(t *testing.T) {
	for _, expr := range []string{
		"1/((d+e*x)*(f+g*x)^(5/2)*sqrt(a+c*x^2))", // RUBI 1.2.1.4, the row of the bead
		"1/((d+e*x)*(f+g*x)^(3/2)*sqrt(a+c*x^2))",
		"1/((d+e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))",
		"sqrt(f+g*x)/((d+e*x)*sqrt(a+c*x^2))",
		"1/((d+e*x)^2*sqrt(f+g*x)*sqrt(a+c*x^2))",
		"1/((d+e*x)*(f+g*x)^(3/2)*sqrt(a+b*x+c*x^2))",
		"(A+B*x)/((d+e*x)*sqrt(f+g*x)*(a+c*x^2)^(3/2))",
		"1/((2+e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", // u rational, v symbolic: p = -2/e is still transcendental
	} {
		if !ceForeignPoleProved(t, expr) {
			t.Errorf("%q: not proved", expr)
		}
	}
}

// TestCubicEllipticForeignPoleDoesNotProve: outside the theorem.
func TestCubicEllipticForeignPoleDoesNotProve(t *testing.T) {
	for _, c := range []struct{ expr, why string }{
		{"1/((a+e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", "the pole shares the symbol a with the radicand"},
		{"1/((d+d*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", "u and v share a symbol: p = -1 is rational"},
		{"1/((1+2*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", "numeric pole"},
		{"1/((e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", "pole at 0: u = 0"},
		{"1/((d+e*x)*(h+k*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", "two poles"},
		{"1/((d+e*x^2)*sqrt(f+g*x)*sqrt(a+c*x^2))", "quadratic pole"},
		{"1/((d+e*x)*sqrt(1+x)*sqrt(1-x^2))", "numeric radicand"},
		{"1/((d+e*x)*sqrt(a+b*x^3))", "symbolic cubic base"},
		{"1/((d+e*x)*sqrt(a+c*x^2))", "radicand of degree 2 (genus 0)"},
		{"1/(sqrt(f+g*x)*sqrt(a+c*x^2))", "no pole: the zero-residue theorem's class"},
		{"1/((d+e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))+1/((d+e*x)*(f+g*x)^(3/2)*sqrt(a+c*x^2))", "two additive terms"},
	} {
		if ceForeignPoleProved(t, c.expr) {
			t.Errorf("%q: proved (%s)", c.expr, c.why)
		}
	}
}

// TestCubicEllipticSpecialisedForeignPole: the numeric reduction sees a residue (Pi term), declines a pole on a
// branch point, and still decides a pole factor whose residue vanishes.
func TestCubicEllipticSpecialisedForeignPole(t *testing.T) {
	for _, c := range []struct {
		expr              string
		notExact, decided bool
	}{
		{"1/((x-5)*sqrt(2*x)*sqrt(-1+x^2))", true, true},
		{"1/((x-5)^2*sqrt(2*x)*sqrt(-1+x^2))", true, true},
		{"1/((x-1)*sqrt(2*x)*sqrt(-4+x^2))", true, true},
		{"1/((x-2)*sqrt(2*x)*sqrt(-4+x^2))", false, false}, // the pole is a root of the radicand
		{"1/(sqrt(2*x)*sqrt(-1+x^2))", false, false},       // no pole factor: the other theorem
	} {
		parsed, errs := parser.Parse(c.expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		notExact, decided := ceSpecialisedNotExact(parsed, "x", 1)
		if notExact != c.notExact || decided != c.decided {
			t.Errorf("%q: notExact=%v decided=%v, want %v %v", c.expr, notExact, decided, c.notExact, c.decided)
		}
	}
}

// TestCubicEllipticForeignPolePipelineAnswers: the full pipeline answers the family with certified Legendre
// integrals before the affine descent (whose image core ran past ten minutes on the first row), and a tampered
// answer is refuted.
func TestCubicEllipticForeignPolePipelineAnswers(t *testing.T) {
	for _, c := range []b21dCase{
		{"1/((d+e*x)*(f+g*x)^(5/2)*sqrt(a+c*x^2))", []string{"a", "c", "d", "e", "f", "g"}},
		{"1/((d+e*x)*(f+g*x)^(3/2)*sqrt(a+c*x^2))", []string{"a", "c", "d", "e", "f", "g"}},
		{"1/((d+e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", []string{"a", "c", "d", "e", "f", "g"}},
	} {
		start := time.Now()
		res := b21dIntegrate(t, c)
		if !qebHasLegendre(res) {
			t.Errorf("%q: no Legendre integral in %.200s", c.expr, res)
		}
		if verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+res+")", "x").Certifies() {
			t.Errorf("%q: tampered answer was certified", c.expr)
		}
		t.Logf("%q: %v", c.expr, time.Since(start))
	}
}

// TestCubicEllipticForeignPolePreCoreGuards: outermost requests with heuristics only.
func TestCubicEllipticForeignPolePreCoreGuards(t *testing.T) {
	expr, params := "1/((d+e*x)*sqrt(f+g*x)*sqrt(a+c*x^2))", []string{"a", "c", "d", "e", "f", "g"}
	if _, ok := cubicEllipticForeignPolePreCoreOutcome(expr, "x", &IntegrateOptions{Params: params, AllowHeuristics: true, nestedWork: true}, nil); ok {
		t.Fatal("answered a nested request")
	}
	if _, ok := cubicEllipticForeignPolePreCoreOutcome(expr, "x", &IntegrateOptions{Params: params}, nil); ok {
		t.Fatal("answered with heuristics off")
	}
}

// TestCubicEllipticForeignPolePreCoreFallsBackToLinearRadical: where the theorem proves the integrand non-elementary
// and the cubic route declines, the linear-radical elliptic route answers under the same license, before the descent
// and the exact core (Ferratica-5v9xh). RUBI 1.2.1.3 :914 is the first row: the cubic route reaches its work
// limit there, and the same route's answer used to arrive only at the end of the chain, 27 s later, with the reason
// naming the earlier failure. The other rows are the family; a certified Legendre answer is required of them.
func TestCubicEllipticForeignPolePreCoreFallsBackToLinearRadical(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f", "g"}
	for i, expr := range []string{
		"1/((d+e*x)^3*sqrt(f+g*x)*sqrt(a+b*x+c*x^2))", // RUBI 1.2.1.3 Special :914
		"1/((d+e*x)^2*sqrt(f+g*x)*sqrt(a+b*x+c*x^2))",
		"1/((d+e*x)*sqrt(f+g*x)*sqrt(a+b*x+c*x^2))",
	} {
		start := time.Now()
		out, err := integrateStringOutcome(expr, "x", params, AlgebraicLogDisplayExplicit)
		if err != nil || out == nil || out.Certificate == nil {
			t.Errorf("%q: no outcome: %v", expr, err)
			continue
		}
		t.Logf("%q: %s in %v", expr, out.Certificate.Method, time.Since(start))
		if i == 0 && (out.Certificate.Method != "linear-radical-elliptic" ||
			strings.Contains(out.Certificate.Reason, "Earlier routes returned")) {
			t.Errorf("%q: want the linear-radical route before the core, got %q (%s)", expr, out.Certificate.Method, out.Certificate.Reason)
		}
		if !qebHasLegendre(out.Formatted) {
			t.Errorf("%q: no Legendre integral in %.200s", expr, out.Formatted)
		}
		if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+out.Formatted+")", "x").Certifies() {
			t.Errorf("%q: tampered answer was certified", expr)
		}
	}
}
