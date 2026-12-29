package polynomial

// Ferratica-hei75: arctan(u) + arccot(u) is π/2 only where u > 0. Under the repo's convention
// arccot(u) = arctan(1/u) (NIST Handbook 4.23.9; user decision 2026-11-07) it is −π/2 where u < 0, so the
// rewrite to π/2 answered arctan(x) + arccot(x) with π/2*x, wrong for every x < 0. The pair now keeps the
// locally constant sum; arcsin/arccos and arcsec/arccsc, whose sums are π/2 everywhere, keep the rewrite.

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// TestArctanArccotPairRightOnBothSidesHei75 integrates the family end to end and checks each answer on the
// real line at points where the argument is negative and where it is positive.
func TestArctanArccotPairRightOnBothSidesHei75(t *testing.T) {
	for _, c := range []struct {
		integrand string
		xs        []float64 // both signs of the arctan/arccot argument, never 0
	}{
		{"arctan(x)+arccot(x)", []float64{-3.3, -1.7, -0.8, 0.6, 1.4, 2.9}},
		{"arccot(x)+arctan(x)", []float64{-3.3, -0.8, 0.6, 2.9}},
		{"arccot(x)-arctan(x)", []float64{-3.3, -1.7, -0.8, 0.6, 1.4, 2.9}},
		{"x*(arctan(x)+arccot(x))", []float64{-3.3, -0.8, 0.6, 2.9}},
		{"arctan(2*x+1)+arccot(2*x+1)", []float64{-3.3, -1.7, -0.8, 0.6, 1.4}},
		{"3*arctan(x)-arccot(x)", []float64{-2.2, -0.7, 0.9, 2.4}},
	} {
		got, err := IntegrateString(c.integrand, "x")
		if err != nil {
			t.Errorf("%s: %v", c.integrand, err)
			continue
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Errorf("%s: no answer: %s", c.integrand, got)
			continue
		}
		bad, _ := lowhxRealLineMismatches(t, c.integrand, got, c.xs)
		if len(bad) > 0 {
			t.Errorf("%s -> %s is wrong on the real line:\n  %s", c.integrand, got, strings.Join(bad, "\n  "))
		}
	}
}

// TestArctanArccotRewriteKeepsTheSumHei75: the string rewrite folds arcsin+arccos and arcsec+arccsc to π/2
// but leaves the arctan/arccot pair (sum, difference, product) alone.
func TestArctanArccotRewriteKeepsTheSumHei75(t *testing.T) {
	for _, c := range []struct {
		in       string
		folds    bool
		wantText string
	}{
		{"arcsin(x)+arccos(x)", true, "π"},
		{"arcsec(x)+arccsc(x)", true, "π"},
		{"arctan(x)+arccot(x)", false, "arccot"},
		{"arctan(x)-arccot(x)", false, "arccot"},
		{"arctan(x)*arccot(x)", false, "arccot"},
		{"atan(x)+acot(x)", false, "acot"},
	} {
		e, errs := parser.Parse(c.in)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", c.in, errs)
		}
		out := ast.Format(rewriteInverseTrigCofunctionIdentities(e))
		if !strings.Contains(out, c.wantText) {
			t.Errorf("%s rewrote to %s, want it to contain %q", c.in, out, c.wantText)
		}
		if folded := !strings.Contains(out, "arc") && !strings.Contains(out, "acot"); folded != c.folds {
			t.Errorf("%s rewrote to %s: folded=%v, want %v", c.in, out, folded, c.folds)
		}
	}
}

// TestArctanArccotPiHalfAnswerRefutedHei75 is the tamper control: the old answer is wrong for x < 0 and
// the final refuter says so, while the answer with the locally constant sum is not refuted.
func TestArctanArccotPiHalfAnswerRefutedHei75(t *testing.T) {
	if refuted, _ := preExactIndependentRefutation("arctan(x)+arccot(x)", "π/2*x", "x", nil); !refuted {
		t.Errorf("π/2*x for arctan(x)+arccot(x) is wrong for x < 0 and must be refuted")
	}
	if refuted, why := preExactIndependentRefutation("arctan(x)+arccot(x)", "x*(arctan(x) + arccot(x))", "x", nil); refuted {
		t.Errorf("x*(arctan(x) + arccot(x)) is right and must not be refuted: %s", why)
	}
	bad, _ := lowhxRealLineMismatches(t, "arctan(x)+arccot(x)", "pi/2*x", []float64{-1.5, 1.5})
	if len(bad) != 1 {
		t.Errorf("π/2*x should be wrong at x = -1.5 only, got %v", bad)
	}
}
