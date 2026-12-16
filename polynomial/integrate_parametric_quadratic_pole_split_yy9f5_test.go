package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-yy9f5: a parametric quadratic pole beside a radical is presented through one
// of its roots. RUBI 1.2.1.6 line 110, (A+B*x)*sqrt(a+b*x+c*x^2)/(d-f*x^2), ran 11 minutes at
// 1 GB/s in the Euler chart's rational base case without an answer.

func TestQuadraticPoleSplitPlan(t *testing.T) {
	params := []string{"A", "B", "a", "b", "c", "d", "e", "f"}
	accepted := []struct {
		name, expr, pivot, root string
	}{
		{"reported row", "(A+B*x)*(a+b*x+c*x^2)^(1/2)/(d-f*x^2)", "d", "sqrt(d / f)"},
		{"radical in the denominator", "(A+B*x)/((a+b*x+c*x^2)^(1/2)*(d-f*x^2))", "d", "sqrt(d / f)"},
		{"general quadratic pole", "(A+B*x)*sqrt(a+b*x+c*x^2)/(d+e*x+f*x^2)", "d", ""},
		{"even radicand, pole with a linear term", "x*sqrt(a+c*x^2)/(d+e*x+f*x^2)", "d", ""},
		{"pivot in the leading coefficient", "sqrt(a+b*x+c*x^2)/(1+f*x^2)", "f", ""},
		{"pivot in the middle coefficient", "sqrt(a+b*x+c*x^2)/(1+e*x+x^2)", "e", ""},
		{"negative power in the numerator", "sqrt(a+b*x+c*x^2)*(d-f*x^2)^(-1)", "d", "sqrt(d / f)"},
	}
	for _, tc := range accepted {
		t.Run(tc.name, func(t *testing.T) {
			plan, ok := planQuadraticPoleSplit(tc.expr, "x", params)
			if !ok {
				t.Fatalf("no plan for %s", tc.expr)
			}
			if plan.pivot != tc.pivot {
				t.Fatalf("pivot = %s, want %s", plan.pivot, tc.pivot)
			}
			if tc.root != "" && plan.root != tc.root {
				t.Fatalf("root = %s, want %s", plan.root, tc.root)
			}
			rewritten, errs := parser.Parse(plan.rewritten)
			if len(errs) > 0 || rewritten == nil {
				t.Fatalf("rewritten integrand does not parse: %s", plan.rewritten)
			}
			syms := map[string]bool{}
			collectFreeSymbols(rewritten, syms)
			if syms[plan.pivot] || !syms[plan.sym] {
				t.Fatalf("rewritten integrand must mention %s and not %s: %s", plan.sym, plan.pivot, plan.rewritten)
			}
			for _, p := range plan.params {
				if p == plan.pivot {
					t.Fatalf("pivot %s is still a declared parameter: %v", plan.pivot, plan.params)
				}
			}
			// The rewritten integrand has no quadratic pole left for this stage.
			if again, ok := planQuadraticPoleSplit(plan.rewritten, "x", plan.params); ok {
				t.Fatalf("the root presentation is split again: %s", again.rewritten)
			}
		})
	}

	declined := []struct{ name, expr string }{
		{"rational integrand", "(A+B*x)/(d-f*x^2)"},
		{"numeric quadratic", "sqrt(a+b*x+c*x^2)/(1+x^2)"},
		{"quadratic in the numerator", "sqrt(a+b*x+c*x^2)*(d-f*x^2)"},
		{"square discriminant", "sqrt(a+b*x+c*x^2)/(d^2-f^2*x^2)"},
		{"every parameter shared with the radicand", "1/((a+b*x^2)*sqrt(a+b*x+c*x^2))"},
		{"pivot in two coefficients", "sqrt(A+B*x+x^2)/(d+d*x+x^2)"},
		{"quadratic pivot", "sqrt(A+B*x+x^2)/(d^2+x^2)"},
		{"linear radicand", "(a+b*x)^(1/2)/(d-f*x^2)"},
		{"squared pole", "sqrt(a+b*x+c*x^2)/(d+f*x^2)^2"},
		{"pole and radicand both even", "sqrt(a+b*x^2)/(c+d*x^2)"},
		{"a second pole", "sqrt(a+c*x^2)/(x*(d+e*x+f*x^2))"},
		{"pole parameters shared with the radicand", "1/((d+b*x+c*x^2)*sqrt(a+b*x+c*x^2))"},
		{"linear pole only", "sqrt(a+b*x+c*x^2)/(d+e*x)"},
		{"transcendental function", "exp(x)*sqrt(a+b*x+c*x^2)/(d-f*x^2)"},
		{"sum of terms", "sqrt(a+b*x+c*x^2)/(d-f*x^2) + x"},
	}
	for _, tc := range declined {
		t.Run("declines "+tc.name, func(t *testing.T) {
			if plan, ok := planQuadraticPoleSplit(tc.expr, "x", params); ok {
				t.Fatalf("unexpected plan for %s: %s", tc.expr, plan.rewritten)
			}
		})
	}
}

// The pivot solved for must reproduce the factor: with pivot = phi(r) the quadratic vanishes at r.
func TestQuadraticPolePivotVanishesAtRoot(t *testing.T) {
	for _, expr := range []string{"d-f*x^2", "d+e*x+f*x^2", "1+f*x^2", "1+e*x+x^2", "3*d/a+e*x-f*x^2"} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %s", expr)
		}
		p, err := BuildPolyOverField(parsed, "x")
		if err != nil {
			t.Fatalf("build %s: %v", expr, err)
		}
		coeffs := [3]*RationalFunc{polyOverFieldCoeffAt(p, 0), polyOverFieldCoeffAt(p, 1), polyOverFieldCoeffAt(p, 2)}
		solvedAny := false
		for _, pivot := range []string{"d", "e", "f"} {
			split, _, ok := quadraticPolePivot(coeffs, pivot, "r")
			if !ok {
				continue
			}
			solvedAny = true
			r := NewRationalFunc(NewPolyVar("r"), polyOne)
			at := split[0].Add(split[1].Mul(r)).Add(split[2].Mul(r).Mul(r)).Simplify()
			if !at.IsZero() {
				t.Fatalf("%s solved for %s does not vanish at the root: %s", expr, pivot, at)
			}
		}
		if !solvedAny {
			t.Fatalf("no pivot solved for %s", expr)
		}
	}
}

func TestQuadraticPoleSplitIntegratesAndVerifies(t *testing.T) {
	// Parameter sets with both signs: d/f < 0 makes the root imaginary, and the answer must hold
	// there as well (a parametric answer is an identity in the parameters).
	bindSets := []map[string]float64{
		{"g": 1.3, "h": 0.7, "a": 2.1, "b": 0.4, "c": 1.7, "d": 3.3, "k": 0.9, "f": 0.6},
		{"g": -0.8, "h": 1.9, "a": 3.2, "b": -0.5, "c": 2.3, "d": -2.7, "k": 1.1, "f": 1.4},
		{"g": 0.6, "h": -1.2, "a": 4.1, "b": 1.5, "c": 0.9, "d": 1.8, "k": -2.3, "f": -0.7},
	}
	xs := []float64{-0.83, -0.31, 0.27, 0.64, 1.12}
	// The complex-AD verifier binds names case-insensitively, so the RUBI rows are written with
	// g, h, k for A, B, e; TestQuadraticPoleSplitReportedRow runs the row as reported.
	rows := []string{
		"(g+h*x)*(a+b*x+c*x^2)^(1/2)/(d-f*x^2)",
		"(g+h*x)/((a+b*x+c*x^2)^(1/2)*(d-f*x^2))",
		"x*(a+b*x+c*x^2)^(1/2)/(d-f*x^2)",
		"(g+h*x)*(a+b*x+c*x^2)^(1/2)/(d+k*x+f*x^2)",
		"sqrt(a+b*x+c*x^2)/(1+f*x^2)",
	}
	for _, row := range rows {
		t.Run(row, func(t *testing.T) {
			got, err := IntegrateStringWithParams(row, "x", []string{"g", "h", "a", "b", "c", "d", "k", "f"})
			if err != nil {
				t.Fatalf("integrate: %v", err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("no antiderivative: %q", got)
			}
			if strings.Contains(got, "PoleRoot") {
				t.Fatalf("the root symbol leaked into the answer: %s", got)
			}
			for i, binds := range bindSets {
				worst, ok := verifyRenderedAnswerComplex(t, row, got, "x", binds, xs)
				if !ok {
					t.Fatalf("bind set %d: the answer could not be evaluated: %s", i, got)
				}
				if worst > 1e-6 {
					t.Fatalf("bind set %d: derivative differs from the integrand, relative error %.3g: %s", i, worst, got)
				}
			}
		})
	}
}

// The row as RUBI writes it (1.2.1.6 line 110) must be answered, by this stage, in closed form.
func TestQuadraticPoleSplitReportedRow(t *testing.T) {
	const row = "(A+B*x)*(a+b*x+c*x^2)^(1/2)/(d-f*x^2)"
	got, err := IntegrateStringWithParams(row, "x", []string{"A", "B", "a", "b", "c", "d", "f"})
	if err != nil {
		t.Fatalf("integrate: %v", err)
	}
	if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
		t.Fatalf("no antiderivative: %q", got)
	}
	if strings.Contains(got, "PoleRoot") || strings.Contains(got, "Σ") {
		t.Fatalf("want a closed form in sqrt(d/f) without a root sum, got: %s", got)
	}
	if !strings.Contains(got, "sqrt(d/f)") {
		t.Fatalf("the answer does not mention the root sqrt(d/f): %s", got)
	}
}

// A sparse radicand of huge degree must cost its term count in the scope check, not its degree
// (Codex review of PR 320).
func TestQuadraticPoleSplitSparseRadicandScopeCheckIsFast(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"sqrt(1+x^1000000000000)/(d+e*x+f*x^2)", true},
		{"sqrt(1+x^1000000000000)/(d+f*x^2)", false},
		{"sqrt(1+x^1000000000001)/(d+f*x^2)", true},
	} {
		if _, ok := planQuadraticPoleSplit(tc.expr, "x", []string{"d", "e", "f"}); ok != tc.want {
			t.Fatalf("plan(%s) = %v, want %v", tc.expr, ok, tc.want)
		}
	}
}
