package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-ogv1n: quadratics with one common axis are all made even by x = u + mu.
// RUBI 1.2.1.5 1/((d+b*x+c*x^2)^4*sqrt(a+b*x+c*x^2)) and
// 1/((a*e+b*e*x+b*f*x^2)^2*sqrt(d+e*x+f*x^2)) were undecided after 40 s and 6 s.

func TestCoaxialQuadraticDescentShape(t *testing.T) {
	for _, tc := range []struct {
		name, expr string
		want       bool
	}{
		{"reported row, fourth power", "1/((d+b*x+c*x^2)^4*sqrt(a+b*x+c*x^2))", true},
		{"reported row, scaled pole", "1/((a*k+b*k*x+b*f*x^2)^2*sqrt(d+k*x+f*x^2))", true},
		{"first power pole", "1/((d+b*x+c*x^2)*sqrt(a+b*x+c*x^2))", true},
		{"quadratic in the numerator only", "(d+b*x+c*x^2)/sqrt(a+b*x+c*x^2)", false},
		{"two radicals, no integer pole", "1/((d+b*x+c*x^2)^(3/2)*sqrt(a+b*x+c*x^2))", false},
		{"radical in the numerator", "sqrt(a+b*x+c*x^2)/(d+b*x+c*x^2)^2", true},
		{"negative literal power", "(d+b*x+c*x^2)^(-2)*(a+b*x+c*x^2)^(3/2)", true},
		{"linear factor on the axis", "(b+2*c*x)/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))", true},
		{"numeric axis, parametric constants", "1/((d+2*x+x^2)^2*sqrt(a+2*x+x^2))", true},
		{"different axes", "1/((d+b*x+c*x^2)^2*sqrt(a+k*x+c*x^2))", false},
		{"axis shared only up to the leading coefficient", "1/((d+b*x+f*x^2)^2*sqrt(a+b*x+c*x^2))", false},
		{"already even", "1/((d+c*x^2)^2*sqrt(a+c*x^2))", false},
		{"one quadratic only", "1/sqrt(a+b*x+c*x^2)", false},
		{"no radical", "1/((d+b*x+c*x^2)^2*(a+b*x+c*x^2))", false},
		{"linear factor off the axis", "x/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))", false},
		{"parameter-free", "1/((3+2*x+x^2)^2*sqrt(5+2*x+x^2))", false},
		{"sum of terms", "1/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2)) + x", false},
		{"transcendental factor", "exp(x)/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))", false},
		{"cubic factor", "(1+x^3)/((d+b*x+c*x^2)*sqrt(a+b*x+c*x^2))", false},
		{"radical of a linear factor", "sqrt(b+2*c*x)/((d+b*x+c*x^2)*sqrt(a+b*x+c*x^2))", false},
		{"sparse factor of huge degree", "(1+x^1000000000000)/((d+b*x+c*x^2)*sqrt(a+b*x+c*x^2))", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %s: %v", tc.expr, errs)
			}
			if got := coaxialQuadraticDescentShape(parsed, "x"); got != tc.want {
				t.Fatalf("shape(%s) = %v, want %v", tc.expr, got, tc.want)
			}
		})
	}
}

// Every image of the candidate is even, and equal coefficient values share their symbol.
func TestCoaxialQuadraticDescentImagesAreEven(t *testing.T) {
	parsed, errs := parser.Parse("1/((d+b*x+c*x^2)^4*sqrt(a+b*x+c*x^2))")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	rads, cand, ok := coaxialQuadraticDescent(parsed, "x", "u")
	if !ok || len(rads) != 2 || !cand.coaxial || !cand.lambda.IsOne() {
		t.Fatalf("no coaxial candidate: ok=%v rads=%d", ok, len(rads))
	}
	p2, p1 := polyOverFieldCoeffAt(rads[0].poly, 2), polyOverFieldCoeffAt(rads[0].poly, 1)
	if at := cand.mu.Mul(p2).Mul(NewRationalConst(big.NewRat(2, 1))).Add(p1).Simplify(); !at.IsZero() {
		t.Fatalf("mu = %s is not the vertex -b/(2*c)", cand.mu)
	}
	for i, img := range cand.images {
		if c1 := polyOverFieldCoeffAt(img, 1); c1 != nil && !c1.Simplify().IsZero() {
			t.Fatalf("image %d keeps a linear term: %s", i, img)
		}
		back := composePolyOverFieldAffine(img, NewRationalOne(), cand.mu.Neg(), "x")
		if diff := back.Sub(rads[i].poly); !normalizePolyOverFieldInput(diff).IsZero() {
			t.Fatalf("image %d does not compose back to its quadratic: %s", i, diff)
		}
	}
}

func TestCoaxialQuadraticDescentIntegratesAndVerifies(t *testing.T) {
	// Bindings with a-d, the discriminants and c of both signs: the answer is an identity in the
	// parameters, and its square roots of constants must hold on every side.
	bindSets := []map[string]float64{
		{"a": 2.1, "b": 0.4, "c": 1.7, "d": 3.3, "k": 0.9, "f": 0.6},
		{"a": 3.2, "b": -0.5, "c": 2.3, "d": 0.7, "k": 1.1, "f": 1.4},
		{"a": 4.1, "b": 1.5, "c": 0.9, "d": -1.8, "k": -2.3, "f": 0.7},
	}
	xs := []float64{-0.83, -0.31, 0.27, 0.64, 1.12}
	params := []string{"a", "b", "c", "d", "k", "f"}
	for _, row := range []string{
		"1/((d+b*x+c*x^2)^4*sqrt(a+b*x+c*x^2))",
		"1/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))",
		"1/((d+b*x+c*x^2)*sqrt(a+b*x+c*x^2))",
		"1/((a*k+b*k*x+b*f*x^2)^2*sqrt(d+k*x+f*x^2))",
		"1/((a+b*x+b*f*x^2/k)*sqrt(d+k*x+f*x^2))",
		"sqrt(a+b*x+c*x^2)/(d+b*x+c*x^2)^2",
		"1/((d+b*x+c*x^2)^2*(a+b*x+c*x^2)^(3/2))",
		"1/((d+2*x+x^2)^2*sqrt(a+2*x+x^2))",
	} {
		t.Run(row, func(t *testing.T) {
			got, err := IntegrateStringWithParams(row, "x", params)
			if err != nil {
				t.Fatalf("integrate: %v", err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" || strings.Contains(got, "Undecided") {
				t.Fatalf("no antiderivative: %q", got)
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

// The rows as RUBI writes them (parameter e included) are answered, without the fresh symbols.
func TestCoaxialQuadraticDescentReportedRows(t *testing.T) {
	for _, row := range []string{
		"1/((d+b*x+c*x^2)^4*sqrt(a+b*x+c*x^2))",
		"1/((a*e+b*e*x+b*f*x^2)^2*sqrt(d+e*x+f*x^2))",
	} {
		got, err := IntegrateStringWithParams(row, "x", []string{"a", "b", "c", "d", "e", "f"})
		if err != nil {
			t.Fatalf("integrate %s: %v", row, err)
		}
		if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" || strings.Contains(got, "Undecided") {
			t.Fatalf("no antiderivative for %s: %q", row, got)
		}
		syms := map[string]bool{}
		if parsed, errs := parser.Parse(got); len(errs) == 0 && parsed != nil {
			collectFreeSymbols(parsed, syms)
		}
		for s := range syms {
			if strings.HasPrefix(s, "K") {
				t.Fatalf("a compression symbol leaked into the answer for %s: %s", row, s)
			}
		}
	}
}
