package polynomial

import (
	"ferratica/parser"
	"fmt"
	"strings"
	"testing"
)

func TestEulerSplitEvenImage(t *testing.T) {
	for _, input := range []string{
		"2*D^3*x^4/((b*x^2-d)^2*(c-a*x^2)^2)",
		"(1+x^12)/((a+x^2)^2*(b+x^2)^2)",
		"(a+x^2)^(-3)*(b+x^2)^(-2)",
		"(1+x^2)/(x^4*(a+x^2)^2)",
		"1/((a+x^2)^2*(b+x^2)*(c+x^2)^3)",
	} {
		t.Run(input, func(t *testing.T) {
			e, errs := parser.Parse(input)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			out, ok := integrateEvenRationalSplit(e, "x")
			if !ok {
				t.Fatal("even image declined")
			}
			assertRadicalPullbackDerivative(t, input, out, map[string]float64{"a": 2, "b": 3, "c": 5, "d": 7, "D": 11})
		})
	}
}

func TestEulerSplitParametricFamily(t *testing.T) {
	for _, power := range []int{1, 3, 5} {
		for _, pole := range []int{1, 2, 3} {
			input := fmt.Sprintf("(c+d*x)^(%d/2)*sqrt(a+b*x)/x^%d", power, pole)
			t.Run(input, func(t *testing.T) {
				out, err := IntegrateString(input, "x")
				if err != nil || out == "" || IsNoElementaryAnswerOutput(out) {
					t.Fatalf("%s: %v", out, err)
				}
				for _, params := range []map[string]float64{
					{"a": 2, "b": 3, "c": 5, "d": 7},
					{"a": -1, "b": -2, "c": 3, "d": 4},
					{"a": 3, "b": 2, "c": -2, "d": -3},
				} {
					assertRadicalPullbackDerivative(t, input, out, params)
				}
			})
		}
	}
}

func TestEulerSplitSpecializations(t *testing.T) {
	for _, factors := range [][2]string{{"c+b*x", "a+b*x"}, {"c+x", "a+b*x"}, {"c+d*x", "1+b*x"}} {
		for _, power := range []int{3, 5} {
			input := fmt.Sprintf("(%s)^(%d/2)*sqrt(%s)/x", factors[0], power, factors[1])
			t.Run(input, func(t *testing.T) {
				out, err := IntegrateString(input, "x")
				if err != nil || out == "" || IsNoElementaryAnswerOutput(out) {
					t.Fatalf("%s: %v", out, err)
				}
				assertRadicalPullbackDerivative(t, input, out, map[string]float64{"a": 2, "b": 3, "c": 5, "d": 7})
			})
		}
	}
}

func TestEulerSplitRootChart(t *testing.T) {
	for _, input := range []string{"sqrt((a+b*x)*(c+d*x))/x^2", "sqrt(b*d*x^2+(a*d+b*c)*x+a*c)/x^2"} {
		t.Run(input, func(t *testing.T) {
			e, _ := parser.Parse(input)
			out, ok := tryIntegrateRationalOfSqrtQuadraticSymbolic(e, "x")
			if !ok {
				t.Fatal("root chart declined")
			}
			if strings.Contains(out, "__sA") || strings.Contains(out, "Σ_") {
				t.Fatalf("lost rational root chart: %s", out)
			}
			assertRadicalPullbackDerivative(t, input, out, map[string]float64{"a": 2, "b": 3, "c": 5, "d": 7})
		})
	}
}

func TestEulerSplitPolynomialSquares(t *testing.T) {
	for _, source := range []string{"a*d-b*c", "a+b+c", "a^4+b^2*c-a*c+1"} {
		fb := NewFieldBuilder("x")
		r := buildInBuilder(t, fb, source)
		p := r.Num.Mul(r.Num)
		s, ok := exactEulerPolynomialSquareRoot(p)
		if !ok || !s.Mul(s).Sub(p).IsZero() {
			t.Fatalf("missed square of %s", source)
		}
	}
	for _, source := range []string{"a+b", "a^2+2*a*b+b^2+1", "-a^2"} {
		fb := NewFieldBuilder("x")
		p := buildInBuilder(t, fb, source).Num
		if _, ok := exactEulerPolynomialSquareRoot(p); ok {
			t.Fatalf("accepted nonsquare %s", source)
		}
	}
}

func TestEulerSplitLinearOverRoot(t *testing.T) {
	for _, input := range []string{
		"(m*x+n)/sqrt(a*x^2+b*x+c)",
		"(m*x+n)/sqrt(-a*x^2+b*x+c)",
		"(m*x+n)/sqrt(2*e*x^2+b*x+c)",
	} {
		t.Run(input, func(t *testing.T) {
			e, _ := parser.Parse(input)
			out, ok := tryIntegrateRationalOfSqrtQuadraticSymbolic(e, "x")
			if !ok {
				t.Fatal("linear-over-root reduction declined")
			}
			for _, a := range []float64{2, -2} {
				assertRadicalPullbackDerivative(t, input, out, map[string]float64{"a": a, "b": 3, "c": 5, "m": 7, "n": 11})
			}
		})
	}
}

func TestEulerSplitConstantRelation(t *testing.T) {
	e, _ := parser.Parse("sqrt(b*d)/(1+x^2)")
	fb := newIntegrationServiceBuilder(e, "x", extractSymbolicParams(e, "x"))
	if _, err := fb.BuildNormalized(e); err != nil {
		t.Fatal(err)
	}
	if !fb.Field.UseCanonicalConstantArithmetic() || len(fb.Field.ConstField.AlgebraicConstants) != 1 {
		t.Fatal("missing relative constant field")
	}
	s := fb.Field.ConstField.AlgebraicConstants[0].Rep.Var
	got := buildInBuilder(t, fb, s+"^202-(b*d)^101")
	if !IsZeroInField(got, fb.Field) {
		t.Fatalf("lost minimal-polynomial relation: %s", got)
	}
}

func TestEulerSplitConstantImage(t *testing.T) {
	for _, input := range []string{
		"sqrt(b*d)/(1+x^2)",
		"sqrt(2*e)/(1+x^2)",
		"1/(x+sqrt(a))^2",
		"(sqrt(a)+sqrt(b))/(1+x^2)",
		"sqrt(a)*(1+sqrt(1+sqrt(a)))/(1+x^2)",
	} {
		t.Run(input, func(t *testing.T) {
			out, ok := integrateEulerConstantImage(input, "x")
			if !ok {
				t.Fatal("constant image declined")
			}
			assertRadicalPullbackDerivative(t, input, out, map[string]float64{"a": 2, "b": 3, "d": 7})
		})
	}
}

func TestEulerSplitHermiteReceivesNoAlgebraicGenerator(t *testing.T) {
	calls := 0
	_, ok := integrateEulerConstantImageWith("(1+sqrt(b*d))/(x+sqrt(b*d))^2", "x", func(source, variable string) (string, error) {
		calls++
		e, errs := parser.Parse(source)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		symbols := map[string]bool{}
		collectSymbolNames(e, symbols)
		for name := range symbols {
			if name != "b" && name != "d" && name != "x" {
				t.Fatalf("unreduced constant %q reached rational solver: %s", name, source)
			}
		}
		return "0", nil // only inspecting the exact inputs of the rational solver
	})
	if !ok || calls != 2 {
		t.Fatalf("expected two rational basis coefficients, got %d (%v)", calls, ok)
	}
}
