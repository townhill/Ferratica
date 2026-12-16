package polynomial

import (
	"fmt"
	"testing"

	"ferratica/parser"
)

var affineRadicalParameterFieldCases = []string{
	"1/((a+b*x)^4*(c+d*x)^(3/2))",
	"1/(sqrt((-b+b*c)/d+b*x)*sqrt(c+d*x))",
	"1/(sqrt((b-b*c)/d+b*x)*sqrt(c-d*x))",
}

func TestAffineRadicalParameterFieldFamilies(t *testing.T) {
	inputs := []string{
		"x*sqrt(a+b*x)*sqrt(c+d*x)",
		"(1+x)/(sqrt(a/b+c*x/d)*sqrt(e/f+g*x/h))",
		"sqrt(a/b+c*x/d)/(e/f+g*x/h)^(3/2)",
		"(a/b+c*x/d)^(1/3)/(e/f+g*x/h)^(4/3)",
		"(a/b+c*x/d)^(1/4)/(e/f+g*x/h)^(5/4)",
		"1/((a+b*x)^3*(c/d+x)^(3/2))",
		"1/((a+b*x)^3*(c+d*x)^(-1/2))",
		"(1+x^3)/((a+b*x)^3*(c+d*x)^(5/2))",
	}
	for n := 1; n <= 6; n++ {
		inputs = append(inputs, fmt.Sprintf("1/((a+b*x)^%d*(c+d*x)^(3/2))", n))
	}
	params := map[string]float64{"a": 2, "b": 3, "c": 1, "d": -2, "e": 4, "f": 3, "g": -2, "h": 7}
	for _, input := range inputs {
		t.Run(input, func(t *testing.T) {
			answer, err := IntegrateString(input, "x", NoOpTracer{})
			if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("%s, %v", answer, err)
			}
			assertRadicalPullbackDerivative(t, input, answer, params)
		})
	}
}

func TestAffineCoefficientFieldRejectsVariableDenominators(t *testing.T) {
	for _, input := range []string{"(a+b*x)/(c+d*x)", "a+sin(x)", "a+x^2", "a+x*exp(x)"} {
		parsed, errs := parser.Parse(input)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		if a, b, ok := affineCoeffStringsFromExpr(parsed, "x"); ok {
			t.Fatalf("claimed affine: %s -> (%s)+(%s)*x", input, a, b)
		}
	}
}

func TestAffineRadicalParameterFieldReported(t *testing.T) {
	for i, input := range affineRadicalParameterFieldCases {
		t.Run(input, func(t *testing.T) {
			parsed, errs := parser.Parse(input)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			route := tryIntegrateTwoAffinePowerMobiusSymbolic
			if i == 0 {
				route = tryIntegrateRationalOfSqrtLinearSymbolic
			}
			direct, ok := route(parsed, "x")
			if !ok {
				t.Fatal("general rationalization declined")
			}
			t.Log(direct)
			answer, err := IntegrateString(input, "x", NoOpTracer{})
			if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("public route: %s, %v", answer, err)
			}
			for _, params := range []map[string]float64{
				{"a": 2, "b": 3, "c": 5, "d": 7},
				{"a": -1, "b": -2, "c": 3, "d": 4},
				{"a": 3, "b": 2, "c": -2, "d": -3},
			} {
				assertRadicalPullbackDerivative(t, input, direct, params)
				assertRadicalPullbackDerivative(t, input, answer, params)
			}
		})
	}
}
