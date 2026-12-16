package polynomial

import (
	"fmt"
	"testing"
	"time"

	"ferratica/parser"
)

func init() {
	BLRegisterSubprocCase("symbolic-repeated-radical-poles", checkSymbolicRepeatedRadicalPoles)
}

func TestSymbolicRepeatedRadicalPolesReported(t *testing.T) {
	BLRunBounded(t, "symbolic-repeated-radical-poles", 60*time.Second)
}

func checkSymbolicRepeatedRadicalPoles(t *testing.T) {
	for _, input := range []string{
		"(A+B*x+C*x^2)*sqrt(c+d*x)/((a+b*x)^4*sqrt(e+f*x))",
		"x^7*(A+B*x+C*x^2)/(a+b*x^2)^(9/2)",
	} {
		start := time.Now()
		answer, err := IntegrateString(input, "x", NoOpTracer{})
		if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
			t.Fatalf("%s: %s, %v", input, answer, err)
		}
		t.Logf("%s: %v, %d output bytes", input, time.Since(start), len(answer))
		for _, params := range []map[string]float64{
			{"a": 2, "b": 3, "c": 5, "d": -2, "e": 4, "f": 3},
			{"a": -3, "b": -2, "c": -2, "d": -3, "e": 1, "f": 2},
		} {
			assertRadicalPullbackDerivative(t, input, answer, params)
		}
	}
}

func TestSymbolicRepeatedRadicalPoleFamilies(t *testing.T) {
	for m := 1; m <= 6; m++ {
		for _, input := range []string{
			fmt.Sprintf("(1+x^3)*sqrt(c+d*x)/((a+b*x)^%d*sqrt(e+f*x))", m),
			fmt.Sprintf("(1+x^2)/(sqrt(a+b*x)*sqrt(c+d*x)*(a+b*x)^%d)", m),
			fmt.Sprintf("(1+x^2)/(sqrt(a+b*x)*sqrt(c+d*x)*(c+d*x)^%d)", m),
			fmt.Sprintf("(1+x+x^4)/(a+b*x^2)^(%d/2)", 2*m+1),
			fmt.Sprintf("(x^7+x^8+x^9)/(a+b*x^2)^(%d/2)", 2*m+1),
		} {
			t.Run(input, func(t *testing.T) {
				expr, errs := parser.Parse(input)
				if len(errs) != 0 {
					t.Fatal(errs)
				}
				answer, ok := tryIntegrateSymbolicQuadraticBranchPole(expr, "x")
				if !ok {
					answer, ok = tryIntegrateAffineProductPoleSymbolic(expr, "x")
				}
				if !ok {
					t.Fatal("direct Hermite reduction declined")
				}
				for _, params := range []map[string]float64{
					{"a": 2, "b": 3, "c": 5, "d": -2, "e": 4, "f": 3},
					{"a": -3, "b": -2, "c": -2, "d": -3, "e": 1, "f": 2},
				} {
					assertRadicalPullbackDerivative(t, input, answer, params)
				}
			})
		}
	}
}

func TestSymbolicQuadraticBranchPoleCoefficientField(t *testing.T) {
	for _, input := range []string{
		"(1+x^8)/(c*(a-b^2*x^2)^(9/2))",
		"(1+x+x^9)*(a/b+c*x^2/d)^(-9/2)",
	} {
		expr, _ := parser.Parse(input)
		answer, ok := tryIntegrateSymbolicQuadraticBranchPole(expr, "x")
		if !ok {
			t.Fatalf("declined %s", input)
		}
		assertRadicalPullbackDerivative(t, input, answer, map[string]float64{"a": 3, "b": 2, "c": -2, "d": -3})
	}
}
