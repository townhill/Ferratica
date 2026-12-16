package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func init() {
	BLRegisterSubprocCase("symbolic-quadratic-origin-pole", func(t *testing.T) {
		input := "(a+b*x^2)^(9/2)/x^22"
		start := time.Now()
		outcome, err := IntegrateExpr(input, "x", nil)
		if err != nil || outcome == nil || outcome.Certificate == nil || outcome.Certificate.Method != "symbolic-quadratic-laurent-hermite-reduction" {
			t.Fatalf("missing direct reduction: %+v, %v", outcome, err)
		}
		answer := outcome.Formatted
		if strings.Contains(answer, "atan") || strings.Contains(answer, "arctan") || strings.Contains(answer, "log") {
			t.Fatalf("even origin poles must reduce to an algebraic primitive: %s", answer)
		}
		t.Logf("%v, %d output bytes", time.Since(start), len(answer))
		for _, params := range []map[string]float64{{"a": 2, "b": 3}, {"a": -3, "b": -2}, {"a": 5, "b": -2}} {
			assertRadicalPullbackDerivative(t, input, answer, params)
		}
	})
}

func TestSymbolicQuadraticLaurentReported(t *testing.T) {
	BLRunBounded(t, "symbolic-quadratic-origin-pole", 30*time.Second)
}

func TestSymbolicQuadraticLaurentFamilies(t *testing.T) {
	inputs := []string{
		"(1+x+x^4)*(a+b*x^2)^(3/2)/x^7",
		"sqrt(a+b*x^2)/x",
		"1/(x^4*sqrt(a+b*x^2))",
		"(e+f*x^2)^(5/2)/x^9",
	}
	for _, numerator := range []int{1, 3, 9, 13} {
		for _, pole := range []int{2, 7, 22, 23} {
			inputs = append(inputs, fmt.Sprintf("(a+b*x^2)^(%d/2)/x^%d", numerator, pole))
		}
	}
	for _, input := range inputs {
		t.Run(input, func(t *testing.T) {
			expr, _ := parser.Parse(input)
			answer, ok := tryIntegrateSymbolicQuadraticLaurent(expr, "x")
			if !ok {
				t.Fatal("Laurent reduction declined")
			}
			for _, params := range []map[string]float64{
				{"a": 2, "b": 3, "e": 3, "f": 4},
				{"a": -3, "b": -2, "e": -2, "f": -3},
			} {
				assertRadicalPullbackDerivative(t, input, answer, params)
			}
		})
	}
}
