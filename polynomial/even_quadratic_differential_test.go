package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func init() {
	BLRegisterSubprocCase("even-quadratic-differential", checkEvenQuadraticDifferential)
}

func TestEvenQuadraticDifferential(t *testing.T) {
	BLRunBounded(t, "even-quadratic-differential", 90*time.Second)
}

func checkEvenQuadraticDifferential(t *testing.T) {
	input := "(a+b*x^2)^(5/2)/(c+d*x^2)^5"
	start := time.Now()
	out, err := IntegrateExpr(input, "x", nil)
	if err != nil || out == nil || out.Certificate == nil || out.Certificate.Method != "even-quadratic-differential-descent" {
		t.Fatalf("reported integral did not use differential descent: %v, %v", out, err)
	}
	t.Logf("reported integral: %s", time.Since(start))
	check := func(input, answer string) {
		t.Helper()
		if strings.Contains(answer, "__conic") || answer == "" {
			t.Fatalf("invalid output: %s", answer)
		}
		for _, params := range []map[string]float64{
			{"a": 2, "b": 3, "c": 5, "d": 11},
			{"a": 2, "b": 3, "c": 5, "d": -2},
			{"a": -3, "b": -2, "c": -2, "d": -3},
		} {
			assertRadicalPullbackDerivative(t, input, answer, params)
		}
	}
	check(input, out.Formatted)
	for m := 2; m <= 7; m++ {
		for k := 0; k <= m-2; k++ {
			input := fmt.Sprintf("(a+b*x^2)^(%d/2)/(c+d*x^2)^%d", 2*k+1, m)
			expr, errs := parser.Parse(input)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			answer, ok := tryIntegrateEvenQuadraticDifferential(expr, "x")
			if !ok {
				t.Fatalf("descent declined %s", input)
			}
			check(input, answer)
		}
	}
	for _, input := range []string{
		"(1+x^2)*(a+b*x^2)^(3/2)/(c+d*x^2)^5",
		"(a+b*x^2)^2*sqrt(a+b*x^2)/(c+d*x^2)^5",
	} {
		expr, _ := parser.Parse(input)
		answer, ok := tryIntegrateEvenQuadraticDifferential(expr, "x")
		if !ok {
			t.Fatalf("descent declined %s", input)
		}
		check(input, answer)
	}
}

func TestEvenQuadraticDifferentialDeclinesNonInvariantForms(t *testing.T) {
	for _, input := range []string{
		"x*sqrt(a+b*x^2)/(c+d*x^2)^5",
		"(1+sqrt(a+b*x^2))/(c+d*x^2)^5",
		"sqrt(a+x+b*x^2)/(c+d*x^2)^5",
	} {
		expr, _ := parser.Parse(input)
		if result, ok := tryIntegrateEvenQuadraticDifferential(expr, "x"); ok {
			t.Fatalf("accepted non-invariant %s: %s", input, result)
		}
	}
}
