package polynomial

import (
	"testing"
)

func TestLogInverseTrigPullbackFamilies(t *testing.T) {
	for _, input := range []string{
		"b/((a+b*x)*sqrt(c^2-log(a+b*x)^2))",
		"2*x/((1+x^2)*log(1+x^2)*sqrt(a+log(1+x^2)^2))",
		"(1+log(x)^2)/(x*sqrt(2+log(x)^2))",
		"1/(x*ln(x)*sqrt(a+ln(x)^2))",
		"1/(x*sqrt(a+b*log(x)+log(x)^2))",
		"arcsin(sqrt((a+b*x)/(c+d*x)))",
		"-x*arccos(sqrt((-a+x)/(a+x)))",
		"arcsin(sqrt((a/b+x)/(c/d+x)))",
		"arcsin(sqrt(a/(b+x)))",
		"arccos(sqrt((a+x)/b))",
		"arcsin(sqrt((a+b*x)/(c+d*x)))/(h+x)^2",
		"x^2*arcsin(sqrt((-a+x)/(a+x)))",
		"1/(x*sqrt(__logu^2-log(x)^2))",
	} {
		t.Run(input, func(t *testing.T) {
			answer, err := IntegrateString(input, "x", NoOpTracer{})
			if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("%s: %v", answer, err)
			}
			t.Log(answer)
			for _, params := range []map[string]float64{
				{"a": 2, "b": 3, "c": 5, "d": 7, "h": 4, "__logu": 3},
				{"a": -3, "b": 2, "c": -2, "d": 1, "h": -4, "__logu": -2},
			} {
				assertRadicalPullbackDerivative(t, input, answer, params)
			}
		})
	}
}

func TestLogPullbackDeclinesResidualBaseDependence(t *testing.T) {
	for _, input := range []string{"1/sqrt(a^2-log(x)^2)", "1/(x*sqrt(a^2+x*log(x)^2))", "exp(x)*log(x)"} {
		e, _ := parseStandaloneExpr(input)
		if p, ok := tryIntegrateLogAlgebraicPullback(e, "x"); ok {
			t.Fatalf("residual x accepted: %s -> %s", input, p)
		}
	}
}

func TestLogInverseTrigPullbackReported(t *testing.T) {
	for _, input := range []string{
		"1/(x*sqrt(a^2-log(x)^2))",
		"1/(x*log(x)*sqrt(a^2+log(x)^2))",
		"1/(x*log(x)*sqrt(-a^2+log(x)^2))",
		"arcsin(sqrt((-a+x)/(a+x)))",
	} {
		t.Run(input, func(t *testing.T) {
			answer, err := IntegrateString(input, "x", NoOpTracer{})
			if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("%s: %v", answer, err)
			}
			t.Log(answer)
			for _, a := range []float64{2, -3, 0.7} {
				assertRadicalPullbackDerivative(t, input, answer, map[string]float64{"a": a})
			}
		})
	}
}
