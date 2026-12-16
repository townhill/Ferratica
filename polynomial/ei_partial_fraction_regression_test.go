package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func TestEiPartialFraction_SplitLinearDenominators(t *testing.T) {
	cases := []string{
		"e^(2*x)/(x-1)",
		"e^(2*x)/(-1+x)",
		"exp(3*x)/(2*x+1)",
		"e^(2*x)/(2-3*x+x^2)",
		"exp(3*x)/((x-1)*(x+2))",
		"(x+1)*exp(-x)/(x^2-1)",
		"exp(2*x)/((2*x+1)*(3*x-4))",
		"exp(a*x)/((b*x+c)*(d*x+e))",
		"(x+1)*exp(a*x)/((b*x+c)*(d*x+e))",
	}

	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 3*time.Second)
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want Ei partial-fraction primitive", expr, got)
			}
			if !strings.Contains(got, "Ei(") {
				t.Fatalf("IntegrateString(%q) = %q, want Ei terms", expr, got)
			}
		})
	}
}

func TestEiPartialFraction_UserApostolCaseShape(t *testing.T) {
	got := integrateOrTimeout(t, "e^(2*x)/(2-3*x+x^2)", "x", 3*time.Second)
	for _, want := range []string{"Ei(", "x - 1", "x - 2", "exp(2)", "exp(4)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("result %q missing expected theorem fragment %q", got, want)
		}
	}
}

func TestEiPartialFraction_SingleShiftedLinearDenominator(t *testing.T) {
	got := integrateOrTimeout(t, "e^(2*t)/(-1+t)", "t", 3*time.Second)
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString returned non-elementary for shifted simple pole: %q", got)
	}
	for _, want := range []string{"Ei(", "exp(2)", "t - 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("result %q missing expected simple-pole Ei fragment %q", got, want)
		}
	}
}

func TestEiPartialFraction_RepeatedAffinePoles(t *testing.T) {
	cases := []string{
		"a^x*x/(1+b*x)^2",
		"a^x/(1+b*x)^2",
		"exp(2*x)/(x-1)^2",
		"exp(2*x)/(x-1)^3",
		"exp(2*x)*(x^3+1)/(x-1)^2",
		"exp(a*x)*(x+1)/((b*x+c)^2*(d*x+2))",
		"exp(2*x)/(x^2-2*x+1)",
	}

	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 5*time.Second)
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want repeated-pole Ei primitive", expr, got)
			}
			if !strings.Contains(got, "Ei(") {
				t.Fatalf("IntegrateString(%q) = %q, want Ei contribution", expr, got)
			}
			if !verifyEiPrimitiveAfterSymbolicDifferentiation(t, expr, got, "x") {
				t.Fatalf("primitive failed differentiated numeric checks: expr=%q got=%q", expr, got)
			}
		})
	}
}

// The production route already proves the rational partial-fraction identity
// exactly before formatting. For the rendered Ei expression, differentiate
// symbolically first (which removes Ei), then evaluate the resulting elementary
// expression. Finite-differencing the rendered primitive itself is not suitable:
// the numeric evaluator intentionally does not implement Ei.
func verifyEiPrimitiveAfterSymbolicDifferentiation(t *testing.T, integrand, primitive, variable string) bool {
	t.Helper()
	derivative, err := DifferentiateString(primitive, variable)
	if err != nil || strings.TrimSpace(derivative) == "" {
		t.Logf("DifferentiateString failed: derivative=%q err=%v", derivative, err)
		return false
	}
	dAST, dErrs := parser.Parse(derivative)
	iAST, iErrs := parser.Parse(integrand)
	if len(dErrs) > 0 || len(iErrs) > 0 || dAST == nil || iAST == nil {
		t.Logf("parse failed: derivative errors=%v integrand errors=%v", dErrs, iErrs)
		return false
	}
	constants := map[string]float64{"a": 1.3, "b": 0.9, "c": 2.1, "d": 1.7}
	checked := 0
	for _, x0 := range []float64{-0.4, 0.35, 1.2} {
		bindings := make(map[string]float64, len(constants)+1)
		for name, value := range constants {
			bindings[name] = value
		}
		bindings[variable] = x0
		got, gotErr := evalNumericExprFloat64(dAST, bindings)
		want, wantErr := evalNumericExprFloat64(iAST, bindings)
		if gotErr != nil || wantErr != nil || math.IsNaN(got) || math.IsNaN(want) || math.IsInf(got, 0) || math.IsInf(want, 0) {
			continue
		}
		// DifferentiateString expands the fully symbolic multi-pole case into a
		// high-degree rational expression before float64 evaluation. The exact
		// production certificate is primary; this looser check only guards the
		// rendered recurrence against an assembly/sign regression.
		if math.Abs(got-want) > 1e-5*(1+math.Abs(want)) {
			t.Logf("derivative mismatch at %s=%g: got=%g want=%g derivative=%s", variable, x0, got, want, derivative)
			return false
		}
		checked++
	}
	return checked > 0
}

func TestEiPartialFraction_ReportedSymbolicBaseResultShape(t *testing.T) {
	got := integrateOrTimeout(t, "a^x*x/(1+b*x)^2", "x", 5*time.Second)
	for _, want := range []string{"a^x", "log(a)", "Ei(", "1 + b*x"} {
		if !strings.Contains(got, want) {
			t.Fatalf("result %q missing reported-case fragment %q", got, want)
		}
	}
}
