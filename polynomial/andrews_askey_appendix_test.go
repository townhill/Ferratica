package polynomial

import (
	"strings"
	"testing"
)

func TestAbelMeanString_CFiniteAlternatingExamples(t *testing.T) {
	for input, want := range map[string]string{
		"(-1)^n":       "abel_mean = 1/2",
		"(n+1)*(-1)^n": "abel_mean = 1/4",
	} {
		got, err := AbelMeanString(input, "n")
		if err != nil {
			t.Fatalf("AbelMeanString(%s) failed: %v", input, err)
		}
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output for %s:\n%s", want, input, got)
		}
		if !strings.Contains(got, "ordinary_generating_function") {
			t.Fatalf("missing recovered OGF in output:\n%s", got)
		}
	}
}

func TestCesaroMeanString_FiniteGrandiMean(t *testing.T) {
	got, err := CesaroMeanString("(-1)^n", "n", "1", "2")
	if err != nil {
		t.Fatalf("CesaroMeanString failed: %v", err)
	}
	for _, want := range []string{
		"source = Andrews-Askey Appendix B",
		"finite_cesaro_mean = 2/3",
		"formula = N!/(alpha+1)_N",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestFractionalIntegralString_NormalizedPowerLaw(t *testing.T) {
	got, err := FractionalIntegralString("t^2", "t", "1/2")
	if err != nil {
		t.Fatalf("FractionalIntegralString failed: %v", err)
	}
	for _, want := range []string{
		"source = Andrews-Askey Appendix B",
		"operator = I_1/2",
		"rule = I_alpha(t^p)",
		"t^(5/2)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestLagrangeInversionString_GeometricInverse(t *testing.T) {
	got, err := LagrangeInversionString("1+x", "x", "x", "y", "4")
	if err != nil {
		t.Fatalf("LagrangeInversionString failed: %v", err)
	}
	for _, want := range []string{
		"source = Andrews-Askey Appendix E",
		"functional_equation = x = y*(1+x)",
		"coefficient_rule",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
	for _, want := range []string{"y", "y^2", "y^3", "y^4"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected expansion term %q in output:\n%s", want, got)
		}
	}
}

func TestInfiniteProductDataString(t *testing.T) {
	got, err := InfiniteProductDataString("1/n^2", "n")
	if err != nil {
		t.Fatalf("InfiniteProductDataString failed: %v", err)
	}
	for _, want := range []string{
		"Theorems A.1.2-A.1.5",
		"sum log(1 + a_n)",
		"product converges absolutely iff sum a_n converges absolutely",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestFractionalIntegralString_ConstantAndIntegrationVariable(t *testing.T) {
	// I_alpha[c] = c*t^alpha/Gamma(alpha+1): the constant used to be dropped.
	point := map[string]complex128{"t": 2, "q": complex(1.5, 0.5), "tau": complex(-0.7, 0.2)}
	for _, tc := range []struct{ expr, alpha, want string }{
		{"3", "1/2", "3*sqrt(t)/Gamma(3/2)"},
		{"q", "1/3", "q*t^(1/3)/Gamma(4/3)"},
		{"tau", "1/2", "tau*sqrt(t)/Gamma(3/2)"},
		{"1", "1/2", "sqrt(t)/Gamma(3/2)"},
	} {
		got, err := FractionalIntegralString(tc.expr, "t", tc.alpha)
		if err != nil {
			t.Errorf("FractionalIntegralString(%s, t, %s): %v", tc.expr, tc.alpha, err)
			continue
		}
		result := answerLine(t, got, "result")
		if g, w := exTestValue(t, result, point), exTestValue(t, tc.want, point); !exTestClose(g, w) {
			t.Errorf("FractionalIntegralString(%s, t, %s): result = %q is %v at %v, want %v", tc.expr, tc.alpha, result, g, point, w)
		}
	}
	got, err := FractionalIntegralString("0", "t", "1/2")
	if err != nil || answerLine(t, got, "result") != "0" {
		t.Errorf("FractionalIntegralString(0, t, 1/2) = %q, %v, want result = 0", got, err)
	}

	// The integration variable is the first of tau, tau1, ... that the function does not use.
	got, err = FractionalIntegralString("tau*exp(t)", "t", "1/2")
	if want := "(1/Gamma(1/2))*int((1/(((t - tau1))^(1/2)))*(tau*exp(tau1)), tau1, 0, t)"; err != nil || answerLine(t, got, "result") != want {
		t.Errorf("FractionalIntegralString(tau*exp(t), t, 1/2) = %q, %v, want result = %q", got, err, want)
	}
	got, err = FractionalIntegralString("exp(t)", "t", "1/2")
	if err != nil || !strings.Contains(answerLine(t, got, "result"), "(exp(tau)), tau, 0, t)") {
		t.Errorf("FractionalIntegralString(exp(t), t, 1/2) = %q, %v, want an integral over tau", got, err)
	}
	for _, tc := range [][2]string{{"q*exp(t)", "q"}, {"exp(t)", "t"}} {
		got, err := FractionalIntegralString(tc[0], "t", "1/2", tc[1])
		if err == nil {
			t.Errorf("FractionalIntegralString(%s, t, 1/2, %s) = %q, want an error: %s is taken", tc[0], tc[1], got, tc[1])
		}
	}
}
