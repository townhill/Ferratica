package polynomial

import (
	"strings"
	"testing"
)

func assertLaplaceEquivalent(t *testing.T, got, want, variable string) {
	t.Helper()
	diff, err := SimplifyString("(("+got+")-("+want+"))", variable)
	if err != nil {
		t.Fatalf("SimplifyString diff failed for got=%q want=%q: %v", got, want, err)
	}
	if strings.TrimSpace(diff) != "0" {
		t.Fatalf("expressions are not equivalent:\n got: %q\nwant: %q\ndiff: %q", got, want, diff)
	}
}

func TestLaplaceString_Exponential(t *testing.T) {
	got, err := LaplaceString("exp(2*t)", "t", "s")
	if err != nil {
		t.Fatalf("LaplaceString returned error: %v", err)
	}
	assertLaplaceEquivalent(t, got, "1/(s - 2)", "s")
}

func TestLaplaceString_SymbolicParameterFamilies(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{expr: "exp(-a*t)", want: "1/(s+a)"},
		{expr: "t*exp(-a*t)", want: "1/(s+a)^2"},
		{expr: "sin(w*t)", want: "w/(s^2+w^2)"},
		{expr: "cos(w*t)", want: "s/(s^2+w^2)"},
		{expr: "exp(b+2*t)", want: "exp(b)/(s-2)"},
	}
	for _, tt := range tests {
		got, err := LaplaceString(tt.expr, "t", "s")
		if err != nil {
			t.Fatalf("LaplaceString(%q) returned error: %v", tt.expr, err)
		}
		assertLaplaceEquivalent(t, got, tt.want, "s")
	}
}

func TestLaplaceString_TimeMultiplicationPreservesFactoredDisplay(t *testing.T) {
	tests := []struct {
		expr      string
		want      string
		contains1 string
		contains2 string
	}{
		{expr: "t*exp(-a*t)", want: "1/(s+a)^2", contains1: "^2", contains2: "s + a"},
		{expr: "t*sin(t)", want: "(2*s)/(s^2+1)^2", contains1: "^2", contains2: "s^2 + 1"},
	}
	for _, tt := range tests {
		got, err := LaplaceString(tt.expr, "t", "s")
		if err != nil {
			t.Fatalf("LaplaceString(%q) returned error: %v", tt.expr, err)
		}
		assertLaplaceEquivalent(t, got, tt.want, "s")
		if !strings.Contains(got, tt.contains1) || !strings.Contains(got, tt.contains2) {
			t.Fatalf("expected LaplaceString(%q) to preserve factored display markers %q and %q, got %q", tt.expr, tt.contains1, tt.contains2, got)
		}
	}
}

func TestLaplaceString_TimeShift(t *testing.T) {
	got, err := LaplaceString("u(t-3)*sin(t-3)", "t", "s")
	if err != nil {
		t.Fatalf("LaplaceString shift returned error: %v", err)
	}
	for _, want := range []string{"exp((-3)*s)", "s^2 + 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected shifted Laplace transform to contain %q, got %q", want, got)
		}
	}
}

func TestLaplaceString_DeltaShift(t *testing.T) {
	got, err := LaplaceString("delta(t-3)", "t", "s")
	if err != nil {
		t.Fatalf("LaplaceString delta returned error: %v", err)
	}
	if got != "exp(-(3)*s)" {
		t.Fatalf("LaplaceString(delta(t-3)) = %q, want %q", got, "exp(-(3)*s)")
	}
}

func TestLaplaceString_AbstractDerivative(t *testing.T) {
	got, err := LaplaceString("diff(y(t), t, 2)", "t", "s")
	if err != nil {
		t.Fatalf("LaplaceString derivative returned error: %v", err)
	}
	for _, want := range []string{"L_y(s)", "y_0", "y_1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected derivative transform to contain %q, got %q", want, got)
		}
	}
}

func TestInverseLaplaceString_ShiftedPole(t *testing.T) {
	got, err := InverseLaplaceString("exp(-3*s)/(s-2)", "s", "t")
	if err != nil {
		t.Fatalf("InverseLaplaceString shifted pole returned error: %v", err)
	}
	for _, want := range []string{"u(t-3)", "exp(2*(t-3))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected shifted inverse Laplace transform to contain %q, got %q", want, got)
		}
	}
}

func TestInverseLaplaceString_FactorableDistinctLinearFactorsPreferExponentialSplit(t *testing.T) {
	got, err := InverseLaplaceString("1/((s+1)*(s+2))", "s", "t")
	if err != nil {
		t.Fatalf("InverseLaplaceString split-linear factors returned error: %v", err)
	}
	assertLaplaceEquivalent(t, got, "exp(-t)-exp(-2*t)", "t")
	if !strings.Contains(got, "exp((-1)*t)") && !strings.Contains(got, "exp(-t)") {
		t.Fatalf("expected split-linear inverse Laplace output to expose the first exponential, got %q", got)
	}
	if !strings.Contains(got, "exp((-2)*t)") && !strings.Contains(got, "exp(-2*t)") {
		t.Fatalf("expected split-linear inverse Laplace output to expose the second exponential, got %q", got)
	}
}

func TestInverseLaplaceString_DeltaShift(t *testing.T) {
	got, err := InverseLaplaceString("exp(-3*s)", "s", "t")
	if err != nil {
		t.Fatalf("InverseLaplaceString shifted delta returned error: %v", err)
	}
	if got != "delta(t - 3)" {
		t.Fatalf("InverseLaplaceString(exp(-3*s)) = %q, want %q", got, "delta(t - 3)")
	}
}

func TestInverseLaplaceString_ShiftedDistributionAndRegularPart(t *testing.T) {
	got, err := InverseLaplaceString("exp(-3*s)*(s/(s+2))", "s", "t")
	if err != nil {
		t.Fatalf("InverseLaplaceString shifted mixed term returned error: %v", err)
	}
	for _, want := range []string{"delta(t - 3)", "u(t - 3)", "exp(-2*(t-3))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected shifted mixed inverse Laplace transform to contain %q, got %q", want, got)
		}
	}
}

func TestInverseLaplaceString_QuadraticCosine(t *testing.T) {
	got, err := InverseLaplaceString("s/(s^2+1)", "s", "t")
	if err != nil {
		t.Fatalf("InverseLaplaceString quadratic returned error: %v", err)
	}
	if !strings.Contains(got, "cos(1*t)") {
		t.Fatalf("expected cosine carrier in %q", got)
	}
}

func TestInverseLaplaceString_GammaPower(t *testing.T) {
	got, err := InverseLaplaceString("Gamma(3/2)/(s^(3/2))", "s", "t")
	if err != nil {
		t.Fatalf("InverseLaplaceString Gamma power returned error: %v", err)
	}
	if got != "sqrt(t)" {
		t.Fatalf("InverseLaplaceString Gamma power = %q, want %q", got, "sqrt(t)")
	}
}

func TestInverseLaplaceMethodString_ResidueRepeatedPole(t *testing.T) {
	got, err := InverseLaplaceMethodString("1/((s-2)^2)", "s", "t", "residue")
	if err != nil {
		t.Fatalf("InverseLaplaceMethodString repeated pole returned error: %v", err)
	}
	for _, want := range []string{"t", "exp((2)*t)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected repeated-pole inversion to contain %q, got %q", want, got)
		}
	}
}

func TestInverseLaplaceMethodString_ResidueBranchPower(t *testing.T) {
	got, err := InverseLaplaceMethodString("1/sqrt(s+1)", "s", "t", "residue")
	if err != nil {
		t.Fatalf("InverseLaplaceMethodString branch power returned error: %v", err)
	}
	if !strings.Contains(got, "1/sqrt(pi)") {
		t.Fatalf("expected branch-power inversion to contain %q, got %q", "1/sqrt(pi)", got)
	}
	if !strings.Contains(got, "exp((-1)*t)") && !strings.Contains(got, "exp(-(1)*t)") {
		t.Fatalf("expected branch-power inversion to contain the exponential decay factor, got %q", got)
	}
}

func TestLaplacePeriodicString_Constant(t *testing.T) {
	got, err := LaplacePeriodicString("1", "t", "s", "p")
	if err != nil {
		t.Fatalf("LaplacePeriodicString constant returned error: %v", err)
	}
	if got != "1/s" {
		t.Fatalf("LaplacePeriodicString constant = %q, want %q", got, "1/s")
	}
}

func TestLaplacePeriodicString_SineUsesDirectClosedForm(t *testing.T) {
	got, err := LaplacePeriodicString("sin(t)", "t", "s", "2*pi")
	if err != nil {
		t.Fatalf("LaplacePeriodicString sine returned error: %v", err)
	}
	if got != "1/(s^2 + 1)" {
		t.Fatalf("LaplacePeriodicString sine = %q, want %q", got, "1/(s^2 + 1)")
	}
}

func TestLaplacePeriodicString_TrigCombinationUsesDirectClosedForm(t *testing.T) {
	got, err := LaplacePeriodicString("2*sin(t)+3*cos(t)", "t", "s", "2*pi")
	if err != nil {
		t.Fatalf("LaplacePeriodicString trig combination returned error: %v", err)
	}
	if got != "(3*s + 2)/(s^2 + 1)" {
		t.Fatalf("LaplacePeriodicString trig combination = %q, want %q", got, "(3*s + 2)/(s^2 + 1)")
	}
}

func TestLaplacePeriodicString_AllowsIntegerMultipleOfFundamentalPeriod(t *testing.T) {
	got, err := LaplacePeriodicString("sin(2*t)", "t", "s", "2*pi")
	if err != nil {
		t.Fatalf("LaplacePeriodicString higher-frequency sine returned error: %v", err)
	}
	if got != "2/(s^2 + 4)" {
		t.Fatalf("LaplacePeriodicString higher-frequency sine = %q, want %q", got, "2/(s^2 + 4)")
	}
}

func TestLaplacePeriodicString_RejectsTransformVariableInExpr(t *testing.T) {
	_, err := LaplacePeriodicString("s+1", "t", "s", "p")
	if err == nil || !strings.Contains(err.Error(), "independent of s") {
		t.Fatalf("LaplacePeriodicString should reject transform-variable contamination in expr, got err=%v", err)
	}
}

func TestLaplacePeriodicString_RejectsTransformVariableInPeriod(t *testing.T) {
	_, err := LaplacePeriodicString("sin(t)", "t", "s", "p+s")
	if err == nil || !strings.Contains(err.Error(), "period must be independent of s") {
		t.Fatalf("LaplacePeriodicString should reject transform-variable contamination in period, got err=%v", err)
	}
}

func TestLaplaceTransformDerivativeOperatorString(t *testing.T) {
	got, err := LaplaceTransformDerivativeOperatorString("1/(s^2+1)", "s", "t", "1")
	if err != nil {
		t.Fatalf("LaplaceTransformDerivativeOperatorString returned error: %v", err)
	}
	if !strings.Contains(got, "t") || !strings.Contains(got, "sin(1*t)") || !strings.Contains(got, "-") {
		t.Fatalf("unexpected transform-derivative operator output: %q", got)
	}
}

func TestLaplaceTransformIntegralOperatorString(t *testing.T) {
	got, err := LaplaceTransformIntegralOperatorString("1/(s^2+1)", "s", "t")
	if err != nil {
		t.Fatalf("LaplaceTransformIntegralOperatorString returned error: %v", err)
	}
	for _, want := range []string{"sin(1*t)", "/(t)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected transform-integral operator output to contain %q, got %q", want, got)
		}
	}
}

// TestInverseLaplaceString_TranscendentalIsNotRational: a transform that is not a rational
// function of s must not reach the partial-fraction route, where the differential-field parser
// turns exp(-s^2) into a tower variable that was then read as a constant coefficient
// (the answer was "(t1)*(delta(t))"). These are declined; none of them has an inverse in the
// tables, and exp(s^2) has none at all.
func TestInverseLaplaceString_TranscendentalIsNotRational(t *testing.T) {
	for _, expr := range []string{
		"exp(-s^2)", "exp(s^2)", "exp(-s^3)", "exp(1/s)", "exp(-sqrt(s))", "exp(-s^2)/s",
		"exp(-s)*exp(-s^2)", "sin(s)", "log(s)/s", "exp(-2*s)*sin(s)", "cosh(s)/(s^2+1)",
	} {
		got, err := InverseLaplaceString(expr, "s", "t")
		if err == nil {
			t.Errorf("inverse_laplace(%s) = %q, want an error", expr, got)
		}
		for _, leak := range []string{"t1", "t2", "u1", "y1"} {
			if strings.Contains(got, leak) {
				t.Errorf("inverse_laplace(%s) = %q leaks the tower variable %s", expr, got, leak)
			}
		}
	}
	// The rational and shifted cases still work.
	for expr, want := range map[string]string{
		"exp(-s)":           "delta(t - 1)",
		"exp(-2*s)/s":       "u(t-2)",
		"exp(-3*s)/(s^2+1)": "u(t-3)*sin(t-3)",
		"s^2":               "diff(delta(t), t, 2)",
		"(s+1)/(s^2+2*s+5)": "exp((-1)*t)*cos(2*t)",
		"s*exp(-s)":         "diff(delta(t - 1), t, 1)",
	} {
		if got, err := InverseLaplaceString(expr, "s", "t"); err != nil || got != want {
			t.Errorf("inverse_laplace(%s) = %q, %v; want %q", expr, got, err, want)
		}
	}
}

func TestExprRationalInVariable(t *testing.T) {
	for expr, want := range map[string]bool{
		"(s^2+1)/(s-3)^2": true,
		"a*s + exp(2)":    true,
		"s^(-3)":          true,
		"sin(a)/s":        true,
		"exp(-s^2)":       false,
		"sqrt(s)":         false,
		"s^(1/2)":         false,
		"2^s":             false,
		"1/(s+log(s))":    false,
		"s^a":             false,
	} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatal(err)
		}
		if got := exprRationalInVariable(parsed, "s"); got != want {
			t.Errorf("exprRationalInVariable(%s) = %v, want %v", expr, got, want)
		}
	}
}
