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
	for _, want := range []string{"heaviside(t-3)", "exp(2*(t-3))"} {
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
	if got != "dirac(t - 3)" {
		t.Fatalf("InverseLaplaceString(exp(-3*s)) = %q, want %q", got, "dirac(t - 3)")
	}
}

func TestInverseLaplaceString_ShiftedDistributionAndRegularPart(t *testing.T) {
	got, err := InverseLaplaceString("exp(-3*s)*(s/(s+2))", "s", "t")
	if err != nil {
		t.Fatalf("InverseLaplaceString shifted mixed term returned error: %v", err)
	}
	for _, want := range []string{"dirac(t - 3)", "heaviside(t - 3)", "exp(-2*(t-3))"} {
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
		"exp(-s)":           "dirac(t - 1)",
		"exp(-2*s)/s":       "heaviside(t-2)",
		"exp(-3*s)/(s^2+1)": "heaviside(t-3)*sin(t-3)",
		"s^2":               "diff(dirac(t), t, 2)",
		"(s+1)/(s^2+2*s+5)": "exp((-1)*t)*cos(2*t)",
		"s*exp(-s)":         "diff(dirac(t - 1), t, 1)",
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

// laplace(s*t) read s*t as a function of t with the parameter s, and wrote the answer in the
// same s: s/s^2, printed as 1/s. The answer's variable is now the first numbered name the input
// leaves unused, and the answer has the value it has when the parameter is called a.
func TestLaplaceString_ParameterNamedLikeTheTransformVariable(t *testing.T) {
	for _, form := range []string{
		"P*t", "exp(-P*t)", "sin(P*t)", "t*cos(P*t)", "t^2*exp(-P*t)", "P^2 + P*exp(-3*t)",
		"P*t*heaviside(t-2)", "P*abs(t-1)", "P*delta(t-1)", "P*sinh(2*t)*exp(-5*t)",
	} {
		control, err := LaplaceString(strings.ReplaceAll(form, "P", "a"), "t", "")
		if err != nil {
			t.Errorf("laplace of %q with the parameter a: %v", form, err)
			continue
		}
		clash, err := LaplaceString(strings.ReplaceAll(form, "P", "s"), "t", "")
		if err != nil {
			t.Errorf("laplace of %q with the parameter s: %v", form, err)
			continue
		}
		if names := identifiersIn(clash); !names["s1"] {
			t.Errorf("laplace of %q with the parameter s is %q: no variable s1", form, clash)
			continue
		}
		sameValueUnderRenaming(t, form, control, [2]string{"a", "s"}, clash, [2]string{"s", "s1"})

		// The same with s1 taken too.
		twice, err := LaplaceString("s1*("+strings.ReplaceAll(form, "P", "s")+")", "t", "")
		if err != nil {
			t.Errorf("laplace of s1*(%q) with the parameter s: %v", form, err)
			continue
		}
		for _, at := range [][2]complex128{{3, 2}, {0.7, 1.9}} {
			want := 5 * exTestValue(t, control, map[string]complex128{"a": at[0], "s": at[1]})
			got := exTestValue(t, twice, map[string]complex128{"s": at[0], "s1": 5, "s2": at[1]})
			if !exTestClose(got, want) {
				t.Errorf("laplace of s1*(%q) with the parameter s: %q is %v, want %v", form, twice, got, want)
			}
		}
	}
	for _, tc := range []struct{ expr, timeVar, want string }{
		{"s*y(t)", "t", "s*L_y(s1)"},
		{"exp(-s)", "s", "1 / (s1 + 1)"}, // a function of s: the input's own variable is not reused
	} {
		if got, err := LaplaceString(tc.expr, tc.timeVar, ""); err != nil || got != tc.want {
			t.Errorf("laplace of %q in %s: got %q, %v; want %q", tc.expr, tc.timeVar, got, err, tc.want)
		}
	}
}

func TestLaplaceString_GivenTransformVariable(t *testing.T) {
	for _, tc := range []struct{ expr, timeVar, transformVar string }{
		{"s*t", "t", "s"},
		{"exp(-s*t)", "t", "s"},
		{"p*sin(t)", "t", "p"},
		{"s(t)", "t", "s"},
		{"t", "t", "t"},
		{"t", "t", "2s"},
	} {
		got, err := LaplaceString(tc.expr, tc.timeVar, tc.transformVar)
		if err == nil {
			t.Errorf("laplace of %q in %s with the variable %s: got %q, want an error", tc.expr, tc.timeVar, tc.transformVar, got)
		}
	}
	// Without a clash the name that is given is kept, and no name is the same as s.
	if got, err := LaplaceString("a*t", "t", "p"); err != nil || got != "a/p^2" {
		t.Errorf("laplace of a*t with the variable p: got %q, %v", got, err)
	}
	for _, expr := range []string{"exp(2*t)", "a*t", "t^2*exp(-a*t)", "y(t)", "t*heaviside(t-2)"} {
		named, err1 := LaplaceString(expr, "t", "s")
		plain, err2 := LaplaceString(expr, "", "")
		if err1 != nil || err2 != nil || named != plain {
			t.Errorf("laplace of %q: %q (%v) with s given, %q (%v) without", expr, named, err1, plain, err2)
		}
	}
}

// inverse_laplace(t*F(s)) read t as a parameter and answered in the same t: t*sin(t) for
// t/(s^2+1).
func TestInverseLaplaceString_ParameterNamedLikeTheTimeVariable(t *testing.T) {
	for _, method := range []string{"auto", "residue"} {
		for _, form := range []string{"P*(1/(s^2+1))", "P*(1/((s+1)*(s+2)))", "P*(2/s^3) + P^2*(1/(s+4))", "P*(s/(s^2+4))"} {
			control, err := InverseLaplaceMethodString(strings.ReplaceAll(form, "P", "a"), "s", "", method)
			if err != nil {
				t.Errorf("inverse_laplace (%s) of %q with the parameter a: %v", method, form, err)
				continue
			}
			clash, err := InverseLaplaceMethodString(strings.ReplaceAll(form, "P", "t"), "s", "", method)
			if err != nil {
				t.Errorf("inverse_laplace (%s) of %q with the parameter t: %v", method, form, err)
				continue
			}
			if names := identifiersIn(clash); !names["t1"] {
				t.Errorf("inverse_laplace (%s) of %q with the parameter t is %q: no variable t1", method, form, clash)
				continue
			}
			sameValueUnderRenaming(t, method+" "+form, control, [2]string{"a", "t"}, clash, [2]string{"t", "t1"})
		}
	}
	for _, tc := range []struct{ expr, want string }{
		{"t*exp(-2*s)*(1/s^2)", "heaviside(t1 - 2)*t*(t1 - 2)"}, // was u(t - 2)*(t - 2)^2
		{"t*L_y(s)", "t*y(t1)"},
	} {
		if got, err := InverseLaplaceString(tc.expr, "s", ""); err != nil || TidyDisplayString(got) != tc.want {
			t.Errorf("inverse_laplace of %q: got %q, %v; want %q", tc.expr, TidyDisplayString(got), err, tc.want)
		}
	}
}

func TestInverseLaplaceString_GivenTimeVariable(t *testing.T) {
	for _, tc := range []struct{ expr, transformVar, timeVar string }{
		{"t*(1/(s^2+1))", "s", "t"},
		{"x*L_y(s)", "s", "x"},
		{"1/s", "s", "s"},
	} {
		for _, method := range []string{"auto", "residue"} {
			got, err := InverseLaplaceMethodString(tc.expr, tc.transformVar, tc.timeVar, method)
			if err == nil {
				t.Errorf("inverse_laplace (%s) of %q with the time variable %s: got %q, want an error", method, tc.expr, tc.timeVar, got)
			}
		}
	}
	for _, method := range []string{"auto", "residue"} {
		if got, err := InverseLaplaceMethodString("1/(s^2+1)", "s", "x", method); err != nil || TidyDisplayString(got) != "sin(x)" {
			t.Errorf("inverse_laplace (%s) of 1/(s^2+1) in x: got %q, %v", method, got, err)
		}
		named, err1 := InverseLaplaceMethodString("a*(1/((s+1)*(s+2)))", "s", "t", method)
		plain, err2 := InverseLaplaceMethodString("a*(1/((s+1)*(s+2)))", "", "", method)
		if err1 != nil || err2 != nil || named != plain {
			t.Errorf("inverse_laplace (%s): %q (%v) with t given, %q (%v) without", method, named, err1, plain, err2)
		}
	}
}

func TestLaplaceTransformOperators_TimeVariable(t *testing.T) {
	derivative := func(expr, timeVar string) (string, error) {
		return LaplaceTransformDerivativeOperatorString(expr, "s", timeVar, "1")
	}
	second := func(expr, timeVar string) (string, error) {
		return LaplaceTransformDerivativeOperatorString(expr, "s", timeVar, "2")
	}
	integral := func(expr, timeVar string) (string, error) {
		return LaplaceTransformIntegralOperatorString(expr, "s", timeVar)
	}
	for name, op := range map[string]func(string, string) (string, error){"derivative": derivative, "second derivative": second, "integral": integral} {
		for _, form := range []string{"P*(1/(s^2+1))", "P*(1/((s+1)*(s+2)))", "P^2*(1/(s+4))"} {
			control, err := op(strings.ReplaceAll(form, "P", "a"), "")
			if err != nil {
				t.Errorf("%s of %q with the parameter a: %v", name, form, err)
				continue
			}
			clash, err := op(strings.ReplaceAll(form, "P", "t"), "")
			if err != nil {
				t.Errorf("%s of %q with the parameter t: %v", name, form, err)
				continue
			}
			sameValueUnderRenaming(t, name+" "+form, control, [2]string{"a", "t"}, clash, [2]string{"t", "t1"})
			if got, err := op(strings.ReplaceAll(form, "P", "t"), "t"); err == nil {
				t.Errorf("%s of %q with the parameter t and the time variable t: got %q, want an error", name, form, got)
			}
			named, err1 := op(strings.ReplaceAll(form, "P", "a"), "t")
			if err1 != nil || named != control {
				t.Errorf("%s of %q: %q (%v) with t given, %q without", name, form, named, err1, control)
			}
		}
	}
}

func TestLaplacePeriodicString_TheTwoVariablesDiffer(t *testing.T) {
	for _, tc := range [][4]string{{"1", "s", "s", "2"}, {"t", "t", "t", "2"}, {"q", "t", "t", "p"}} {
		got, err := LaplacePeriodicString(tc[0], tc[1], tc[2], tc[3])
		if err == nil || !strings.Contains(err.Error(), "are both "+tc[1]) {
			t.Errorf("laplace_periodic(%s, %s, %s, %s): got %q, %v; want an error that both variables are %s", tc[0], tc[1], tc[2], tc[3], got, err, tc[1])
		}
	}
	if got, err := LaplacePeriodicString("1", "t", "s", "p"); err != nil || got != "1/s" {
		t.Errorf("laplace_periodic(1, t, s, p): got %q, %v", got, err)
	}
}
