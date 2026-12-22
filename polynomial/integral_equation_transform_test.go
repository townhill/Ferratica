package polynomial

import (
	"strings"
	"testing"
)

func TestVolterraSolveString_SecondKindExample(t *testing.T) {
	got, err := VolterraSolveString("-tau", "1", "t")
	if err != nil {
		t.Fatalf("VolterraSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"kind = second",
		"transform_solution = U(s) =",
		"s^2 + 1",
		"solution = cos(",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Volterra second-kind output to contain %q, got %q", want, got)
		}
	}
}

func TestVolterraSolveString_FirstKindFormal(t *testing.T) {
	got, err := VolterraSolveString("exp(-tau)", "f(t)", "t", "first")
	if err != nil {
		t.Fatalf("VolterraSolveString first-kind returned error: %v", err)
	}
	for _, want := range []string{
		"kind = first",
		"laplace_forcing = L_f(s)",
		"laplace_kernel = 1 / (s + 1)",
		"transform_solution = U(s) =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Volterra first-kind output to contain %q, got %q", want, got)
		}
	}
}

func TestAbelSolveString_WorkedExample(t *testing.T) {
	got, err := AbelSolveString("t", "t")
	if err != nil {
		t.Fatalf("AbelSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"alpha = 1/2",
		"transform_solution = U(s) =",
		"solution =",
		"sqrt(t)",
		"Gamma(1/2)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Abel solver output to contain %q, got %q", want, got)
		}
	}
}

func TestAbelSolveString_GeneralAlphaFormal(t *testing.T) {
	got, err := AbelSolveString("f(t)", "t", "1/3")
	if err != nil {
		t.Fatalf("AbelSolveString general alpha returned error: %v", err)
	}
	for _, want := range []string{
		"alpha = 1/3",
		"laplace_forcing = L_f(s)",
		"transform_solution = U(s) =",
		"solution =",
		"diff(",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected generalized Abel output to contain %q, got %q", want, got)
		}
	}
}

func TestWienerHopfString_GaussianExample(t *testing.T) {
	got, err := WienerHopfString("exp(-abs(t))", "sqrt(2*pi)*exp(-t^2/2)", "t")
	if err != nil {
		t.Fatalf("WienerHopfString returned error: %v", err)
	}
	for _, want := range []string{
		"solution =",
		"half_line_status = not_solved_formal_setup_only",
		"half_line_reason = certified Wiener-Hopf factorization and Hardy plus/minus split are not implemented",
		"half_line_solution_returned = false",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Wiener-Hopf output to contain %q, got %q", want, got)
		}
	}
	for key, want := range map[string]string{
		"fourier_forcing":    "2*pi*exp((-1/2)*w^2)",
		"fourier_kernel":     "(2*(1))/(((1))^2 + w^2)",
		"transform_solution": "U(w) = (w^2 + 1)*exp((-1/2)*w^2)*pi",
		"solution":           "pi/(2*(pi/sqrt(pi*2)))*(exp(-((t^2))/2)-diff(exp(-((t^2))/2), t, 2))",
	} {
		if gotLine := integralEquationOutputLine(got, key); gotLine != want {
			t.Fatalf("unexpected %s:\n got: %q\nwant: %q\nfull output:\n%s", key, gotLine, want, got)
		}
	}
	if strings.Contains(got, "half_line_solution =") || strings.Contains(got, "half_line_solution_template") || strings.Contains(got, "Q_-(w)/K_-(w)") {
		t.Fatalf("full-line Wiener-Hopf solve must not claim a certified half-line solution, got %q", got)
	}
}

func integralEquationOutputLine(output, key string) string {
	prefix := key + " = "
	for _, line := range strings.Split(output, "\n") {
		if strings.HasPrefix(line, prefix) {
			return strings.TrimSpace(strings.TrimPrefix(line, prefix))
		}
	}
	return ""
}

func TestUnknownFunctionNames(t *testing.T) {
	for _, tc := range []struct {
		used         []string
		lower, upper string
	}{
		{nil, "u", "U"},
		{[]string{"u"}, "u1", "U1"},
		{[]string{"U"}, "u1", "U1"},
		{[]string{"u", "U1"}, "u2", "U2"},
		{[]string{"u1", "U1"}, "u", "U"},
	} {
		used := map[string]bool{}
		for _, name := range tc.used {
			used[name] = true
		}
		lower, upper := unknownFunctionNames(used)
		if lower != tc.lower || upper != tc.upper || !used[lower] || !used[upper] {
			t.Errorf("unknownFunctionNames(%v) = %s, %s, want %s, %s, both recorded as used", tc.used, lower, upper, tc.lower, tc.upper)
		}
	}
}

// The transform variable is a symbol the answer adds. With a parameter s in the forcing, the
// transform of s*t was taken to be s/s^2 = 1/s, and volterra_solve(exp(-tau), s*t, t) gave the
// solution 1 + t, in which s does not occur.
func TestVolterraSolveString_TransformVariableIsUnused(t *testing.T) {
	got, err := VolterraSolveString("exp(-tau)", "s*t", "t")
	if err != nil {
		t.Fatalf("VolterraSolveString returned error: %v", err)
	}
	for key, want := range map[string]string{
		"laplace_forcing":    "s/s1^2",
		"laplace_kernel":     "1 / (s1 + 1)",
		"transform_equation": "U(s1) = s/s1^2 + (1 / (s1 + 1))*U(s1)",
	} {
		if line := answerLine(t, got, key); line != want {
			t.Errorf("%s = %q, want %q", key, line, want)
		}
	}
	// U = F/(1 - K), at a point where the parameter s and the variable s1 differ.
	solved, ok := strings.CutPrefix(answerLine(t, got, "transform_solution"), "U(s1) = ")
	if !ok {
		t.Fatalf("transform_solution = %q, want U(s1) = ...", answerLine(t, got, "transform_solution"))
	}
	point := map[string]complex128{"s": complex(0.7, 0.3), "s1": complex(1.9, -0.4), "t": 1.3}
	if g, w := exTestValue(t, solved, point), exTestValue(t, "(s/s1^2)/(1 - 1/(s1 + 1))", point); !exTestClose(g, w) {
		t.Errorf("transform_solution %q is %v at %v, want F/(1 - K) = %v", solved, g, point, w)
	}
	// The solution is s*(t + t^2/2): whatever its form, it depends on s.
	if solution := answerLine(t, got, "solution"); !identifiersIn(solution)["s"] {
		t.Errorf("solution = %q does not contain the parameter s", solution)
	}

	// The same equation with the parameter under another name has the same answer, up to the names.
	other, err := VolterraSolveString("exp(-tau)", "q*t", "t")
	if err != nil {
		t.Fatalf("VolterraSolveString with q: %v", err)
	}
	otherSolved, _ := strings.CutPrefix(answerLine(t, other, "transform_solution"), "U(s) = ")
	otherPoint := map[string]complex128{"q": point["s"], "s": point["s1"]}
	if g, w := exTestValue(t, otherSolved, otherPoint), exTestValue(t, solved, point); !exTestClose(g, w) {
		t.Errorf("with the parameter called q the transform solution %q is %v, with s it is %q = %v", otherSolved, g, solved, w)
	}

	// A transform variable that is given and occurs in the input is an error.
	for _, extras := range [][]string{{"second", "s"}, {"first", "s"}} {
		got, err := VolterraSolveString("exp(-tau)", "s*t", "t", extras...)
		if err == nil || !strings.Contains(err.Error(), "already uses s") {
			t.Errorf("VolterraSolveString(exp(-tau), s*t, t, %v) = %q, %v, want an error: s is taken", extras, got, err)
		}
	}
	// One that is free is used as given, as before.
	got, err = VolterraSolveString("exp(-v)", "t", "t", "first", "p", "v")
	if err != nil || answerLine(t, got, "transform_solution") != "U(p) = (p + 1)/p^2" || answerLine(t, got, "solution") != "1 + t" {
		t.Errorf("VolterraSolveString(exp(-v), t, t, first, p, v) = %q, %v", got, err)
	}
}

func TestVolterraSolveString_UnknownIsNotASymbolOfTheInput(t *testing.T) {
	for _, tc := range []struct{ forcing, equation, transformed string }{
		{"u*t", "u1(t) = u*t + int((exp(-1*(t-tau)))*u1(tau), tau, 0, t)", "U1(s) = "},
		{"U*t", "u1(t) = U*t + int((exp(-1*(t-tau)))*u1(tau), tau, 0, t)", "U1(s) = "},
		{"u*u1*t", "u2(t) = u*u1*t + int((exp(-1*(t-tau)))*u2(tau), tau, 0, t)", "U2(s) = "},
		{"q*t", "u(t) = q*t + int((exp(-1*(t-tau)))*u(tau), tau, 0, t)", "U(s) = "},
	} {
		got, err := VolterraSolveString("exp(-tau)", tc.forcing, "t")
		if err != nil {
			t.Errorf("VolterraSolveString(exp(-tau), %s, t): %v", tc.forcing, err)
			continue
		}
		if line := answerLine(t, got, "equation"); line != tc.equation {
			t.Errorf("forcing %s: equation = %q, want %q", tc.forcing, line, tc.equation)
		}
		if line := answerLine(t, got, "transform_solution"); !strings.HasPrefix(line, tc.transformed) {
			t.Errorf("forcing %s: transform_solution = %q, want it to start with %q", tc.forcing, line, tc.transformed)
		}
	}
}

func TestVolterraSolveString_DeclinesAnInputItCannotRead(t *testing.T) {
	for _, tc := range []struct {
		kernel, forcing string
		extras          []string
		want            string
	}{
		{"exp(-t)", "1", nil, "must not contain t"},
		{"exp(-tau)", "tau*t", nil, "the function of t contains it too"},
		{"exp(-v)", "v*t", []string{"second", "s", "v"}, "the function of t contains it too"},
		{"1", "1", []string{"second", "t"}, "distinct transform, time, and lag variables"},
		// 0 = integral 0*u: every u solves it when the forcing is 0, and none otherwise
		{"0", "t", []string{"first"}, "the kernel is zero"},
		{"0", "0", []string{"first"}, "the kernel is zero"},
	} {
		got, err := VolterraSolveString(tc.kernel, tc.forcing, "t", tc.extras...)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("VolterraSolveString(%s, %s, t, %v) = %q, %v, want an error that contains %q", tc.kernel, tc.forcing, tc.extras, got, err, tc.want)
		}
	}
	// Of the second kind a zero kernel leaves u = f.
	got, err := VolterraSolveString("0", "t", "t")
	if err != nil || answerLine(t, got, "solution") != "t" {
		t.Errorf("VolterraSolveString(0, t, t) = %q, %v, want solution = t", got, err)
	}
}

func TestAbelSolveString_MadeUpSymbolsAreUnused(t *testing.T) {
	got, err := AbelSolveString("s*t", "t")
	if err != nil {
		t.Fatalf("AbelSolveString(s*t, t): %v", err)
	}
	for key, want := range map[string]string{
		"laplace_forcing": "s/s1^2",
		"laplace_kernel":  "Gamma(1/2)/(sqrt(s1))",
		"solution":        "1/pi*diff(int((s*tau)/(sqrt((t - tau))), tau, 0, t), t)",
	} {
		if line := answerLine(t, got, key); line != want {
			t.Errorf("abel_solve(s*t, t): %s = %q, want %q", key, line, want)
		}
	}

	got, err = AbelSolveString("tau*t", "t")
	if err != nil {
		t.Fatalf("AbelSolveString(tau*t, t): %v", err)
	}
	for key, want := range map[string]string{
		"equation": "tau*t = int((1/sqrt(t - tau1))*u(tau1), tau1, 0, t)",
		"kernel":   "1/sqrt(tau1)",
		"solution": "1/pi*diff(int((tau*tau1)/(sqrt((t - tau1))), tau1, 0, t), t)",
	} {
		if line := answerLine(t, got, key); line != want {
			t.Errorf("abel_solve(tau*t, t): %s = %q, want %q", key, line, want)
		}
	}

	got, err = AbelSolveString("u*t", "t")
	if err != nil || !strings.HasSuffix(answerLine(t, got, "equation"), "*u1(tau), tau, 0, t)") || !strings.HasPrefix(answerLine(t, got, "transform_solution"), "U1(s) = ") {
		t.Errorf("AbelSolveString(u*t, t) = %q, %v, want the unknown u1 with the transform U1", got, err)
	}

	// The constant of a constant forcing is kept: the solution of 3 = A[u] is 3/(pi*sqrt(t)).
	got, err = AbelSolveString("3", "t")
	if err != nil {
		t.Fatalf("AbelSolveString(3, t): %v", err)
	}
	point := map[string]complex128{"t": 2}
	if g, w := exTestValue(t, answerLine(t, got, "solution"), point), exTestValue(t, "3/(pi*sqrt(t))", point); !exTestClose(g, w) {
		t.Errorf("abel_solve(3, t): solution = %q is %v at t = 2, want %v", answerLine(t, got, "solution"), g, w)
	}

	for _, tc := range []struct {
		forcing string
		extras  []string
		want    string
	}{
		{"q*t", []string{"1/2", "q"}, "already uses q"},
		{"s*t", []string{"1/2", "v", "s"}, "already uses s"},
		{"t", []string{"1/2", "t"}, "distinct"},
	} {
		got, err := AbelSolveString(tc.forcing, "t", tc.extras...)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("AbelSolveString(%s, t, %v) = %q, %v, want an error that contains %q", tc.forcing, tc.extras, got, err, tc.want)
		}
	}
}

func TestWienerHopfString_MadeUpSymbolsAreUnused(t *testing.T) {
	got, err := WienerHopfString("exp(-abs(t))", "w*exp(-t^2)", "t")
	if err != nil {
		t.Fatalf("WienerHopfString with w in the forcing: %v", err)
	}
	for key, want := range map[string]string{
		"fourier_convention": "F(w1) = int(f(t)*exp(-i*w1*t), t, -inf, inf)",
		"fourier_forcing":    "sqrt(pi)*w*exp((-1/4)*w1^2)",
		"fourier_kernel":     "(2*(1))/(((1))^2 + w1^2)",
	} {
		if line := answerLine(t, got, key); line != want {
			t.Errorf("wiener_hopf with w in the forcing: %s = %q, want %q", key, line, want)
		}
	}
	// U = F/K, at a point where the parameter w and the variable w1 differ.
	solved, ok := strings.CutPrefix(answerLine(t, got, "transform_solution"), "U(w1) = ")
	if !ok {
		t.Fatalf("transform_solution = %q, want U(w1) = ...", answerLine(t, got, "transform_solution"))
	}
	point := map[string]complex128{"w": complex(0.7, 0.3), "w1": 1.9}
	if g, w := exTestValue(t, solved, point), exTestValue(t, "sqrt(pi)*w*exp(-w1^2/4)*(1 + w1^2)/2", point); !exTestClose(g, w) {
		t.Errorf("transform_solution %q is %v at %v, want F/K = %v", solved, g, point, w)
	}

	got, err = WienerHopfString("exp(-abs(t))", "tau*exp(-t^2)", "t")
	if want := "tau*exp(-1*t^2) = int((exp(-1*abs(t-tau1)))*u(tau1), tau1, -inf, inf)"; err != nil || answerLine(t, got, "equation") != want {
		t.Errorf("wiener_hopf with tau in the forcing = %q, %v, want equation = %q", got, err, want)
	}

	if got, err := WienerHopfString("exp(-abs(t))", "w*exp(-t^2)", "t", "w"); err == nil || !strings.Contains(err.Error(), "already uses w") {
		t.Errorf("wiener_hopf with the taken frequency variable w = %q, %v, want an error", got, err)
	}
	if got, err := WienerHopfString("0", "exp(-t^2)", "t"); err == nil || !strings.Contains(err.Error(), "the kernel is zero") {
		t.Errorf("wiener_hopf with a zero kernel = %q, %v, want an error", got, err)
	}
}
