package polynomial

import (
	"strings"
	"testing"
)

func TestFourierSeriesString_Constant(t *testing.T) {
	got, err := FourierSeriesString("1", "t", "3")
	if err != nil {
		t.Fatalf("FourierSeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"period = 2*pi",
		"a_0 = 2",
		"a_1 = 0",
		"b_1 = 0",
		"partial_sum_3 = 1",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Fourier series output to contain %q, got %q", want, got)
		}
	}
}

func TestFourierSeriesString_Cosine(t *testing.T) {
	got, err := FourierSeriesString("cos(t)", "t", "2")
	if err != nil {
		t.Fatalf("FourierSeriesString returned error: %v", err)
	}
	for _, want := range []string{
		"a_0 = 0",
		"a_1 = 1",
		"b_1 = 0",
		"partial_sum_2 = cos(t)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected cosine series output to contain %q, got %q", want, got)
		}
	}
}

func TestFourierConvolutionString_Gaussian(t *testing.T) {
	got, err := FourierConvolutionString("exp(-t^2)", "exp(-t^2)", "t")
	if err != nil {
		t.Fatalf("FourierConvolutionString returned error: %v", err)
	}
	for _, want := range []string{
		"convolution = int(",
		"left_transform = sqrt(pi/(1))*exp(-(w^2)/(4*(1)))",
		"right_transform = sqrt(pi/(1))*exp(-(w^2)/(4*(1)))",
		"transform_product = pi*exp((-1/2)*w^2)",
		"closed_form =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Fourier convolution output to contain %q, got %q", want, got)
		}
	}
	if strings.Contains(got, "tan(") {
		t.Fatalf("expected Gaussian convolution closed form to stay in the time variable, got %q", got)
	}
}

func TestFourierPDESolveString_Wave(t *testing.T) {
	got, err := FourierPDESolveString("wave", "a", "f(x)", "x", "t", "g(x)")
	if err != nil {
		t.Fatalf("FourierPDESolveString wave returned error: %v", err)
	}
	for _, want := range []string{
		"problem = whole-line wave equation",
		"equation = u_tt = (a^2)*u_xx",
		"solution = (1/2)*((f(x+a*t)) + (f(x-a*t))) + (1/(2*(a)))*int(g(xi), xi, x - (a)*t, x + (a)*t)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected wave PDE output to contain %q, got %q", want, got)
		}
	}
}

func TestFourierPDESolveString_Heat(t *testing.T) {
	got, err := FourierPDESolveString("heat", "a", "f(x)", "x", "t")
	if err != nil {
		t.Fatalf("FourierPDESolveString heat returned error: %v", err)
	}
	for _, want := range []string{
		"problem = whole-line heat equation",
		"equation = u_t = (a^2)*u_xx",
		"solution = (1/(2*(a)*sqrt(pi*t)))*int((f(tau))*(exp(-((x - tau)^2)/(4*(a^2)*t))), tau, -inf, inf)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected heat PDE output to contain %q, got %q", want, got)
		}
	}
}

// The integration variable and the frequency variable are symbols the answer adds. With a
// parameter tau in f, int((tau*exp(-tau^2))*..., tau, -inf, inf) would integrate over it; with a
// parameter w, the transform sqrt(pi)*w*exp(-w^2/4) would read it as the frequency.
func TestFourierConvolutionString_MadeUpSymbolsAreUnused(t *testing.T) {
	for _, tc := range []struct {
		left, right, variable string
		lines                 map[string]string
	}{
		{"tau*exp(-x^2)", "exp(-x^2)", "x", map[string]string{
			"convolution":       "int((tau*exp(-((sigma^2))))*(exp(-(((x-sigma)^2)))), sigma, -inf, inf)",
			"transform_product": "pi*tau*exp((-1/2)*w^2)",
		}},
		{"w*exp(-x^2)", "exp(-x^2)", "x", map[string]string{
			"convolution":       "int((w*exp(-((tau^2))))*(exp(-(((x-tau)^2)))), tau, -inf, inf)",
			"left_transform":    "sqrt(pi)*w*exp((-1/4)*w1^2)",
			"transform_product": "pi*w*exp((-1/2)*w1^2)",
		}},
		// the variable is called w, or tau
		{"exp(-w^2)", "exp(-w^2)", "w", map[string]string{
			"convolution":       "int((exp(-((tau^2))))*(exp(-(((w-tau)^2)))), tau, -inf, inf)",
			"transform_product": "pi*exp((-1/2)*w1^2)",
		}},
		{"sigma*exp(-tau^2)", "exp(-tau^2)", "tau", map[string]string{
			"convolution": "int((sigma*exp(-((tau1^2))))*(exp(-(((tau-tau1)^2)))), tau1, -inf, inf)",
		}},
		// without a clash the names are tau and w, as before
		{"exp(-x^2)", "exp(-x^2)", "x", map[string]string{
			"convolution":       "int((exp(-((tau^2))))*(exp(-(((x-tau)^2)))), tau, -inf, inf)",
			"transform_product": "pi*exp((-1/2)*w^2)",
		}},
	} {
		got, err := FourierConvolutionString(tc.left, tc.right, tc.variable)
		if err != nil {
			t.Errorf("FourierConvolutionString(%s, %s, %s): %v", tc.left, tc.right, tc.variable, err)
			continue
		}
		for key, want := range tc.lines {
			if line := answerLine(t, got, key); line != want {
				t.Errorf("fourier_conv(%s, %s, %s): %s = %q, want %q", tc.left, tc.right, tc.variable, key, line, want)
			}
		}
	}

	for _, tc := range []struct{ left, tau, want string }{
		{"q*exp(-x^2)", "q", "already uses q"},
		{"exp(-x^2)", "x", "must differ from x"},
	} {
		got, err := FourierConvolutionString(tc.left, "exp(-x^2)", "x", tc.tau)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("FourierConvolutionString(%s, exp(-x^2), x, %s) = %q, %v, want an error that contains %q", tc.left, tc.tau, got, err, tc.want)
		}
	}
	got, err := FourierConvolutionString("exp(-x^2)", "exp(-x^2)", "x", "v")
	if err != nil || !strings.HasSuffix(answerLine(t, got, "convolution"), ", v, -inf, inf)") {
		t.Errorf("fourier_conv with the integration variable v = %q, %v", got, err)
	}
}

// The closed form is the convolution itself: for two Gaussians exp(-x^2) it is
// sqrt(pi/2)*exp(-x^2/2), with a parameter in front when one factor has it. For two unknown
// functions it is conv(f, g), with no constant, as for the Gaussians.
func TestFourierConvolutionString_ClosedForm(t *testing.T) {
	point := map[string]complex128{"x": 0.4, "w": complex(0.7, 0.3), "tau": complex(-1.1, 0.2)}
	for _, tc := range []struct{ left, want string }{
		{"exp(-x^2)", "sqrt(pi/2)*exp(-x^2/2)"},
		{"w*exp(-x^2)", "w*sqrt(pi/2)*exp(-x^2/2)"},
		{"tau*exp(-x^2)", "tau*sqrt(pi/2)*exp(-x^2/2)"},
	} {
		got, err := FourierConvolutionString(tc.left, "exp(-x^2)", "x")
		if err != nil {
			t.Errorf("FourierConvolutionString(%s, exp(-x^2), x): %v", tc.left, err)
			continue
		}
		closed := answerLine(t, got, "closed_form")
		if g, w := exTestValue(t, closed, point), exTestValue(t, tc.want, point); !exTestClose(g, w) {
			t.Errorf("fourier_conv(%s, exp(-x^2), x): closed_form = %q is %v at %v, want %v", tc.left, closed, g, point, w)
		}
	}
	got, err := FourierConvolutionString("f(x)", "g(x)", "x")
	if want := "conv(f(tau), g(x), tau, x)"; err != nil || answerLine(t, got, "closed_form") != want {
		t.Errorf("fourier_conv(f(x), g(x), x) = %q, %v, want closed_form = %q", got, err, want)
	}
}

func TestFourierPDESolveString_IntegrationVariableIsUnused(t *testing.T) {
	for _, tc := range []struct {
		args []string
		want string // the end of the solution line
	}{
		{[]string{"wave", "a", "xi*sin(x)", "x", "t", "cos(x)"}, "*int(cos(u), u, x - (a)*t, x + (a)*t)"},
		{[]string{"wave", "a", "sin(xi)", "xi", "t", "u*cos(xi)"}, "*int(u*cos(xi1), xi1, xi - (a)*t, xi + (a)*t)"},
		{[]string{"wave", "xi", "sin(x)", "x", "t", "cos(x)"}, "*int(cos(u), u, x - (xi)*t, x + (xi)*t)"},
		{[]string{"heat", "a", "tau*exp(-x^2)", "x", "t"}, "*int((tau*exp(-((u^2))))*(exp(-((x - u)^2)/(4*(a^2)*t))), u, -inf, inf)"},
		{[]string{"heat", "tau", "exp(-x^2)", "x", "t"}, "*int((exp(-((u^2))))*(exp(-((x - u)^2)/(4*(tau^2)*t))), u, -inf, inf)"},
		// without a clash the names are xi and tau, as before
		{[]string{"wave", "a", "sin(x)", "x", "t", "cos(x)"}, "*int(cos(xi), xi, x - (a)*t, x + (a)*t)"},
		{[]string{"heat", "a", "exp(-x^2)", "x", "t"}, "*int((exp(-((tau^2))))*(exp(-((x - tau)^2)/(4*(a^2)*t))), tau, -inf, inf)"},
	} {
		got, err := FourierPDESolveString(tc.args[0], tc.args[1], tc.args[2], tc.args[3], tc.args[4], tc.args[5:]...)
		if err != nil {
			t.Errorf("FourierPDESolveString(%v): %v", tc.args, err)
			continue
		}
		if solution := answerLine(t, got, "solution"); !strings.HasSuffix(solution, tc.want) {
			t.Errorf("pde_solve_fourier(%v): solution = %q, want it to end with %q", tc.args, solution, tc.want)
		}
	}
}

// a is a constant of the equation. Written as a sum it used to be pasted in without parentheses:
// (c+1^2)*u_xx and sin(x+c+1*t).
func TestFourierPDESolveString_SpeedIsAConstant(t *testing.T) {
	point := map[string]complex128{"x": 0.3, "t": 0.7, "c": complex(0.5, 0.2)}
	for _, a := range []string{"c+1", "c - 1", "2", "-2", "c/3", "-c"} {
		got, err := FourierPDESolveString("wave", a, "sin(x)", "x", "t", "cos(x)")
		if err != nil {
			t.Errorf("wave with a = %s: %v", a, err)
			continue
		}
		// d'Alembert: (f(x + a*t) + f(x - a*t))/2 is the part before the integral.
		solution := answerLine(t, got, "solution")
		travelling, _, ok := strings.Cut(solution, " + (1/(2*")
		if !ok {
			t.Errorf("wave with a = %s: solution = %q, want the two travelling waves and an integral", a, solution)
			continue
		}
		want := "(sin(x + (" + a + ")*t) + sin(x - (" + a + ")*t))/2"
		if g, w := exTestValue(t, travelling, point), exTestValue(t, want, point); !exTestClose(g, w) {
			t.Errorf("wave with a = %s: %q is %v at %v, want %v", a, travelling, g, point, w)
		}
		// The limits of the integral are x -+ a*t.
		args := intCallArgs(t, solution)
		if len(args) != 4 {
			t.Errorf("wave with a = %s: solution = %q, want an integral with two limits", a, solution)
			continue
		}
		for k, limit := range map[int]string{2: "x - (" + a + ")*t", 3: "x + (" + a + ")*t"} {
			if g, w := exTestValue(t, args[k], point), exTestValue(t, limit, point); !exTestClose(g, w) {
				t.Errorf("wave with a = %s: limit %q is %v at %v, want %v", a, args[k], g, point, w)
			}
		}
		// The coefficient of u_xx is a^2.
		coefficient, _ := strings.CutSuffix(strings.TrimPrefix(answerLine(t, got, "equation"), "u_tt = "), "*u_xx")
		if g, w := exTestValue(t, coefficient, point), exTestValue(t, "("+a+")^2", point); !exTestClose(g, w) {
			t.Errorf("wave with a = %s: the coefficient %q is %v at %v, want %v", a, coefficient, g, point, w)
		}

		heat, err := FourierPDESolveString("heat", a, "exp(-x^2)", "x", "t")
		if err != nil {
			t.Errorf("heat with a = %s: %v", a, err)
			continue
		}
		coefficient, _ = strings.CutSuffix(strings.TrimPrefix(answerLine(t, heat, "equation"), "u_t = "), "*u_xx")
		if g, w := exTestValue(t, coefficient, point), exTestValue(t, "("+a+")^2", point); !exTestClose(g, w) {
			t.Errorf("heat with a = %s: the coefficient %q is %v at %v, want %v", a, coefficient, g, point, w)
		}
	}

	// The whole-line formulas hold for a constant a only.
	for _, tc := range []struct {
		args []string
		want string
	}{
		{[]string{"wave", "x", "sin(x)", "x", "t", "cos(x)"}, "a must be constant"},
		{[]string{"wave", "c*t", "sin(x)", "x", "t", "cos(x)"}, "a must be constant"},
		{[]string{"heat", "2*t", "exp(-x^2)", "x", "t"}, "a must be constant"},
		{[]string{"heat", "1+x", "exp(-x^2)", "x", "t"}, "a must be constant"},
		{[]string{"wave", "0", "sin(x)", "x", "t", "cos(x)"}, "a must not be zero"},
		{[]string{"heat", "0", "exp(-x^2)", "x", "t"}, "a must not be zero"},
		{[]string{"wave", "a", "sin(x)", "x", "x", "cos(x)"}, "distinct space and time variables"},
	} {
		got, err := FourierPDESolveString(tc.args[0], tc.args[1], tc.args[2], tc.args[3], tc.args[4], tc.args[5:]...)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("FourierPDESolveString(%v) = %q, %v, want an error that contains %q", tc.args, got, err, tc.want)
		}
	}
}
