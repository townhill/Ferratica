package polynomial

import (
	"regexp"
	"strings"
	"testing"
)

func TestFourierString_Gaussian(t *testing.T) {
	got, err := FourierString("exp(-t^2)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString Gaussian returned error: %v", err)
	}
	for _, want := range []string{"sqrt(pi/(1))", "exp(-(w^2)/(4*(1)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Gaussian Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestFourierString_CausalExponential(t *testing.T) {
	got, err := FourierString("heaviside(t)*exp(-2*t)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString causal exponential returned error: %v", err)
	}
	if got != "1/((2) + i*w)" {
		t.Fatalf("FourierString causal exponential = %q, want %q", got, "1/((2) + i*w)")
	}
}

func TestFourierString_AbstractAffine(t *testing.T) {
	got, err := FourierString("y(2*t-3)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString abstract affine returned error: %v", err)
	}
	for _, want := range []string{"exp(i*((-3)/(2))*w)", "(1/abs(2))", "F_y((w)/(2))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected abstract affine Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestFourierString_Derivative(t *testing.T) {
	got, err := FourierString("diff(y(t), t)", "t", "w")
	if err != nil {
		t.Fatalf("FourierString derivative returned error: %v", err)
	}
	if !strings.Contains(got, "F_y(w)") {
		t.Fatalf("expected derivative Fourier transform to contain %q, got %q", "F_y(w)", got)
	}
	if !strings.Contains(got, "i*w") && !strings.Contains(got, "(0+1i)*w") {
		t.Fatalf("expected derivative Fourier transform to contain an imaginary frequency factor, got %q", got)
	}
}

func TestInverseFourierString_Gaussian(t *testing.T) {
	got, err := InverseFourierString("exp(-w^2)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString Gaussian returned error: %v", err)
	}
	for _, want := range []string{"1/(2*sqrt(pi*(1)))", "exp(-(t^2)/(4*(1)))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected inverse Gaussian Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestInverseFourierString_GaussianConstantFactorStaysInTimeVariable(t *testing.T) {
	got, err := InverseFourierString("pi*exp((-1/2)*w^2)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString scaled Gaussian returned error: %v", err)
	}
	if strings.Contains(got, "tan(") {
		t.Fatalf("expected scaled Gaussian inverse Fourier transform to stay in t, got %q", got)
	}
	for _, want := range []string{"sqrt(pi", "exp(-((t^2))/2)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected scaled Gaussian inverse Fourier transform to contain %q, got %q", want, got)
		}
	}
}

func TestInverseFourierString_Lorentzian(t *testing.T) {
	got, err := InverseFourierString("4/(w^2+4)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString Lorentzian returned error: %v", err)
	}
	if got != "exp(-(2)*abs(t))" {
		t.Fatalf("InverseFourierString Lorentzian = %q, want %q", got, "exp(-(2)*abs(t))")
	}
}

func TestInverseFourierString_CausalPole(t *testing.T) {
	got, err := InverseFourierString("1/(2+i*w)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString causal pole returned error: %v", err)
	}
	if got != "heaviside(t)*exp(-(2)*t)" {
		t.Fatalf("InverseFourierString causal pole = %q, want %q", got, "heaviside(t)*exp(-(2)*t)")
	}
}

func TestInverseFourierString_ProductRule(t *testing.T) {
	got, err := InverseFourierString("F_y(w)*F_z(w)", "w", "t")
	if err != nil {
		t.Fatalf("InverseFourierString product rule returned error: %v", err)
	}
	// No constant in front: the transform of conv(y, z) is F_y*F_z (Debnath-Bhatta Theorem 2.5.5,
	// p.41, in the convention without the factor 1/sqrt(2*pi)). The answer used to carry 1/(2*pi).
	if want := "conv(y(tau), z(t), tau, t)"; got != want {
		t.Fatalf("InverseFourierString product rule = %q, want %q", got, want)
	}
	back, err := FourierString(got, "t", "w")
	if err != nil || back != "F_y(w)*F_z(w)" {
		t.Fatalf("FourierString(%q) = %q, %v, want the product F_y(w)*F_z(w) back", got, back, err)
	}
}

func TestInverseFourierString_ProductRuleIntegrationVariable(t *testing.T) {
	for _, tc := range []struct{ expr, freq, time, want string }{
		// tau is the time variable
		{"F_y(w)*F_z(w)", "w", "tau", "conv(y(sigma), z(tau), sigma, tau)"},
		// tau is the frequency variable
		{"F_y(tau)*F_z(tau)", "tau", "t", "conv(y(sigma), z(t), sigma, t)"},
		// the functions are called tau and sigma
		{"F_tau(w)*F_sigma(w)", "w", "t", "conv(tau(tau1), sigma(t), tau1, t)"},
	} {
		got, err := InverseFourierString(tc.expr, tc.freq, tc.time)
		if err != nil || got != tc.want {
			t.Errorf("InverseFourierString(%s, %s, %s) = %q, %v, want %q", tc.expr, tc.freq, tc.time, got, err, tc.want)
		}
	}
}

func TestInverseFourierMethodString_ResidueLorentzian(t *testing.T) {
	got, err := InverseFourierMethodString("4/(w^2+4)", "w", "t", "residue")
	if err != nil {
		t.Fatalf("InverseFourierMethodString Lorentzian returned error: %v", err)
	}
	if got != "exp(-(2)*abs(t))" {
		t.Fatalf("InverseFourierMethodString Lorentzian = %q, want %q", got, "exp(-(2)*abs(t))")
	}
}

func TestInverseFourierMethodString_ResidueCausalPole(t *testing.T) {
	got, err := InverseFourierMethodString("1/(2+i*w)", "w", "t", "residue")
	if err != nil {
		t.Fatalf("InverseFourierMethodString causal pole returned error: %v", err)
	}
	if got != "heaviside(t)*exp(-(2)*t)" {
		t.Fatalf("InverseFourierMethodString causal pole = %q, want %q", got, "heaviside(t)*exp(-(2)*t)")
	}
}

// fourier(w*exp(-t^2)) read w as a parameter and answered in the same w.
func TestFourierString_ParameterNamedLikeTheFrequencyVariable(t *testing.T) {
	for _, form := range []string{"P*exp(-t^2)", "P*t*exp(-t^2)", "P^2*exp(-2*t^2) + P*exp(-t^2)", "exp(-3*t^2)*P"} {
		control, err := FourierString(strings.ReplaceAll(form, "P", "a"), "t", "")
		if err != nil {
			t.Errorf("fourier of %q with the parameter a: %v", form, err)
			continue
		}
		clash, err := FourierString(strings.ReplaceAll(form, "P", "w"), "t", "")
		if err != nil {
			t.Errorf("fourier of %q with the parameter w: %v", form, err)
			continue
		}
		if names := identifiersIn(clash); !names["w1"] {
			t.Errorf("fourier of %q with the parameter w is %q: no variable w1", form, clash)
			continue
		}
		sameValueUnderRenaming(t, form, control, [2]string{"a", "w"}, clash, [2]string{"w", "w1"})
		if got, err := FourierString(strings.ReplaceAll(form, "P", "w"), "t", "w"); err == nil {
			t.Errorf("fourier of %q with the parameter w and the variable w: got %q, want an error", form, got)
		}
		named, err := FourierString(strings.ReplaceAll(form, "P", "a"), "t", "w")
		if err != nil || named != control {
			t.Errorf("fourier of %q: %q (%v) with w given, %q without", form, named, err, control)
		}
	}
	for _, tc := range []struct{ expr, timeVar, want string }{
		{"w*y(t)", "t", "w*F_y(w1)"},
		{"w*exp(i*3*t)*y(t)", "t", "w*F_y(w1-3)"},
		{"y(w)", "w", "F_y(w1)"}, // the input's own variable is not reused
	} {
		if got, err := FourierString(tc.expr, tc.timeVar, ""); err != nil || got != tc.want {
			t.Errorf("fourier of %q in %s: got %q, %v; want %q", tc.expr, tc.timeVar, got, err, tc.want)
		}
	}
	if got, err := FourierString("exp(-t^2)", "t", "t"); err == nil {
		t.Errorf("fourier of exp(-t^2) in t with the variable t: got %q, want an error", got)
	}
}

// atPositiveTime rewrites abs(x) to (x) and the unit step heaviside(x) to 1 for a variable x. The test
// evaluator knows neither function, and both rewrites are exact at the positive test points of
// sameValueUnderRenaming.
func atPositiveTime(answer string) string {
	answer = regexp.MustCompile(`\babs\(`).ReplaceAllString(answer, "(")
	return regexp.MustCompile(`\bheaviside\(\w+\)`).ReplaceAllString(answer, "1")
}

// inverse_fourier(t*exp(-w^2)) read t as a parameter and answered in the same t.
func TestInverseFourierString_ParameterNamedLikeTheTimeVariable(t *testing.T) {
	for _, tc := range []struct{ form, method string }{
		{"P*exp(-w^2)", "auto"},
		{"P*(4/(w^2 + 4))", "auto"},
		{"P^2*exp(-2*w^2) + P*(6/(w^2 + 9))", "auto"},
		{"P*(4/(w^2 + 4))", "residue"},
		{"P*(1/(2 + i*w))", "residue"},
	} {
		control, err := InverseFourierMethodString(strings.ReplaceAll(tc.form, "P", "a"), "w", "", tc.method)
		if err != nil {
			t.Errorf("inverse_fourier (%s) of %q with the parameter a: %v", tc.method, tc.form, err)
			continue
		}
		clash, err := InverseFourierMethodString(strings.ReplaceAll(tc.form, "P", "t"), "w", "", tc.method)
		if err != nil {
			t.Errorf("inverse_fourier (%s) of %q with the parameter t: %v", tc.method, tc.form, err)
			continue
		}
		if names := identifiersIn(clash); !names["t1"] {
			t.Errorf("inverse_fourier (%s) of %q with the parameter t is %q: no variable t1", tc.method, tc.form, clash)
			continue
		}
		sameValueUnderRenaming(t, tc.method+" "+tc.form, atPositiveTime(control), [2]string{"a", "t"}, atPositiveTime(clash), [2]string{"t", "t1"})
		if got, err := InverseFourierMethodString(strings.ReplaceAll(tc.form, "P", "t"), "w", "t", tc.method); err == nil {
			t.Errorf("inverse_fourier (%s) of %q with the parameter t and the variable t: got %q, want an error", tc.method, tc.form, got)
		}
		named, err := InverseFourierMethodString(strings.ReplaceAll(tc.form, "P", "a"), "w", "t", tc.method)
		if err != nil || named != control {
			t.Errorf("inverse_fourier (%s) of %q: %q (%v) with t given, %q without", tc.method, tc.form, named, err, control)
		}
	}
	for _, tc := range []struct{ expr, want string }{
		{"t*F_y(w)", "t*y(t1)"},
		{"t*F_y(w)*F_z(w)", "t*conv(y(tau), z(t1), tau, t1)"},
	} {
		if got, err := InverseFourierString(tc.expr, "w", ""); err != nil || got != tc.want {
			t.Errorf("inverse_fourier of %q: got %q, %v; want %q", tc.expr, got, err, tc.want)
		}
	}
}

// The product rule names its integration variable from the product alone; a factor beside the
// product may hold the same name, and the two must not meet in the answer.
func TestInverseFourierString_ConvolutionVariableAvoidsTheWholeInput(t *testing.T) {
	for _, tc := range []struct{ expr, timeVar, method, want string }{
		{"tau*F_y(w)*F_z(w)", "", "auto", "tau*conv(y(sigma), z(t), sigma, t)"},
		{"tau*F_y(w)*F_z(w)", "x", "residue", "tau*conv(y(sigma), z(x), sigma, x)"},
		{"tau*sigma*F_y(w)*F_z(w)", "", "auto", "tau*sigma*conv(y(tau1), z(t), tau1, t)"},
		{"tau*F_y(w)*F_z(w) + tau*F_a(w)*F_b(w)", "", "auto", "tau*conv(y(sigma), z(t), sigma, t)+tau*conv(a(sigma), b(t), sigma, t)"},
		{"F_y(w)*F_z(w)", "tau", "auto", "conv(y(sigma), z(tau), sigma, tau)"},
		{"F_y(w)*F_z(w)", "", "auto", "conv(y(tau), z(t), tau, t)"},
		{"q*F_y(w)*F_z(w)", "", "auto", "q*conv(y(tau), z(t), tau, t)"},
	} {
		got, err := InverseFourierMethodString(tc.expr, "w", tc.timeVar, tc.method)
		if err != nil || got != tc.want {
			t.Errorf("inverse_fourier (%s) of %q: got %q, %v; want %q", tc.method, tc.expr, got, err, tc.want)
		}
	}
}

func TestRenameShadowingConvVariables(t *testing.T) {
	for _, tc := range []struct {
		answer string
		used   []string
		want   string
	}{
		{"conv(y(tau), z(t), tau, t)", nil, "conv(y(tau), z(t), tau, t)"},
		{"conv(y(tau), z(t), tau, t)", []string{"sigma", "t"}, "conv(y(tau), z(t), tau, t)"},
		{"tau*conv(y(tau), z(t), tau, t)", []string{"tau"}, "tau*conv(y(sigma), z(t), sigma, t)"},
		{"tau*conv(y(tau, tau1)*F_tau(tau), z(t), tau, t)", []string{"tau"}, "tau*conv(y(sigma, tau1)*F_tau(sigma), z(t), sigma, t)"},
		{"conv(f(tau), g(t), tau, t) + 2*conv(a(tau), b(t), tau, t)", []string{"tau", "sigma"}, "conv(f(tau1), g(t), tau1, t) + 2*conv(a(tau1), b(t), tau1, t)"},
		{"fourier_conv(y(tau), z(t), tau, t)", []string{"tau"}, "fourier_conv(y(tau), z(t), tau, t)"},
		{"conv(y(tau), z(t))", []string{"tau"}, "conv(y(tau), z(t))"},
		{"tau*conv(y(tau), z(t), tau, t", []string{"tau"}, "tau*conv(y(tau), z(t), tau, t"},
		{"tau*exp(-t)", []string{"tau"}, "tau*exp(-t)"},
	} {
		used := map[string]bool{}
		for _, name := range tc.used {
			used[name] = true
		}
		if got := renameShadowingConvVariables(tc.answer, used); got != tc.want {
			t.Errorf("%q with %v in the input: got %q, want %q", tc.answer, tc.used, got, tc.want)
		}
	}
}
