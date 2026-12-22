package polynomial

import (
	"strings"
	"testing"
)

func TestAbelIntegralString_PowerLaw(t *testing.T) {
	got, err := AbelIntegralString("1", "t")
	if err != nil {
		t.Fatalf("AbelIntegralString returned error: %v", err)
	}
	for _, want := range []string{"Gamma(1/2)", "Gamma(3/2)", "sqrt(t)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Abel integral to contain %q, got %q", want, got)
		}
	}
}

func TestAbelIntegralString_GeneralAlphaFormal(t *testing.T) {
	got, err := AbelIntegralString("exp(t)", "t", "1/3")
	if err != nil {
		t.Fatalf("AbelIntegralString general alpha returned error: %v", err)
	}
	// "(t-tau)^-1/3" was the old printer's text, which re-parses as ((t-tau)^-1)/3; the exponent
	// -1/3 is now parenthesised (Ferratica-packq).
	for _, want := range []string{"int(", "exp(tau)", "(t-tau)^(-1/3)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected general-alpha Abel integral to contain %q, got %q", want, got)
		}
	}
}

func TestInverseAbelString_PowerLaw(t *testing.T) {
	got, err := InverseAbelString("sqrt(t)", "t")
	if err != nil {
		t.Fatalf("InverseAbelString returned error: %v", err)
	}
	if !strings.Contains(got, "Gamma(1/2)") || !strings.Contains(got, "Gamma(3/2)") {
		t.Fatalf("expected inverse Abel power law to contain Gamma ratio data, got %q", got)
	}
}

func TestInverseAbelString_Formal(t *testing.T) {
	got, err := InverseAbelString("exp(t)", "t")
	if err != nil {
		t.Fatalf("InverseAbelString formal returned error: %v", err)
	}
	for _, want := range []string{"1/pi", "diff(", "int(", "sqrt((t - tau))"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected formal inverse Abel operator to contain %q, got %q", want, got)
		}
	}
}

func TestVolterraConvolutionString_PowerLaw(t *testing.T) {
	got, err := VolterraConvolutionString("tau^(-1/2)", "1", "t")
	if err != nil {
		t.Fatalf("VolterraConvolutionString returned error: %v", err)
	}
	for _, want := range []string{"Gamma(1/2)", "Gamma(3/2)", "sqrt(t)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected Volterra convolution to contain %q, got %q", want, got)
		}
	}
}

func TestVolterraConvolutionString_Formal(t *testing.T) {
	got, err := VolterraConvolutionString("exp(-tau)", "exp(t)", "t")
	if err != nil {
		t.Fatalf("VolterraConvolutionString formal returned error: %v", err)
	}
	for _, want := range []string{"int(", "exp(-((t-tau)))", "exp(tau)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected formal Volterra convolution to contain %q, got %q", want, got)
		}
	}
}

// The operators are linear, so a constant function keeps its constant: A[c] = c*A[1]. It used
// to be dropped, and abel_integral(3, t) gave A[1].
func TestAbelIntegralString_ConstantIsKept(t *testing.T) {
	point := map[string]complex128{"t": 2, "q": complex(1.5, 0.5), "tau": complex(-0.7, 0.2)}
	for _, tc := range []struct {
		expr   string
		extras []string
		want   string // the value, as an expression
	}{
		// integral_0^t c/sqrt(t-tau) dtau = 2*c*sqrt(t)
		{"3", nil, "6*sqrt(t)"},
		{"q", nil, "2*q*sqrt(t)"},
		{"q+1", nil, "2*(q+1)*sqrt(t)"},
		{"1/q", nil, "2*sqrt(t)/q"},
		// tau is a parameter here, not the integration variable
		{"tau", nil, "2*tau*sqrt(t)"},
		// integral_0^t c*(t-tau)^(-1/3) dtau = (3/2)*c*t^(2/3)
		{"5", []string{"1/3"}, "(15/2)*t^(2/3)"},
		{"1", nil, "2*sqrt(t)"},
		// a constant that is zero without being written 0
		{"q - q", nil, "0"},
	} {
		got, err := AbelIntegralString(tc.expr, "t", tc.extras...)
		if err != nil {
			t.Errorf("AbelIntegralString(%s, t, %v): %v", tc.expr, tc.extras, err)
			continue
		}
		if strings.Contains(got, "int(") {
			t.Errorf("AbelIntegralString(%s, t, %v) = %q, want the closed form", tc.expr, tc.extras, got)
			continue
		}
		if g, w := exTestValue(t, got, point), exTestValue(t, tc.want, point); !exTestClose(g, w) {
			t.Errorf("AbelIntegralString(%s, t, %v) = %q is %v at %v, want %v", tc.expr, tc.extras, got, g, point, w)
		}
	}
}

func TestAbelOperators_ZeroInput(t *testing.T) {
	for name, call := range map[string]func() (string, error){
		"abel_integral(0, t)":          func() (string, error) { return AbelIntegralString("0", "t") },
		"inverse_abel(0, t)":           func() (string, error) { return InverseAbelString("0", "t") },
		"inverse_abel(0, t, 1/3)":      func() (string, error) { return InverseAbelString("0", "t", "1/3") },
		"volterra_convolution(tau, 0)": func() (string, error) { return VolterraConvolutionString("tau", "0", "t") },
		"volterra_convolution(0, t)":   func() (string, error) { return VolterraConvolutionString("0", "t", "t") },
	} {
		if got, err := call(); err != nil || got != "0" {
			t.Errorf("%s = %q, %v, want 0", name, got, err)
		}
	}
}

// The integration variable is a symbol the answer adds. With a parameter tau in the function,
// int(...*(tau*exp(tau)), tau, 0, t) would integrate over the parameter.
func TestAbelOperators_IntegrationVariableIsUnused(t *testing.T) {
	for _, tc := range []struct {
		name string
		got  func() (string, error)
		want string
	}{
		{"abel_integral(tau*exp(t), t)", func() (string, error) { return AbelIntegralString("tau*exp(t)", "t") },
			"int((1/sqrt(t-tau1))*(tau*exp(tau1)), tau1, 0, t)"},
		{"abel_integral(tau*tau1*exp(t), t)", func() (string, error) { return AbelIntegralString("tau*tau1*exp(t)", "t") },
			"int((1/sqrt(t-tau2))*(tau*tau1*exp(tau2)), tau2, 0, t)"},
		// the time variable is called tau
		{"abel_integral(exp(tau), tau)", func() (string, error) { return AbelIntegralString("exp(tau)", "tau") },
			"int((1/sqrt(tau-tau1))*(exp(tau1)), tau1, 0, tau)"},
		{"abel_integral(exp(t), t, 1/3, v)", func() (string, error) { return AbelIntegralString("exp(t)", "t", "1/3", "v") },
			"int(((t-v)^(-1/3))*(exp(v)), v, 0, t)"},
		{"inverse_abel(tau*exp(t), t)", func() (string, error) { return InverseAbelString("tau*exp(t)", "t") },
			"1/pi*diff(int((tau*exp(tau1))/(sqrt((t - tau1))), tau1, 0, t), t)"},
		// without a clash the name is tau, as before
		{"abel_integral(exp(t), t)", func() (string, error) { return AbelIntegralString("exp(t)", "t") },
			"int((1/sqrt(t-tau))*(exp(tau)), tau, 0, t)"},
	} {
		if got, err := tc.got(); err != nil || got != tc.want {
			t.Errorf("%s = %q, %v, want %q", tc.name, got, err, tc.want)
		}
	}

	// A name that is given is not changed: one that the function contains, or the time variable,
	// is an error.
	for _, tc := range []struct {
		name string
		got  func() (string, error)
		want string
	}{
		{"abel_integral(q*exp(t), t, 1/2, q)", func() (string, error) { return AbelIntegralString("q*exp(t)", "t", "1/2", "q") }, "already uses q"},
		{"abel_integral(exp(t), t, 1/2, t)", func() (string, error) { return AbelIntegralString("exp(t)", "t", "1/2", "t") }, "distinct time and lag variables"},
		{"inverse_abel(q*exp(t), t, 1/2, q)", func() (string, error) { return InverseAbelString("q*exp(t)", "t", "1/2", "q") }, "already uses q"},
		{"inverse_abel(exp(t), t, 1/2, t)", func() (string, error) { return InverseAbelString("exp(t)", "t", "1/2", "t") }, "distinct time and lag variables"},
		{"abel_integral(exp(t), t, 1/2, 2*v)", func() (string, error) { return AbelIntegralString("exp(t)", "t", "1/2", "2*v") }, "is not a variable name"},
	} {
		if got, err := tc.got(); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s = %q, %v, want an error that contains %q", tc.name, got, err, tc.want)
		}
	}
}

// Debnath-Bhatta (6.4.16): the solution of g(t) = integral_0^t u(tau)/(t-tau)^alpha dtau is
// u(t) = sin(pi*alpha)/pi * d/dt integral_0^t g(tau)*(t-tau)^(alpha-1) dtau, with g at the
// integration variable. The formal answer is compared, by quadrature and a central difference,
// with the closed form of the power law, which is a separate route.
func TestInverseAbelString_FormalAnswerHoldsTheFunctionAtTau(t *testing.T) {
	const at, h = 2.0, 1e-3
	for _, tc := range []struct {
		formal string   // not a bare power, so the answer is the formal one
		closed string   // a bare power: the same function up to the factor
		factor float64  // formal = factor * closed
		extras []string // alpha
		m      int      // the substitution tau = t - v^m removes the singularity
	}{
		{"3*t", "t", 3, nil, 2},
		{"t*2", "t", 2, []string{"1/3"}, 3},
		{"5*t^2", "t^2", 5, []string{"2/3"}, 3},
		{"t^2/4", "t^2", 0.25, nil, 2},
	} {
		got, err := InverseAbelString(tc.formal, "t", tc.extras...)
		if err != nil {
			t.Errorf("InverseAbelString(%s, t, %v): %v", tc.formal, tc.extras, err)
			continue
		}
		prefactor, rest, ok := strings.Cut(got, "*diff(")
		if !ok {
			t.Errorf("InverseAbelString(%s, t, %v) = %q, want prefactor*diff(int(...), t)", tc.formal, tc.extras, got)
			continue
		}
		args := intCallArgs(t, rest)
		if len(args) != 4 || args[1] != "tau" || args[2] != "0" || args[3] != "t" {
			t.Errorf("InverseAbelString(%s, t, %v) = %q, want an integral over tau from 0 to t", tc.formal, tc.extras, got)
			continue
		}
		integral := func(upper float64) complex128 {
			return midpointIntegral(t, args[0], "tau", upper, tc.m, map[string]complex128{"t": complex(upper, 0)})
		}
		derivative := (integral(at+h) - integral(at-h)) / complex(2*h, 0)
		value := exTestValue(t, prefactor, nil) * derivative

		closed, err := InverseAbelString(tc.closed, "t", tc.extras...)
		if err != nil {
			t.Fatalf("InverseAbelString(%s, t, %v): %v", tc.closed, tc.extras, err)
		}
		want := complex(tc.factor, 0) * exTestValue(t, closed, map[string]complex128{"t": at})
		if !testNear(value, want, 1e-5) {
			t.Errorf("InverseAbelString(%s, t, %v) = %q is %v at t = %v, but %v times the closed form %q is %v", tc.formal, tc.extras, got, value, at, tc.factor, closed, want)
		}
	}
}

func TestInverseAbelString_ConstantIsKept(t *testing.T) {
	point := map[string]complex128{"t": 2, "q": complex(1.5, 0.5)}
	for _, tc := range []struct {
		expr   string
		extras []string
		want   string
	}{
		// A[t^(-1/2)] = Beta(1/2, 1/2) = pi, so the solution of A[u] = c is c/(pi*sqrt(t)).
		{"3", nil, "3/(pi*sqrt(t))"},
		{"q", nil, "q/(pi*sqrt(t))"},
		// A_alpha[t^(alpha-1)] = Beta(1-alpha, alpha) = pi/sin(pi*alpha)
		{"3", []string{"1/3"}, "3*sin(pi/3)/pi*t^(-2/3)"},
	} {
		got, err := InverseAbelString(tc.expr, "t", tc.extras...)
		if err != nil {
			t.Errorf("InverseAbelString(%s, t, %v): %v", tc.expr, tc.extras, err)
			continue
		}
		if g, w := exTestValue(t, got, point), exTestValue(t, tc.want, point); !exTestClose(g, w) {
			t.Errorf("InverseAbelString(%s, t, %v) = %q is %v at %v, want %v", tc.expr, tc.extras, got, g, point, w)
		}
	}
}

func TestVolterraConvolutionString_ConstantsAreKept(t *testing.T) {
	point := map[string]complex128{"t": 2, "q": complex(1.5, 0.5)}
	for _, tc := range []struct{ kernel, expr, want string }{
		{"3", "t", "3*t^2/2"},             // integral_0^t 3*tau dtau
		{"q", "3", "3*q*t"},               // integral_0^t q*3 dtau
		{"tau", "q", "q*t^2/2"},           // integral_0^t (t-tau)*q dtau
		{"q", "q+1", "q*(q+1)*t"},         // both constant
		{"tau^2", "t^3", "t^6/60"},        // Beta(3, 4) = 2!*3!/6! = 1/60, as before
		{"tau^(-1/2)", "5", "10*sqrt(t)"}, // integral_0^t 5/sqrt(t-tau) dtau
	} {
		got, err := VolterraConvolutionString(tc.kernel, tc.expr, "t")
		if err != nil {
			t.Errorf("VolterraConvolutionString(%s, %s, t): %v", tc.kernel, tc.expr, err)
			continue
		}
		if g, w := exTestValue(t, got, point), exTestValue(t, tc.want, point); !exTestClose(g, w) {
			t.Errorf("VolterraConvolutionString(%s, %s, t) = %q is %v at %v, want %v", tc.kernel, tc.expr, got, g, point, w)
		}
	}
}

// The kernel is written in the lag variable and the function in the time variable, so tau in
// the function, or t in the kernel, has no single reading. It used to be read as the lag
// variable: volterra_convolution(exp(-tau), tau*exp(t), t) integrated tau*exp(tau).
func TestVolterraConvolutionString_DeclinesAnInputItCannotRead(t *testing.T) {
	for _, tc := range []struct {
		kernel, expr string
		extras       []string
		want         string
	}{
		{"exp(-tau)", "tau*exp(t)", nil, "the function of t contains it too"},
		{"exp(-tau)", "tau", nil, "the function of t contains it too"},
		{"exp(-t)", "1", nil, "must not contain t"},
		{"tau*t", "exp(t)", nil, "must not contain t"},
		{"exp(-tau)", "1", []string{"t"}, "distinct time and lag variables"},
		{"exp(-v)", "v*exp(t)", []string{"v"}, "the function of t contains it too"},
	} {
		got, err := VolterraConvolutionString(tc.kernel, tc.expr, "t", tc.extras...)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("VolterraConvolutionString(%s, %s, t, %v) = %q, %v, want an error that contains %q", tc.kernel, tc.expr, tc.extras, got, err, tc.want)
		}
	}

	// With another lag variable named, tau in the function is a parameter.
	got, err := VolterraConvolutionString("exp(v)", "tau*exp(t)", "t", "v")
	if want := "int((exp(t-v))*(tau*exp(v)), v, 0, t)"; err != nil || got != want {
		t.Errorf("volterra_convolution(exp(v), tau*exp(t), t, v) = %q, %v, want %q", got, err, want)
	}
	// What was read before is read as before.
	got, err = VolterraConvolutionString("exp(-tau)", "exp(t)", "t")
	if err != nil || !strings.Contains(got, ", tau, 0, t)") || !strings.Contains(got, "exp(tau)") {
		t.Errorf("volterra_convolution(exp(-tau), exp(t), t) = %q, %v", got, err)
	}
}
