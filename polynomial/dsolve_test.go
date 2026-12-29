package polynomial

import (
	"strings"
	"testing"
)

func TestDSolveFirstOrderFamilies(t *testing.T) {
	tests := []struct {
		name     string
		ode      string
		variable string
		contains []string
	}{
		{
			name: "linear integrating factor",
			ode:  "diff(y(x),x)+y(x)=x",
			contains: []string{
				"type = first_order_linear",
				"integrating_factor = exp(x)",
				"general_solution = y = (C1 + (x - 1)*exp(x)) / exp(x)",
			},
		},
		{
			name: "prime notation",
			ode:  "y' + y = x",
			contains: []string{
				"type = first_order_linear",
				"normal_form = y' + (1)*y = x",
			},
		},
		{
			name: "separable",
			ode:  "diff(y(x),x)=x/y(x)",
			contains: []string{
				"type = separable_first_order",
				"implicit_solution = (1/2)*y^2 = (1/2)*x^2 + C1",
			},
		},
		{
			name: "exact nonlinear differential form",
			ode:  "(2*x*y(x)+y(x)^2)+(x^2+2*x*y(x))*diff(y(x),x)=0",
			contains: []string{
				"type = exact_first_order",
				"potential = y*x^2 + y^2*x",
				"implicit_solution = y*x^2 + y^2*x = C1",
			},
		},
		{
			name: "bernoulli",
			ode:  "diff(y(x),x)+y(x)=y(x)^2",
			contains: []string{
				"type = bernoulli_first_order",
				"substitution = v = y^(1-n)",
				"general_solution = y = ((C1 + exp(-x)) / exp(-x))^(-1)",
			},
		},
		{
			name:     "bernoulli non-x independent variable",
			ode:      "diff(y(t),t)+y(t)=y(t)^2",
			variable: "t",
			contains: []string{
				"type = bernoulli_first_order",
				"general_solution = y = ((C1 + exp(-t)) / exp(-t))^(-1)",
			},
		},
		{
			name: "homogeneous also linear",
			ode:  "diff(y(x),x)=(x+y(x))/x",
			contains: []string{
				"type = first_order_linear",
				"general_solution = y = x*C1 + x*log(x)",
			},
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			variable := tt.variable
			if variable == "" {
				variable = "x"
			}
			out, err := DSolveString(tt.ode, "y", variable)
			if err != nil {
				t.Fatalf("DSolveString returned error: %v", err)
			}
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output %q missing %q", out, want)
				}
			}
		})
	}
}

func TestDSolveConstantCoefficientAndUnsupported(t *testing.T) {
	tests := []struct {
		name     string
		ode      string
		contains []string
	}{
		{
			name: "oscillator",
			ode:  "diff(y(x),x,2)+y(x)=0",
			contains: []string{
				"type = constant_coefficient_linear",
				"homogeneous_basis = [cos(x), sin(x)]",
				"general_solution = y = C1*(cos(x)) + C2*(sin(x))",
			},
		},
		{
			name: "hyperbolic roots",
			ode:  "diff(y(x),x,2)-y(x)=0",
			contains: []string{
				"characteristic = r^2 - 1",
				"homogeneous_basis = [exp(x), exp(-x)]",
			},
		},
		{
			name: "repeated characteristic root",
			ode:  "diff(y(x),x,2)-2*diff(y(x),x)+y(x)=0",
			contains: []string{
				"characteristic = r^2 - 2*r + 1",
				"homogeneous_basis = [exp(x), x*(exp(x))]",
				"general_solution = y = C1*(exp(x)) + C2*(x*(exp(x)))",
			},
		},
		{
			name: "complex roots with nonzero real part",
			ode:  "diff(y(x),x,2)-2*diff(y(x),x)+2*y(x)=0",
			contains: []string{
				"characteristic = r^2 - 2*r + 2",
				"homogeneous_basis = [exp(x)*cos(x), exp(x)*sin(x)]",
				"general_solution = y = C1*(exp(x)*cos(x)) + C2*(exp(x)*sin(x))",
			},
		},
		{
			name: "irrational real characteristic roots",
			ode:  "-diff(y(x),x,2)-3*diff(y(x),x)+2*y(x)=0",
			contains: []string{
				"characteristic = -(r^2) - 3*r + 2",
				"sqrt(17)",
				"homogeneous_solution = C1*(exp(((-3 - sqrt(17))/2)*x)) + C2*(exp(((-3 + sqrt(17))/2)*x))",
			},
		},
		{
			name: "irrational imaginary characteristic roots",
			ode:  "diff(y(x),x,2)+2*y(x)=0",
			contains: []string{
				"characteristic = r^2 + 2",
				"homogeneous_basis = [cos(sqrt(2)*x), sin(sqrt(2)*x)]",
			},
		},
		{
			name: "nonresonant exponential forcing closed particular",
			ode:  "diff(y(x),x,2)-3*diff(y(x),x)+2*y(x)-exp(3*x)=0",
			contains: []string{
				"forcing = exp(3*x)",
				"particular_solution = (1/2)*exp(3*x)",
				"general_solution = y = exp(2*x)*C1 + exp(x)*C2 + (1/2)*exp(3*x)",
			},
		},
		{
			name: "negative exponential forcing closed particular",
			ode:  "diff(y(x),x,2)-3*diff(y(x),x)+2*y(x)+exp(3*x)=0",
			contains: []string{
				"forcing = -exp(3*x)",
				"particular_solution = (-1/2)*exp(3*x)",
			},
		},
		{
			name: "negative leading coefficient with radical roots and exponential forcing",
			ode:  "-diff(y(x),x,2)-3*diff(y(x),x)+2*y(x)-exp(3*x)=0",
			contains: []string{
				"characteristic = -(r^2) - 3*r + 2",
				"sqrt(17)",
				"particular_solution = (-1/16)*exp(3*x)",
				"general_solution = y = exp(((-1/2)*sqrt(17) - (3/2))*x)*C1 + exp(((1/2)*sqrt(17) - (3/2))*x)*C2 - (1/16)*exp(3*x)",
			},
		},
		{
			// Ferratica-k2mid: the formal convolution
			// Resonant forcing: undetermined coefficients with the modification rule
			// (Kreyszig 10th ed. section 3.3) gives -x*cos(x)/2, certified exactly by
			// applying the operator. Before, the Green's-function integral
			// int(sin(x-_tau)*sin(_tau), _tau, 0, x) was evaluated instead.
			name: "forced oscillator evaluated particular",
			ode:  "diff(y(x),x,2)+y(x)=sin(x)",
			contains: []string{
				"forcing = sin(x)",
				"homogeneous_solution = C1*(cos(x)) + C2*(sin(x))",
				"particular_solution = -1/2*x*cos(x)",
				"particular_method = undetermined_coefficients",
				"general_solution = y = C1*cos(x) + C2*sin(x) - 1/2*x*cos(x)",
			},
		},
		{
			name: "riccati", // it was unsupported before 41.4
			ode:  "diff(y(x),x)=y(x)^2+x",
			contains: []string{
				"type = riccati_first_order",
				"general_solution = y = ",
				"valid_where = x > 0",
			},
		},
		{
			name: "unsupported abel",
			ode:  "diff(y(x),x)=y(x)^3+x*y(x)^2",
			contains: []string{
				"type = first_order_nonlinear_unclassified",
				"solution = unsupported",
			},
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			out, err := DSolveString(tt.ode, "y", "x")
			if err != nil {
				t.Fatalf("DSolveString returned error: %v", err)
			}
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output %q missing %q", out, want)
				}
			}
		})
	}
}

func TestDSolveVariableCoefficientFallbackSuggestsSeriesCommand(t *testing.T) {
	out, err := DSolveString("-diff(y(x),x,2)-3*x*diff(y(x),x)+2*y(x)-exp(3*x)", "y", "x")
	if err != nil {
		t.Fatalf("DSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"type = second_order_linear_variable_coefficients",
		"forcing = exp(3*x)",
		"fallback = ode_series can compute local series for supported second-order linear equations; inhomogeneous ordinary-point forcing is supported",
		"suggested_series_command = ode_series(-diff(y(x),x,2) - 3*x*diff(y(x),x) + 2*y(x) - exp(3*x), y, x, 0, 8)",
		"suggested_homogeneous_series_command = ode_series(-diff(y(x),x,2) - 3*x*diff(y(x),x) + 2*y(x), y, x, 0, 8)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestDSolveStripConstant(t *testing.T) {
	tests := map[string]string{
		"x + C":       "x",
		"C + x":       "x",
		"(x + 1) + C": "x + 1",
		"x + C + 1":   "x + 1",
		"C - x":       "-x",
	}
	for input, want := range tests {
		if got := dsolveStripConstant(input, "x"); got != want {
			t.Fatalf("dsolveStripConstant(%q) = %q, want %q", input, got, want)
		}
	}
}

func TestODEClassifyString(t *testing.T) {
	out, err := ODEClassifyString("diff(y(x),x,2)+y(x)", "y", "x")
	if err != nil {
		t.Fatalf("ODEClassifyString returned error: %v", err)
	}
	for _, want := range []string{"type = constant_coefficient_linear", "solution = not_requested"} {
		if !strings.Contains(out, want) {
			t.Fatalf("classification %q missing %q", out, want)
		}
	}
}

func TestDSolveSpecialODEFamilies(t *testing.T) {
	dsolve := func(ode, dep, variable string) (string, error) {
		return DSolveString(ode, dep, variable)
	}
	tests := []struct {
		name       string
		fn         func(string, string, string) (string, error)
		ode        string
		contains   []string
		notContain []string
	}{
		{
			name: "mathieu formal basis",
			fn:   dsolve,
			ode:  "diff(y(x),x,2)+(a-2*q*cos(2*x))*y(x)=0",
			contains: []string{
				"type = mathieu",
				"canonical_equation = w'' + (a - 2*q*cos(2*x))*w = 0",
				"general_solution = y = C1*MathieuC(a,q,x) + C2*MathieuS(a,q,x)",
				"eigenvalue_caveat",
			},
		},
		{
			name: "mathieu classification only",
			fn:   ODEClassifyString,
			ode:  "diff(y(x),x,2)+(a-2*q*cos(2*x))*y(x)=0",
			contains: []string{
				"type = mathieu",
				"canonical_solution_basis = [MathieuC(a,q,x), MathieuS(a,q,x)]",
				"solution = not_requested",
			},
			notContain: []string{"general_solution ="},
		},
		{
			name: "modified mathieu formal basis",
			fn:   dsolve,
			ode:  "diff(y(x),x,2)-(a-2*q*cosh(2*x))*y(x)=0",
			contains: []string{
				"type = modified_mathieu",
				"canonical_equation = w'' - (a - 2*q*cosh(2*x))*w = 0",
				"general_solution = y = C1*ModifiedMathieuC(a,q,x) + C2*ModifiedMathieuS(a,q,x)",
			},
		},
		{
			name: "generic hill conservative",
			fn:   dsolve,
			ode:  "diff(y(x),x,2)+(a+b*cos(2*x)+c*cos(4*x))*y(x)=0",
			contains: []string{
				"type = hill",
				"solution = unsupported_general_hill",
				"no closed form is fabricated",
			},
			notContain: []string{"general_solution ="},
		},
		{
			name: "spheroidal formal basis",
			fn:   dsolve,
			ode:  "(1-x^2)*diff(y(x),x,2)-2*x*diff(y(x),x)+(lambda+gamma^2*(1-x^2)-mu^2/(1-x^2))*y(x)=0",
			contains: []string{
				"type = spheroidal_wave",
				"canonical_equation = d/dx((1-x^2)*w') + (lambda + gamma^2*(1-x^2) - mu^2/(1-x^2))*w = 0",
				"general_solution = y = C1*SpheroidalS1(lambda,mu,gamma,x) + C2*SpheroidalS2(lambda,mu,gamma,x)",
				"eigenvalue_caveat",
			},
		},
		{
			name: "heun formal local basis",
			fn:   dsolve,
			ode:  "diff(y(x),x,2)+(gamma/x+delta/(x-1)+epsilon/(x-a))*diff(y(x),x)+(alpha*beta*x-q)/(x*(x-1)*(x-a))*y(x)=0",
			contains: []string{
				"type = heun",
				"local_basis_caveat",
				"general_local_solution = y = C1*HeunG(a,q,alpha,beta,gamma,delta,x)",
				"formal_local_special_function_solution",
			},
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			out, err := tt.fn(tt.ode, "y", "x")
			if err != nil {
				t.Fatalf("solver returned error: %v", err)
			}
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output %q missing %q", out, want)
				}
			}
			for _, forbidden := range tt.notContain {
				if strings.Contains(out, forbidden) {
					t.Fatalf("output %q unexpectedly contains %q", out, forbidden)
				}
			}
		})
	}
}

func TestSpecialODEFamilyString(t *testing.T) {
	tests := []struct {
		name     string
		contains []string
	}{
		{
			name: "mathieu",
			contains: []string{
				"family = Mathieu equation",
				"standard_form = w'' + (a - 2*q*cos(2*z))*w = 0",
				"source = NIST DLMF, Chapter 28",
			},
		},
		{
			name: "heun",
			contains: []string{
				"family = general Heun equation",
				"local_solution_at_0 = HeunG(a,q,alpha,beta,gamma,delta,z)",
				"source = NIST DLMF, Chapter 31",
			},
		},
		{
			name: "spheroidal",
			contains: []string{
				"family = spheroidal wave equation",
				"expanded_form = (1-z^2)*w'' - 2*z*w'",
				"source = NIST DLMF, Chapter 30",
			},
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			out, err := SpecialODEFamilyString(tt.name)
			if err != nil {
				t.Fatalf("SpecialODEFamilyString returned error: %v", err)
			}
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output %q missing %q", out, want)
				}
			}
		})
	}
}

// DSolveString is the REPL's entry. It must decline an equation that already uses a name the
// general solution gives to an arbitrary constant: y' = C1 used to come out as y = (x + 1)*C1,
// the user's symbol merged with the constant.
func TestDSolveStringDeclinesReservedConstantNames(t *testing.T) {
	reserved := []struct{ ode, name string }{
		{"y' = C1", "C1"},
		{"y' = C1*y", "C1"},
		{"y' + C2*y = x", "C2"},
		{"y'' + C2*y = 0", "C2"},
		{"y'' = C1 + x", "C1"},
		{"y''' + y' = C3", "C3"},
		{"y' = -x/(C1*y)", "C1"},
		{"diff(y(x), x) = C12", "C12"},
	}
	for _, tc := range reserved {
		out, err := DSolveString(tc.ode, "y", "x")
		if err == nil {
			t.Errorf("DSolveString(%q) = %q, want an error naming %s", tc.ode, out, tc.name)
			continue
		}
		if !strings.Contains(err.Error(), "the name "+tc.name+",") {
			t.Errorf("DSolveString(%q) error = %v, want it to name %s", tc.ode, err, tc.name)
		}
	}

	// Names that only resemble a constant's are the user's own parameters and still solve.
	allowed := []struct{ ode, want string }{
		{"y' = c1", "general_solution = y = C1 + x*c1"},
		{"y' = C", "C1"},
		{"y' = C1a", "C1a"},
		{"y' = aC1", "aC1"},
	}
	for _, tc := range allowed {
		out, err := DSolveString(tc.ode, "y", "x")
		if err != nil {
			t.Errorf("DSolveString(%q): %v", tc.ode, err)
			continue
		}
		if !strings.Contains(out, tc.want) {
			t.Errorf("DSolveString(%q) = %q, want it to contain %q", tc.ode, out, tc.want)
		}
	}

	// Classification names no constant, so it still answers.
	if out, err := ODEClassifyString("y' = C1", "y", "x"); err != nil || !strings.Contains(out, "first_order_linear") {
		t.Errorf("ODEClassifyString(y' = C1) = %q, %v", out, err)
	}
}
