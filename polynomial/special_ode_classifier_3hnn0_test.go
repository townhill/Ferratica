package polynomial

// Tests for the exact structural special-ODE classifier (Ferratica-3hnn0).
//
// The old classifier matched substrings of the printed coefficients, so x^2*tan(x) was a
// parabolic cylinder equation ("tan" contains an "a"), every equation with a sin or cos was a
// Hill equation, and U, V, W were printed with a literal a. These tests pin the bead rows and
// check the printed parameters against the ORIGINAL ODE coefficients independently of the
// extraction code: a numeric identity (complex AD) for the 2F1 and constant-coefficient bases,
// and the change-of-variables identity for the parabolic cylinder and Mathieu reductions (the
// repo has no derivative rule for U, V, W or Mathieu functions that would let a substitution
// check close, so those rest on the exact extraction plus this independent identity).

import (
	"ferratica/ast"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
)

func special3hnn0Field(out, key string) string {
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, key+" = ") {
			return strings.TrimSuffix(strings.TrimPrefix(line, key+" = "), ",")
		}
	}
	return ""
}

func special3hnn0Solve(t *testing.T, ode string) string {
	t.Helper()
	out, err := DSolveString(ode, "y", "x")
	if err != nil {
		t.Fatalf("DSolveString(%q): %v", ode, err)
	}
	return out
}

func special3hnn0Type(out string) string { return special3hnn0Field(out, "type") }

// special3hnn0Eval evaluates text at x (and the given parameter values) by complex forward-mode
// AD; the dual part is d/dx.
func special3hnn0Eval(t *testing.T, text string, x float64, env map[string]float64) cdual {
	t.Helper()
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("parse %q: %v", text, err)
	}
	e := map[string]complex128{"x": complex(x, 0)}
	for k, v := range env {
		e[k] = complex(v, 0)
	}
	d, err := cdEval(parsed, "x", e)
	if err != nil {
		t.Fatalf("cdEval(%q) at x=%g: %v", text, x, err)
	}
	return d
}

// special3hnn0SecondOrderResidual returns a2*y” + a1*y' + a0*y at x for the printed function
// y, with y' and y” obtained from the repo's symbolic derivative and AD.
func special3hnn0SecondOrderResidual(t *testing.T, y, a2, a1, a0 string, x float64, env map[string]float64) (residual, scale float64) {
	t.Helper()
	d1, err := DifferentiateString(y, "x")
	if err != nil {
		t.Fatalf("DifferentiateString(%q): %v", y, err)
	}
	yv := special3hnn0Eval(t, y, x, env).v
	dv := special3hnn0Eval(t, d1, x, env)
	y1, y2 := dv.v, dv.d
	c2 := special3hnn0Eval(t, a2, x, env).v
	c1 := special3hnn0Eval(t, a1, x, env).v
	c0 := special3hnn0Eval(t, a0, x, env).v
	r := c2*y2 + c1*y1 + c0*yv
	s := cmplx.Abs(c2*y2) + cmplx.Abs(c1*y1) + cmplx.Abs(c0*yv)
	return cmplx.Abs(r), s
}

// special3hnn0Basis splits "y = C1*F1 + C2*F2" into F1 and F2 (parenthesized if the printer
// wrapped them).
func special3hnn0Basis(t *testing.T, out string) (string, string) {
	t.Helper()
	gs := special3hnn0Field(out, "general_solution")
	gs = strings.TrimPrefix(gs, "y = ")
	i := strings.Index(gs, " + C2*")
	if !strings.HasPrefix(gs, "C1*") || i < 0 {
		t.Fatalf("unexpected general_solution %q", gs)
	}
	return strings.TrimPrefix(gs[:i], "C1*"), gs[i+len(" + C2*"):]
}

func TestSpecialODEBeadRowsNoWrongFamily(t *testing.T) {
	// Each row is one line of the bead's reproduction list. A wrong family is the failure.
	tests := []struct {
		name, ode string
		wantType  string // exact type, or "" for "any type but the forbidden ones"
		forbid    []string
		contains  []string
	}{
		{
			name:   "a*x^2 is not Weber (Bessel type, sign of a undecidable)",
			ode:    "diff(y(x),x,2)+a*x^2*y(x)=0",
			forbid: []string{"parabolic_cylinder", "ParabolicCylinder"},
		},
		{
			name:     "x^2/4 + a with plus sign is the W equation, W(-a, +-x)",
			ode:      "diff(y(x),x,2)+(x^2/4+a)*y(x)=0",
			wantType: "parabolic_cylinder",
			contains: []string{"general_solution = y = C1*ParabolicCylinderW(-a,x) + C2*ParabolicCylinderW(-a,-x)", "12.2.3"},
		},
		{
			name:     "x^2/4 + a with minus sign is the U/V equation",
			ode:      "diff(y(x),x,2)-(x^2/4+a)*y(x)=0",
			wantType: "parabolic_cylinder",
			forbid:   []string{"ParabolicCylinderW"},
			contains: []string{"general_solution = y = C1*ParabolicCylinderU(a,x) + C2*ParabolicCylinderV(a,x)", "12.2.2"},
		},
		{
			name:     "Mathieu reads a = 1 from the input",
			ode:      "diff(y(x),x,2)+(1-2*q*cos(2*x))*y(x)=0",
			wantType: "mathieu",
			contains: []string{"general_solution = y = C1*MathieuC(1,q,x) + C2*MathieuS(1,q,x)"},
		},
		{
			name:     "hypergeometric with e = a+b+3 is not 2F1(a,b;c;x)",
			ode:      "x*(1-x)*diff(y(x),x,2)+(c-(a+b+3)*x)*diff(y(x),x)-a*b*y(x)=0",
			wantType: "gauss_hypergeometric",
			forbid:   []string{"Hypergeometric2F1(a,b,c,x)"},
			contains: []string{"sqrt(", "DLMF 15.10.1"},
		},
		{
			name:   "x^2*tan(x) is not Weber (tan contains the letter a)",
			ode:    "diff(y(x),x,2)+x^2*tan(x)*y(x)=0",
			forbid: []string{"parabolic_cylinder", "ParabolicCylinder", "type = hill"},
		},
		{
			name:   "sin(x^2) is not periodic, so not Hill",
			ode:    "diff(y(x),x,2)+sin(x^2)*y(x)=0",
			forbid: []string{"type = hill", "parabolic_cylinder", "mathieu"},
		},
		{
			name:     "sin(1) is a constant, so constant coefficients, not Hill",
			ode:      "diff(y(x),x,2)+sin(1)*y(x)=0",
			wantType: "constant_coefficient_linear",
			forbid:   []string{"hill", "unsupported"},
			contains: []string{"general_solution = y = C1*(cos(sqrt(sin(1))*x)) + C2*(sin(sqrt(sin(1))*x))"},
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			out := special3hnn0Solve(t, tt.ode)
			if tt.wantType != "" && special3hnn0Type(out) != tt.wantType {
				t.Fatalf("type = %q, want %q:\n%s", special3hnn0Type(out), tt.wantType, out)
			}
			for _, bad := range tt.forbid {
				if strings.Contains(out, bad) {
					t.Fatalf("output contains forbidden %q:\n%s", bad, out)
				}
			}
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output missing %q:\n%s", want, out)
				}
			}
		})
	}
}

// Weber's equation after a shift and scaling. y” - (x^2 + 2x + 3) y = 0:
// k = 1, X = x+1, r0 = -2, lambda = 4^(1/4) = sqrt(2), A = 1:
// y” = 2 w” and 2 (z^2/4 + 1) = (x+1)^2 + 2 = x^2 + 2x + 3.
func TestParabolicCylinderShiftedScaled(t *testing.T) {
	out := special3hnn0Solve(t, "diff(y(x),x,2)-(x^2+2*x+3)*y(x)=0")
	for _, want := range []string{
		"type = parabolic_cylinder",
		"substitution = z = sqrt(2)*(x + 1), y(x) = w(z)",
		"parameter_a = 1",
		"general_solution = y = C1*ParabolicCylinderU(1,sqrt(2)*(x + 1)) + C2*ParabolicCylinderV(1,sqrt(2)*(x + 1))",
		"12.2.2",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output missing %q:\n%s", want, out)
		}
	}
	// Positive leading coefficient: y'' + (3x^2 + 6x + b) y = 0 is the W equation with
	// k = 3, X = x+1, r0 = b-3, lambda = 12^(1/4), A = -(b-3)/(2 sqrt 3).
	out = special3hnn0Solve(t, "diff(y(x),x,2)+(3*x^2+6*x+b)*y(x)=0")
	if special3hnn0Type(out) != "parabolic_cylinder" || !strings.Contains(out, "ParabolicCylinderW(") ||
		!strings.Contains(out, "12.2.3") || strings.Contains(special3hnn0Field(out, "general_solution"), "ParabolicCylinderU") {
		t.Fatalf("expected the W equation:\n%s", out)
	}
}

// special3hnn0CheckWeber verifies the printed (A, z) against the ORIGINAL coefficient q(x):
// with lambda = z(1) - z(0), s = z(0)/lambda, y = w(z(x)) solves y” + q y = 0 iff
//
//	U/V:  q(x) = -( (lambda^4/4) (x+s)^2 + lambda^2 A )
//	W:    q(x) =    (lambda^4/4) (x+s)^2 - lambda^2 A.
func special3hnn0CheckWeber(t *testing.T, out, q string, env map[string]float64) {
	t.Helper()
	if special3hnn0Type(out) != "parabolic_cylinder" {
		t.Fatalf("not parabolic_cylinder:\n%s", out)
	}
	A := special3hnn0Eval(t, special3hnn0Field(out, "parameter_a"), 0, env).v
	zText := strings.TrimPrefix(special3hnn0Field(out, "substitution"), "z = ")
	zText = zText[:strings.Index(zText, ", y(x)")]
	z0 := special3hnn0Eval(t, zText, 0, env).v
	z1 := special3hnn0Eval(t, zText, 1, env).v
	lambda := z1 - z0
	s := z0 / lambda
	uv := strings.Contains(special3hnn0Field(out, "general_solution"), "ParabolicCylinderU")
	for _, x := range []float64{-1.3, -0.2, 0.4, 1.7} {
		got := special3hnn0Eval(t, q, x, env).v
		xs := complex(x, 0) + s
		core := lambda * lambda * lambda * lambda / 4 * xs * xs
		var want complex128
		if uv {
			want = -(core + lambda*lambda*A)
		} else {
			want = core - lambda*lambda*A
		}
		if cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(got)) {
			t.Fatalf("Weber identity fails at x=%g: q = %v, reduced = %v (A=%v, lambda=%v, s=%v)\n%s", x, got, want, A, lambda, s, out)
		}
	}
}

func TestParabolicCylinderChangeOfVariablesIdentity(t *testing.T) {
	cases := []struct {
		ode, q string
		env    map[string]float64
	}{
		{"diff(y(x),x,2)-(x^2+2*x+3)*y(x)=0", "-(x^2+2*x+3)", nil},
		{"diff(y(x),x,2)+(3*x^2+6*x+b)*y(x)=0", "3*x^2+6*x+b", map[string]float64{"b": 1.7}},
		{"diff(y(x),x,2)+(x^2/4+a)*y(x)=0", "x^2/4+a", map[string]float64{"a": 0.3}},
		{"diff(y(x),x,2)-(x^2/4+a)*y(x)=0", "-(x^2/4+a)", map[string]float64{"a": 0.3}},
		{"diff(y(x),x,2)+(x^2/4-a)*y(x)=0", "x^2/4-a", map[string]float64{"a": -0.6}},
		{"diff(y(x),x,2)+(nu+1/2-x^2/4)*y(x)=0", "nu+1/2-x^2/4", map[string]float64{"nu": 2.5}},
		{"diff(y(x),x,2)+(2*x^2-x+a)*y(x)=0", "2*x^2-x+a", map[string]float64{"a": 0.9}},
		{"diff(y(x),x,2)-2*x^2*y(x)=0", "-2*x^2", nil},
		{"diff(y(x),x,2)-(5/9*x^2-4*x+c)*y(x)=0", "-(5/9*x^2-4*x+c)", map[string]float64{"c": -2.2}},
		{"3*diff(y(x),x,2)+(x^2-6*x+a)*y(x)=0", "(x^2-6*x+a)/3", map[string]float64{"a": 1.1}},
	}
	for _, tc := range cases {
		t.Run(tc.ode, func(t *testing.T) {
			special3hnn0CheckWeber(t, special3hnn0Solve(t, tc.ode), tc.q, tc.env)
		})
	}
}

func TestParabolicCylinderDeclines(t *testing.T) {
	for _, ode := range []string{
		"diff(y(x),x,2)+a*x^2*y(x)=0",                    // sign of the leading coefficient undecidable
		"diff(y(x),x,2)+(a*x^2+1)*y(x)=0",                // same
		"diff(y(x),x,2)+(pi*x^2+1)*y(x)=0",               // not an exact rational
		"diff(y(x),x,2)+x*y(x)=0",                        // degree 1 (Airy), not Weber
		"diff(y(x),x,2)+(x^3+1)*y(x)=0",                  // degree 3
		"diff(y(x),x,2)+x*diff(y(x),x)+(x^2/4+a)*y(x)=0", // first-derivative term
		"x*diff(y(x),x,2)+(x^2/4+a)*y(x)=0",              // variable leading coefficient
	} {
		out := special3hnn0Solve(t, ode)
		if strings.Contains(out, "parabolic_cylinder") || strings.Contains(out, "ParabolicCylinder") {
			t.Fatalf("%s was classified as parabolic cylinder:\n%s", ode, out)
		}
	}
}

func TestParabolicCylinderClassifyOnlyAndAuxNameCollision(t *testing.T) {
	out, err := ODEClassifyString("diff(y(x),x,2)+(x^2/4-a)*y(x)", "y", "x")
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"type = parabolic_cylinder", "canonical_solution_basis = [ParabolicCylinderW(a,x), ParabolicCylinderW(a,-x)]", "solution = not_requested"} {
		if !strings.Contains(out, want) {
			t.Fatalf("classification missing %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "general_solution") {
		t.Fatalf("classify-only printed a solution:\n%s", out)
	}
	// A parameter called z or w must not be captured by the canonical form's own z and w.
	out = special3hnn0Solve(t, "diff(y(x),x,2)-(x^2/4+z)*y(x)=0")
	if !strings.Contains(out, "canonical_equation = w'' - (z_^2/4 + z)*w = 0") ||
		!strings.Contains(out, "general_solution = y = C1*ParabolicCylinderU(z,x) + C2*ParabolicCylinderV(z,x)") {
		t.Fatalf("auxiliary variable collided with the parameter z:\n%s", out)
	}
	out = special3hnn0Solve(t, "diff(y(x),x,2)-(x^2/4+w)*y(x)=0")
	if !strings.Contains(out, "canonical_equation = w_'' - (z^2/4 + w)*w_ = 0") {
		t.Fatalf("auxiliary variable collided with the parameter w:\n%s", out)
	}
}

// y” + (A - 2Q cos(2 beta x)) y = 0 reduces to Mathieu's equation in z = beta x with
// a = A/beta^2 and q = Q/beta^2 (DLMF 28.2.1): y” = beta^2 w”.
func TestMathieuExactParameters(t *testing.T) {
	tests := []struct {
		name, ode string
		contains  []string
	}{
		{"beta = 1, numeric a", "diff(y(x),x,2)+(1-2*q*cos(2*x))*y(x)=0",
			[]string{"type = mathieu", "MathieuC(1,q,x)", "MathieuS(1,q,x)", "DLMF 28.2.1"}},
		{"beta = 1, symbolic a, q", "diff(y(x),x,2)+(a-2*q*cos(2*x))*y(x)=0",
			[]string{"type = mathieu", "general_solution = y = C1*MathieuC(a,q,x) + C2*MathieuS(a,q,x)"}},
		{"beta = 2", "diff(y(x),x,2)+(a-2*q*cos(4*x))*y(x)=0",
			[]string{"type = mathieu", "substitution = z = 2*x", "MathieuC((1/4)*a,(1/4)*q,2*x)", "MathieuS((1/4)*a,(1/4)*q,2*x)"}},
		{"beta = 1/2", "diff(y(x),x,2)+(a+b*cos(x))*y(x)=0",
			[]string{"type = mathieu", "MathieuC(4*a,-2*b,(1/2)*x)"}},
		{"a scaled leading coefficient", "3*diff(y(x),x,2)+(6-6*q*cos(2*x))*y(x)=0",
			[]string{"type = mathieu", "MathieuC(2,q,x)"}},
		{"modified Mathieu, DLMF 28.20.1", "diff(y(x),x,2)-(a-2*q*cosh(2*x))*y(x)=0",
			[]string{"type = modified_mathieu", "ModifiedMathieuC(a,q,x)", "ModifiedMathieuS(a,q,x)", "DLMF Chapter 28, Sections 28.20-28.28 (28.20.1)"}},
		{"modified Mathieu, beta = 2", "diff(y(x),x,2)-(a-2*q*cosh(4*x))*y(x)=0",
			[]string{"type = modified_mathieu", "ModifiedMathieuC((1/4)*a,(1/4)*q,2*x)"}},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			out := special3hnn0Solve(t, tt.ode)
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output missing %q:\n%s", want, out)
				}
			}
		})
	}
}

// The reduction identity for Mathieu, evaluated on the ORIGINAL coefficient: with a_m, q_m read
// from the printed basis and beta from its argument, q(x) = beta^2 (a_m - 2 q_m cos(2 beta x)).
func TestMathieuReductionIdentity(t *testing.T) {
	env := map[string]float64{"a": 0.8, "q": 0.35, "b": -1.2}
	cases := []struct {
		ode, q string
		mod    bool
	}{
		{"diff(y(x),x,2)+(a-2*q*cos(4*x))*y(x)=0", "a-2*q*cos(4*x)", false},
		{"diff(y(x),x,2)+(a+b*cos(x))*y(x)=0", "a+b*cos(x)", false},
		{"diff(y(x),x,2)-(a-2*q*cosh(4*x))*y(x)=0", "-(a-2*q*cosh(4*x))", true},
		{"diff(y(x),x,2)+(3/2-b*cos(6*x))*y(x)=0", "3/2-b*cos(6*x)", false},
	}
	for _, tc := range cases {
		t.Run(tc.ode, func(t *testing.T) {
			out := special3hnn0Solve(t, tc.ode)
			gs := special3hnn0Field(out, "general_solution")
			open := strings.Index(gs, "MathieuC(")
			args := gs[open+len("MathieuC("):]
			args = args[:strings.Index(args, ") + C2")]
			// split "a_m,q_m,z" at top-level commas
			var parts []string
			depth, start := 0, 0
			for i, r := range args {
				switch r {
				case '(':
					depth++
				case ')':
					depth--
				case ',':
					if depth == 0 {
						parts = append(parts, args[start:i])
						start = i + 1
					}
				}
			}
			parts = append(parts, args[start:])
			if len(parts) != 3 {
				t.Fatalf("cannot split basis arguments %q", args)
			}
			am := special3hnn0Eval(t, parts[0], 0, env).v
			qm := special3hnn0Eval(t, parts[1], 0, env).v
			beta := special3hnn0Eval(t, parts[2], 1, env).v - special3hnn0Eval(t, parts[2], 0, env).v
			for _, x := range []float64{-0.9, 0.1, 0.77, 2.3} {
				got := special3hnn0Eval(t, tc.q, x, env).v
				if tc.mod {
					want := -beta * beta * (am - 2*qm*cmplx.Cosh(2*beta*complex(x, 0)))
					if cmplx.Abs(got-want) > 1e-10 {
						t.Fatalf("modified Mathieu identity fails at x=%g: %v vs %v\n%s", x, got, want, out)
					}
					continue
				}
				want := beta * beta * (am - 2*qm*cmplx.Cos(2*beta*complex(x, 0)))
				if cmplx.Abs(got-want) > 1e-10 {
					t.Fatalf("Mathieu identity fails at x=%g: %v vs %v\n%s", x, got, want, out)
				}
			}
		})
	}
}

func TestMathieuAndHillDeclines(t *testing.T) {
	// Not Mathieu: two frequencies, a sine, a quadratic argument, an x-dependent leading coefficient.
	for _, ode := range []string{
		"diff(y(x),x,2)+(a+b*cos(2*x)+c*cos(4*x))*y(x)=0",
		"diff(y(x),x,2)+(1-2*q*cos(x^2))*y(x)=0",
		"diff(y(x),x,2)+(1-2*q*cos(2*x)+x)*y(x)=0",
		"diff(y(x),x,2)+(1-2*q*cos(2*x)*cos(2*x))*y(x)=0",
		"x*diff(y(x),x,2)+(1-2*q*cos(2*x))*y(x)=0",
		"diff(y(x),x,2)+(1-2*q*tan(2*x))*y(x)=0",
	} {
		out := special3hnn0Solve(t, ode)
		if special3hnn0Type(out) == "mathieu" {
			t.Fatalf("%s classified as Mathieu:\n%s", ode, out)
		}
	}
	// Not Hill: the dependence on x is not a trigonometric polynomial in one frequency lattice.
	for _, ode := range []string{
		"diff(y(x),x,2)+sin(x^2)*y(x)=0",
		"diff(y(x),x,2)+tan(x)*y(x)=0",
		"diff(y(x),x,2)+x^2*tan(x)*y(x)=0",
		"diff(y(x),x,2)+(1+x*cos(2*x))*y(x)=0",
		"diff(y(x),x,2)+cos(sqrt(x))*y(x)=0",
		"diff(y(x),x,2)+(cos(2*x)/x)*y(x)=0",
		"diff(y(x),x,2)+exp(cos(2*x))*y(x)=0",
		"diff(y(x),x,2)+cosh(2*x)*y(x)=0",
		"diff(y(x),x,2)+sin(1)*y(x)=0",
		"diff(y(x),x,2)+(sin(1)+cos(2))*y(x)=0",
	} {
		out := special3hnn0Solve(t, ode)
		if special3hnn0Type(out) == "hill" {
			t.Fatalf("%s classified as Hill:\n%s", ode, out)
		}
	}
	// Genuine Hill equations stay classified, with the frequency read from the input.
	for _, tc := range []struct{ ode, want string }{
		{"diff(y(x),x,2)+(a+b*cos(2*x)+c*cos(4*x))*y(x)=0", "theta_frequency = 2 "},
		{"diff(y(x),x,2)+(1+sin(x)*cos(x)+cos(x)^2)*y(x)=0", "theta_frequency = 1 "},
		{"diff(y(x),x,2)+(1+sin(x/2)+cos(x))*y(x)=0", "theta_frequency = 1/2 "},
		{"diff(y(x),x,2)+(1+sin(3*x)+cos(2*x))*y(x)=0", "theta_frequency = 1 "},
	} {
		out := special3hnn0Solve(t, tc.ode)
		if special3hnn0Type(out) != "hill" || !strings.Contains(out, tc.want) ||
			!strings.Contains(out, "solution = unsupported_general_hill") || strings.Contains(out, "general_solution") {
			t.Fatalf("%s: expected an unsupported Hill equation with %q:\n%s", tc.ode, tc.want, out)
		}
	}
}

// 2F1 parameters are read exactly: A + B = e - 1 and A B = f for the equation
// x(1-x) y” + (c - e x) y' - f y = 0 (DLMF 15.10.1), and BOTH printed solutions are checked
// numerically against the original coefficients.
func TestGaussHypergeometricExactParameters(t *testing.T) {
	out := special3hnn0Solve(t, "x*(1-x)*diff(y(x),x,2)+(c-(a+b+1)*x)*diff(y(x),x)-a*b*y(x)=0")
	for _, want := range []string{
		"type = gauss_hypergeometric",
		"general_solution = y = C1*Hypergeometric2F1(a,b,c,x) + C2*x^(1 - c)*Hypergeometric2F1(a - c + 1,b - c + 1,2 - c,x)",
		"DLMF 15.10.1",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output missing %q:\n%s", want, out)
		}
	}
	// e = a+b+3: A + B = a+b+2, A B = ab, so A, B = (a+b+2 +- sqrt((a+b+2)^2-4ab))/2.
	out = special3hnn0Solve(t, "x*(1-x)*diff(y(x),x,2)+(c-(a+b+3)*x)*diff(y(x),x)-a*b*y(x)=0")
	if strings.Contains(out, "Hypergeometric2F1(a,b,") || !strings.Contains(out, "(a + b + 2 + sqrt(") || !strings.Contains(out, "(a + b + 2 - sqrt(") {
		t.Fatalf("e = a+b+3 must give A, B = (a+b+2 +- sqrt(...))/2:\n%s", out)
	}
	// A rational discriminant that is a perfect square gives rational parameters.
	out = special3hnn0Solve(t, "x*(1-x)*diff(y(x),x,2)+(3/2-5*x)*diff(y(x),x)-3*y(x)=0") // A+B=4, AB=3
	if !strings.Contains(out, "C1*Hypergeometric2F1(1,3,3/2,x)") {
		t.Fatalf("A+B=4, AB=3 must give 2F1(1,3;3/2;x):\n%s", out)
	}
	// A repeated parameter: A = B = 2.
	out = special3hnn0Solve(t, "x*(1-x)*diff(y(x),x,2)+(1/3-5*x)*diff(y(x),x)-4*y(x)=0") // A+B=4, AB=4
	if !strings.Contains(out, "C1*Hypergeometric2F1(2,2,1/3,x)") {
		t.Fatalf("A=B=2 expected:\n%s", out)
	}
	// A scaled equation (kappa = 2) and a zero accessory term.
	out = special3hnn0Solve(t, "2*x*(1-x)*diff(y(x),x,2)+(2*c-2*(a+b+1)*x)*diff(y(x),x)-2*a*b*y(x)=0")
	if !strings.Contains(out, "C1*Hypergeometric2F1(a,b,c,x)") {
		t.Fatalf("kappa-scaled equation must still give 2F1(a,b;c;x):\n%s", out)
	}

	cases := []struct {
		ode, a2, a1, a0 string
		env             map[string]float64
	}{
		{"x*(1-x)*diff(y(x),x,2)+(c-(a+b+1)*x)*diff(y(x),x)-a*b*y(x)=0", "x*(1-x)", "c-(a+b+1)*x", "-a*b", map[string]float64{"a": 0.3, "b": 0.7, "c": 1.4}},
		{"x*(1-x)*diff(y(x),x,2)+(c-(a+b+3)*x)*diff(y(x),x)-a*b*y(x)=0", "x*(1-x)", "c-(a+b+3)*x", "-a*b", map[string]float64{"a": 1, "b": 2, "c": 0.4}},
		{"x*(1-x)*diff(y(x),x,2)+(c-(a+b+2)*x)*diff(y(x),x)-(a*b+1)*y(x)=0", "x*(1-x)", "c-(a+b+2)*x", "-(a*b+1)", map[string]float64{"a": 0.5, "b": 1.5, "c": 0.8}},
		{"x*(1-x)*diff(y(x),x,2)+(1/2-6*x)*diff(y(x),x)-2*y(x)=0", "x*(1-x)", "1/2-6*x", "-2", nil},
		{"x*(1-x)*diff(y(x),x,2)+(3/2-5*x)*diff(y(x),x)-3*y(x)=0", "x*(1-x)", "3/2-5*x", "-3", nil},
		{"4*x*(1-x)*diff(y(x),x,2)+(3-2*x)*diff(y(x),x)+y(x)=0", "4*x*(1-x)", "3-2*x", "1", nil},
	}
	for _, tc := range cases {
		t.Run(tc.ode, func(t *testing.T) {
			out := special3hnn0Solve(t, tc.ode)
			if special3hnn0Type(out) != "gauss_hypergeometric" {
				t.Fatalf("not gauss_hypergeometric:\n%s", out)
			}
			b1, b2 := special3hnn0Basis(t, out)
			for _, f := range []string{b1, b2} {
				for _, x := range []float64{0.15, 0.4, 0.62} {
					res, scale := special3hnn0HypResidual(t, f, tc.a2, tc.a1, tc.a0, x, tc.env)
					if res > 1e-7*(1+scale) {
						t.Fatalf("basis function %s does not solve the ODE at x=%g: residual %g (scale %g)\n%s", f, x, res, scale, out)
					}
				}
			}
		})
	}
}

func TestGaussHypergeometricDeclines(t *testing.T) {
	for _, ode := range []string{
		"x*(1+x)*diff(y(x),x,2)+(c-(a+b+1)*x)*diff(y(x),x)-a*b*y(x)=0",      // not x(1-x)
		"x*(1-x)*diff(y(x),x,2)+(0-(a+b+1)*x)*diff(y(x),x)-a*b*y(x)=0",      // c = 0: 2F1 undefined
		"x*(1-x)*diff(y(x),x,2)+(-2-(a+b+1)*x)*diff(y(x),x)-a*b*y(x)=0",     // c = -2
		"x*(1-x)*diff(y(x),x,2)+(c-(a+b+1)*x^2)*diff(y(x),x)-a*b*y(x)=0",    // a1 quadratic
		"x*(1-x)*diff(y(x),x,2)+(c-(a+b+1)*x)*diff(y(x),x)-a*b*x*y(x)=0",    // a0 depends on x
		"x*(1-x)*diff(y(x),x,2)+(c-(a+b+1)*x)*diff(y(x),x)-tan(x)*y(x)=0",   // a0 = tan(x)
		"x*(1-x)*diff(y(x),x,2)+(c-(a+b+1)*tan(x))*diff(y(x),x)-a*b*y(x)=0", // a1 = c - e tan(x)
	} {
		out := special3hnn0Solve(t, ode)
		if strings.Contains(out, "gauss_hypergeometric") || strings.Contains(out, "Hypergeometric2F1") {
			t.Fatalf("%s classified as Gauss hypergeometric:\n%s", ode, out)
		}
	}
}

// Constant coefficients are never a special-function family, and the solution is exact.
func TestConstantCoefficientSymbolicBasis(t *testing.T) {
	tests := []struct {
		ode, a2, a1, a0 string
		env             map[string]float64
		contains        []string
	}{
		{"diff(y(x),x,2)+sin(1)*y(x)=0", "1", "0", "sin(1)", nil, []string{"type = constant_coefficient_linear"}},
		{"diff(y(x),x,2)+a*y(x)=0", "1", "0", "a", map[string]float64{"a": 2.5}, []string{"cos(sqrt(a)*x)"}},
		{"diff(y(x),x,2)-cos(2)*y(x)=0", "1", "0", "-cos(2)", nil, nil},
		{"diff(y(x),x,2)+sin(1)*diff(y(x),x)+y(x)=0", "1", "sin(1)", "1", nil, []string{"exp("}},
		{"a*diff(y(x),x,2)+diff(y(x),x)+b*y(x)=0", "a", "1", "b", map[string]float64{"a": 1.5, "b": 0.2}, []string{"exp("}},
		{"diff(y(x),x,2)+2*a*diff(y(x),x)+a^2*y(x)=0", "1", "2*a", "a^2", map[string]float64{"a": 0.7}, []string{"x*exp("}},
	}
	for _, tt := range tests {
		t.Run(tt.ode, func(t *testing.T) {
			out := special3hnn0Solve(t, tt.ode)
			if strings.Contains(out, "hill") || strings.Contains(out, "unsupported") || special3hnn0Type(out) != "constant_coefficient_linear" {
				t.Fatalf("expected a constant-coefficient solution:\n%s", out)
			}
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output missing %q:\n%s", want, out)
				}
			}
			b1, b2 := special3hnn0Basis(t, out)
			for _, f := range []string{b1, b2} {
				for _, x := range []float64{-0.8, 0.3, 1.9} {
					res, scale := special3hnn0SecondOrderResidual(t, f, tt.a2, tt.a1, tt.a0, x, tt.env)
					if res > 1e-9*(1+scale) {
						t.Fatalf("basis function %s does not solve the ODE at x=%g: residual %g (scale %g)\n%s", f, x, res, scale, out)
					}
				}
			}
		})
	}
	// classify-only never prints a solution
	out, err := ODEClassifyString("diff(y(x),x,2)+sin(1)*y(x)", "y", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(out, "solution = not_requested") || strings.Contains(out, "general_solution") {
		t.Fatalf("classify-only output wrong:\n%s", out)
	}
}

// Spheroidal and Heun keep their output, matched structurally: a coefficient that merely
// contains the right letters (or tan(x)) must not match.
func TestSpheroidalAndHeunStructuralMatch(t *testing.T) {
	sph := "(1-x^2)*diff(y(x),x,2)-2*x*diff(y(x),x)+(l+g^2*(1-x^2)-m^2/(1-x^2))*y(x)=0"
	out := special3hnn0Solve(t, sph)
	if special3hnn0Type(out) != "spheroidal_wave" || !strings.Contains(out, "general_solution = y = C1*SpheroidalS1(l,m,g,x) + C2*SpheroidalS2(l,m,g,x)") {
		t.Fatalf("spheroidal with renamed parameters must print the input's names:\n%s", out)
	}
	for _, ode := range []string{
		"(1-x^2)*diff(y(x),x,2)-2*x*diff(y(x),x)+(lambda+gamma^2*(1-x^2)-mu^2/(1-x^2)+tan(x))*y(x)=0",
		"(1-x^2)*diff(y(x),x,2)-2*x*diff(y(x),x)+(lambda+gamma^2*(1-x^2)-mu^2/(1-x^2)*tan(x))*y(x)=0",
		"(1-x^2)*diff(y(x),x,2)-3*x*diff(y(x),x)+(lambda+gamma^2*(1-x^2)-mu^2/(1-x^2))*y(x)=0",
		"(1-x^2)*diff(y(x),x,2)-2*x*diff(y(x),x)+(lambda+gamma*(1-x^2)-mu^2/(1-x^2))*y(x)=0",
		"(1-x^2)*diff(y(x),x,2)-2*x*diff(y(x),x)+(lambda+gamma^2*(1-x^2)+mu^2/(1-x^2))*y(x)=0",
		"(1-x^2)*diff(y(x),x,2)-2*x*diff(y(x),x)+lambda*gamma*mu*tan(x)*y(x)=0",
	} {
		if out := special3hnn0Solve(t, ode); special3hnn0Type(out) == "spheroidal_wave" {
			t.Fatalf("%s classified as spheroidal:\n%s", ode, out)
		}
	}

	heun := "diff(y(x),x,2)+(g/x+d/(x-1)+e/(x-s))*diff(y(x),x)+(p*r*x-h)/(x*(x-1)*(x-s))*y(x)=0"
	out = special3hnn0Solve(t, heun)
	if special3hnn0Type(out) != "heun" || !strings.Contains(out, "general_local_solution = y = C1*HeunG(s,h,p,r,g,d,x) + C2*x^(1-g)*HeunG(s,h+(s*d+e)*(1-g),p+1-g,r+1-g,2-g,d,x)") {
		t.Fatalf("Heun with renamed parameters must print the input's names:\n%s", out)
	}
	if !strings.Contains(out, "is REQUIRED and is not implied by the input") {
		t.Fatalf("independent parameters leave the Fuchs relation open:\n%s", out)
	}
	// With e = p + r + 1 - g - d the Fuchs relation holds exactly.
	out = special3hnn0Solve(t, "diff(y(x),x,2)+(g/x+d/(x-1)+(p+r+1-g-d)/(x-s))*diff(y(x),x)+(p*r*x-h)/(x*(x-1)*(x-s))*y(x)=0")
	if special3hnn0Type(out) != "heun" || !strings.Contains(out, "holds exactly") {
		t.Fatalf("Fuchs relation must be recognized as satisfied:\n%s", out)
	}
	// With numeric parameters violating it (1 + 1 + 1 != 1 + 1 + 5) the equation is not of Heun type.
	if out := special3hnn0Solve(t, "diff(y(x),x,2)+(1/x+1/(x-1)+5/(x-s))*diff(y(x),x)+(p*r*x-h)/(x*(x-1)*(x-s))*y(x)=0"); special3hnn0Type(out) == "heun" {
		// alpha, beta are symbols here, so the relation is OPEN, not violated: this is allowed.
		if !strings.Contains(out, "REQUIRED") {
			t.Fatalf("an open Fuchs relation must be flagged:\n%s", out)
		}
	}
	for _, ode := range []string{
		"diff(y(x),x,2)+(g/x+d/(x-1)+e/(x-s))*diff(y(x),x)+tan(x)*y(x)=0",
		"diff(y(x),x,2)+(g/x+d/(x-1)+e/(x-s))*diff(y(x),x)+(p*r*x-h)/(x*(x-1)*(x-s))*tan(x)*y(x)=0",
		"diff(y(x),x,2)+(g/x+d/(x-1)+tan(x)/(x-s))*diff(y(x),x)+(p*r*x-h)/(x*(x-1)*(x-s))*y(x)=0",
		"diff(y(x),x,2)+(g/x+d/(x-1))*diff(y(x),x)+(p*r*x-h)/(x*(x-1)*(x-s))*y(x)=0",
		"diff(y(x),x,2)+(g/x+d/(x-1)+e/(x-s))*diff(y(x),x)+(3*x-h)/(x*(x-1)*(x-s))*y(x)=0",
	} {
		if out := special3hnn0Solve(t, ode); special3hnn0Type(out) == "heun" {
			t.Fatalf("%s classified as Heun:\n%s", ode, out)
		}
	}
}

// The classifier decides x-dependence on the AST: a parameter or function name that merely
// contains the letters of a family ("a", "nu", "q", "cos(") cannot select it.
func TestSpecialODEClassifierIgnoresLetters(t *testing.T) {
	for _, ode := range []string{
		"diff(y(x),x,2)+atan(x)*y(x)=0",
		"diff(y(x),x,2)+x^2*atan(x)*y(x)=0",
		"diff(y(x),x,2)+x^2*sqrt(x)*y(x)=0",
		"diff(y(x),x,2)+(x^2*nu+x*cos(x))*y(x)=0",
		"diff(y(x),x,2)+abs(x)*y(x)=0",
		"diff(y(x),x,2)+(x^2/4+a)*y(x)^2=0",
	} {
		out, err := DSolveString(ode, "y", "x")
		if err != nil {
			continue // not a linear ODE at all
		}
		for _, bad := range []string{"parabolic_cylinder", "type = hill", "type = mathieu", "gauss_hypergeometric", "heun", "spheroidal"} {
			if strings.Contains(out, bad) {
				t.Fatalf("%s matched %s:\n%s", ode, bad, out)
			}
		}
	}
}

func TestSpecialODEHelpersExactness(t *testing.T) {
	// Fourth-root and square-root splitting is exact: root^k * rem = n.
	for _, r := range []struct{ num, den int64 }{{4, 1}, {8, 1}, {1, 4}, {3, 2}, {81, 16}, {72, 25}, {1, 1}, {5, 1}} {
		k := big.NewRat(r.num, r.den)
		f, m := specialODERootSplit(k, 4)
		got := math.Pow(special3hnn0RatFloat(f), 4) * float64(m.Int64())
		if math.Abs(got-special3hnn0RatFloat(k)) > 1e-9*special3hnn0RatFloat(k) {
			t.Fatalf("fourth root split of %d/%d: f=%v m=%v", r.num, r.den, f, m)
		}
		f, m = specialODERootSplit(k, 2)
		got = math.Pow(special3hnn0RatFloat(f), 2) * float64(m.Int64())
		if math.Abs(got-special3hnn0RatFloat(k)) > 1e-9*special3hnn0RatFloat(k) {
			t.Fatalf("square root split of %d/%d: f=%v m=%v", r.num, r.den, f, m)
		}
	}
	// Polynomial extraction rejects everything that is not a polynomial in x.
	al := specialODEAlg{variable: "x"}
	for _, expr := range []string{"x^2*tan(x)", "sin(x^2)", "1/x", "x^(1/2)", "x^a", "a^x", "exp(x)", "1/(x+1)"} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatal(err)
		}
		if _, ok := specialODEPolyFromAST(parsed, "x"); ok {
			t.Fatalf("%s accepted as a polynomial in x", expr)
		}
	}
	parsed, _ := parseStandaloneExpr("(a*x+b)^2-(a*x-b)^2")
	poly, ok := specialODEPolyFromAST(parsed, "x")
	if !ok {
		t.Fatal("polynomial rejected")
	}
	tx := specialODEPolyTexts(al, poly)
	if len(tx) != 1 || !al.Zero("("+tx[1]+")-4*a*b") {
		t.Fatalf("(a*x+b)^2-(a*x-b)^2 = 4*a*b*x, got %v", tx)
	}
	_ = ast.Format
}

func special3hnn0RatFloat(r *big.Rat) float64 {
	f, _ := new(big.Float).SetRat(r).Float64()
	return f
}

// special3hnn0SplitTopLevel splits s at commas outside brackets.
func special3hnn0SplitTopLevel(s string) []string {
	var parts []string
	depth, start := 0, 0
	for i, r := range s {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
		case ',':
			if depth == 0 {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	return append(parts, s[start:])
}

// special3hnn0HypResidual checks a printed solution x^p * 2F1(A,B;c;x) (the power is optional)
// against a2 y” + a1 y' + a0 y = 0. It does not use DifferentiateString: F' comes from the
// evaluator's series derivative and F” = (AB/c) * dF(A+1,B+1;c+1)/dx, both independent of the
// symbolic derivative rule (which mis-parenthesizes a*b/c when c is a quotient such as 1/2).
func special3hnn0HypResidual(t *testing.T, basis, a2, a1, a0 string, x float64, env map[string]float64) (residual, scale float64) {
	t.Helper()
	p := 0.0
	rest := basis
	if strings.HasPrefix(rest, "x^(") {
		i := strings.Index(rest, ")*Hypergeometric2F1(")
		p = real(special3hnn0Eval(t, rest[len("x^("):i], 1, env).v)
		rest = rest[i+2:]
	}
	if !strings.HasPrefix(rest, "Hypergeometric2F1(") || !strings.HasSuffix(rest, ")") {
		t.Fatalf("unexpected basis function %q", basis)
	}
	args := special3hnn0SplitTopLevel(rest[len("Hypergeometric2F1(") : len(rest)-1])
	if len(args) != 4 {
		t.Fatalf("2F1 needs four arguments: %q", basis)
	}
	var v [3]float64
	for i := 0; i < 3; i++ {
		v[i] = real(special3hnn0Eval(t, args[i], 1, env).v)
	}
	A, B, C := v[0], v[1], v[2]
	z := complex(x, 0)
	F, F1, ok := cmplxHyp2F1(A, B, C, z)
	if !ok {
		t.Fatalf("evaluator range for %q", basis)
	}
	_, G1, ok := cmplxHyp2F1(A+1, B+1, C+1, z)
	if !ok {
		t.Fatalf("evaluator range for %q (shifted)", basis)
	}
	F2 := complex(A*B/C, 0) * G1
	xp := cmplx.Pow(z, complex(p, 0))
	y := xp * F
	y1 := complex(p, 0)*cmplx.Pow(z, complex(p-1, 0))*F + xp*F1
	y2 := complex(p*(p-1), 0)*cmplx.Pow(z, complex(p-2, 0))*F + complex(2*p, 0)*cmplx.Pow(z, complex(p-1, 0))*F1 + xp*F2
	c2 := special3hnn0Eval(t, a2, x, env).v
	c1 := special3hnn0Eval(t, a1, x, env).v
	c0 := special3hnn0Eval(t, a0, x, env).v
	r := c2*y2 + c1*y1 + c0*y
	return cmplx.Abs(r), cmplx.Abs(c2*y2) + cmplx.Abs(c1*y1) + cmplx.Abs(c0*y)
}

// The W equation w” + (z^2/4 - A) w = 0 is the U equation under z -> exp(+-i*pi/4) z:
// w = U(alpha, c z) has w” = c^2 (c^2 z^2/4 + alpha) w, so with c = exp(i*pi/4), alpha = -i*A
// and with c = exp(-i*pi/4), alpha = i*A the coefficient is -(z^2/4 - A) in both cases.
func TestParabolicCylinderWComplexBasisIdentity(t *testing.T) {
	out := special3hnn0Solve(t, "diff(y(x),x,2)+(x^2/4-a)*y(x)=0")
	for _, want := range []string{
		"domain_caveat = ParabolicCylinderW(a,x) is defined for real a and real argument (DLMF 12.14)",
		"complex_parameter_basis = [ParabolicCylinderU(-i*a,exp(i*pi/4)*x), ParabolicCylinderU(i*a,exp(-i*pi/4)*x)]",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("output missing %q:\n%s", want, out)
		}
	}
	// A = -a for y'' + (x^2/4 + a) y = 0: (-i)(-a) = i*a and i*(-a) = -i*a.
	out = special3hnn0Solve(t, "diff(y(x),x,2)+(x^2/4+a)*y(x)=0")
	if want := "complex_parameter_basis = [ParabolicCylinderU(i*a,exp(i*pi/4)*x), ParabolicCylinderU(-i*a,exp(-i*pi/4)*x)]"; !strings.Contains(out, want) {
		t.Fatalf("output missing %q:\n%s", want, out)
	}
	A := complex(0.37, 0.21)
	for _, sign := range []complex128{1, -1} {
		c := cmplx.Exp(sign * complex(0, math.Pi/4))
		alpha := -sign * complex(0, 1) * A
		for _, z := range []complex128{complex(0.4, 0), complex(-1.1, 0.3)} {
			got := c * c * (c*c*z*z/4 + alpha) // w''/w for w = U(alpha, c z)
			want := -(z*z/4 - A)
			if cmplx.Abs(got-want) > 1e-12 {
				t.Fatalf("sign %v: w''/w = %v, want %v", sign, got, want)
			}
		}
	}
}

// The classifier uses the ODE's own independent and dependent variable names.
func TestSpecialODEClassifierOtherVariableNames(t *testing.T) {
	out, err := DSolveString("diff(u(t),t,2)+(t^2/4+a)*u(t)=0", "u", "t")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(out, "general_solution = u = C1*ParabolicCylinderW(-a,t) + C2*ParabolicCylinderW(-a,-t)") {
		t.Fatalf("variable names not respected:\n%s", out)
	}
	out, err = DSolveString("diff(u(t),t,2)+(1-2*q*cos(2*t))*u(t)=0", "u", "t")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(out, "general_solution = u = C1*MathieuC(1,q,t) + C2*MathieuS(1,q,t)") {
		t.Fatalf("variable names not respected:\n%s", out)
	}
	out, err = DSolveString("t*(1-t)*diff(u(t),t,2)+(c-(a+b+1)*t)*diff(u(t),t)-a*b*u(t)=0", "u", "t")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(out, "C1*Hypergeometric2F1(a,b,c,t)") || !strings.Contains(out, "C2*t^(1 - c)*Hypergeometric2F1(a - c + 1,b - c + 1,2 - c,t)") {
		t.Fatalf("variable names not respected:\n%s", out)
	}
}
