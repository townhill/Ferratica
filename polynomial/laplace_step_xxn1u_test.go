package polynomial

// Ferratica-xxn1u: steps and impulses left of the origin, generated names in answers, and
// named transforms of known functions. Every expected closed form below was checked against
// mpmath quadrature of integral_0^oo f(t) exp(-s*t) dt at s = 1.3 and s = 2.7.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// xxn1uValue evaluates a transform at a real s with the complex evaluator of the verifier.
func xxn1uValue(t *testing.T, expr string, variable string, at float64) complex128 {
	t.Helper()
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		t.Fatalf("parse %q: %v", expr, err)
	}
	v, err := cdEval(parsed, variable, map[string]complex128{variable: complex(at, 0)})
	if err != nil {
		t.Fatalf("evaluate %q at %s = %g: %v", expr, variable, at, err)
	}
	return v.v
}

func xxn1uAssertSameFunction(t *testing.T, got, want, variable string) {
	t.Helper()
	for _, at := range []float64{1.3, 2.7} {
		g, w := xxn1uValue(t, got, variable, at), xxn1uValue(t, want, variable, at)
		if cmplx.Abs(g-w) > 1e-11*(1+cmplx.Abs(w)) {
			t.Errorf("at %s = %g: got %q = %v, want %q = %v", variable, at, got, g, want, w)
		}
	}
}

type xxn1uRow struct{ expr, want string }

func xxn1uRunRows(t *testing.T, rows []xxn1uRow) {
	t.Helper()
	for _, row := range rows {
		got, err := LaplaceString(row.expr, "t", "s")
		if err != nil {
			t.Errorf("LaplaceString(%q): %v", row.expr, err)
			continue
		}
		xxn1uAssertSameFunction(t, got, row.want, "s")
	}
}

func TestLaplaceXxn1u_StepsAndImpulsesOnTheHalfLine(t *testing.T) {
	xxn1uRunRows(t, []xxn1uRow{
		// Left of the origin: the step is 1 on t >= 0 and the impulse is outside the range.
		{"heaviside(t+1)", "1/s"},
		{"u(t+1)", "1/s"},
		{"step(t+5/2)", "1/s"},
		{"heaviside(t)", "1/s"},
		{"dirac(t+1)", "0"},
		{"delta(t+1/3)", "0"},
		{"t*heaviside(t+2)", "1/s^2"},
		{"exp(-t)*heaviside(t+1)", "1/(s+1)"},
		{"sin(2*t)*u(t+3)", "2/(s^2+4)"},
		{"t*dirac(t+1)", "0"},
		// Scaled and reversed arguments.
		{"heaviside(2*t-4)", "exp(-2*s)/s"},
		{"heaviside(2*t+4)", "1/s"},
		{"heaviside(1-t)", "(1-exp(-s))/s"},
		{"heaviside(-t-1)", "0"},
		{"heaviside(-t)", "0"},
		{"t*heaviside(1-t)", "(1-exp(-s)*(s+1))/s^2"},
		{"heaviside(t-1)*heaviside(3-t)", "(exp(-s)-exp(-3*s))/s"},
		{"dirac(2*t-4)", "exp(-2*s)/2"},
		{"dirac(-3*t+6)", "exp(-2*s)/3"},
		{"dirac(2*t)", "1/2"},
		// Controls: right shifts and the impulse at the origin are unchanged.
		{"dirac(t)", "1"},
		{"dirac(t-1)", "exp(-s)"},
		{"heaviside(t-1)", "exp(-s)/s"},
		{"exp(-t)*heaviside(t-2)", "exp(-2*s-2)/(s+1)"},
		{"heaviside(t-1/2)*heaviside(t-2)", "exp(-2*s)/s"},
	})
}

func TestLaplaceXxn1u_RightShiftControlsKeepTheirText(t *testing.T) {
	for expr, want := range map[string]string{
		"heaviside(t-1)":         "exp(-(1)*s)/(s)",
		"dirac(t-1)":             "exp(-(1)*s)",
		"dirac(t)":               "1",
		"exp(-t)*heaviside(t-2)": "exp((-2)*s)*(exp(-2)/(s + 1))",
	} {
		got, err := LaplaceString(expr, "t", "s")
		if err != nil || got != want {
			t.Errorf("LaplaceString(%q) = %q, %v; want %q", expr, got, err, want)
		}
	}
}

func TestLaplaceXxn1u_NoGeneratedSymbolInAnswers(t *testing.T) {
	rows := []xxn1uRow{
		{"t*heaviside(t-1)", "exp(-s)*(s+1)/s^2"},
		{"u(t-1)*t", "exp(-s)*(s+1)/s^2"},
		{"t*exp(-t)*heaviside(t-1)", "exp(-s-1)*(s+2)/(s+1)^2"},
		{"t^2*heaviside(t-3)", "exp(-3*s)*(9*s^2+6*s+2)/s^3"},
		{"t^3*heaviside(t-1/2)", "exp(-s/2)*(6/s^4+3/s^3+3/(4*s^2)+1/(8*s))"},
		{"exp(2*t)*heaviside(t-1)", "exp(-(s-2))/(s-2)"},
		{"t*exp(-t)*heaviside(t-2)", "exp(-2*s-2)*(2*s+3)/(s+1)^2"},
		{"sin(t)*heaviside(t-2)", "exp(-2*s)*(cos(2)+s*sin(2))/(s^2+1)"},
		{"cos(t)*heaviside(t-1)", "exp(-s)*(s*cos(1)-sin(1))/(s^2+1)"},
		{"t*heaviside(t-1)+t*heaviside(t-2)", "exp(-s)*(s+1)/s^2+exp(-2*s)*(2*s+1)/s^2"},
		{"t*heaviside(t-1)-exp(-t)*heaviside(t-3)", "exp(-s)*(s+1)/s^2-exp(-3*s-3)/(s+1)"},
		{"heaviside(t-1)+heaviside(t-2)", "(exp(-s)+exp(-2*s))/s"},
		{"pi*t", "pi/s^2"},
		{"t*exp(-(t+2))", "exp(-2)/(s+1)^2"},
		{"t^2*exp(-(t+2))", "2*exp(-2)/(s+1)^3"},
		{"sin(2*t+1)", "(2*cos(1)+s*sin(1))/(s^2+4)"},
		{"cos(t-3)", "(s*cos(3)+sin(3))/(s^2+1)"},
		{"sinh(t+1)", "(cosh(1)+s*sinh(1))/(s^2-1)"},
		{"cosh(2*t-1)", "(s*cosh(1)-2*sinh(1))/(s^2-4)"},
	}
	xxn1uRunRows(t, rows)
	for _, row := range rows {
		got, err := LaplaceString(row.expr, "t", "s")
		if err != nil {
			continue
		}
		for _, generated := range []string{"t1", "t2", "cexp", "c1"} {
			if strings.Contains(got, generated) {
				t.Errorf("LaplaceString(%q) = %q shows the generated name %s", row.expr, got, generated)
			}
		}
	}
}

func TestLaplaceXxn1u_ForeignSymbolGuard(t *testing.T) {
	input, err := parseStandaloneExpr("a*t*heaviside(t-1) + diff(y(t),t)")
	if err != nil {
		t.Fatal(err)
	}
	for answer, wantForeign := range map[string]bool{
		"(t1*s + t1)/s^2":                    true,
		"(t1*cexp2*s + 2*t1*cexp2)/(s+1)^2":  true,
		"q_0/s":                              true,
		"c1/s^2":                             true,
		"a*exp(-s)*(s+1)/s^2 + s*L_y(s)-y_0": false,
		"pi*a/s + e + i*y_1":                 false,
	} {
		name, found := laplaceForeignSymbol(answer, []ast.Expr{input}, "s")
		if found != wantForeign {
			t.Errorf("laplaceForeignSymbol(%q) = %q, %v; want found = %v", answer, name, found, wantForeign)
		}
	}
	if err := laplaceCheckAnswerSymbols("(t1*s + t1)/s^2", nil, "s"); err == nil {
		t.Errorf("an answer in t1 passed the guard")
	}
}

func TestLaplaceXxn1u_KnownFunctionsAreNotNamedTransforms(t *testing.T) {
	// The transform of an unknown function keeps its name, with every rule built on it.
	for expr, want := range map[string]string{
		"f(t)":           "L_f(s)",
		"y(t)":           "L_y(s)",
		"foo(t)":         "L_foo(s)",
		"diff(f(t),t)":   "s*L_f(s)-f_0",
		"diff(y(t),t,2)": "s^2*L_y(s)-y_0*s-y_1",
		"3*f(t)+t":       "3*L_f(s)+1/s^2",
		"t*f(t)":         "-1*diff(L_f(s), s)",
	} {
		got, err := LaplaceString(expr, "t", "s")
		if err != nil || got != want {
			t.Errorf("LaplaceString(%q) = %q, %v; want %q", expr, got, err, want)
		}
	}
	// A function the system defines is computed or declined, alone or under another rule.
	for _, expr := range []string{
		"tan(t)", "gamma(t)", "lambertw(t)", "ceil(t)",
		"abs(sin(t))", "floor(2*t)", "exp(-t)*tan(t)", "3*gamma(t)+t",
		"cot(t)", "arcsinh(t)", "zeta(t)",
	} {
		got, err := LaplaceString(expr, "t", "s")
		if err == nil {
			t.Errorf("LaplaceString(%q) = %q, want a decline", expr, got)
		}
	}
	xxn1uRunRows(t, []xxn1uRow{
		// Found by the rules of laplace_rules.go.
		{"log(t)", "-(log(s)+EulerGamma)/s"},
		{"sqrt(t)", "sqrt(pi)/(2*s^(3/2))"},
		{"erfc(t)", "(1-exp(s^2/4)*erfc(s/2))/s"},
		{"sign(t)", "1/s"},
		{"abs(t)", "1/s^2"},
		{"abs(2*t+1)", "(s+2)/s^2"},
		{"abs(-t-3)", "(3*s+1)/s^2"},
		{"abs(t-1)", "(s+2*exp(-s)-1)/s^2"},
		{"abs(4-2*t)", "(4*s+4*exp(-2*s)-2)/s^2"},
		{"t*abs(t-2)", "(2*s-2+exp(-2*s)*(4*s+4))/s^3"},
		{"exp(-t)*abs(t)", "1/(s+1)^2"},
		{"erf(t)", "exp(s^2/4)*erfc(s/2)/s"},
		{"erf(2*t)", "exp(s^2/16)*erfc(s/4)/s"},
		{"erf(-t/3)", "-exp(9*s^2/4)*erfc(3*s/2)/s"},
		{"exp(-t)*erf(t)", "exp((s+1)^2/4)*erfc((s+1)/2)/(s+1)"},
		{"t*erf(t)", "exp(s^2/4)*erfc(s/2)*(1/s^2-1/2)+1/(sqrt(pi)*s)"},
		{"floor(t)", "1/(s*(exp(s)-1))"},
		{"exp(-t)*floor(t)", "1/((s+1)*(exp(s+1)-1))"},
	})
}

func TestLaplaceXxn1u_UndecidedShiftsAreDeclined(t *testing.T) {
	// The sign of a symbolic shift is unknown, and it may not be answered by the shift theorem for
	// a >= 0. The sign of a constant such as pi is decided exactly by the cases of heaviside
	// (laplaceByCases).
	xxn1uRunRows(t, []xxn1uRow{
		{"heaviside(t-pi)", "exp(-pi*s)/s"},
		{"sin(t)*heaviside(t-pi)", "-exp(-pi*s)/(s^2+1)"},
		{"heaviside(t+sqrt(2))", "1/s"},
	})
	for _, expr := range []string{
		"heaviside(t-a)", "dirac(t-a)", "t*heaviside(t-a)", "sin(t+a)", "abs(t-a)",
	} {
		got, err := LaplaceString(expr, "t", "s")
		if err == nil {
			t.Errorf("LaplaceString(%q) = %q, want a decline", expr, got)
		}
	}
}

func TestFourierXxn1u_ImpulseAndKnownFunctions(t *testing.T) {
	for expr, want := range map[string]string{
		"dirac(t)":     "1",
		"delta(t)":     "1",
		"dirac(t-a)":   "exp(i*((-a)/(1))*w)",
		"dirac(2*t+3)": "(1/abs(2))*exp(i*((3)/(2))*w)",
		"f(t)":         "F_f(w)",
	} {
		got, err := FourierString(expr, "t", "w")
		if err != nil {
			t.Errorf("FourierString(%q): %v", expr, err)
			continue
		}
		if strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(want, " ", "") {
			t.Errorf("FourierString(%q) = %q, want %q", expr, got, want)
		}
	}
	for _, expr := range []string{"erf(t)", "tan(t)", "arctan(t)", "gamma(t-1)", "floor(t)"} {
		if got, err := FourierString(expr, "t", "w"); err == nil {
			t.Errorf("FourierString(%q) = %q, want a decline", expr, got)
		}
	}
}

func TestInverseLaplaceXxn1u_ShiftRoundTrips(t *testing.T) {
	for expr, want := range map[string]string{
		"exp(-s)/s":     "u(t - 1)",
		"exp(-2*s)/s^2": "u(t - 2)*(t - 2)",
	} {
		got, err := InverseLaplaceString(expr, "s", "t")
		if err != nil {
			t.Errorf("InverseLaplaceString(%q): %v", expr, err)
			continue
		}
		if strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(want, " ", "") {
			t.Logf("InverseLaplaceString(%q) = %q (expected text %q)", expr, got, want)
		}
		back, err := LaplaceString(got, "t", "s")
		if err != nil {
			t.Errorf("LaplaceString(%q): %v", got, err)
			continue
		}
		xxn1uAssertSameFunction(t, back, expr, "s")
	}
}
