package polynomial

import (
	"ferratica/ast"
	"math/big"
	"strings"
	"testing"
)

// Ferratica-k2mid: dsolve's particular solution of a2*y'' + a1*y' + a0*y = f
// used basis[1] (or the sin element) as the convolution kernel and divided only by
// a2. The kernel must be the causal Green's function g(s) = (y1(0) y2(s) - y2(0) y1(s)) /
// (a2 W(0)), which has g(0) = 0 and g'(0) = 1/a2. These tests go through the same entry
// point as the REPL's dsolve (DSolveString) and certify the printed particular
// solution exactly: either L[y_p] - f simplifies to 0, or, when the convolution is left
// unevaluated, the printed kernel has g(0) = 0 and g'(0) = 1/a2.

type k2midCase struct {
	name    string
	ode     string
	a2      string // y'' coefficient
	a1      string // y' coefficient
	a0      string // y coefficient
	forcing string
}

var k2midCases = []k2midCase{
	{"oscillator_ramp", "y''+4*y=x", "1", "0", "4", "x"},
	{"hyperbolic_ramp", "y''-y=x", "1", "0", "-1", "x"},
	{"hyperbolic_constant", "y''-4*y=1", "1", "0", "-4", "1"},
	{"distinct_real_roots_ramp", "y''-3*y'+2*y=x", "1", "-3", "2", "x"},
	{"oscillator_sine", "y''+9*y=sin(x)", "1", "0", "9", "sin(x)"},
	{"scaled_leading_coefficient", "2*y''+8*y=x", "2", "0", "8", "x"},
	{"complex_roots_with_damping", "y''+2*y'+5*y=x", "1", "2", "5", "x"},
	{"double_root_ramp", "y''-2*y'+y=x", "1", "-2", "1", "x"},
	{"free_particle", "y''=x", "1", "0", "0", "x"},
	{"resonant_exponential", "y''-y=exp(x)", "1", "0", "-1", "exp(x)"},
	{"resonant_exponential_scaled", "3*y''-3*y=exp(x)", "3", "0", "-3", "exp(x)"},
	{"resonant_double_root_exponential", "y''-2*y'+y=exp(x)", "1", "-2", "1", "exp(x)"},
	{"unit_oscillator_sine", "y''+y=sin(x)", "1", "0", "1", "sin(x)"},
	{"negative_leading_coefficient", "-y''-y=x", "-1", "0", "-1", "x"},
}

// k2midParticular returns the particular_solution field of the REPL dsolve output.
func k2midParticular(t *testing.T, ode string) string {
	t.Helper()
	out, err := DSolveString(ode, "y", "x")
	if err != nil {
		t.Fatalf("DSolveString(%q) returned error: %v", ode, err)
	}
	const key = "particular_solution = "
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		if !strings.HasPrefix(line, key) {
			continue
		}
		return strings.TrimSuffix(strings.TrimPrefix(line, key), ",")
	}
	t.Fatalf("DSolveString(%q) printed no particular_solution:\n%s", ode, out)
	return ""
}

func k2midRat(t *testing.T, raw string) *big.Rat {
	t.Helper()
	r, ok := dsolveParseRat(raw)
	if !ok {
		t.Fatalf("not a rational constant: %q", raw)
	}
	return r
}

// k2midZero reports whether expr simplifies exactly to 0.
func k2midZero(expr string) bool {
	if out, err := simplifyMultivariateExpr(expr); err == nil && strings.TrimSpace(out) == "0" {
		return true
	}
	out, err := SimplifyString(expr, "x")
	return err == nil && strings.TrimSpace(out) == "0"
}

// k2midResidual returns a2*D^2(y) + a1*D(y) + a0*y - f for the printed y, by exact
// differentiation.
func k2midResidual(t *testing.T, c k2midCase, y string) string {
	t.Helper()
	d1, err := DifferentiateString(y, "x")
	if err != nil {
		t.Fatalf("DifferentiateString(%q): %v", y, err)
	}
	d2, err := DifferentiateString(d1, "x")
	if err != nil {
		t.Fatalf("DifferentiateString(%q): %v", d1, err)
	}
	return "(" + c.a2 + ")*(" + d2 + ") + (" + c.a1 + ")*(" + d1 + ") + (" + c.a0 + ")*(" + y + ") - (" + c.forcing + ")"
}

// k2midValueAtZero substitutes x = 0 into an expression and simplifies it.
func k2midValueAtZero(t *testing.T, expr string) *big.Rat {
	t.Helper()
	out, err := dsolveSubstituteSymbolString(expr, "x", "0", "x")
	if err != nil {
		t.Fatalf("substituting x=0 into %q: %v", expr, err)
	}
	return k2midRat(t, out)
}

// k2midKernelOfConvolution extracts g(x - _tau) from the printed
// int((g(x-_tau))*(f(_tau)), _tau, 0, x) and returns g as an expression in x
// (that is, g(x) = the printed kernel at _tau = 0).
func k2midKernelOfConvolution(t *testing.T, printed string) string {
	t.Helper()
	const prefix = "int("
	const suffix = ", _tau, 0, x)"
	if !strings.HasPrefix(printed, prefix) || !strings.HasSuffix(printed, suffix) {
		t.Fatalf("not a formal convolution: %q", printed)
	}
	body := strings.TrimSuffix(strings.TrimPrefix(printed, prefix), suffix)
	parsed, err := parseStandaloneExpr(body)
	if err != nil {
		t.Fatalf("cannot parse convolution integrand %q: %v", body, err)
	}
	product, ok := parsed.(*ast.BinaryExpr)
	if !ok || product.Op != ast.BinaryMul {
		t.Fatalf("convolution integrand %q is not kernel*forcing", body)
	}
	kernelText := ast.Format(product.Left)
	kernelAtShift, err := dsolveSubstituteSymbolRawString(kernelText, "_tau", "0")
	if err != nil {
		t.Fatalf("cannot set _tau=0 in kernel %q: %v", kernelText, err)
	}
	return kernelAtShift
}

// k2midAssertKernel checks the Green's-function normalization g(0) = 0, g'(0) = 1/a2.
func k2midAssertKernel(t *testing.T, c k2midCase, g string) {
	t.Helper()
	a2 := k2midRat(t, c.a2)
	if v := k2midValueAtZero(t, g); v.Sign() != 0 {
		t.Fatalf("kernel %q has g(0) = %s, want 0", g, v.RatString())
	}
	dg, err := DifferentiateString(g, "x")
	if err != nil {
		t.Fatalf("DifferentiateString(%q): %v", g, err)
	}
	want := new(big.Rat).Inv(a2)
	if got := k2midValueAtZero(t, dg); got.Cmp(want) != 0 {
		t.Fatalf("kernel %q has g'(0) = %s, want 1/a2 = %s", g, got.RatString(), want.RatString())
	}
}

func TestDSolveConstantCoefficientParticularSolvesODE(t *testing.T) {
	for _, c := range k2midCases {
		t.Run(c.name, func(t *testing.T) {
			printed := k2midParticular(t, c.ode)
			if printed == "unsupported" {
				t.Fatalf("%s: particular solution unavailable", c.ode)
			}
			if strings.HasPrefix(printed, "int(") {
				// Unevaluated convolution: the kernel must be the exact Green's function.
				g := k2midKernelOfConvolution(t, printed)
				k2midAssertKernel(t, c, g)
				t.Logf("%s: unevaluated, kernel %s, particular = %s", c.ode, g, printed)
				return
			}
			residual := k2midResidual(t, c, printed)
			if !k2midZero(residual) {
				t.Fatalf("%s: particular solution %q does not satisfy the ODE; residual %q does not simplify to 0",
					c.ode, printed, residual)
			}
			t.Logf("%s: evaluated and verified, particular = %s", c.ode, printed)
		})
	}
}

// TestDSolveConstantCoefficientGreenKernelNormalization exercises the kernel builder
// directly, independent of whether the convolution evaluates: g(0) = 0 and g'(0) = 1/a2
// for every characteristic-root type (distinct real, double, complex) and for scaled
// leading coefficients.
func TestDSolveConstantCoefficientGreenKernelNormalization(t *testing.T) {
	for _, c := range k2midCases {
		t.Run(c.name, func(t *testing.T) {
			coeffs := []*big.Rat{k2midRat(t, c.a0), k2midRat(t, c.a1), k2midRat(t, c.a2)}
			basis, err := dsolveConstantCoeffBasis(coeffs, "x")
			if err != nil {
				t.Fatalf("basis: %v", err)
			}
			pair, ok := dsolveFundamentalPairAtOrigin(basis, "x")
			if !ok {
				t.Fatalf("fundamental pair data unavailable for basis %v", basis)
			}
			g, ok := dsolveGreenKernel(coeffs[2], pair, "x")
			if !ok {
				t.Fatalf("no Green's kernel for %s (basis %v)", c.ode, basis)
			}
			k2midAssertKernel(t, c, g)
		})
	}
}

// The reported REPL bug: the oscillator with ramp forcing (second derivative plus 4y
// equals x) printed the kernel sin(2(x-tau)), twice the true Green's function sin(2s)/2,
// so its y_p solved the equation with forcing 2x.
func TestDSolveConstantCoefficientParticularRegressionOscillatorRamp(t *testing.T) {
	printed := k2midParticular(t, "y''+4*y=x")
	if printed == "int(((sin(2*(x-_tau)))*(_tau)), _tau, 0, x)" {
		t.Fatalf("particular solution still uses the unnormalized kernel: %s", printed)
	}
	c := k2midCases[0]
	if strings.HasPrefix(printed, "int(") {
		k2midAssertKernel(t, c, k2midKernelOfConvolution(t, printed))
		return
	}
	if !k2midZero(k2midResidual(t, c, printed)) {
		t.Fatalf("particular solution %q does not satisfy y''+4y=x", printed)
	}
}

// Non-resonant exponential forcing keeps its closed form from the exponential path.
func TestDSolveConstantCoefficientExponentialForcingStillClosedForm(t *testing.T) {
	if got := k2midParticular(t, "y''+y=exp(x)"); got != "(1/2)*exp(x)" {
		t.Fatalf("y''+y=exp(x): particular solution = %q, want (1/2)*exp(x)", got)
	}
	if got := k2midParticular(t, "y''-3*y'+2*y=exp(3*x)"); got != "(1/2)*exp(3*x)" {
		t.Fatalf("y''-3y'+2y=exp(3x): particular solution = %q, want (1/2)*exp(3*x)", got)
	}
}

// The kernel builder must decline, never guess, on degenerate input.
func TestDSolveConstantCoefficientParticularDeclinesWithoutFundamentalPair(t *testing.T) {
	if _, ok := dsolveFundamentalPairAtOrigin([]string{"exp(x)"}, "x"); ok {
		t.Fatalf("a single basis element must not give a fundamental pair")
	}
	// Linearly dependent pair: the Wronskian at 0 is 0.
	if _, ok := dsolveFundamentalPairAtOrigin([]string{"exp(x)", "2*exp(x)"}, "x"); ok {
		t.Fatalf("a dependent pair has W(0) = 0 and must be declined")
	}
	coeffs := []*big.Rat{big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(0, 1)}
	if got, _ := dsolveParticularConstantCoefficient(2, coeffs, []string{"1", "x"}, "x", "x"); got != "" {
		t.Fatalf("zero leading coefficient must decline, got %q", got)
	}
}

// Every family below was left as a formal convolution (often with a wrong kernel) before
// k2mid. Exact variation of parameters now evaluates them, and each printed result is
// certified by TestDSolveConstantCoefficientParticularSolvesODE. The sine-forced
// oscillator with a different frequency (y”+9y=sin(x)) is the one family that
// stays formal: the integrator answers cos(3x)sin(x) with a degree-20 tan(x/2) rational
// function whose residual the simplifier cannot reduce to 0, so it is correctly declined.
func TestDSolveConstantCoefficientEvaluatedFamiliesAreNotFormal(t *testing.T) {
	stayFormal := map[string]bool{"oscillator_sine": true}
	for _, c := range k2midCases {
		if stayFormal[c.name] {
			continue
		}
		t.Run(c.name, func(t *testing.T) {
			if printed := k2midParticular(t, c.ode); strings.HasPrefix(printed, "int(") {
				t.Fatalf("%s: particular solution is still a formal convolution: %s", c.ode, printed)
			}
		})
	}
}

// The tower simplifier rewrites sin/cos as tan(x/2)-type rational functions, so a merged
// general solution would print C1*cos(x) as a degree-6 rational function in tan. With
// circular basis functions the general solution is printed as the exact sum of the two
// parts shown above it: (homogeneous)+(particular) when the particular solution comes from the
// Green's function, and one sum C1*cos(2*x) + C2*sin(2*x) + 1/4*x when it comes from
// undetermined coefficients.
func TestDSolveConstantCoefficientTrigGeneralSolutionStaysReadable(t *testing.T) {
	for _, ode := range []string{"y''+4*y=x", "y''+y=sin(x)", "y''+9*y=sin(x)"} {
		out, err := DSolveString(ode, "y", "x")
		if err != nil {
			t.Fatalf("DSolveString(%q): %v", ode, err)
		}
		var hom, particular, general, method string
		for _, line := range strings.Split(out, "\n") {
			line = strings.TrimSuffix(strings.TrimSpace(line), ",")
			switch {
			case strings.HasPrefix(line, "homogeneous_solution = "):
				hom = strings.TrimPrefix(line, "homogeneous_solution = ")
			case strings.HasPrefix(line, "particular_solution = "):
				particular = strings.TrimPrefix(line, "particular_solution = ")
			case strings.HasPrefix(line, "general_solution = y = "):
				general = strings.TrimPrefix(line, "general_solution = y = ")
			case strings.HasPrefix(line, "particular_method = "):
				method = strings.TrimPrefix(line, "particular_method = ")
			}
		}
		want := "(" + hom + ")+(" + particular + ")"
		if method == "undetermined_coefficients" {
			basis := strings.NewReplacer("*(", "*", "))", ")").Replace(hom)
			want = dsolveJoinSum(basis, particular)
		}
		if strings.Contains(general, "tan(") || general != want {
			t.Fatalf("%s: general_solution = %q, want the exact sum %q", ode, general, want)
		}
	}
}
