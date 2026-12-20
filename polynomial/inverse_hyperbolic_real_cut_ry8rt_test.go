package polynomial

// Ferratica-ry8rt: arccosh and arctanh on their branch cuts.
//
// Variables are real, functions take principal values and inverse functions read their cuts
// counter-clockwise (Ferratica-k0co7, bmhw9): arctanh(x) = (1/2)*(log(1+x) - log(1-x)) and
// arccosh(x) = log(x + sqrt(x-1)*sqrt(x+1)) on the whole real line. Two defects:
//
//   - D arccosh(u) was u'/sqrt(u^2-1), which has the wrong sign for real u < -1 (Corless-Jeffrey
//     p.31: sqrt(u-1)*sqrt(u+1) = -sqrt(u^2-1) there).
//   - the builder's logarithm for arctanh(u) printed as log((1+u)/(1-u)), the conjugate of 2*arctanh(u)
//     for real u > 1, so an answer carrying it with an x-dependent coefficient differentiated to the
//     conjugate of the integrand there.

import (
	"strings"
	"testing"
)

// ry8rtRealPoints lie on both sides of every branch point -1, 0, 1 of the inverse functions.
var ry8rtRealPoints = []complex128{-2.6, -1.31, -0.4, 0.4, 1.31, 2.6}

// ry8rtRealAxisError is the worst relative error of D(answer) against integrand at ry8rtRealPoints,
// by principal-branch complex AD ON the real axis. Every point must be evaluated.
func ry8rtRealAxisError(t *testing.T, answer, integrand string) float64 {
	t.Helper()
	v, err := verifyByComplexADAtRealAxis(answer, integrand, "x", nil, ry8rtRealPoints)
	if err != nil {
		t.Fatalf("D(%s) against %s: %v", answer, integrand, err)
	}
	if v.checked != len(ry8rtRealPoints) {
		t.Fatalf("D(%s) against %s: only %d of %d real points were evaluated", answer, integrand, v.checked, len(ry8rtRealPoints))
	}
	return v.worst
}

// ry8rtCheckDerivatives checks both user-facing derivatives of f on the real line: the chain rule on
// the expression as written (the CLI's diff) and the principal-branch field derivative (the REPL's).
func ry8rtCheckDerivatives(t *testing.T, f string) {
	t.Helper()
	for name, diff := range map[string]func(string, string) (string, error){
		"DiffExprString":              DiffExprString,
		"DifferentiateFunctionString": func(e, v string) (string, error) { return DifferentiateFunctionString(e, v) },
	} {
		d, err := diff(f, "x")
		if err != nil {
			t.Errorf("%s(%s): %v", name, f, err)
			continue
		}
		if worst := ry8rtRealAxisError(t, f, d); worst > 1e-9 {
			t.Errorf("%s(%s) = %s is wrong on the real line (relative error %.3g)", name, f, d, worst)
		}
	}
}

func TestArccoshDerivativeIsRightBelowMinusOne_ry8rt(t *testing.T) {
	raw, err := DiffExprString("arccosh(x)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if got, want := TidyDisplayString(raw), "1/(sqrt(x - 1)*sqrt(x + 1))"; got != want {
		t.Fatalf("D arccosh(x) = %q, want %q", got, want)
	}
	for _, f := range []string{
		"arccosh(x)", "acosh(x)", "arccosh(2*x+1)", "arccosh(x^2)", "x*arccosh(x)", "arccosh(1/x)",
		"arccosh(-x)", "arccosh(x)^2", "arccosh(x/3)", "arccosh(x-1)", "arccosh(3-2*x)", "exp(arccosh(x))",
		"sinh(arccosh(x))", "tanh(arccosh(2*x))", "exp(2*arccosh(x))", "x*exp(arccosh(x/2))",
	} {
		ry8rtCheckDerivatives(t, f)
	}
}

// The derivative rule of every inverse trigonometric and hyperbolic function agrees with the function's
// own values along the real line, cut intervals included. arcsec and arccsc are left out: their rule is
// written with abs, which the complex-AD evaluator does not read.
func TestInverseFunctionDerivativesOnTheRealLine_ry8rt(t *testing.T) {
	for _, name := range []string{
		"arcsin", "arccos", "arctan", "arccot", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech", "arccsch",
		"asin", "acos", "atan", "acot", "asinh", "acosh", "atanh", "acoth", "asech", "acsch",
	} {
		for _, arg := range []string{"x", "2*x+1", "x/3"} {
			f := name + "(" + arg + ")"
			ry8rtCheckDerivatives(t, f)
		}
	}
}

func TestArccoshIntegralsStillVerify_ry8rt(t *testing.T) {
	for _, f := range []string{"arccosh(x)", "1/sqrt(x^2-1)", "1/(sqrt(x-1)*sqrt(x+1))", "x*arccosh(x)", "arccosh(x)^2"} {
		ans, err := IntegrateString(f, "x")
		if err != nil {
			t.Errorf("int %s: %v", f, err)
			continue
		}
		if v := VerifyByDifferentiation(f, ans, "x"); !v.Certifies() {
			t.Errorf("int %s = %s is no longer certified: %s", f, ans, v.Details)
		}
		if worst := ry8rtRealAxisError(t, ans, f); worst > 1e-9 {
			t.Errorf("int %s = %s is wrong on the real line (relative error %.3g)", f, ans, worst)
		}
	}
}

func TestAtanhAntiderivativesAreRightOnTheCut_ry8rt(t *testing.T) {
	for _, f := range []string{
		// The reported rows.
		"arctanh(x)", "x*arctanh(x)", "arctanh(sqrt(x))", "arctanh(1/x)",
		// The family: other arguments, powers of x, powers of the generator, acoth.
		"arctanh(2*x)", "x^2*arctanh(x)", "x^3*arctanh(x)", "arctanh(x)/x^2", "arctanh(x^2)", "sqrt(x)*arctanh(x)",
		"x*arctanh(x)^2", "arctanh(x)/(1-x^2)^2", "(1-x^2)*arctanh(x)", "1/((1-x^2)*arctanh(x))",
		"arccoth(x)", "x*arccoth(x)", "arccoth(x)^2/(1-x^2)", "arccoth(tanh(x))", "x*arctanh(2)",
		"x*atanh(x)+arctanh(x)", "x*arctanh(x)+x^2*arccoth(1/x)",
		// An explicit logarithm that the tower expresses through the arctanh generator, in both orders,
		// and an arctanh whose logarithm depends on logarithms of the integrand.
		"arctanh(x)+log((1+x)/(1-x))", "x*arctanh(x)+x*log((1+x)/(1-x))", "x*log((1+x)/(1-x))+x*arctanh(x)",
		"x*arctanh(x)+x*log(((1+x)/(1-x))^2)", "x*arctanh(x)*log(1-x)+log(1+x)",
		// Control: an explicit logarithm alone keeps its own cut.
		"x*log((1+x)/(1-x))",
	} {
		ans, err := IntegrateString(f, "x")
		if err != nil {
			t.Errorf("int %s: %v", f, err)
			continue
		}
		if worst := ry8rtRealAxisError(t, ans, f); worst > 1e-8 {
			t.Errorf("int %s = %s is wrong on the real line (relative error %.3g)", f, ans, worst)
		}
		if v := VerifyByDifferentiation(f, ans, "x"); v.Refuted() {
			t.Errorf("int %s = %s is refuted: %s", f, ans, v.Details)
		}
	}
}

// The reported answers print the generator as the inverse function, and the exact check no longer
// certifies the old log form, whose derivative is the conjugate of the integrand for x > 1.
func TestAtanhGeneratorPrintsAsTheInverseFunction_ry8rt(t *testing.T) {
	for _, tc := range []struct{ integrand, want, old string }{
		{"arctanh(x)", "arctanh(x)", "(1/2)*x*log((-x - 1)/(x - 1)) + (1/2)*log(x - 1) + (1/2)*log(1 + x)"},
		{"x*arctanh(x)", "arctanh(x)", "((1/4)*x^2 - (1/4))*log((-x - 1)/(x - 1)) + (1/2)*x"},
		{"arctanh(1/x)", "arctanh(1/x)", "(1/2)*x*log((x + 1)/(x - 1)) + (1/2)*log(x - 1) + (1/2)*log(1 + x)"},
		// The same answer with the factor 1/2 next to the logarithm, the shape normalizeForVerification
		// used to rewrite to arctanh(x).
		{"arctanh(x)", "arctanh(x)", "x*((1/2)*log((1+x)/(1-x))) + (1/2)*log(x - 1) + (1/2)*log(1 + x)"},
		{"x*arctanh(x)", "arctanh(x)", "((1/2)*x^2 - (1/2))*(log((1+x)/(1-x))/2) + (1/2)*x"},
	} {
		ans, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Fatalf("int %s: %v", tc.integrand, err)
		}
		if !strings.Contains(ans, tc.want) || strings.Contains(ans, "log((") {
			t.Errorf("int %s = %s: want the generator printed as %s", tc.integrand, ans, tc.want)
		}
		if v := VerifyByDifferentiation(tc.integrand, ans, "x"); !v.Certifies() {
			t.Errorf("int %s = %s is not certified: %s", tc.integrand, ans, v.Details)
		}
		if v := VerifyByDifferentiation(tc.integrand, tc.old, "x"); v.Certifies() {
			t.Errorf("the conjugated answer %s is still certified for %s", tc.old, tc.integrand)
		}
		if worst := ry8rtRealAxisError(t, tc.old, tc.integrand); worst < 1e-2 {
			t.Errorf("control: the old answer %s should fail on the cut (relative error %.3g)", tc.old, worst)
		}
	}
}

// The public simplify (branch-safe mode) prints sinh, tanh and exp of arccosh(u) with the principal radical sqrt(u-1)*sqrt(u+1): the
// merged sqrt(u^2-1) is the negative of sinh(arccosh u) for real u < -1.
func TestSimplifyOfAcoshCompositionsKeepsThePrincipalRadical_ry8rt(t *testing.T) {
	for _, f := range []string{"exp(arccosh(x))", "sinh(arccosh(x))", "tanh(arccosh(x))", "sinh(arccosh(2*x+1))", "exp(arccosh(x))+sinh(arcsinh(x))"} {
		simplified, err := SimplifyStringWithRenderMode(f, "x", OutputSyntaxText)
		if err != nil {
			t.Errorf("simplify %s: %v", f, err)
			continue
		}
		d, err := DiffExprString(f, "x")
		if err != nil {
			t.Fatalf("D %s: %v", f, err)
		}
		if worst := ry8rtRealAxisError(t, simplified, d); worst > 1e-9 {
			t.Errorf("simplify %s = %s is a different function on the real line (relative error %.3g)", f, simplified, worst)
		}
	}
}

// An explicit (1/2)*log((1+u)/(1-u)) keeps its own cut: it is not read as arctanh(u), in the integrand
// or in the answer, and its antiderivative is right on the whole real line.
func TestExplicitLogQuotientIsNotReadAsAtanh_ry8rt(t *testing.T) {
	for _, f := range []string{
		"log((1+x)/(1-x))/2", "(1/2)*log((1+x)/(1-x))", "x*log((1+x)/(1-x))/2", "(1/2)*log((1+x)/(1-x))/(1-x^2)",
		"(1/2)*log((1+2*x)/(1-2*x))*x^2", "(1/2)*log((1+sqrt(x))/(1-sqrt(x)))",
	} {
		ans, err := IntegrateString(f, "x")
		if err != nil {
			t.Errorf("int %s: %v", f, err)
			continue
		}
		if strings.Contains(ans, "arctanh") {
			t.Errorf("int %s = %s: the explicit logarithm was read as arctanh", f, ans)
		}
		if worst := ry8rtRealAxisError(t, ans, f); worst > 1e-8 {
			t.Errorf("int %s = %s is wrong on the real line (relative error %.3g)", f, ans, worst)
		}
		if v := VerifyByDifferentiation(f, ans, "x"); !v.Certifies() {
			t.Errorf("int %s = %s is not certified: %s", f, ans, v.Details)
		}
	}
	// x*arctanh(x) is not an antiderivative of the explicit logarithm either.
	if v := VerifyByDifferentiation("log((1+x)/(1-x))/2", "x*arctanh(x) + (1/2)*log(x - 1) + (1/2)*log(1 + x)", "x"); v.Certifies() {
		t.Errorf("x*arctanh(x) + ... is certified for the explicit logarithm, which is its conjugate for x > 1")
	}
}
