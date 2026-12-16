package polynomial

import (
	"strings"
	"testing"
)

// speCertified builds the candidate for expr in x and requires the complex-AD certificate, and that an
// 11/10-scaled copy is not certified.
func speCertified(t *testing.T, expr string) string {
	t.Helper()
	answer, ok := symbolicPowerExponentialAnswer(mustParseOrNil(expr), "x")
	if !ok {
		t.Fatalf("%s: not read as a power times a sum of exponentials", expr)
	}
	if v := verifyHypergeometricAnswerByComplexAD(expr, answer, "x"); !v.Certifies() {
		t.Fatalf("%s: candidate not certified (%s): %s", expr, v.Details, answer)
	}
	if v := verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+answer+")", "x"); v.Certifies() {
		t.Fatalf("%s: an 11/10-scaled candidate was certified", expr)
	}
	return answer
}

// The theorem for each way the reader writes an exponential: exp, sinh, cosh, sin, cos, a constant base, with
// symbolic and numeric slopes and phases, on the bases x and c + d*x, and for symbolic and rational exponents.
func TestSymbolicPowerExponentialFamily(t *testing.T) {
	for _, expr := range []string{
		"x^m*exp(b*x)",
		"x^m*exp(a+b*x)",
		"(c+d*x)^m*exp(a+b*x)",
		"x^m*cosh(a+b*x)", // RUBI 6.2.1 line 83
		"x^(3+m)*cosh(a+b*x)",
		"x^(-3+m)*cosh(a+b*x)",
		"(c+d*x)^m*cosh(a+b*x)", // RUBI 6.2.1 line 77
		"x^m*sinh(a+b*x)",
		"(c+d*x)^m*sinh(a+b*x)",
		"x^m*sin(a+b*x)",
		"x^m*cos(a+b*x)",
		"(c+d*x)^m*sin(a+b*x)",
		"x^m*sin(2*x)",
		"x^m*cos(x)",
		"f^(a+b*x)*x^m",
		"2^x*(1+3*x)^m",
		"x^(1/3)*sinh(x)",
		"(2+x)^(-2/3)*exp(-x)",
		"x^(m/2)*cosh(x)",
		"cosh(a+b*x)/x^m",
		"3*x^m*cosh(a+b*x)/(2*b)",
		"-x^m*sinh(x)",
	} {
		t.Run(expr, func(t *testing.T) {
			if answer := speCertified(t, expr); !strings.Contains(answer, "GAMMA(") {
				t.Errorf("%s: no incomplete Gamma in %s", expr, answer)
			}
		})
	}
}

// Products and powers of the exponential factors, and integer powers of the base absorbed into the exponent.
func TestSymbolicPowerExponentialProductsAndPowers(t *testing.T) {
	for _, expr := range []string{
		"x^m*cosh(a+b*x)^2",
		"(c+d*x)^m*sinh(a+b*x)^3",
		"x^m*sin(a+b*x)^2",
		"x^m*cos(x)*cosh(x)",
		"x^m*sin(a+b*x)*cos(c+d*x)",
		"x^m*exp(x)*sinh(2*x)",
		"x^2*x^m*cosh(x)",
		"x*x^m*exp(b*x)/x^(1/2)",
		"(c+d*x)^m*(c+d*x)^2*sinh(x)",
	} {
		t.Run(expr, func(t *testing.T) { speCertified(t, expr) })
	}
}

// A mode with kappa = 0 is integrated by the power rule: sinh^2 = (cosh(2q) - 1)/2 leaves -u^(m+1)/(2*d*(m+1)).
func TestSymbolicPowerExponentialZeroModeIsThePowerRule(t *testing.T) {
	answer := speCertified(t, "(c+d*x)^m*sinh(a+b*x)^2")
	if !strings.Contains(answer, "(c + d*x)^(m + 1)") {
		t.Errorf("no power-rule term in %s", answer)
	}
	if got := strings.Count(answer, "GAMMA("); got != 2 {
		t.Errorf("%d incomplete Gamma terms, want 2: %s", got, answer)
	}
	// A rational frequency against a symbolic phase: sin(x)*sin(a+x) = (cos(a) - cos(2*x+a))/2.
	for _, expr := range []string{"x^m*sin(x)*sin(a+x)", "x^m*sin(x)*sin(1+x)", "x^m*cos(2*x)*cos(a-2*x)"} {
		mixed := speCertified(t, expr)
		if !strings.Contains(mixed, "x^(m + 1)") || strings.Count(mixed, "GAMMA(") != 2 {
			t.Errorf("%s: want a power-rule term and 2 incomplete Gamma terms: %s", expr, mixed)
		}
	}
}

// Outside the class the reading declines: an integer exponent (the core's and the Ei routes' ground), no
// exponential at all, a quadratic exponent, a base that is not affine, a function the reader does not write in
// exponentials, a polynomial cofactor in another base, an exponent depending on the variable.
func TestSymbolicPowerExponentialDeclines(t *testing.T) {
	for _, expr := range []string{
		"x^2*cosh(a+b*x)",
		"cosh(a+b*x)/x",
		"x^m",
		"x^m*exp(x^2)",
		"x^m*cosh(a+b*x^2)",
		"(1+x^2)^m*cosh(x)",
		"x^m*tanh(a+b*x)",
		"x^m*(1+x)*cosh(x)",
		"x^x*cosh(x)",
		"x^m*log(x)*exp(x)",
	} {
		if answer, ok := symbolicPowerExponentialAnswer(mustParseOrNil(expr), "x"); ok {
			t.Errorf("%s: expected a decline, got %s", expr, answer)
		}
	}
}

// sin and cos with a symbolic slope or phase are read only when the reader is asked to (phase): the Gaussian
// mode-sum route keeps its reading.
func TestGaussianReaderSymbolicPhaseIsOptIn(t *testing.T) {
	for _, expr := range []string{"sin(a+b*x)", "cos(b*x)", "sin(1+x)"} {
		parsed := mustParseOrNil(expr)
		if _, ok := (gtReader{t: "x", wide: true}).modes(parsed); ok {
			t.Errorf("%s: read without phase", expr)
		}
		sum, ok := gtReader{t: "x", wide: true, phase: true}.modes(parsed)
		if !ok || len(sum.list()) != 2 {
			t.Errorf("%s: not read as two modes with phase", expr)
		}
	}
	if sum, ok := (gtReader{t: "x", wide: true, phase: true}).modes(mustParseOrNil("sin(a+b*x)^2+cos(a+b*x)^2")); !ok || len(sum.list()) != 1 {
		t.Errorf("sin^2 + cos^2 did not collapse to one mode")
	}
}

// End to end: the pipeline returns a certified incomplete-Gamma answer for the RUBI 6.2.1 rows and their
// relatives, with the corpus's parameter declarations.
func TestSymbolicPowerExponentialEndToEnd(t *testing.T) {
	for _, r := range []struct {
		expr   string
		params []string
	}{
		{"x^(3+m)*cosh(a+b*x)", []string{"a", "b", "m"}},
		{"x^(2+m)*cosh(a+b*x)", []string{"a", "b", "m"}},
		{"x^(1+m)*cosh(a+b*x)", []string{"a", "b", "m"}},
		{"x^m*cosh(a+b*x)", []string{"a", "b", "m"}},
		{"x^(-1+m)*cosh(a+b*x)", []string{"a", "b", "m"}},
		{"x^(-2+m)*cosh(a+b*x)", []string{"a", "b", "m"}},
		{"x^(-3+m)*cosh(a+b*x)", []string{"a", "b", "m"}},
		{"(c+d*x)^m*cosh(a+b*x)", []string{"a", "b", "c", "d", "m"}},
		{"(c+d*x)^m*sinh(a+b*x)", []string{"a", "b", "c", "d", "m"}},
		{"(c+d*x)^m*sin(a+b*x)", []string{"a", "b", "c", "d", "m"}},
		{"x^m*exp(a+b*x)", []string{"a", "b", "m"}},
	} {
		t.Run(r.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(r.expr, "x", r.params)
			if err != nil {
				t.Fatalf("%s: %v", r.expr, err)
			}
			if !strings.Contains(got, "GAMMA(") {
				t.Fatalf("%s: expected an incomplete-Gamma answer, got %s", r.expr, got)
			}
			if !CertifiesSpecialFunctionAntiderivative(r.expr, got, "x") {
				t.Fatalf("%s: answer not certified: %s", r.expr, got)
			}
			if CertifiesSpecialFunctionAntiderivative(r.expr, "(11/10)*("+got+")", "x") {
				t.Fatalf("%s: the certificate accepted an 11/10-scaled answer", r.expr)
			}
		})
	}
}

// Before the core only when the exponent really depends on a parameter: a numeric exponent, and a symbolic one
// that cancels to a number, wait for the post-failure position. The 4.7.3 and 4.1.10 rows ran past two minutes
// through the routes between.
func TestSymbolicPowerExponentialPreCoreScope(t *testing.T) {
	for expr, want := range map[string]bool{
		"x^m*cosh(a+b*x)":                     true,
		"(c+d*x)^(m/2)*sin(a+b*x)":            true,
		"x^(1/3)*sinh(x)":                     false,
		"x^m*x^(1-m)*cosh(x)":                 false,
		"x^2*cosh(a+b*x)":                     false,
		"(c+d*x)^m*cos(a+b*x)^2*sin(a+b*x)^3": true,
	} {
		if got := speExponentDependsOnParameter(mustParseOrNil(expr), "x"); got != want {
			t.Errorf("%s: pre-core %v, want %v", expr, got, want)
		}
	}
	// One exponential alone is left to the older routes before the core: exp(-x)*x^(a-1) keeps GammaInc.
	if _, ok := symbolicPowerExponentialPreCoreOutcome("exp(-x)*x^(a-1)", "x", nil, nil); ok {
		t.Error("exp(-x)*x^(a-1): answered before the core")
	}
	if got, err := IntegrateString("exp(-x)*x^(a-1)", "x"); err != nil || !strings.Contains(got, "GammaInc(") {
		t.Errorf("exp(-x)*x^(a-1): %q, %v", got, err)
	}
	for _, r := range []struct {
		expr   string
		params []string
	}{
		{"(c+d*x)^m*cos(a+b*x)^2*sin(a+b*x)^3", []string{"a", "b", "c", "d", "m"}},
		{"(c+d*x)^m*(a+b*sin(e+f*x))^2", []string{"a", "b", "c", "d", "e", "f", "m"}},
	} {
		got, err := IntegrateStringWithParams(r.expr, "x", r.params)
		if err != nil || !strings.Contains(got, "GAMMA(") {
			t.Fatalf("%s: %q, %v", r.expr, got, err)
		}
		if !CertifiesSpecialFunctionAntiderivative(r.expr, got, "x") {
			t.Fatalf("%s: answer not certified: %s", r.expr, got)
		}
	}
}

// RUBI's own answer for 6.2.1 line 83 is certified, and with the order of one Gamma changed it is not.
func TestSymbolicPowerExponentialReferenceAndTamper(t *testing.T) {
	const integrand = "x^m*cosh(a+b*x)"
	ref := func(order string) string {
		return "1/2*exp(a)*x^m*GAMMA(" + order + ",-b*x)/(b*(-b*x)^m)-1/2*x^m*GAMMA(1+m,b*x)/(exp(a)*b*(b*x)^m)"
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("1+m"), "x"); !v.Certifies() {
		t.Fatalf("the reference answer is not certified: %s", v.Details)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("2+m"), "x"); v.Certifies() {
		t.Fatal("a tampered Gamma order was certified")
	}
}
