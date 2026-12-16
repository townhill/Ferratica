package polynomial

import (
	"strings"
	"testing"
)

// RUBI batch 14 correctness fixes (Ferratica-3pgle).

// 1/(c*cos(theta) + b*sin(theta)) with b = +-i*c is c*exp(+-i*theta): the rectified atanh form of
// reciprocal-pure-sin-cos divided by sqrt(b^2 + c^2) = sqrt(0).
func TestReciprocalPureSinCosDegenerateImaginary(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
	}{
		{"1/(a*cos(c+d*x)+i*a*sin(c+d*x))", []string{"a", "c", "d"}},
		{"1/(a*cos(c+d*x)-i*a*sin(c+d*x))", []string{"a", "c", "d"}},
		{"1/(2*cos(3*x)+2*i*sin(3*x))", nil},
		{"1/(i*b*sin(x)+b*cos(x))", []string{"b"}},
	}
	for _, row := range rows {
		outcome, err := IntegrateExpr(row.integrand, "x", &IntegrateOptions{
			Params: row.params, AllowSplit: true, AllowHeuristics: true, Verify: true,
			DisplayMode: AlgebraicLogDisplayExplicit,
		})
		if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
			t.Fatalf("%q: %v %+v", row.integrand, err, outcome)
		}
		if v := verifyHypergeometricAnswerByComplexAD(row.integrand, outcome.Formatted, "x"); !v.Certifies() {
			t.Fatalf("%q: complex AD does not certify %q: %+v", row.integrand, outcome.Formatted, v)
		}
		if v := verifyHypergeometricAnswerByComplexAD(row.integrand, "(101/100)*("+outcome.Formatted+")", "x"); v.Certifies() {
			t.Fatalf("%q: negative control certified", row.integrand)
		}
	}
	// The generic case keeps the rectified form.
	got, ok := tryIntegrateReciprocalPureSinCos(mustParseExpr(t, "1/(a*cos(x)+b*sin(x))"), "x")
	if !ok || got == "" || !strings.Contains(got, "atanh") {
		t.Fatalf("generic 1/(a*cos(x)+b*sin(x)): %q, %v", got, ok)
	}
}

// The dense real-sample check rejects a sign-carrier answer that is wrong on part of the real domain,
// which the 10-sample check may miss: |cos(x)| written for cos(x).
func TestDenseNumericVerdictCatchesSignCarrier(t *testing.T) {
	integrand := "cos(x)*sin(x)^2"
	wrong := "sqrt(sin(x)^2*(1 - sin(x)^2))/sin(x)*sin(x)^3/3"
	right := "sin(x)^3/3"
	if v := verifyAntiderivativeNumericVerdictDense(integrand, wrong, "x", nil); v != numericDerivativeFail {
		t.Fatalf("dense verdict on the sign-wrong answer = %v, want Fail", v)
	}
	if v := verifyAntiderivativeNumericVerdictDense(integrand, right, "x", nil); v != numericDerivativePass {
		t.Fatalf("dense verdict on the right answer = %v, want Pass", v)
	}
}

// RUBI 4.7.7: 1/(csc(x)-sin(x))^(7/2) shipped a primitive wrong on (pi/2, pi) through the trig-carrier
// route; the answer must now pass the dense real check.
func TestCscMinusSinPowerAnswerCorrect(t *testing.T) {
	if testing.Short() {
		t.Skip("integrates for ~25 s")
	}
	for _, integrand := range []string{"1/(csc(x)-sin(x))^(7/2)", "1/(csc(x)-sin(x))^(5/2)"} {
		got, err := IntegrateString(integrand, "x")
		if err != nil || isNonElementaryOutputString(got) {
			t.Fatalf("%q: %v %q", integrand, err, got)
		}
		if v := verifyAntiderivativeNumericVerdictDense(integrand, got, "x", nil); v != numericDerivativePass {
			t.Fatalf("%q: dense verdict %v on %q", integrand, v, got)
		}
	}
}

// RUBI 4.7.7: (cos(x)*cot(x))^(5/2) = (cos(x)^2/sin(x))^(5/2) got a trig-carrier variant that drops
// sign(cos(x)) on (pi/2, pi). Branch-aware complex AD certified it (its samples missed that region), so
// the carrier's dense veto must also run when the rendered check refutes the variant. Variations: other
// half-integer powers and the sin*tan mirror.
func TestCosCotPowerCarrierSignVeto(t *testing.T) {
	if testing.Short() {
		t.Skip("integrates for ~15 s")
	}
	integrand := "(cos(x)*cot(x))^(5/2)"
	wrong := "sqrt(sin(x)^2)/sin(x)*(((-2)/5*sqrt(sin(x)^2*(1 - sin(x)^2)/sin(x))/sin(x)*sin(x)^4 + " +
		"4*sqrt(sin(x)^2*(1 - sin(x)^2)/sin(x))/sin(x)*sin(x)^2 + 2/3*sqrt(sin(x)^2*(1 - sin(x)^2)/sin(x))/sin(x))*" +
		"sqrt(sin(x)^2*(1 - sin(x)^2))/sin(x))/(sin(x)^3 - sin(x))"
	if v := verifyAntiderivativeNumericVerdictDense(integrand, wrong, "x", nil); v != numericDerivativeFail {
		t.Fatalf("dense verdict on the sign-dropping variant = %v, want Fail", v)
	}
	if v := verifyRenderedAnswerNumeric(integrand, wrong, "x"); v != renderedMismatch {
		t.Fatalf("rendered verdict on the sign-dropping variant = %v, want Mismatch", v)
	}
	for _, in := range []string{integrand, "(cos(x)*cot(x))^(3/2)", "(sin(x)*tan(x))^(5/2)", "(sin(x)*tan(x))^(3/2)"} {
		got, err := IntegrateString(in, "x")
		if err != nil || isNonElementaryOutputString(got) {
			t.Fatalf("%q: %v %q", in, err, got)
		}
		if v := verifyRenderedAnswerNumeric(in, got, "x"); v == renderedMismatch {
			t.Fatalf("%q: rendered check refutes %q", in, got)
		}
		if v := verifyAntiderivativeNumericVerdictDense(in, got, "x", nil); v == numericDerivativeFail {
			t.Fatalf("%q: dense check refutes %q", in, got)
		}
	}
}

// A symbolic verifier that declines is decided by the bounded numeric checks: correct answers to trig
// products of two different linear arguments compared DIFFER.
func TestRubiResultEquivalentDecidesDeclinedSymbolicCheck(t *testing.T) {
	cases := []struct {
		integrand, result, expected string
		want                        bool
	}{
		{"csc(c+b*x)*sin(a+b*x)",
			"((-x)*tan((1/2)*a - (1/2)*c)^2 + x)/(tan((1/2)*a - (1/2)*c)^2 + 1) + (-sin(a - c))/b*log(1 + tan((1/2)*x*b + (1/2)*c)^2) + sin(a - c)/b*log(tan((1/2)*x*b + (1/2)*c))",
			"x*cos(a-c)+log(sin(c+b*x))*sin(a-c)/b", true},
		{"sin(a+b*x)*sin(c+b*x)", "1/2*x*cos(a-c)-1/4*sin(a+c+2*b*x)/b", "1/2*x*cos(a-c)-1/4*sin(a+c+2*b*x)/b", true},
		{"sin(a+b*x)*sin(c+b*x)", "1/2*x*cos(a-c)-1/3*sin(a+c+2*b*x)/b", "1/2*x*cos(a-c)-1/4*sin(a+c+2*b*x)/b", false},
		{"csc(c+b*x)*sin(a+b*x)", "x*cos(a-c)+log(sin(c+b*x))*sin(a+c)/b", "x*cos(a-c)+log(sin(c+b*x))*sin(a-c)/b", false},
	}
	for _, c := range cases {
		if got := RubiResultEquivalent(c.integrand, "x", c.result, c.expected); got != c.want {
			t.Fatalf("RubiResultEquivalent(%q, %q) = %v, want %v", c.integrand, c.result, got, c.want)
		}
	}
}
