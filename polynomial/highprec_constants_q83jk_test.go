package polynomial

// RUBI 2.2 line 266 (batch 09): F^(a+b*(c+d*x)^2)*(c+d*x)^12. The exp-gamma route's answer is the reduced form
// P(u)*exp(k*u^2) + C*sqrt(pi)*erfi(sqrt(k)*u) (NIST Handbook 8.4.1, 8.8.2), whose terms cancel to u^13/13 near
// u = c+d*x = 0. In float64 that leaves residuals from 1e-15 to 9e-6 on one parameter set, the spread that sends
// the set to the 256-bit recheck (complexADSpreadRecheckBest). The recheck then read the SYMBOL pi as float64
// while erfi' carries the working-precision 2/sqrt(pi) (DLMF 7.2.1), a relative 1.95e-17 that the same
// cancellation multiplied to 3.3e-7, above the 1e-8 acceptance bound: a correct answer was refuted. The
// evaluator now reads pi and e at its working precision.

import (
	"math/cmplx"
	"strings"
	"testing"
)

func TestHighPrecisionEvaluatorReadsPiAndEAtWorkingPrecision_q83jk(t *testing.T) {
	points := []complex128{complex(0.7, 0.3), complex(-1.1, 0.4), complex(1.3, -0.6), complex(-0.4, -0.8), complex(0.2, 1.1)}
	for _, c := range []struct {
		integrand, answer string
		certified         bool
	}{
		{"exp(x^2)", "sqrt(pi)/2*erfi(x)", true},
		{"exp(-3*x^2)", "sqrt(pi)/2*erf(sqrt(3)*x)/sqrt(3)", true},
		{"pi*exp(-x^2)", "pi^(3/2)/2*erf(x)", true},
		{"exp(x)", "e^x", true},
		{"exp(2*x+1)", "e*e^(2*x)/2", true},
		{"exp(x^2)", "(11/10)*(sqrt(pi)/2*erfi(x))", false},
		{"exp(x)", "(11/10)*e^x", false},
		{"exp(x^2)", "sqrt(355/113)/2*erfi(x)", false},
	} {
		v := verifyComplexADAtHighPrecision(ve7d1Parse(t, c.answer), ve7d1Parse(t, c.integrand), "x", map[string]complex128{}, points)
		if v.checked != len(points) {
			t.Errorf("%s: %d of %d points evaluated (%v)", c.answer, v.checked, len(points), v.excluded)
			continue
		}
		if (c.certified && v.worst >= 1e-60) || (!c.certified && v.worst < 1e-8) {
			t.Errorf("%s against %s: worst 256-bit residual %.3g", c.answer, c.integrand, v.worst)
		}
	}
}

// The route's own answer and its own check, over the family: even powers 12..20 (odd powers are elementary and
// belong to the core), both signs of the quadratic coefficient, other bases, renamed parameters.
func TestExpGammaHighEvenPowersCertify_q83jk(t *testing.T) {
	for _, integrand := range []string{
		"F^(a+b*(c+d*x)^2)*(c+d*x)^12",
		"F^(a+b*(c+d*x)^2)*(c+d*x)^14",
		"F^(a+b*(c+d*x)^2)*(c+d*x)^16",
		"F^(a+b*(c+d*x)^2)*(c+d*x)^18",
		"F^(a+b*(c+d*x)^2)*(c+d*x)^20",
		"F^(a-b*(c+d*x)^2)*(c+d*x)^12",
		"F^(a-b*(c+d*x)^2)*(c+d*x)^18",
		"e^(a+b*(c+d*x)^2)*(c+d*x)^12",
		"exp(a-b*(c+d*x)^2)*(c+d*x)^14",
		"2^(a+b*(c+d*x)^2)*(c+d*x)^12",
		"2^(a-b*(c+d*x)^2)*(c+d*x)^16",
		"G^(p+q*(r+s*x)^2)*(r+s*x)^12",
		"F^(a+b*(c+d*x)^2)*(c+d*x)^10",
		"F^(a+b*(c+d*x)^2)/(c+d*x)^9",
		"F^(a+b*(c+d*x)^2)/(c+d*x)^12",
	} {
		t.Run(integrand, func(t *testing.T) {
			answer := pfgoRouteAnswer(t, integrand)
			ver, ok := inverseTrigSubstitutionCheck(integrand, answer, "x")
			if !ok {
				t.Fatalf("the route's check refuses its answer (%+v): %s", ver, answer)
			}
			tampered := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+answer+")", "x")
			if tampered.Certifies() {
				t.Errorf("an 11/10 copy of the answer certifies: %+v", tampered)
			}
		})
	}
}

// A wrong coefficient on the erfi term alone (the term the float64 pi sat on) must stay refused at 256 bits.
func TestExpGammaWrongErfiCoefficientStaysRefused_q83jk(t *testing.T) {
	const integrand = "F^(a+b*(c+d*x)^2)*(c+d*x)^12"
	answer := pfgoRouteAnswer(t, integrand)
	if !strings.Contains(answer, "erfi(") {
		t.Fatalf("answer has no erfi term to tamper with: %s", answer)
	}
	wrong := strings.Replace(answer, "erfi(", "(1+1/1000000)*erfi(", 1)
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, wrong, "x"); ver.Certifies() {
		t.Errorf("an answer whose erfi term is off by 1e-6 certifies: %+v", ver)
	}
}

// End to end. The answer is compared with quadrature of the integrand on u = c+d*x in [1, 2], where its terms have
// the size of the integral: near u = 0 they cancel to u^13/13, and a float64 difference quotient there measures
// the rounding of the test, not the answer (the certificate resolves those points at 256 bits).
func TestIntegrateShiftedGaussianTimesTwelfthPower_q83jk(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
		values    map[string]float64
	}{
		{"F^(a+b*(c+d*x)^2)*(c+d*x)^12", []string{"F", "a", "b", "c", "d"},
			map[string]float64{"F": 2, "a": -0.3, "b": 0.6, "c": 0.7, "d": 1.3}},
		{"F^(a+b*(c+d*x)^2)*(c+d*x)^12", []string{"F", "a", "b", "c", "d"},
			map[string]float64{"F": 3, "a": 0.2, "b": -0.8, "c": -0.4, "d": 0.9}},
		{"2^(a-b*(c+d*x)^2)*(c+d*x)^16", []string{"a", "b", "c", "d"},
			map[string]float64{"a": 0.1, "b": 0.7, "c": 0.5, "d": 1}},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(c.integrand, "x", c.params)
			if err != nil {
				t.Fatalf("%v", err)
			}
			if isNonElementaryOutputString(answer) || strings.Contains(answer, UndecidedIntegralText) {
				t.Fatalf("no answer: %s", answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, answer, "x"); !ver.Certifies() {
				t.Errorf("the answer does not certify (%+v): %s", ver, answer)
			}
			x0, d := -c.values["c"]/c.values["d"], c.values["d"]
			f, a := ve7d1Parse(t, c.integrand), ve7d1Parse(t, answer)
			want := pfgoIntegral(t, f, c.values, x0, 1, 2/d) - pfgoIntegral(t, f, c.values, x0, 1, 1/d)
			got := pfgoMustEval(t, a, x0+2/d, c.values) - pfgoMustEval(t, a, x0+1/d, c.values)
			if cmplx.Abs(got-want) > 1e-7*cmplx.Abs(want) {
				t.Errorf("F(u=2) - F(u=1) = %v, quadrature %v", got, want)
			}
		})
	}
}
