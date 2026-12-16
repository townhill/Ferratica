package polynomial

import (
	"strings"
	"testing"
)

// RUBI batch 21, Maxima 2.2 and 3.1: end-to-end tests of the routes in integrate_maxima_b21_*.go.

type b21Case struct {
	expr   string
	params []string
}

func b21Integrate(t *testing.T, c b21Case) string {
	t.Helper()
	res, err := IntegrateStringWithParams(c.expr, "x", c.params)
	if err != nil {
		t.Fatalf("%s: %v", c.expr, err)
	}
	return res
}

func b21Certified(t *testing.T, cases []b21Case) {
	t.Helper()
	for _, c := range cases {
		res := b21Integrate(t, c)
		if IsNoElementaryAnswerOutput(res) || !verifyHypergeometricAnswerByComplexAD(c.expr, res, "x").Certifies() {
			t.Errorf("%s: answer not certified: %s", c.expr, res)
		}
	}
}

// Powers of one exponential: x^k * R(E) with carriers E^m (exp_carriers).
func TestB21ExpCarriersIntegerPowers(t *testing.T) {
	b21Certified(t, []b21Case{
		{"x/(1+2*exp(x)+exp(2*x))", nil},
		{"x^2/(-1+exp(x)+exp(2*x))", nil},
		{"f^x*x/(a+b*f^(2*x))", []string{"a", "b", "f"}},
		{"f^x*x^2/(a+b*f^(2*x))^2", []string{"a", "b", "f"}},
		{"x^2/(a+b*f^(-c-d*x)+c*f^(c+d*x))", []string{"a", "b", "c", "d", "f"}},
		// variations outside the RUBI corpus
		{"x^3/(1+3*exp(x)+exp(2*x))", nil},
		{"x*exp(3*x)/(2+exp(3*x)+exp(6*x))", nil},
	})
}

// Declines: carriers that are not integer powers of one exponential.
func TestB21ExpCarriersDeclineIndependentRates(t *testing.T) {
	res := b21Integrate(t, b21Case{"x/(1+exp(x)+exp(sqrt(2)*x))", nil})
	if specialAnswerCertifies("x/(1+exp(x)+exp(sqrt(2)*x))", res) && strings.Contains(res, "polylog") {
		t.Errorf("independent rates must not be answered by the one-carrier ladder: %s", res)
	}
}

func TestB21ExpBinomialHypergeometric(t *testing.T) {
	cases := []b21Case{
		{"F^(e*(c+d*x))*(a+b*G^(h*(f+g*x)))^n", []string{"F", "G", "a", "b", "c", "d", "e", "f", "g", "h", "n"}},
		{"F^(e*(c+d*x))*H^(t*(r+s*x))/(a+b*F^(e*(c+d*x)))", []string{"F", "H", "a", "b", "c", "d", "e", "r", "s", "t"}},
		{"F^(e*(f+d*x))*H^(t*(r+s*x))/(a+b*F^(e*(c+d*x)))", []string{"F", "H", "a", "b", "c", "d", "e", "f", "r", "s", "t"}},
		// variation: another symbolic power
		{"exp(p*x)*(a+b*exp(q*x))^m", []string{"a", "b", "m", "p", "q"}},
	}
	b21Certified(t, cases)
	// tampered answer is refuted
	c := cases[3]
	res := b21Integrate(t, c)
	if verifyHypergeometricAnswerByComplexAD(c.expr, "(11/10)*("+res+")", "x").Certifies() {
		t.Errorf("tampered answer certified")
	}
}

func TestB21ExpBinomialDeclinesTwoBinomials(t *testing.T) {
	expr := "exp(p*x)*(a+b*exp(q*x))^n*(c+d*exp(r*x))^m"
	if _, ok := ebAnswer(mustParseExpr(t, expr), "x"); ok {
		t.Errorf("two binomials must be declined")
	}
}

func TestB21ExpLogPowerRewrite(t *testing.T) {
	b21Certified(t, []b21Case{
		{"F^(a+b*log(c+d*x^n))*x^2", []string{"F", "a", "b", "c", "d", "n"}},
		{"F^(a+b*log(c+d*x^n))/x^3", []string{"F", "a", "b", "c", "d", "n"}},
		{"F^(a+b*log(c+d*x^n))*(d*x)^m", []string{"F", "a", "b", "c", "d", "m", "n"}},
		// variation: a linear radicand
		{"F^(a+b*log(c+d*x))*x", []string{"F", "a", "b", "c", "d"}},
	})
}

func TestB21LogHalfPowerChart(t *testing.T) {
	b21Certified(t, []b21Case{
		{"(d+e*x^2)^(3/2)*(a+b*log(c*x^n))", []string{"a", "b", "c", "d", "e", "n"}},
		{"x^2*(a+b*log(c*x^n))/(d+e*x^2)^(3/2)", []string{"a", "b", "c", "d", "e", "n"}},
		{"(d+e*x^2)^(3/2)*(a+b*log(c*x^n))/x^4", []string{"a", "b", "c", "d", "e", "n"}},
		{"x^4*(a+b*log(c*x^n))/(d+e*x^2)^(5/2)", []string{"a", "b", "c", "d", "e", "n"}},
		{"(a+b*log(c*x^n))/(x*sqrt(d-e*x)*sqrt(d+e*x))", []string{"a", "b", "c", "d", "e", "n"}},
		// variation
		{"(d+e*x^2)^(5/2)*(a+b*log(c*x))", []string{"a", "b", "c", "d", "e"}},
	})
}

func TestB21LogByPartsConstantPart(t *testing.T) {
	b21Certified(t, []b21Case{
		{"(a+b*log(c*x^n))/(x^3*(d+e*x^2)^3)", []string{"a", "b", "c", "d", "e", "n"}},
		{"(a+b*log(c*x^n))/(x^3*(d+e*x^2)^2)", []string{"a", "b", "c", "d", "e", "n"}},
	})
}

func TestB21LogBinomialPowerChart(t *testing.T) {
	b21Certified(t, []b21Case{
		{"(d+e*x^r)^(1/2)*(a+b*log(c*x^n))/x", []string{"a", "b", "c", "d", "e", "n", "r"}},
		{"(a+b*log(c*x^n))/(x*(d+e*x^r)^(3/2))", []string{"a", "b", "c", "d", "e", "n", "r"}},
		{"(d+e*x^r)^(5/2)*(a+b*log(c*x^n))/x", []string{"a", "b", "c", "d", "e", "n", "r"}},
	})
}

func TestB21LogChebyshevBinomial(t *testing.T) {
	cases := []b21Case{
		{"(d+e/x^(1/(1+q)))^q*(a+b*log(c*x^n))", []string{"a", "b", "c", "d", "e", "n", "q"}},
		{"(f*x)^(-1-(1+q)*r)*(d+e*x^r)^q*(a+b*log(c*x^n))", []string{"a", "b", "c", "d", "e", "f", "n", "q", "r"}},
		// variation: Chebyshev's condition M = -1-(1+q)*r with f = 1
		{"x^(-1-(1+q)*r)*(d+e*x^r)^q*(a+b*log(c*x^n))", []string{"a", "b", "c", "d", "e", "n", "q", "r"}},
	}
	b21Certified(t, cases)
	res := b21Integrate(t, cases[0])
	if verifyHypergeometricAnswerByComplexAD(cases[0].expr, "(11/10)*("+res+")", "x").Certifies() {
		t.Errorf("tampered answer certified")
	}
	// outside the class: (M+1)/p + q + 1 != 0, a symbolic exponent q on a generic p
	if _, ok := lcwAnswer(mustParseExpr(t, "(d+e*x^r)^q*(a+b*log(c*x^n))"), "x", []string{"a", "b", "c", "d", "e", "n", "q", "r"}); ok {
		t.Errorf("generic binomial weight must be declined")
	}
}

func TestB21LogPowerChart(t *testing.T) {
	b21Certified(t, []b21Case{
		{"log(a*x^(1-n))/(a*x-x^n)", []string{"a", "n"}},
	})
}
