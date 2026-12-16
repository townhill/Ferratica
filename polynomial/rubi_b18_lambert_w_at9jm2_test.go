package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// RUBI batch 18, 8.9 ProductLog (bead Ferratica-at9jm.2): the power chart u = c*x^n of
// integrate_lambert_w_substitution.go, int x^mu*F(W(c*x^n)) dx = kappa*int (1/n)*w^(k-1)*exp(k*w)*(1+w)*F(w) dw
// with k = (mu+1)/n and kappa = x^(mu+1)*w^(-k)*exp(-k*w) locally constant (NIST 4.13.1, 4.13.4).

// at9jm2Row is one RUBI row with its reference answer.
type at9jm2Row struct {
	integrand, expected string
	params              []string
}

// The family rows of TestRubiMaximasyntaxtestfiles8SpecialFunctions89Parametric, with RUBI's answers.
var at9jm2Rows = []at9jm2Row{
	// x^m*W(a*x)^k, sqrt, 1/sqrt, symbolic power, 1/(d+d*W): symbolic k = m+1, in Gamma.
	{"x^m*ProductLog(a*x)", "x^m*GAMMA(3+m,-(1+m)*ProductLog(a*x))*ProductLog(a*x)^2*(-(1+m)*ProductLog(a*x))^(-2-m)/(e^(m*ProductLog(a*x))*a*(1+m))+x^m*GAMMA(2+m,-(1+m)*ProductLog(a*x))*ProductLog(a*x)*(-(1+m)*ProductLog(a*x))^(-1-m)/(e^(m*ProductLog(a*x))*a*(1+m))", []string{"a", "m"}},
	{"x^m*ProductLog(a*x)^2", "x^m*GAMMA(4+m,-(1+m)*ProductLog(a*x))*ProductLog(a*x)^3*(-(1+m)*ProductLog(a*x))^(-3-m)/(e^(m*ProductLog(a*x))*a*(1+m))+x^m*GAMMA(3+m,-(1+m)*ProductLog(a*x))*ProductLog(a*x)^2*(-(1+m)*ProductLog(a*x))^(-2-m)/(e^(m*ProductLog(a*x))*a*(1+m))", []string{"a", "m"}},
	{"x^m/ProductLog(a*x)", "x^m*GAMMA(m,-(1+m)*ProductLog(a*x))*(-(1+m)*ProductLog(a*x))^(1-m)/(e^(m*ProductLog(a*x))*a*(1+m)*ProductLog(a*x))+x^m*GAMMA(1+m,-(1+m)*ProductLog(a*x))/(e^(m*ProductLog(a*x))*a*(1+m)*(-(1+m)*ProductLog(a*x))^m)", []string{"a", "m"}},
	{"x^m/ProductLog(a*x)^2", "x^m*GAMMA(m,-(1+m)*ProductLog(a*x))*(-(1+m)*ProductLog(a*x))^(1-m)/(e^(m*ProductLog(a*x))*a*(1+m)*ProductLog(a*x))+x^m*GAMMA(-1+m,-(1+m)*ProductLog(a*x))*(-(1+m)*ProductLog(a*x))^(2-m)/(e^(m*ProductLog(a*x))*a*(1+m)*ProductLog(a*x)^2)", []string{"a", "m"}},
	{"x^m*sqrt(c*ProductLog(a*x))", "x^m*GAMMA(5/2+m,-(1+m)*ProductLog(a*x))*(c*ProductLog(a*x))^(3/2)*(-(1+m)*ProductLog(a*x))^(-3/2-m)/(e^(m*ProductLog(a*x))*a*c*(1+m))+x^m*GAMMA(3/2+m,-(1+m)*ProductLog(a*x))*(-(1+m)*ProductLog(a*x))^(-1/2-m)*sqrt(c*ProductLog(a*x))/(e^(m*ProductLog(a*x))*a*(1+m))", []string{"a", "c", "m"}},
	{"x^m/sqrt(c*ProductLog(a*x))", "x^m*GAMMA(1/2+m,-(1+m)*ProductLog(a*x))*(-(1+m)*ProductLog(a*x))^(1/2-m)/(e^(m*ProductLog(a*x))*a*(1+m)*sqrt(c*ProductLog(a*x)))+x^m*GAMMA(3/2+m,-(1+m)*ProductLog(a*x))*(-(1+m)*ProductLog(a*x))^(-1/2-m)*sqrt(c*ProductLog(a*x))/(e^(m*ProductLog(a*x))*a*c*(1+m))", []string{"a", "c", "m"}},
	{"x^m*(c*ProductLog(a*x))^p", "x^m*GAMMA(2+m+p,-(1+m)*ProductLog(a*x))*(c*ProductLog(a*x))^(1+p)*(-(1+m)*ProductLog(a*x))^(-1-m-p)/(e^(m*ProductLog(a*x))*a*c*(1+m))+x^m*GAMMA(1+m+p,-(1+m)*ProductLog(a*x))*(c*ProductLog(a*x))^p*(-(1+m)*ProductLog(a*x))^(-m-p)/(e^(m*ProductLog(a*x))*a*(1+m))", []string{"a", "c", "m", "p"}},
	{"x^m/(d+d*ProductLog(a*x))", "x^m*GAMMA(1+m,-(1+m)*ProductLog(a*x))/(e^(m*ProductLog(a*x))*a*d*(1+m)*(-(1+m)*ProductLog(a*x))^m)", []string{"a", "d", "m"}},
	// x^(-1-n)*(c*W(a*x^n))^(j/2): k = -1, Gamma of half-integer order, RUBI's erf.
	{"x^(-1-n)*(c*ProductLog(a*x^n))^(9/2)", "-135/8*c^3*(c*ProductLog(a*x^n))^(3/2)/(n*x^n)-45/4*c^2*(c*ProductLog(a*x^n))^(5/2)/(n*x^n)-9/2*c*(c*ProductLog(a*x^n))^(7/2)/(n*x^n)-(c*ProductLog(a*x^n))^(9/2)/(n*x^n)+135/16*a*c^(9/2)*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-n)*(c*ProductLog(a*x^n))^(7/2)", "-21/4*c^2*(c*ProductLog(a*x^n))^(3/2)/(n*x^n)-7/2*c*(c*ProductLog(a*x^n))^(5/2)/(n*x^n)-(c*ProductLog(a*x^n))^(7/2)/(n*x^n)+21/8*a*c^(7/2)*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-n)*(c*ProductLog(a*x^n))^(5/2)", "-5/2*c*(c*ProductLog(a*x^n))^(3/2)/(n*x^n)-(c*ProductLog(a*x^n))^(5/2)/(n*x^n)+5/4*a*c^(5/2)*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-n)*(c*ProductLog(a*x^n))^(3/2)", "-(c*ProductLog(a*x^n))^(3/2)/(n*x^n)+3/2*a*c^(3/2)*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-n)*(c*ProductLog(a*x^n))^(1/2)", "-a*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)*sqrt(c)/n-2*sqrt(c*ProductLog(a*x^n))/(n*x^n)", []string{"a", "c", "n"}},
	{"x^(-1-n)/(c*ProductLog(a*x^n))^(1/2)", "-2/3*a*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)/(n*sqrt(c))+(-2/3)/(n*x^n*sqrt(c*ProductLog(a*x^n)))-2/3*sqrt(c*ProductLog(a*x^n))/(c*n*x^n)", []string{"a", "c", "n"}},
	{"x^(-1-n)/(c*ProductLog(a*x^n))^(3/2)", "(-2/5)/(n*x^n*(c*ProductLog(a*x^n))^(3/2))+4/5*a*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)/(c^(3/2)*n)+(-2/5)/(c*n*x^n*sqrt(c*ProductLog(a*x^n)))+4/5*sqrt(c*ProductLog(a*x^n))/(c^2*n*x^n)", []string{"a", "c", "n"}},
	{"x^(-1-n)/(c*ProductLog(a*x^n))^(5/2)", "(-2/7)/(n*x^n*(c*ProductLog(a*x^n))^(5/2))+(-2/7)/(c*n*x^n*(c*ProductLog(a*x^n))^(3/2))-8/21*a*erf(sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(pi)/(c^(5/2)*n)+4/21/(c^2*n*x^n*sqrt(c*ProductLog(a*x^n)))-8/21*sqrt(c*ProductLog(a*x^n))/(c^3*n*x^n)", []string{"a", "c", "n"}},
	// x^(-1-2*n)*(c*W(a*x^n))^(j/2): k = -2, the core's conversion error before.
	{"x^(-1-2*n)*(c*ProductLog(a*x^n))^(11/2)", "-165/128*c^3*(c*ProductLog(a*x^n))^(5/2)/(n*x^(2*n))-55/32*c^2*(c*ProductLog(a*x^n))^(7/2)/(n*x^(2*n))-11/8*c*(c*ProductLog(a*x^n))^(9/2)/(n*x^(2*n))-1/2*(c*ProductLog(a*x^n))^(11/2)/(n*x^(2*n))+165/256*a^2*c^(11/2)*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(1/2*pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-2*n)*(c*ProductLog(a*x^n))^(9/2)", "-27/32*c^2*(c*ProductLog(a*x^n))^(5/2)/(n*x^(2*n))-9/8*c*(c*ProductLog(a*x^n))^(7/2)/(n*x^(2*n))-1/2*(c*ProductLog(a*x^n))^(9/2)/(n*x^(2*n))+27/64*a^2*c^(9/2)*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(1/2*pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-2*n)*(c*ProductLog(a*x^n))^(7/2)", "-7/8*c*(c*ProductLog(a*x^n))^(5/2)/(n*x^(2*n))-1/2*(c*ProductLog(a*x^n))^(7/2)/(n*x^(2*n))+7/16*a^2*c^(7/2)*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(1/2*pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-2*n)*(c*ProductLog(a*x^n))^(5/2)", "-1/2*(c*ProductLog(a*x^n))^(5/2)/(n*x^(2*n))+5/4*a^2*c^(5/2)*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(1/2*pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-2*n)*(c*ProductLog(a*x^n))^(3/2)", "-2*(c*ProductLog(a*x^n))^(3/2)/(n*x^(2*n))-3*a^2*c^(3/2)*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(1/2*pi)/n", []string{"a", "c", "n"}},
	{"x^(-1-2*n)*(c*ProductLog(a*x^n))^(1/2)", "2/3*(c*ProductLog(a*x^n))^(3/2)/(c*n*x^(2*n))+2/3*a^2*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(2*pi)*sqrt(c)/n-2/3*sqrt(c*ProductLog(a*x^n))/(n*x^(2*n))", []string{"a", "c", "n"}},
	{"x^(-1-2*n)/(c*ProductLog(a*x^n))^(1/2)", "8/15*(c*ProductLog(a*x^n))^(3/2)/(c^2*n*x^(2*n))+8/15*a^2*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(2*pi)/(n*sqrt(c))+(-2/5)/(n*x^(2*n)*sqrt(c*ProductLog(a*x^n)))-2/15*sqrt(c*ProductLog(a*x^n))/(c*n*x^(2*n))", []string{"a", "c", "n"}},
	{"x^(-1-2*n)/(c*ProductLog(a*x^n))^(3/2)", "(-2/7)/(n*x^(2*n)*(c*ProductLog(a*x^n))^(3/2))-32/35*(c*ProductLog(a*x^n))^(3/2)/(c^3*n*x^(2*n))-32/35*a^2*erf(sqrt(2)*sqrt(c*ProductLog(a*x^n))/sqrt(c))*sqrt(2*pi)/(c^(3/2)*n)+(-6/35)/(c*n*x^(2*n)*sqrt(c*ProductLog(a*x^n)))+8/35*sqrt(c*ProductLog(a*x^n))/(c^2*n*x^(2*n))", []string{"a", "c", "n"}},
	// Integer k <= -1: elementary.
	{"x^(-1-3*n)*ProductLog(a*x^n)^4", "-4/9*ProductLog(a*x^n)^3/(n*x^(3*n))-1/3*ProductLog(a*x^n)^4/(n*x^(3*n))", []string{"a", "n"}},
	{"x^(-1-2*n)*ProductLog(a*x^n)^3", "-3/4*ProductLog(a*x^n)^2/(n*x^(2*n))-1/2*ProductLog(a*x^n)^3/(n*x^(2*n))", []string{"a", "n"}},
	{"x^(-1-n)*ProductLog(a*x^n)^2", "-2*ProductLog(a*x^n)/(n*x^n)-ProductLog(a*x^n)^2/(n*x^n)", []string{"a", "n"}},
	// x^(-1+n*(j-p))*(c*W(a*x^n))^p: k = j-p symbolic, the w-integrand w^(j-1)*(1+w)*exp((j-p)*w) elementary.
	{"x^(-1+n*(1-p))*(c*ProductLog(a*x^n))^p", "-c*p*x^(n*(1-p))*(c*ProductLog(a*x^n))^(-1+p)/(n*(1-p)^2)+x^(n*(1-p))*(c*ProductLog(a*x^n))^p/(n*(1-p))", []string{"a", "c", "n", "p"}},
	{"x^(-1+n*(2-p))*(c*ProductLog(a*x^n))^p", "c^2*p*x^(n*(2-p))*(c*ProductLog(a*x^n))^(-2+p)/(n*(2-p)^3)-c*p*x^(n*(2-p))*(c*ProductLog(a*x^n))^(-1+p)/(n*(2-p)^2)+x^(n*(2-p))*(c*ProductLog(a*x^n))^p/(n*(2-p))", []string{"a", "c", "n", "p"}},
	{"x^(-1+n*(3-p))*(c*ProductLog(a*x^n))^p", "-2*c^3*p*x^(n*(3-p))*(c*ProductLog(a*x^n))^(-3+p)/(n*(3-p)^4)+2*c^2*p*x^(n*(3-p))*(c*ProductLog(a*x^n))^(-2+p)/(n*(3-p)^3)-c*p*x^(n*(3-p))*(c*ProductLog(a*x^n))^(-1+p)/(n*(3-p)^2)+x^(n*(3-p))*(c*ProductLog(a*x^n))^p/(n*(3-p))", []string{"a", "c", "n", "p"}},
}

// Variations the rule must also cover: other exponents and powers, symbolic and numeric n, scaled powers of
// x, a sign flip in the radicand, and an argument a/x^n.
var at9jm2Variations = []at9jm2Row{
	{"x^m*ProductLog(a*x)^3", "", []string{"a", "m"}},
	{"x^m/ProductLog(a*x)^3", "", []string{"a", "m"}},
	{"x^m*ProductLog(a*x^2)", "", []string{"a", "m"}},
	{"x^m*ProductLog(a*x^n)^2", "", []string{"a", "m", "n"}},
	{"(e*x)^m*ProductLog(a*x)", "", []string{"a", "e", "m"}},
	{"x^m*(c*ProductLog(a*x))^(3/2)", "", []string{"a", "c", "m"}},
	{"x^m/(d+d*ProductLog(a*x^3))", "", []string{"a", "d", "m"}},
	{"x^(-1-3*n)*(c*ProductLog(a*x^n))^(7/2)", "", []string{"a", "c", "n"}},
	{"x^(-1-n)*(-c*ProductLog(a*x^n))^(3/2)", "", []string{"a", "c", "n"}},
	{"x^(-1-2*n)/(c*ProductLog(a*x^n))^(5/2)", "", []string{"a", "c", "n"}},
	{"x^(-1-2*n)*ProductLog(a*x^n)^5", "", []string{"a", "n"}},
	{"x^(-1-3*n)*ProductLog(a*x^n)^2", "", []string{"a", "n"}}, // an Ei term: (w^-2 + w^-1)*exp(-3*w)
	{"x^(-1+n)*ProductLog(a/x^n)^2", "", []string{"a", "n"}},
	{"x^(-1+n*(4-p))*(c*ProductLog(a*x^n))^p", "", []string{"a", "c", "n", "p"}},
	{"x^(-1-n*(2-p))*(c*ProductLog(a*x^n))^(-p)", "", []string{"a", "c", "n", "p"}},
}

// at9jm2Check integrates one row, certifies the answer against the integrand (and against RUBI's answer when
// given), and checks that the 11/10 copy of the answer is refused: a check that passes everything would
// pass the copy too.
func at9jm2Check(t *testing.T, row at9jm2Row) {
	t.Helper()
	answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
	if err != nil {
		t.Errorf("%s: %v", row.integrand, err)
		return
	}
	if IsNoElementaryAnswerOutput(answer) {
		t.Errorf("%s: no answer: %s", row.integrand, answer)
		return
	}
	reference := row.expected
	if reference == "" {
		reference = "unrelated-reference"
	}
	if !RubiResultEquivalent(row.integrand, "x", answer, reference) {
		t.Errorf("%s: answer not certified: %s", row.integrand, answer)
	}
	if RubiResultEquivalent(row.integrand, "x", "(11/10)*("+answer+")", "unrelated-reference") {
		t.Errorf("%s: an 11/10 copy of the answer was accepted", row.integrand)
	}
}

func TestRubiB18LambertWPowerChartRowsAt9jm2(t *testing.T) {
	for _, row := range at9jm2Rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) { at9jm2Check(t, row) })
	}
}

func TestRubiB18LambertWPowerChartVariationsAt9jm2(t *testing.T) {
	for _, row := range at9jm2Variations {
		row := row
		t.Run(row.integrand, func(t *testing.T) { at9jm2Check(t, row) })
	}
}

// The power chart reads only u = c*x^n and x^mu*F(w): a W of a binomial argument, a factor of x inside a sum
// with w, two W calls, and a pole 1/(d+e*w) of a general linear form (no closed form in w: RUBI leaves it
// unintegrated) are declined by the route, never answered.
func TestRubiB18LambertWPowerChartDeclinesAt9jm2(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"x^m*ProductLog(a+b*x^n)", []string{"a", "b", "m", "n"}},
		{"x^m*ProductLog(a*x)/(1+x*ProductLog(a*x))", []string{"a", "m"}},
		{"x^m*ProductLog(a*x)*ProductLog(b*x)", []string{"a", "b", "m"}},
		{"x^m/(d+e*ProductLog(a*x))", []string{"a", "d", "e", "m"}},
	} {
		parsed, errs := parser.Parse(tc.integrand)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.integrand, errs)
		}
		answer, ok := lambertWSubstitutionAnswers(parsed, "x", tc.params, func(candidate string) bool {
			return verifyHypergeometricAnswerByComplexAD(tc.integrand, candidate, "x").Certifies()
		})
		if ok {
			t.Errorf("%s: the route answered %s", tc.integrand, answer)
		}
	}
}

// Merging powers of one base is exact: z^A*z^B = z^(A+B) for principal powers, z^0 = 1, and numeric factors
// collect into one coefficient.
func TestLambertMergePowersAt9jm2(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"w^(m+3)*w^(-m-1)*x", "w^2*x"},
		{"w^(-p)*(c*w)^p*w^(p-2)", "(c*w)^p/w^2"},
		{"3*2*sqrt(w)*w^(-1/2)*y/4", "3*y/2"},
		{"w^(1/2)*w^(1/2)/w", "1"},
	} {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.in, errs)
		}
		got := strings.ReplaceAll(sfbpKey(lambertMergePowers(parsed)), " ", "")
		want, _ := parser.Parse(tc.want)
		if got != strings.ReplaceAll(sfbpKey(want), " ", "") {
			t.Errorf("%s: got %s, want %s", tc.in, got, sfbpKey(want))
		}
	}
}
