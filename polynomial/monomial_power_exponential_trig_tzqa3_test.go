package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-tzqa3: sin and cos of a + b*x^n with a symbolic n in the monomial-power-exponential route
// (RUBI 4.1.13, 4.2.x), and a polynomial cofactor after the affine shift. mpe496b9Solve integrates, requires an
// incomplete-Gamma (or 1F1 lower-form) answer and certifies it against the integrand with "0" as the expected
// text, so the equal-string shortcut certifies nothing.

func TestMonomialPowerExponentialTrigFamilyTzqa3(t *testing.T) {
	abn := []string{"a", "b", "n"}
	abmn := []string{"a", "b", "m", "n"}
	cases := []struct {
		expr   string
		params []string
	}{
		// RUBI rows
		{"sin(a+b*x^n)", abn}, {"sin(a+b*x^n)^2", abn}, {"cos(a+b*x^n)^3", abn},
		{"x^m*sin(a+b*x^n)^3", abmn}, {"x^m*cos(a+b*x^n)^2", abmn},
		{"x^(-1-n)*sin(a+b*x^n)", abn}, {"x^(-1-n)*cos(a+b*x^n)^2", abn},
		{"x^(-1-2*n)*sin(a+b*x^n)^3", abn}, {"x^(-1-2*n)*cos(a+b*x^n)", abn},
		{"(e*x)^m*(a+b*sin(c+d*x^2))^2", []string{"a", "b", "c", "d", "e", "m"}},
		{"(e*x)^m*(a+b*sin(c+d*x^3))", []string{"a", "b", "c", "d", "e", "m"}},
		// variations not in the corpus
		{"cos(b*x^n)", []string{"b", "n"}}, {"sin(a-b*x^n)", abn}, {"sin(a+b*x^n)*cos(a+b*x^n)", abn},
		{"sin(a+b*x^n)/x^2", abn}, {"x^(-1+1/2*n)*cos(a+b*x^n)", abn},
		{"sin(a+b*x^n)*sinh(a+b*x^n)", abn}, {"exp(b*x^n)*cos(a+b*x^n)", abn},
		{"(e*x)^m*cos(a+b/x^2)", []string{"a", "b", "e", "m"}},
		{"x^m*(a+b*cos(c+d*x^n))^2", []string{"a", "b", "c", "d", "m", "n"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) { mpe496b9Solve(t, tc.expr, tc.params) })
	}
}

// A polynomial cofactor: directly, and as the image of the affine shift t = c + d*x.
func TestMonomialPowerExponentialPolynomialCofactorTzqa3(t *testing.T) {
	shifted := []string{"a", "b", "c", "d", "n"}
	cases := []struct {
		expr   string
		params []string
	}{
		{"sin(a+b*(c+d*x)^n)", shifted}, {"x*sin(a+b*(c+d*x)^n)", shifted},
		{"x^2*sin(a+b*(c+d*x)^n)", shifted}, {"x^3*cos(a+b*(c+d*x)^n)", shifted},
		{"x^2*sinh(a+b*(c+d*x)^n)", shifted}, {"x^3*exp(a+b*(c+d*x)^n)", shifted},
		{"x^2*(a+b*sin(c+d*(f+g*x)^n))^2", []string{"a", "b", "c", "d", "f", "g", "n"}},
		{"(1+x)^2*cos(b*x^n)", []string{"b", "n"}},
		{"(x^2-3*x)*x^m*sin(a+b*x^n)", []string{"a", "b", "m", "n"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) { mpe496b9Solve(t, tc.expr, tc.params) })
	}
}

// (c*sin(u)^3)^(k/3): the factor (c*sin(u)^3)^(k/3)/sin(u)^k is locally constant and stays in the answer.
func TestMonomialPowerExponentialTrigRadicalTzqa3(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"(c*sin(a+b*x^n)^3)^(1/3)", []string{"a", "b", "c", "n"}},
		{"x^m*(c*sin(a+b*x^n)^3)^(2/3)", []string{"a", "b", "c", "m", "n"}},
		{"(c*sin(a+b*x^n)^3)^(1/3)/x^2", []string{"a", "b", "c", "n"}},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			got := mpe496b9Solve(t, tc.expr, tc.params)
			// The printer writes the principal cube root as cbrt.
			if !strings.Contains(got, "cbrt(c*sin(a + b*x^n)^3)") && !strings.Contains(got, "(c*sin(a + b*x^n)^3)^(") {
				t.Fatalf("%s: the answer lost the original radical: %s", tc.expr, got)
			}
		})
	}
}

// The candidate is what the complex-AD certificate accepts, and a tampered copy is refuted.
func TestMonomialPowerExponentialTrigCertificateTzqa3(t *testing.T) {
	for _, expr := range []string{"x^m*sin(a+b*x^n)", "x^2*cos(a+b*x^n)^2", "(1+x)^2*sin(b*x^n)"} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		answer, ok := monomialPowerExponentialAnswer(parsed, "x")
		if !ok {
			answer, ok = monomialPowerExponentialPolynomialAnswer(parsed, "x")
		}
		if !ok {
			t.Fatalf("%s: no candidate", expr)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(expr, answer, "x"); !ver.Certifies() {
			t.Fatalf("%s: candidate not certified: %s (%+v)", expr, answer, ver)
		}
		tampered := "(11/10)*(" + answer + ")"
		if ver := verifyHypergeometricAnswerByComplexAD(expr, tampered, "x"); !ver.Refuted() {
			t.Fatalf("%s: tampered answer not refuted: %+v", expr, ver)
		}
	}
}

// Declines are "not handled": two different powers, a polynomial in a denominator, a non-polynomial cofactor.
func TestMonomialPowerExponentialTrigDeclinesTzqa3(t *testing.T) {
	for _, expr := range []string{
		"sin(a+b*x^n+x)", "sin(a+b*x^n)*cos(a+b*x^(2*n))", "sin(a+b*x^n)/(1+x)", "log(x)*sin(a+b*x^n)",
		"tan(a+b*x^n)",
	} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if text, ok := monomialPowerExponentialAnswer(parsed, "x"); ok {
			t.Errorf("%s: answered %s", expr, text)
		}
		if text, ok := monomialPowerExponentialPolynomialAnswer(parsed, "x"); ok {
			t.Errorf("%s: polynomial variant answered %s", expr, text)
		}
	}
}

// The route is post-failure: elementary integrands keep their elementary answers.
func TestMonomialPowerExponentialTrigKeepsElementaryTzqa3(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"x*sin(a+b*x^2)", []string{"a", "b"}}, {"x^2*cos(a+b*x^3)", []string{"a", "b"}},
		{"x^(n-1)*sin(a+b*x^n)", []string{"a", "b", "n"}}, {"x^(n-1)*cos(a+b*x^n)^2", []string{"a", "b", "n"}},
		{"x^(2*n-1)*sin(a+b*x^n)", []string{"a", "b", "n"}}, {"sin(a+b*x)^2", []string{"a", "b"}},
		{"x^2*sin(a+b*x)", []string{"a", "b"}},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil || strings.Contains(got, "Undecided") || strings.Contains(got, "Non-elementary") {
				t.Fatalf("%s: err=%v result=%q", tc.expr, err, got)
			}
			for _, special := range []string{"GAMMA", "Gamma", "Hypergeometric", "erf", "Fresnel"} {
				if strings.Contains(got, special) {
					t.Fatalf("%s: elementary integrand answered in %s: %s", tc.expr, special, got)
				}
			}
			if !RubiResultEquivalent(tc.expr, "x", got, "0") {
				t.Fatalf("%s: answer not certified: %s", tc.expr, got)
			}
		})
	}
}
