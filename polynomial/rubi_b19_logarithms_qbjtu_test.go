package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-qbjtu: the 23 undecided rows of RUBI batch 19 in the logarithm suites 3.1.4 and 3.1.5
// (integrate_log_power_monomial_gamma.go, the region refinement of dependentLogDenominatorDefect, and the
// quadratic root-sum expansion of the log-power by-parts remainder), plus variations of each family.

type qbjtuCase struct {
	integrand string
	params    []string
}

func qbjtuCertify(t *testing.T, cases []qbjtuCase) {
	t.Helper()
	for _, tc := range cases {
		res, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil || strings.TrimSpace(res) == "" || isNonElementaryOutputString(res) || strings.Contains(res, UndecidedIntegralText) {
			t.Errorf("%s: no answer (%q, err %v)", tc.integrand, res, err)
			continue
		}
		if !RubiResultEquivalent(tc.integrand, "x", res, "0") {
			t.Errorf("%s: answer %s is not certified", tc.integrand, res)
		}
	}
}

func TestRubiB19LogarithmRowsQbjtu(t *testing.T) {
	p7 := []string{"a", "b", "c", "f", "m", "n", "p"}
	pr := []string{"a", "b", "c", "d", "e", "f", "m", "n", "p", "r"}
	pe := []string{"a", "b", "c", "d", "e", "f", "m", "n"}
	pg := []string{"a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "r"}
	pq := []string{"a", "b", "c", "d", "e", "m", "n", "q"}
	pqp := []string{"a", "b", "c", "d", "e", "m", "n", "p", "q"}
	qbjtuCertify(t, []qbjtuCase{
		{"(f*x)^m*(d+e*x^r)^3*(a+b*log(c*x^n))^p", pr},
		{"(f*x)^m*(d+e*x^r)^2*(a+b*log(c*x^n))^p", pr},
		{"(f*x)^m*(d+e*x^r)*(a+b*log(c*x^n))^p", pr},
		{"(f*x)^m*(a+b*log(c*x^n))^p", p7},
		{"x^2*(a+b*log(c*x^n))/(d+e*log(f*x^m))", pe},
		{"x*(a+b*log(c*x^n))/(d+e*log(f*x^m))", pe},
		{"(a+b*log(c*x^n))/(d+e*log(f*x^m))", pe},
		{"(a+b*log(c*x^n))/(x*(d+e*log(f*x^m)))", pe},
		{"(a+b*log(c*x^n))/(x^2*(d+e*log(f*x^m)))", pe},
		{"(a+b*log(c*x^n))/(x^3*(d+e*log(f*x^m)))", pe},
		{"(a+b*log(c*x^n))/(d+e*log(c*x^n))^2", []string{"a", "b", "c", "d", "e", "n"}},
		{"(g*x)^m*(a+b*log(c*x^n))^p*(d+e*log(f*x^r))", pg},
		{"x^2*(a+b*log(c*x^n))^p*(d+e*log(f*x^r))", pr},
		{"x*(a+b*log(c*x^n))^p*(d+e*log(f*x^r))", pr},
		{"(a+b*log(c*x^n))^p*(d+e*log(f*x^r))", pr},
		{"(a+b*log(c*x^n))^p*(d+e*log(f*x^r))/x", pr},
		{"(a+b*log(c*x^n))^p*(d+e*log(f*x^r))/x^2", pr},
		{"(a+b*log(c*x^n))^p*(d+e*log(f*x^r))/x^3", pr},
		{"(a+b*log(c*x^n))^p*(d+e*log(f*x^r))/x^4", pr},
		{"(d+e*x^2)*acosh(a*x)*log(c*x^n)", []string{"a", "c", "d", "e", "n"}},
		{"(e*x)^q/(a+b*log(c*(d*x^m)^n))", pq},
		{"(e*x)^q/(a+b*log(c*(d*x^m)^n))^2", pq},
		{"(e*x)^q*(a+b*log(c*(d*x^m)^n))^p", pqp},
	})
}

// Variations: other exponents, signs, a sqrt cofactor, a squared second logarithm, a third power in the
// denominator, numeric coefficients, a quotient of power-monomials, and the acosh family at other degrees.
func TestRubiB19LogarithmVariationsQbjtu(t *testing.T) {
	qbjtuCertify(t, []qbjtuCase{
		{"(f*x)^m*(d-e*x^r)^2*(a+b*log(c*x^n))^p", []string{"a", "b", "c", "d", "e", "f", "m", "n", "p", "r"}},
		{"(f*x)^m*(a+b*log(c*x^n))^p/x^r", []string{"a", "b", "c", "f", "m", "n", "p", "r"}},
		{"sqrt(x)*(a+b*log(c*x^n))^p", []string{"a", "b", "c", "n", "p"}},
		{"x^m*(a+b*log(c*x^2))^p", []string{"a", "b", "c", "m", "p"}},
		{"(f*x)^m*(a+b*log(c*x^n))^(3/2)", []string{"a", "b", "c", "f", "m", "n"}},
		{"(g*x)^m*(a+b*log(c*x^n))^p*(d+e*log(f*x^r))^2", []string{"a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "r"}},
		{"x^3*(a+b*log(c*x^n))/(d+e*log(f*x^m))", []string{"a", "b", "c", "d", "e", "f", "m", "n"}},
		{"(a+b*log(c*x^n))^2/(x*(d+e*log(f*x^m)))", []string{"a", "b", "c", "d", "e", "f", "m", "n"}},
		{"x*(a+b*log(c*x^n))/(d+e*log(c*x^n))^3", []string{"a", "b", "c", "d", "e", "n"}},
		{"(e*x)^q/(a+b*log(c*(d*x^m)^n))^3", []string{"a", "b", "c", "d", "e", "m", "n", "q"}},
		{"x^q*(a+b*log(c*(d*x^m)^n))^p/x^2", []string{"a", "b", "c", "d", "m", "n", "p", "q"}},
		{"(2+3*log(5*x^2))^p*(1-log(7*x^3))/x", []string{"p"}},
		{"x^2*(1+log(2*x))/(3+log(x^2))", nil},
		{"(d+e*x^2)^2*acosh(a*x)*log(c*x^n)", []string{"a", "c", "d", "e", "n"}},
		{"(2*x)^(-1)*log(x)^p*log(x^2)", []string{"p"}},    // sigma = 0 with the unit x*T = 1/2
		{"sqrt(x^2)/x^2*log(x)^p*log(x^2)", []string{"p"}}, // sigma = 0 with a sign unit
		{"(f*x)^(-1)*(a+b*log(c*x^n))^p", []string{"a", "b", "c", "f", "n", "p"}},
		{"x^4*acosh(a*x)*log(c*x^n)", []string{"a", "c", "n"}}, // even degree: an odd one leaves acosh(a*x)/x, a dilogarithm
	})
}

// The engine declines what is outside its scope; a decline is "not handled", never a verdict.
func TestLogPowerMonomialGammaDeclinesQbjtu(t *testing.T) {
	for _, integrand := range []string{
		"(a+b*log(c*x^n))^p*(d+e*log(f*x^r))^q", // two non-integer powers
		"(a+b*log(c*(d+e*x)))^p*log(x)",         // a log argument that is not a power-monomial
		"(d+e*x)^m*(a+b*log(c*x^n))^p",          // a symbolic power of a sum
		"(a+b*log(c*x^n))^p/(d+e*x)",            // a sum in the denominator
		"sin(x)*(a+b*log(c*x^n))^p",             // a transcendental cofactor
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", integrand, errs)
		}
		if ans, ok := logPowerMonomialAnswer(parsed, "x"); ok {
			t.Errorf("%s: engine answered %s", integrand, formatExpr(ans))
		}
	}
}

// The region refinement: a log argument that is a nonconstant polynomial in log x with a parameter-only coefficient
// cannot vanish on a region, while the canonical defect (a quotient over the locally constant term) is still caught.
func TestDependentLogRegionRefinementQbjtu(t *testing.T) {
	// g in place of e: the pipeline aliases a declared e (reserved_symbol_names.go), the builder alone reads it as Euler's.
	params := []string{"a", "b", "c", "d", "g", "f", "m", "n"}
	ok := "(a+b*log(c*x^n)-b*n/(g*m)*(d+g*log(f*x^m)))/(g*m)*log(d+g*log(f*x^m))+b*n/(g^2*m^2)*(d+g*log(f*x^m))"
	if defect, bad := dependentLogSpecializationDefect(ok, "x", params); bad {
		t.Errorf("veto on an answer defined on every region: %s", defect)
	}
	bad := "(log(log(x)) - log(log(x) + (log(x^2)-2*log(x))/2))/(log(x^2)-2*log(x))"
	if _, isBad := dependentLogSpecializationDefect(bad, "x", nil); !isBad {
		t.Errorf("the 0/0 answer of dx/(x*log(x)*log(x^2)) is no longer caught")
	}
}

// sigma = 0 keeps the unit x*T, which is locally constant but not 1: the engine's own answer must pass the check
// against the original integrand (before the fix it lost the factor 1/2 and the sign of sqrt(x^2)/x).
func TestLogPowerMonomialGammaSigmaZeroUnitQbjtu(t *testing.T) {
	for _, integrand := range []string{
		"(2*x)^(-1)*log(x)^p*log(x^2)",
		"sqrt(x^2)/x^2*log(x)^p*log(x^2)",
		"(f*x)^(-1)*(a+b*log(c*x^n))^p",
		"sqrt(x^2)/x^2/(a+b*log(c*x^n))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", integrand, errs)
		}
		ans, ok := logPowerMonomialAnswer(parsed, "x")
		if !ok {
			t.Errorf("%s: engine declined", integrand)
			continue
		}
		answer := strings.TrimSpace(formatExpr(ans))
		if _, accepted := inverseTrigSubstitutionCheck(integrand, answer, "x"); !accepted {
			t.Errorf("%s: engine answer %s is not accepted", integrand, answer)
		}
	}
}
