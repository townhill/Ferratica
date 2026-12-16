package polynomial

import (
	"strings"
	"testing"
)

// casbench H 268: (a+c*x^4)^(1/2)*((d+par_e*x^2)^2)^(-1) was answered with Legendre integrals whose coefficients
// divide by an expression that is identically 0, and the complex-AD certificate passed that answer at 256 bits.
//
// The even-quartic reparametrization read ((d+e*x^2)^2)^(-1) as the reciprocal of a GENERIC quartic 1 + K1*z^2 +
// K2*z^4 and split it over its two roots in z^2. After K1 and K2 are substituted back the roots coincide, so the
// partial-fraction coefficients are c/0. In floating point the 0 is rounding noise h, and the two elliptic_pi terms
// at n+h and n-h over 2*h are a difference quotient: it converges, to a derivative of elliptic_pi in n, as the
// precision grows. The value at the benchmark's parameters was wrong by 12 percent (F' = 1.1449, f = 1.0209 at
// x = 0.21 with a = 1.7, c = 2.3, d = 1.1, par_e = 0.7).

// casbenchH268UndefinedAnswer is the answer revision 9329ff39e returned.
const casbenchH268UndefinedAnswer = `((sqrt(a + c*x^4)/(sqrt(c)*sqrt(sqrt(((-4)*a)/c)/2)^2*sqrt((x/sqrt(sqrt(((-4)*a)/c)/2))^2 - 1)*sqrt((x/sqrt(sqrt(((-4)*a)/c)/2))^2 - ((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2)))*sqrt(sqrt(((-4)*a)/c)/2)*sqrt(c)*sqrt(sqrt(((-4)*a)/c)/2)^2*(d^2)^(-1)*x/sqrt(sqrt(((-4)*a)/c)/2)*sqrt((x/sqrt(sqrt(((-4)*a)/c)/2))^2 - 1))/sqrt((-4)*(x/sqrt(sqrt(((-4)*a)/c)/2))^4 + 4*(x/sqrt(sqrt(((-4)*a)/c)/2))^2)*2*sqrt(-((((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2))) + (x/sqrt(sqrt(((-4)*a)/c)/2))^2))/sqrt((((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2) - (x/sqrt(sqrt(((-4)*a)/c)/2))^2)/(((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2)))*((-1)/((((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)*elliptic_f((-1/4)*pi + (1/2)*arcsin((-2)*(x/sqrt(sqrt(((-4)*a)/c)/2))^2 + 1), 1/(((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2))) + ((((-((((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2))))*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2 + 1)/((((2*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2) + (((((-((((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2))))*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2 - 1)*2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d + (((((-2)*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2) - 2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)/(((2*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2)*((2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d)^2 - (((8*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)*sqrt((((2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d)^2 - (4*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)/((sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)^2))*elliptic_pi(((-1)*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d + ((-1/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2*sqrt((((2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d)^2 - (4*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)/((sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)^2), (-1/4)*pi + (1/2)*arcsin((-2)*(x/sqrt(sqrt(((-4)*a)/c)/2))^2 + 1), 1/(((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2))) + ((((-((((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2))))*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2 + 1)/((((2*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2) + ((((((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2 + 1)*2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d + ((((2*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2) + 2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)/(((2*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2)*((2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d)^2 - (((8*(-sqrt(((-4)*a)/c)))/2)/(sqrt(((-4)*a)/c)/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)*sqrt((((2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d)^2 - (4*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)/((sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)^2))*elliptic_pi(((-1)*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d + ((1/2)*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2*sqrt((((2*sqrt(sqrt(((-4)*a)/c)/2)^2*par_e)/d)^2 - (4*sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)/((sqrt(sqrt(((-4)*a)/c)/2)^4*par_e^2)/d^2)^2), (-1/4)*pi + (1/2)*arcsin((-2)*(x/sqrt(sqrt(((-4)*a)/c)/2))^2 + 1), 1/(((-sqrt(((-4)*a)/c))/2)/(sqrt(((-4)*a)/c)/2))))`

func TestIdenticalZeroDivisorReadsThroughRadicals(t *testing.T) {
	for _, tc := range []struct {
		expr string
		zero bool
	}{
		// The divisor of the casbench answer, with R = sqrt(sqrt(-4*a/c)/2).
		{"1/(8*sqrt(sqrt((-4)*a/c)/2)^4*e^2/d^2 - 2*(2*sqrt(sqrt((-4)*a/c)/2)^2*e/d)^2)", true},
		{"x/(sqrt(a)*b - b*sqrt(a))", true},
		{"log(exp(x)*sin(a) - sin(a)*exp(x))", true},
		{"(a^b - a^b)^(-2)", true},
		{"1/((x^(1/3) + 1)^2 - (x^(1/3))^2 - 2*x^(1/3) - 1)", true},
		{"1/(elliptic_f(x, m) + cos(x)^2 - elliptic_f(x, m) - cos(x)^2)", true},
		// Controls. Distinct radicals are distinct indeterminates, and a relation between radicals is not read:
		// treating a radical as an indeterminate may miss a zero, and must never invent one.
		{"1/(sqrt(a) - sqrt(b))", false},
		{"1/(sqrt(a)*b - b*sqrt(c))", false},
		{"1/(sqrt(a)^2 - a)", false},
		{"1/(a^b - a^c)", false},
		{"1/(8*sqrt(sqrt((-4)*a/c)/2)^4*e^2/d^2 - 2*(3*sqrt(sqrt((-4)*a/c)/2)^2*e/d)^2)", false},
		{"log(exp(x)*sin(a) - sin(b)*exp(x))", false},
		{"1/(sin(x) - sin(-x))", false},
	} {
		why := answerDividesByIdenticalZero(mustParseForTest(t, tc.expr))
		if got := why != ""; got != tc.zero {
			t.Errorf("%s: reported=%v (%q), want %v", tc.expr, got, why, tc.zero)
		}
	}
	// The strict reader keeps its contract: a radical of a nonzero expression is not a rational function.
	for _, unreadable := range []string{"sqrt(a)", "a^b", "sin(a)", "a^(-1/2)"} {
		if _, ok := readExactRational(mustParseForTest(t, unreadable)); ok {
			t.Errorf("%s: read by the strict reader", unreadable)
		}
	}
}

func TestCasbenchH268UndefinedAnswerIsNotCertified(t *testing.T) {
	parsed := mustParseForTest(t, casbenchH268UndefinedAnswer)
	why := answerDividesByIdenticalZero(parsed)
	if why == "" {
		t.Fatalf("the answer divides by an identically 0 expression, and that was not reported")
	}
	const integrand = "(a+c*x^4)^(1/2)*((d+par_e*x^2)^2)^(-1)"
	v := verifyHypergeometricAnswerByComplexAD(integrand, casbenchH268UndefinedAnswer, "x")
	if v.Certifies() {
		t.Fatalf("an answer that is undefined everywhere was certified: %s", v.Details)
	}
	if !strings.Contains(v.Details, undefinedAnswerWitness) {
		t.Errorf("want the undefined-answer witness in the record, got %q", v.Details)
	}
	params := []string{"a", "c", "d", "par_e"}
	if refuted, detail := preExactIndependentRefutationLimits(integrand, casbenchH268UndefinedAnswer, "x", params, preExactVetoLimits); !refuted {
		t.Errorf("the final-answer veto does not withhold the undefined answer (%s)", detail)
	}
}

func TestMergeIntegerPowersOfPowers(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"(a+c*x^4)^(1/2)*((d+e*x^2)^2)^(-1)", "(a + c*x^4)^(1/2)*(d + e*x^2)^(-2)"},
		{"((d+e*x^2)^2)^(-1)/sqrt(a+c*x^4)", "(d + e*x^2)^(-2)/sqrt(a + c*x^4)"},
		{"((x+1)^3)^2", "(x + 1)^6"},
		{"(((x+1)^2)^3)^(-1)", "(x + 1)^(-6)"},
		{"sin(((x+1)^2)^2)", "sin((x + 1)^4)"},
		{"((x+1)^(-1))^(-1)", "x + 1"},
	} {
		got, ok := mergeIntegerPowersOfPowers(tc.in)
		if !ok {
			t.Errorf("%s: not merged", tc.in)
			continue
		}
		if formatExpr(mustParseForTest(t, got)) != formatExpr(mustParseForTest(t, tc.want)) {
			t.Errorf("%s: got %s, want %s", tc.in, got, tc.want)
		}
	}
	// A fractional or symbolic outer exponent carries an unwinding factor ((x^2)^(1/2) is not x), and is kept.
	// A fractional inner exponent is kept as the power of one radical.
	for _, kept := range []string{"((x+1)^(1/2))^3", "((exp(x)*(exp(2*x)+x))^(1/3))^2", "(x^2)^(1/2)", "((x+1)^2)^(1/3)", "((x+1)^2)^n", "(x^n)^2", "sqrt(x)^2", "x^2*(x+1)^3", "exp(x)^2"} {
		if got, ok := mergeIntegerPowersOfPowers(kept); ok {
			t.Errorf("%s: rewritten to %s", kept, got)
		}
	}
}
