package polynomial

import (
	"strings"
	"testing"
)

// The answer the affine descent shipped for RUBI 1.1.6.5 sqrt(a*x+b*x^2)/(x^2*(c+d*x)) (Abbasi row
// 26744) before Ferratica-occw3. Its second log term divides by
// 4/d^2*(c/d)^2*(c^2*b-d*c*a)/d^2 - 4/d*(-c/d)^3*(d*a-2*c*b)/d^2 + 4*(c/d)^4*b/d^2, which is 0 for
// every a, b, c, d: the radicand b*x^2+a*x vanishes at the root x = 0 of the other linear factor.
const occw3ShippedAnswer26744 = "1/d*(sqrt(b*x^2 + a*x)/(((-c)/d)^2 + ((d*x + c)/d*(-c))/d) + (-1)/(2*((-c)/d)^2)*sqrt(((-d)*c*a + c^2*b)/d^2)*log((2*((-d)*c*a + c^2*b))/d^2 + ((d*x + c)*(d*a - 2*c*b))/d^2 + 2*sqrt(b*x^2 + a*x)*sqrt(((-d)*c*a + c^2*b)/d^2)) - (-1)/(2*((-c)/d)^2)*sqrt(((-d)*c*a + c^2*b)/d^2)*log((2*((-d)*c*a + c^2*b))/d^2 + ((d*x + c)*(d*a - 2*c*b))/d^2 - 2*sqrt(b*x^2 + a*x)*sqrt(((-d)*c*a + c^2*b)/d^2)) + ((2/d*((-d)*c*a + c^2*b))/d^2 - ((-c)/d*(d*a - 2*c*b))/d^2)/((4*(1/d)^2*((-c)/d)^2*((-d)*c*a + c^2*b))/d^2 - (4/d*((-c)/d)^3*(d*a - 2*c*b))/d^2 + (4*((-c)/d)^4*b)/d^2)*sqrt(((1/d)^2*((-d)*c*a + c^2*b))/d^2 - ((1/d*(-c))/d*(d*a - 2*c*b))/d^2 + (((-c)/d)^2*b)/d^2)*log((2/d*((-d)*c*a + c^2*b))/d^2 + (((d*x + c)/d - (-c)/d)*(d*a - 2*c*b))/d^2 - ((2*(d*x + c)*(-c))/d*b)/d^2 + 2*sqrt(b*x^2 + a*x)*sqrt(((1/d)^2*((-d)*c*a + c^2*b))/d^2 - ((1/d*(-c))/d*(d*a - 2*c*b))/d^2 + (((-c)/d)^2*b)/d^2)) - ((2/d*((-d)*c*a + c^2*b))/d^2 - ((-c)/d*(d*a - 2*c*b))/d^2)/((4*(1/d)^2*((-c)/d)^2*((-d)*c*a + c^2*b))/d^2 - (4/d*((-c)/d)^3*(d*a - 2*c*b))/d^2 + (4*((-c)/d)^4*b)/d^2)*sqrt(((1/d)^2*((-d)*c*a + c^2*b))/d^2 - ((1/d*(-c))/d*(d*a - 2*c*b))/d^2 + (((-c)/d)^2*b)/d^2)*log((2/d*((-d)*c*a + c^2*b))/d^2 + (((d*x + c)/d - (-c)/d)*(d*a - 2*c*b))/d^2 - ((2*(d*x + c)*(-c))/d*b)/d^2 - 2*sqrt(b*x^2 + a*x)*sqrt(((1/d)^2*((-d)*c*a + c^2*b))/d^2 - ((1/d*(-c))/d*(d*a - 2*c*b))/d^2 + (((-c)/d)^2*b)/d^2)))"

// answerDividesByIdenticalZero proves an answer undefined by exact rational arithmetic in all its
// symbols, and says nothing about what it cannot read.
func TestAnswerDividesByIdenticalZero(t *testing.T) {
	for _, s := range []string{
		occw3ShippedAnswer26744,
		"1/(a*b - b*a)",
		"(x+1)/((a+x)^2 - a^2 - 2*a*x - x^2)",
		"log(c^2 - c*c) + x",
		"x*(a - a)^(-2)",
		"1/sqrt(a*b - b*a)",          // sqrt(0) = 0
		"1/(1/(a - a) + 1)",          // the inner divisor
		"log(x)/((c/d)^2 - c^2/d^2)", // a rational function, not a polynomial
		"sqrt(x)/(x*(a+b) - a*x - b*x)",
		"1/((a - b)^3 - (a^3 - 3*a^2*b + 3*a*b^2 - b^3))",
		"1/(exp(a) - exp(a))", // a call is read as an indeterminate of its own (casbench H 268)
	} {
		if why := answerDividesByIdenticalZero(mustParseForTest(t, s)); why == "" {
			t.Errorf("%.80s: expected an identically zero divisor", s)
		} else if !strings.Contains(why, "identically 0") {
			t.Errorf("%.80s: unexpected witness %q", s, why)
		}
	}
	for _, s := range []string{
		"1/(a - b)",
		"1/(x^2 - a)",
		"1/sqrt(a)",
		"log(x)",
		"1/(sqrt(a)^2 - a)",     // 0 only modulo the radical's relation: not read, so not a verdict
		"1/(exp(a) - exp(b))",   // two calls are two indeterminates
		"x/((x - a)^(3/2) - 0)", // a non-integer power of a nonzero base: not read
		"1/(a + i^2 + 1 - a)",   // i^2 = -1 is not used (i is an indeterminate): a miss, never a false zero
		"(a - a)*log(x)",        // a zero FACTOR is not a divisor
		"x^2/(2*x)",
	} {
		if why := answerDividesByIdenticalZero(mustParseForTest(t, s)); why != "" {
			t.Errorf("%s: reported %q, but no divisor is identically 0 as a rational function", s, why)
		}
	}
}

// The gate's independent refuter declines the shipped answer by inspection, with no sample point.
func TestPreExactRefuterDeclinesIdenticallyZeroDivisor(t *testing.T) {
	refuted, detail := preExactIndependentRefutation("(b*x^2+a*x)^(1/2)/x^2/(d*x+c)", occw3ShippedAnswer26744, "x", []string{"a", "b", "c", "d"})
	if !refuted || !strings.HasPrefix(detail, undefinedAnswerWitness) {
		t.Fatalf("refuted=%v detail=%q: the answer divides by an identically zero rational function", refuted, detail)
	}
}

// A root-sum answer is read the same way: its plain part, each block's coefficient and argument (the
// root variable is one more symbol), and the leading coefficient of each root polynomial.
func TestRootSumDividesByIdenticalZero(t *testing.T) {
	for _, tc := range []struct {
		answer string
		want   bool
	}{
		{"x/(a*b - b*a) + Σ_{z: z^2 - a = 0} z*log(x - z)", true},
		{"Σ_{z: z^2 - a = 0} z/(z^2 - z*z)*log(x - z)", true},
		{"Σ_{z: z^2 - a = 0} z*log((x - z)*(c - c))", true},
		// A root polynomial whose written top terms cancel is a polynomial of lower degree, and the sum
		// over its roots is defined: no verdict.
		{"Σ_{z: (c^2 - c*c)*z^3 + z^2 - a = 0} z*log(x - z)", false},
		{"Σ_{z: (z - a)^2 - z^2 + b = 0} z*log(x - z)", false},
		{"x/(a - b) + Σ_{z: z^2 - a = 0} z/(z - a)*log(x - z)", false},
		{"Σ_{z: c*z^3 + z^2 - a = 0} z*log(x - z)", false},
	} {
		if why := rootSumDividesByHiddenZero(tc.answer, []string{"a", "b", "c"}); (why != "") != tc.want {
			t.Errorf("%s: %q, want a hit: %v", tc.answer, why, tc.want)
		}
	}
}

// The final-answer veto withholds such an answer, from any route, as found undefined by reading it.
func TestIdenticalZeroDivisorVetoesFinalAnswer(t *testing.T) {
	expr := "(b*x^2+a*x)^(1/2)/x^2/(d*x+c)"
	opts := DefaultIntegrateOptions()
	opts.Params = []string{"a", "b", "c", "d"}
	out := vetoRefutedFinalOutcome(expr, "x", opts, &IntegrationOutcome{Formatted: occw3ShippedAnswer26744, Status: IntegrationStatusSuccess})
	if out.Status == IntegrationStatusSuccess || out.Certificate == nil || strings.Contains(out.Formatted, "log(") {
		t.Fatalf("shipped an answer that is undefined everywhere: status=%s %s", out.Status, out.Formatted)
	}
	if reason := out.Certificate.Reason; !strings.Contains(reason, "undefined answer") || !strings.Contains(reason, "identically 0") {
		t.Fatalf("withheld on the wrong ground: %q", reason)
	}
}

// The reader's arithmetic, against expansions done by hand.
func TestReadExactRationalArithmetic(t *testing.T) {
	for _, tc := range []struct {
		expr string
		zero bool
	}{
		{"(a+b)^2 - (a^2 + 2*a*b + b^2)", true},
		{"(a+b)^2 - (a^2 + b^2)", false},
		{"1/a + 1/b - (a+b)/(a*b)", true},
		{"a/b - b/a", false},
		{"(x^2 - 1)/(x - 1) - (x + 1)", true},
		{"-(a - b) + (a - b)", true},
		{"+a - a", true},
		{"(a/b)^(-2) - b^2/a^2", true},
		{"sqrt(a - a) + cbrt(0) + (b - b)^(1/3)", true},
		{"0.5*a - a/2", true},
	} {
		v, ok := readExactRational(mustParseForTest(t, tc.expr))
		if !ok {
			t.Errorf("%s: not read", tc.expr)
			continue
		}
		if got := densePolyIsZero(v.num); got != tc.zero {
			t.Errorf("%s: zero=%v, want %v", tc.expr, got, tc.zero)
		}
	}
	// (a+b+c+d)^16 has 969 terms, past identicalZeroMaxTerms: not read, and so never a verdict, even
	// though the difference below is identically 0.
	for _, unreadable := range []string{"exp(a)", "sqrt(a)", "a^(1/2)", "a^b", "(a+b)^100", "1/(a - a)", "log(a)",
		"(a+b+c+d)^16", "1/((a+b+c+d)^16 - (a+b+c+d)^16)"} {
		if _, ok := readExactRational(mustParseForTest(t, unreadable)); ok {
			t.Errorf("%s: read, but it is not an exact rational expression within the caps", unreadable)
		}
	}
	if why := answerDividesByIdenticalZero(mustParseForTest(t, "1/((a+b+c+d)^16 - (a+b+c+d)^16)")); why != "" {
		t.Errorf("a divisor past the caps is not read, so it must not be reported: %s", why)
	}
	// The work budget is shared by every divisor of one answer: once spent, nothing more is read.
	spent := &exactRationalReader{work: identicalZeroMaxWork}
	if _, ok := spent.read(mustParseForTest(t, "a*b - b*a")); ok {
		t.Errorf("a reader whose work budget is spent must not read a product")
	}
	if !(&exactRationalReader{}).isZero(mustParseForTest(t, "a*b - b*a")) {
		t.Errorf("a fresh reader must read a*b - b*a as 0")
	}
}
