package polynomial

import (
	"math/big"
	"reflect"
	"strings"
	"testing"
)

// sumCase is one call of SumClosedFormString and what it must return.
type sumCase struct {
	term, k, lo, hi string
	want            string
	conditions      []string
	convergence     string
}

func checkSumCases(t *testing.T, cases []sumCase) {
	t.Helper()
	for _, tc := range cases {
		rep, err := SumClosedFormString(tc.term, tc.k, tc.lo, tc.hi)
		if err != nil {
			t.Errorf("sum %s, %s = %s..%s: %v", tc.term, tc.k, tc.lo, tc.hi, err)
			continue
		}
		if rep.Result != tc.want {
			t.Errorf("sum %s, %s = %s..%s: got %q, want %q", tc.term, tc.k, tc.lo, tc.hi, rep.Result, tc.want)
		}
		if !reflect.DeepEqual(rep.Conditions, tc.conditions) {
			t.Errorf("sum %s, %s = %s..%s: conditions %q, want %q", tc.term, tc.k, tc.lo, tc.hi, rep.Conditions, tc.conditions)
		}
		if rep.Convergence != tc.convergence {
			t.Errorf("sum %s, %s = %s..%s: convergence %q, want %q", tc.term, tc.k, tc.lo, tc.hi, rep.Convergence, tc.convergence)
		}
	}
}

// Rational summands keep the text they had before hypergeometric terms were supported.
func TestSumRationalUnchanged(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "k^2", k: "k", lo: "1", hi: "n", want: "1/3*n^3 + 1/2*n^2 + 1/6*n"},
		{term: "1/(k-1)-1/(k+1)", k: "k", lo: "2", hi: "n", want: "-2*n/(n^2 + n) - 1/(n^2 + n) + 3/2"},
		{term: "1/(k*(k+1))", k: "k", lo: "1", hi: "n", want: "-1/(n + 1) + 1"},
		{term: "1/(n*(n+1))", k: "n", lo: "1", hi: "9", want: "9/10"},
		{term: "k", k: "k", lo: "n", hi: "m", want: "1/2*m^2 - 1/2*n^2 + 1/2*m + 1/2*n"},
		{term: "5", k: "k", lo: "1", hi: "n", want: "5*n"},
		{term: "a", k: "k", lo: "1", hi: "n", want: "a*n"},
		{term: "k", k: "x", lo: "1", hi: "n", want: "k*n"},
		// The empty sum, and the convention below it.
		{term: "k", k: "k", lo: "5", hi: "4", want: "0"},
		{term: "k", k: "k", lo: "5", hi: "3", want: "-4"},
	})
}

func TestSumGeometric(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "a*r^k", k: "k", lo: "0", hi: "n", want: "(a*r^(n+1) - a)/(r - 1)", conditions: []string{"r != 1"}},
		{term: "r^k", k: "k", lo: "0", hi: "n", want: "(r^(n+1) - 1)/(r - 1)", conditions: []string{"r != 1"}},
		{term: "r^k", k: "k", lo: "m", hi: "n", want: "(r^(n+1) - r^m)/(r - 1)", conditions: []string{"r != 1"}},
		{term: "2^k", k: "k", lo: "0", hi: "n", want: "2^(n+1) - 1"},
		{term: "2^(2*k)", k: "k", lo: "0", hi: "n", want: "1/3*2^(2*(n+1)) - 1/3"},
		{term: "2^k+3^k", k: "k", lo: "0", hi: "n", want: "2^(n+1) + 1/2*3^(n+1) - 3/2"},
		{term: "(1/2)^k", k: "k", lo: "0", hi: "x", want: "-2*(1/2)^(x+1) + 2"},
		// The degenerate ratios 1 and -1, and a negative ratio.
		{term: "1^k", k: "k", lo: "0", hi: "n", want: "n + 1"},
		{term: "(-1)^k", k: "k", lo: "0", hi: "n", want: "-1/2*(-1)^(n+1) + 1/2"},
		{term: "(-1)^(k+1)", k: "k", lo: "1", hi: "n", want: "1/2*(-1)^(n+1) + 1/2"},
		{term: "(-3)^k", k: "k", lo: "0", hi: "n", want: "-1/4*(-3)^(n+1) + 1/4"},
		// Integer limits: the sum itself, with no condition.
		{term: "k*2^k", k: "k", lo: "1", hi: "10", want: "18434"},
		{term: "k^2*r^k", k: "k", lo: "0", hi: "5", want: "25*r^5 + 16*r^4 + 9*r^3 + 4*r^2 + r"},
		{term: "1/(r-1)*r^k", k: "k", lo: "0", hi: "3", want: "(r^3 + r^2 + r + 1)/(r - 1)"},
	})
}

func TestSumPolynomialTimesExponential(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "k*2^k", k: "k", lo: "1", hi: "n", want: "(n - 1)*2^(n+1) + 2"},
		{term: "k*r^k", k: "k", lo: "1", hi: "n", want: "(((r - 1)*n - 1)*r^(n+1) + r)/(r^2 - 2*r + 1)", conditions: []string{"r != 1"}},
		{term: "k^2*r^k", k: "k", lo: "0", hi: "n",
			want:       "(((r^2 - 2*r + 1)*n^2 + (-2*r + 2)*n + r + 1)*r^(n+1) - (r^2 + r))/(r^3 - 3*r^2 + 3*r - 1)",
			conditions: []string{"r != 1"}},
	})
}

func TestSumFactorialAndBinomial(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "k*factorial(k)", k: "k", lo: "1", hi: "n", want: "factorial(n+1) - 1"},
		{term: "k*factorial(k)", k: "k", lo: "1", hi: "5", want: "719"},
		{term: "(k^2+1)*factorial(k)", k: "k", lo: "0", hi: "n", want: "n*factorial(n+1) + 1"},
		{term: "binomial(k,2)", k: "k", lo: "2", hi: "n", want: "1/6*n^3 - 1/6*n"},
		{term: "binomial(2*k,k)/4^k", k: "k", lo: "0", hi: "n", want: "(2*n + 2)*4^(-(n+1))*binomial(2*(n+1), n+1)"},
		{term: "binomial(n,k)*(-1)^k", k: "k", lo: "0", hi: "m",
			want: "(-(m + 1)*(-1)^(m+1)*binomial(n, m+1))/n", conditions: []string{"n != 0"}},
		{term: "binomial(n,k)*(-1)^k", k: "k", lo: "0", hi: "3", want: "-1/6*n^3 + n^2 - 11/6*n + 1"},
	})
}

// Constants that are not rational numbers are carried exactly.
func TestSumIrrationalBase(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "sqrt(2)^k", k: "k", lo: "0", hi: "n", want: "(sqrt(2)^(n+1)-1)/(sqrt(2)-1)"},
		{term: "exp(k)", k: "k", lo: "0", hi: "n", want: "(e^(n+1)-1)/(e-1)"},
		{term: "2^(k+n)", k: "k", lo: "0", hi: "n", want: "2^n*2^(n+1)-2^n"},
		{term: "exp(-k)", k: "k", lo: "0", hi: "oo", want: "e/(e-1)", convergence: SumConvergent},
		{term: "pi^(-k)", k: "k", lo: "1", hi: "oo", want: "1/(pi-1)", convergence: SumConvergent},
		{term: "sqrt(2)^k", k: "k", lo: "0", hi: "oo", want: "oo", convergence: SumDivergent},
	})
}

func TestSumInfiniteConvergent(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "9*(1/10)^k", k: "k", lo: "1", hi: "oo", want: "1", convergence: SumConvergent},
		{term: "k*3^(-k)", k: "k", lo: "1", hi: "oo", want: "3/4", convergence: SumConvergent},
		{term: "1/(k-1)-1/(k+1)", k: "k", lo: "2", hi: "oo", want: "3/2", convergence: SumConvergent},
		{term: "1/(k*(k+1))", k: "k", lo: "1", hi: "oo", want: "1", convergence: SumConvergent},
		{term: "1/((2*k-1)*(2*k+1))", k: "k", lo: "1", hi: "oo", want: "1/2", convergence: SumConvergent},
		{term: "(-1/2)^k", k: "k", lo: "0", hi: "oo", want: "2/3", convergence: SumConvergent},
		{term: "k*(-1/3)^k", k: "k", lo: "1", hi: "oo", want: "-3/16", convergence: SumConvergent},
		{term: "k^2*2^(-k)", k: "k", lo: "0", hi: "oo", want: "6", convergence: SumConvergent},
		{term: "(k+1)^2*2^(-k)", k: "k", lo: "0", hi: "oo", want: "12", convergence: SumConvergent},
		{term: "3^(k+1)/4^k", k: "k", lo: "0", hi: "oo", want: "12", convergence: SumConvergent},
		{term: "2^(-k)+3^(-k)", k: "k", lo: "0", hi: "oo", want: "7/2", convergence: SumConvergent},
		{term: "k/factorial(k+1)", k: "k", lo: "1", hi: "oo", want: "1", convergence: SumConvergent},
		{term: "1/binomial(k,2)", k: "k", lo: "2", hi: "oo", want: "2", convergence: SumConvergent},
		{term: "0", k: "k", lo: "1", hi: "oo", want: "0", convergence: SumConvergent},
		// The written forms of infinity.
		{term: "(1/2)^k", k: "k", lo: "0", hi: "inf", want: "2", convergence: SumConvergent},
		{term: "(1/2)^k", k: "k", lo: "0", hi: "+oo", want: "2", convergence: SumConvergent},
	})
}

// A parametric ratio gives the value together with the condition it holds under. abs(r) < 1
// already excludes r = 1, which is therefore not listed again.
func TestSumInfiniteConditional(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "r^k", k: "k", lo: "0", hi: "oo", want: "-1/(r - 1)", conditions: []string{"abs(r) < 1"}, convergence: SumConvergent},
		{term: "r^k", k: "k", lo: "1", hi: "oo", want: "-r/(r - 1)", conditions: []string{"abs(r) < 1"}, convergence: SumConvergent},
		{term: "a*r^k", k: "k", lo: "0", hi: "oo", want: "-a/(r - 1)", conditions: []string{"abs(r) < 1"}, convergence: SumConvergent},
		{term: "k*r^k", k: "k", lo: "1", hi: "oo", want: "r/(r^2 - 2*r + 1)", conditions: []string{"abs(r) < 1"}, convergence: SumConvergent},
		{term: "k^2*r^k", k: "k", lo: "1", hi: "oo", want: "(-r^2 - r)/(r^3 - 3*r^2 + 3*r - 1)", conditions: []string{"abs(r) < 1"}, convergence: SumConvergent},
		{term: "(b*a)^k", k: "k", lo: "0", hi: "oo", want: "-1/(b*a - 1)", conditions: []string{"abs(b*a) < 1"}, convergence: SumConvergent},
		{term: "(1/r)^k", k: "k", lo: "0", hi: "oo", want: "r/(r - 1)", conditions: []string{"abs(1/r) < 1"}, convergence: SumConvergent},
	})
}

func TestSumInfiniteDivergent(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "2^k", k: "k", lo: "0", hi: "oo", want: "oo", convergence: SumDivergent},
		{term: "-2^k", k: "k", lo: "0", hi: "oo", want: "-oo", convergence: SumDivergent},
		{term: "1^k", k: "k", lo: "0", hi: "oo", want: "oo", convergence: SumDivergent},
		{term: "5", k: "k", lo: "1", hi: "oo", want: "oo", convergence: SumDivergent},
		{term: "k", k: "k", lo: "1", hi: "oo", want: "oo", convergence: SumDivergent},
		{term: "-k", k: "k", lo: "1", hi: "oo", want: "-oo", convergence: SumDivergent},
		{term: "1/k", k: "k", lo: "1", hi: "oo", want: "oo", convergence: SumDivergent},
		{term: "-1/k", k: "k", lo: "1", hi: "oo", want: "-oo", convergence: SumDivergent},
		{term: "2^k/k", k: "k", lo: "1", hi: "oo", want: "oo", convergence: SumDivergent},
		{term: "2^k+3^(-k)", k: "k", lo: "0", hi: "oo", want: "oo", convergence: SumDivergent},
		{term: "k*factorial(k)", k: "k", lo: "1", hi: "oo", want: "oo", convergence: SumDivergent},
		// The partial sums have no limit, finite or infinite.
		{term: "(-1)^(k+1)", k: "k", lo: "1", hi: "oo", want: "undefined", convergence: SumOscillating},
		{term: "(-1)^k", k: "k", lo: "0", hi: "oo", want: "undefined", convergence: SumOscillating},
		{term: "(-3)^k", k: "k", lo: "0", hi: "oo", want: "undefined", convergence: SumOscillating},
		{term: "k*(-1)^k", k: "k", lo: "1", hi: "oo", want: "undefined", convergence: SumOscillating},
	})
}

func TestSumEvenZetaValues(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "1/k^2", k: "k", lo: "1", hi: "oo", want: "pi^2/6", convergence: SumConvergent},
		{term: "1/k^4", k: "k", lo: "1", hi: "oo", want: "pi^4/90", convergence: SumConvergent},
		{term: "1/k^2", k: "k", lo: "2", hi: "oo", want: "pi^2/6 - 1", convergence: SumConvergent},
		{term: "a/k^2+3/k^4", k: "k", lo: "1", hi: "oo", want: "(1/6)*a*pi^2 + pi^4/30", convergence: SumConvergent},
	})
}

// With integer limits and no closed form the terms are added one by one.
func TestSumDirectAddition(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "1/k", k: "k", lo: "1", hi: "10", want: "7381/2520"},
		{term: "2^k/k", k: "k", lo: "1", hi: "6", want: "416/15"},
		{term: "factorial(k)", k: "k", lo: "0", hi: "4", want: "34"},
	})
}

// Declined sums: each returns an error, never a result.
func TestSumDeclined(t *testing.T) {
	for _, tc := range []struct{ term, k, lo, hi, reason string }{
		// No hypergeometric antidifference exists; no harmonic number is invented.
		{"1/k", "k", "1", "n", "no closed form"},
		{"1/k^2", "k", "1", "n", "no closed form"},
		{"1/(k*(k+a))", "k", "1", "n", "no closed form"},
		{"factorial(k)", "k", "0", "n", "no closed form"},
		{"binomial(n,k)", "k", "0", "n", "no closed form"},
		// Convergent, but the value has no closed form here.
		{"1/k^3", "k", "1", "oo", "converges, but no closed form"},
		{"1/(k^2+1)", "k", "0", "oo", "converges, but no closed form"},
		{"(-1)^k/k", "k", "1", "oo", "converges, but no closed form"},
		{"1/factorial(k)", "k", "0", "oo", "converges, but no closed form"},
		{"x^k/factorial(k)", "k", "0", "oo", "convergence is not established"},
		// Singular summands.
		{"1/k^2", "k", "0", "oo", "singular at k = 0"},
		{"1/((k-3)*(k-2))", "k", "1", "10", "no value at k = 2"},
		{"1/k", "k", "0", "5", "no value at k = 0"},
		// Not hypergeometric in k.
		{"sin(k)", "k", "1", "n", "not a hypergeometric term"},
		{"log(k)", "k", "1", "n", "not a hypergeometric term"},
		{"1/sqrt(k)", "k", "1", "oo", "not a hypergeometric term"},
		{"k^k", "k", "1", "n", "not a hypergeometric term"},
		{"r^(k^2)", "k", "0", "n", "not a hypergeometric term"},
		{"0^k", "k", "0", "n", "power of zero"},
		// Limits.
		{"k", "k", "1", "k", "depends on the summation index"},
		{"1/k^2", "k", "-oo", "0", "infinite lower limit"},
		{"1/k^2", "k", "1", "-oo", "upper limit of -oo"},
	} {
		rep, err := SumClosedFormString(tc.term, tc.k, tc.lo, tc.hi)
		if err == nil {
			t.Errorf("sum %s, %s = %s..%s: got %q, want it declined", tc.term, tc.k, tc.lo, tc.hi, rep.Result)
			continue
		}
		if !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("sum %s, %s = %s..%s: error %q does not say %q", tc.term, tc.k, tc.lo, tc.hi, err, tc.reason)
		}
	}
}

// A pole of the antidifference above the lower limit bounds the upper limit, and the bound is
// reported as a condition.
func TestSumPoleBoundsUpperLimit(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "1/((k-3)*(k-2))", k: "k", lo: "1", hi: "n", want: "-1/(n - 2) - 1/2", conditions: []string{"n < 2"}},
		{term: "1/((k-3)*(k-2))", k: "k", lo: "4", hi: "oo", want: "1", convergence: SumConvergent},
	})
}

// Every symbolic closed form is compared here, independently of the engine's own check, with the
// terms added one by one at integer upper limits and rational parameter values.
func TestSumClosedFormsAgreeWithDirectSums(t *testing.T) {
	params := map[string]*big.Rat{"r": big.NewRat(3, 7), "a": big.NewRat(-5, 2), "m": big.NewRat(2, 1)}
	for _, tc := range []struct {
		term, lo string
		los      int64
	}{
		{"a*r^k", "0", 0}, {"k*r^k", "1", 1}, {"k^2*r^k", "0", 0}, {"k^3*r^k", "2", 2},
		{"(k^2-a*k)*r^k", "0", 0}, {"k*2^k", "1", 1}, {"k^2*(-2)^k", "0", 0}, {"k*3^(-k)", "1", 1},
		{"r^(2*k+1)", "0", 0}, {"a*r^k+k*2^k", "0", 0}, {"k*factorial(k)", "1", 1},
		{"(k^2+1)*factorial(k)", "0", 0}, {"binomial(2*k,k)/4^k", "0", 0},
		{"k*factorial(k)+2^k", "3", 3}, {"(k^2+k-1)/factorial(k+2)", "0", 0},
		{"binomial(k,3)", "3", 3}, {"k^2", "1", 1}, {"1/(k*(k+2))", "1", 1}, {"(-1)^k*k^2", "0", 0},
		{"r^k", "m", 2},
	} {
		rep, err := SumClosedFormString(tc.term, "k", tc.lo, "n")
		if err != nil {
			t.Errorf("sum %s: %v", tc.term, err)
			continue
		}
		closed, err := parseStandaloneExpr(rep.Result)
		if err != nil {
			t.Errorf("sum %s: the result %q does not parse: %v", tc.term, rep.Result, err)
			continue
		}
		term, err := parseStandaloneExpr(tc.term)
		if err != nil {
			t.Fatal(err)
		}
		for _, n := range []int64{tc.los - 1, tc.los, tc.los + 1, tc.los + 7, tc.los + 30} {
			env := map[string]*big.Rat{"n": big.NewRat(n, 1)}
			for name, v := range params {
				env[name] = v
			}
			want, err := sumDirect(term, "k", tc.los, n, env)
			if err != nil {
				t.Errorf("sum %s to %d: %v", tc.term, n, err)
				continue
			}
			got, err := sumEvalExact(closed, env)
			if err != nil {
				t.Errorf("sum %s: %q at n = %d: %v", tc.term, rep.Result, n, err)
				continue
			}
			if got.Cmp(want) != 0 {
				t.Errorf("sum %s to n = %d: closed form %q gives %s, the terms add to %s", tc.term, n, rep.Result, got.RatString(), want.RatString())
			}
		}
	}
}

// The check that guards every printed closed form rejects a wrong one.
func TestSumVerificationRejectsWrongClosedForm(t *testing.T) {
	problem := func(term string) *sumProblem {
		t.Helper()
		parsed, err := parseStandaloneExpr(term)
		if err != nil {
			t.Fatal(err)
		}
		lo, _ := parseStandaloneExpr("0")
		zero := int64(0)
		p := &sumProblem{k: "k", term: parsed, lo: lo, loInt: &zero}
		p.z = newSumNormalizer("k", parsed, lo)
		if p.norm, err = p.z.normalize(parsed); err != nil {
			t.Fatal(err)
		}
		return p
	}
	hi, _ := parseStandaloneExpr("n")
	for _, tc := range []struct {
		term, closed string
		ok           bool
	}{
		{"r^k", "(r^(n+1) - 1)/(r - 1)", true},
		{"r^k", "(r^(n+1) + 1)/(r - 1)", false},
		{"r^k", "(r^n - 1)/(r - 1)", false},
		{"k*2^k", "(n - 1)*2^(n+1) + 2", true},
		{"k*2^k", "(n - 1)*2^(n+1) + 3", false},
		{"k*factorial(k)", "factorial(n+1) - 1", true},
		{"k*factorial(k)", "factorial(n+1)", false},
		// The sign slip a printer once made: - r^2 + r for -(r^2 + r).
		{"k^2*r^k", "(((r^2 - 2*r + 1)*n^2 + (-2*r + 2)*n + r + 1)*r^(n+1) - r^2 + r)/(r^3 - 3*r^2 + 3*r - 1)", false},
	} {
		err := problem(tc.term).verifyFinite(tc.closed, hi)
		if tc.ok && err != nil {
			t.Errorf("%s = %s: rejected: %v", tc.term, tc.closed, err)
		}
		if !tc.ok && err == nil {
			t.Errorf("%s = %s: a wrong closed form passed the check", tc.term, tc.closed)
		}
	}
	// A wrong limit is rejected too: the partial sums of 2^(-k) approach 2, not 3.
	p := problem("2^(-k)")
	if err := p.verifyLimit("-2*(1/2)^(n+1) + 2", "n", "2"); err != nil {
		t.Errorf("the right limit was rejected: %v", err)
	}
	if err := p.verifyLimit("-2*(1/2)^(n+1) + 2", "n", "3"); err == nil {
		t.Errorf("a wrong limit passed the check")
	}
}

func TestSumTidyParens(t *testing.T) {
	for in, want := range map[string]string{
		"r^((n+1))":         "r^(n+1)",
		"2^((2*(n+1)))":     "2^(2*(n+1))",
		"f(((x)))":          "f(x)",
		"(a + b)*(c + d)":   "(a + b)*(c + d)",
		"((a) + (b))":       "((a) + (b))",
		"binomial(n, (m))":  "binomial(n, (m))",
		"x^((a))*y^((b+1))": "x^(a)*y^(b+1)",
	} {
		if got := sumTidyParens(in); got != want {
			t.Errorf("sumTidyParens(%q) = %q, want %q", in, got, want)
		}
	}
}

// Gosper's dispersion step with a parameter in the term ratio: the integer shifts are the
// common integer roots of the coefficients of the parameter monomials.
func TestGosperParametricRatio(t *testing.T) {
	checkSumCases(t, []sumCase{
		{term: "(k*(r-1)+r)*r^k", k: "k", lo: "0", hi: "n", want: "(n + 1)*r^(n+1)"},
		{term: "(a*k+a-1)*factorial(k)*a^k", k: "k", lo: "0", hi: "n", want: "a^(n+1)*factorial(n+1) - 1"},
	})
}
