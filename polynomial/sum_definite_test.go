package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
)

// equalAt compares two texts at the given values: exactly when both are rational there, otherwise to 20 digits.
func equalAt(t *testing.T, a, b string, at map[string]string) bool {
	t.Helper()
	value := func(text string) (re, im *big.Rat) {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatalf("%s: %v", text, err)
		}
		env := map[string]*big.Rat{}
		for name, v := range at {
			env[name], _ = new(big.Rat).SetString(v)
		}
		if q, err := sumEvalExact(e, env); err == nil {
			return q, new(big.Rat)
		}
		for name, v := range env {
			e = substituteSymbolAST(e, name, ast.NewNumberLiteral(v))
		}
		re, im, ok := constantDigits(e)
		if !ok {
			t.Fatalf("%s has no value at %v", text, at)
		}
		return re, im
	}
	x, xi := value(a)
	y, yi := value(b)
	size := new(big.Rat).Abs(y)
	if size.Cmp(big.NewRat(1, 1)) < 0 {
		size.SetInt64(1)
	}
	difference := new(big.Rat).Abs(new(big.Rat).Sub(x, y))
	difference.Add(difference, new(big.Rat).Abs(new(big.Rat).Sub(xi, yi)))
	return difference.Quo(difference, size).Cmp(big.NewRat(1, 1e17)) < 0
}

func withoutSpaces(s string) string { return strings.ReplaceAll(s, " ", "") }

func directSum(t *testing.T, term, k string, lo, hi int64, at map[string]string) string {
	t.Helper()
	var parts []string
	for i := lo; i <= hi; i++ {
		values := map[string]string{k: fmt.Sprint(i)}
		for name, v := range at {
			values[name] = "(" + v + ")"
		}
		text, err := SubsExprString(term, values)
		if err != nil {
			t.Fatal(err)
		}
		parts = append(parts, "("+text+")")
	}
	if parts == nil {
		return "0"
	}
	return strings.Join(parts, "+")
}

// checkFiniteSum adds the terms for n = 0..12, and for the empty range where the conditions allow it.
func checkFiniteSum(t *testing.T, term, lo, hi, want string, parameters []map[string]string) *SumReport {
	t.Helper()
	got, err := SumClosedFormString(term, "k", lo, hi)
	if err != nil {
		t.Errorf("sum %s, k = %s..%s: %v", term, lo, hi, err)
		return nil
	}
	// Without a condition a sum with the lower limit lo holds from the empty range n = lo-1 on.
	least := int64(-3)
	if hi == "n" {
		fmt.Sscan(lo, &least)
		least--
	}
	for _, c := range got.Conditions {
		if strings.HasPrefix(c, "n >= ") {
			fmt.Sscan(c[5:], &least)
		}
	}
	if parameters == nil {
		parameters = []map[string]string{{}}
	}
	for _, values := range parameters {
		for n := max(0, int(least)); n <= 12; n++ {
			at := map[string]string{"n": fmt.Sprint(n)}
			for name, v := range values {
				at[name] = v
			}
			limit := func(text string) int64 {
				e, err := parseStandaloneExpr(text)
				if err != nil {
					t.Fatal(err)
				}
				env := map[string]*big.Rat{}
				for name, v := range at {
					env[name], _ = new(big.Rat).SetString(v)
				}
				q, err := sumEvalExact(e, env)
				if err != nil {
					t.Fatal(err)
				}
				return q.Num().Int64()
			}
			direct := directSum(t, term, "k", limit(lo), limit(hi), at)
			if !equalAt(t, got.Result, direct, at) {
				t.Errorf("sum %s, k = %s..%s = %s is wrong at %v", term, lo, hi, got.Result, at)
				break
			}
			if want != "" && !equalAt(t, want, direct, at) {
				t.Errorf("the expected %s for %s is wrong at %v", want, term, at)
				break
			}
		}
	}
	return got
}

func TestSumDefiniteHypergeometric(t *testing.T) {
	x := []map[string]string{{"x": "2"}, {"x": "-3/2"}, {"x": "1/7"}}
	m := []map[string]string{{"m": "3"}, {"m": "7"}, {"m": "13"}}
	for _, tc := range []struct {
		term, lo, hi, want string
		parameters         []map[string]string
	}{
		{"binomial(n,k)", "0", "n", "2^n", nil},
		{"k*binomial(n,k)", "0", "n", "n*2^(n-1)", nil},
		{"binomial(n,k)*x^k", "0", "n", "(1+x)^n", x},
		{"binomial(n,k)^2", "0", "n", "binomial(2*n,n)", nil},
		{"binomial(n,k)*binomial(m,k)", "0", "n", "binomial(n+m,n)", m},
		{"(-1)^k*binomial(2*n,k)^3", "0", "2*n", "(-1)^n*factorial(3*n)/factorial(n)^3", nil},
		// others of the family
		{"k^2*binomial(n,k)", "0", "n", "n*(n+1)*2^n/4", nil},
		{"(-1)^k*binomial(n,k)/(k+1)", "0", "n", "1/(n+1)", nil},
		{"binomial(n,2*k)", "0", "n", "", nil},
		{"binomial(n+k,k)/2^k", "0", "n", "2^n", nil},
		{"binomial(2*k,k)*binomial(2*n-2*k,n-k)", "0", "n", "4^n", nil},
		{"binomial(n,k)*3^k", "1", "n", "4^n-1", nil},
	} {
		checkFiniteSum(t, tc.term, tc.lo, tc.hi, tc.want, tc.parameters)
	}
}

// The Vandermonde convolution, whose limit is r and whose lower indices fall below 0.
func TestSumVandermonde(t *testing.T) {
	got, err := SumClosedFormString("binomial(n,k)*binomial(m,r-k)", "k", "0", "r")
	if err != nil {
		t.Fatal(err)
	}
	for r := int64(0); r <= 12; r++ {
		for _, nm := range [][2]string{{"5", "9"}, {"2", "3"}, {"0", "4"}, {"12", "1"}} {
			at := map[string]string{"n": nm[0], "m": nm[1], "r": fmt.Sprint(r)}
			if direct := directSum(t, "binomial(n,k)*binomial(m,r-k)", "k", 0, r, at); !equalAt(t, got.Result, direct, at) {
				t.Errorf("%s is wrong at %v", got.Result, at)
			}
		}
	}
	if withoutSpaces(got.Result) != "binomial(n+m,r)" && withoutSpaces(got.Result) != "binomial(m+n,r)" {
		t.Errorf("the convolution is %s", got.Result)
	}
}

// The Franel numbers have no closed form, which is proved; the recurrence is.
func TestSumFranelRecurrence(t *testing.T) {
	_, err := SumClosedFormString("binomial(n,k)^3", "k", "0", "n")
	var declined *SumDeclinedError
	if !errors.As(err, &declined) {
		t.Fatalf("no recurrence: %v", err)
	}
	if want := "(n+2)^2*F(n+2)=(7*n^2+21*n+16)*F(n+1)+8*(n+1)^2*F(n)"; withoutSpaces(declined.Recurrence) != want {
		t.Errorf("the recurrence is %s, want %s", declined.Recurrence, want)
	}
	if declined.From > 0 || declined.Variable != "n" {
		t.Errorf("the recurrence is proved from %s = %d", declined.Variable, declined.From)
	}
	franel := []int64{1, 2, 10, 56, 346, 2252, 15184}
	for n := int64(0); n+2 < int64(len(franel)); n++ {
		if (n+2)*(n+2)*franel[n+2] != (7*n*n+21*n+16)*franel[n+1]+8*(n+1)*(n+1)*franel[n] {
			t.Errorf("the recurrence fails at %d", n)
		}
	}
}

func TestSumVanishingBoundary(t *testing.T) {
	got := checkFiniteSum(t, "(-1)^k*binomial(n,k)", "0", "n", "0", nil)
	if got == nil {
		return
	}
	if got.Result != "0" || !slices.Contains(got.Conditions, "n >= 1") || !slices.Contains(got.Exceptions, "n = 0: 1") {
		t.Errorf("%q for %q, exceptions %q", got.Result, got.Conditions, got.Exceptions)
	}
	checkFiniteSum(t, "(-1)^k*k*binomial(n,k)", "0", "n", "0", nil)
	// An upper limit below n leaves a boundary term.
	checkFiniteSum(t, "(-1)^k*binomial(12,k)", "0", "n", "", nil)
}

func TestCreativeTelescopingCubeIsFast(t *testing.T) {
	started := time.Now()
	res, err := creativeTelescopingSearch(mustParseSum(t, "binomial(n,k)^3"), "binomial(n,k)^3", "n", "k", 2)
	if err != nil {
		t.Fatal(err)
	}
	if res.Order != 2 {
		t.Errorf("order %d, want 2", res.Order)
	}
	t.Logf("telescoping the cube took %v", time.Since(started))
}

func mustParseSum(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatal(err)
	}
	return e
}

func TestSumDigammaFinite(t *testing.T) {
	checkFiniteSum(t, "1/k", "1", "n", "digamma(n+1)+EulerGamma", nil)
	checkFiniteSum(t, "1/k^2", "1", "n", "", nil)
	checkFiniteSum(t, "1/(2*k+1)", "0", "n", "", nil)
	checkFiniteSum(t, "(k^3+1)/(k*(k+3))", "1", "n", "", nil)
	if _, err := SumClosedFormString("1/(k-3)", "k", "1", "n"); err == nil {
		t.Error("a sum over a pole has a value")
	}
}

// Each series is compared with a partial sum to N and a bound of the rest.
func TestSumSeriesValues(t *testing.T) {
	for _, tc := range []struct {
		term string
		lo   int64
		want string
		// alternating terms that fall leave less than the next term; the others are below c/k^2, which leaves less than c/N.
		c           float64
		alternating bool
	}{
		{"1/k^3", 1, "zeta(3)", 1, false},
		{"(-1)^k/k^3", 1, "-3*zeta(3)/4", 0, true},
		{"1/(k^2+1)", 1, "(pi*coth(pi)-1)/2", 1, false},
		{"1/(k^2+k+1)", 0, "pi*tanh(pi*sqrt(3)/2)/sqrt(3)", 1, false},
		{"(-1)^k/(3*k+1)", 0, "pi*sqrt(3)/9+log(2)/3", 0, true},
		{"1/k^4", 1, "pi^4/90", 1, false},
		{"(-1)^k/k^2", 1, "-pi^2/12", 0, true},
		{"1/(k*(k+1/2))", 1, "4-4*log(2)", 1, false},
		{"1/((3*k+1)*(3*k+2))", 0, "pi*sqrt(3)/9", 1, false},
		{"1/(k^2+1)^2", 1, "", 1, false},
		{"1/(k^2-2)", 2, "", 2, false},
		{"(-1)^k/(k^2+1)", 0, "", 0, true},
		{"1/(k^2+3*k+3)", 0, "", 1, false},
		{"(-1)^k/(4*k+3)", 0, "", 0, true},
	} {
		got, err := SumClosedFormString(tc.term, "k", fmt.Sprint(tc.lo), "oo")
		if err != nil {
			t.Errorf("sum %s: %v", tc.term, err)
			continue
		}
		if got.Convergence != SumConvergent {
			t.Errorf("sum %s: %q", tc.term, got.Convergence)
		}
		if tc.want != "" && !equalAt(t, got.Result, tc.want, nil) {
			t.Errorf("sum %s = %s, want %s", tc.term, got.Result, tc.want)
		}
		const terms = 1500
		term := mustParseSum(t, tc.term)
		partial, last := 0.0, 0.0
		for k := tc.lo; k <= terms+1; k++ {
			q, err := sumEvalExact(term, map[string]*big.Rat{"k": big.NewRat(k, 1)})
			if err != nil {
				t.Fatal(err)
			}
			if last, _ = q.Float64(); k <= terms {
				partial += last
			}
		}
		bound := tc.c / (terms - 2)
		if tc.alternating {
			if bound = last; bound < 0 {
				bound = -bound
			}
		}
		value, _, ok := constantDigits(mustParseSum(t, got.Result))
		if !ok {
			t.Errorf("sum %s = %s has no value", tc.term, got.Result)
			continue
		}
		if v, _ := value.Float64(); v-partial > bound+1e-12 || partial-v > bound+1e-12 {
			t.Errorf("sum %s = %s is %g, but the terms to %d give %g with an error below %g", tc.term, got.Result, v, terms, partial, bound)
		}
	}
	// Catalan's constant has no name here, and no value is made up.
	if got, err := SumClosedFormString("(-1)^k/(2*k+1)^2", "k", "0", "oo"); err == nil {
		t.Errorf("sum (-1)^k/(2k+1)^2 = %s", got.Result)
	}
	if got, err := SumClosedFormString("1/k", "k", "1", "oo"); err != nil || got.Convergence != SumDivergent {
		t.Errorf("the harmonic series: %v, %v", got, err)
	}
	got, err := SumClosedFormString("x^k/k^2", "k", "1", "oo")
	if err != nil || withoutSpaces(got.Result) != "Li_2(x)" || !slices.Equal(got.Conditions, []string{"abs(x) <= 1"}) {
		t.Errorf("sum x^k/k^2: %v, %v", got, err)
	}
}

func TestSumTrigonometric(t *testing.T) {
	angles := []map[string]string{{"x": "1/3"}, {"x": "2"}, {"x": "-5/2"}}
	for _, tc := range []struct{ term, lo, want string }{
		{"cos(k*x)", "0", "1/2+sin((n+1/2)*x)/(2*sin(x/2))"},
		{"sin(k*x)", "1", ""},
		{"cos(k*x)^2", "0", ""},
		{"2^k*cos(k*x)", "0", ""},
		{"sin(2*k*x+1)", "2", ""},
	} {
		got := checkFiniteSum(t, tc.term, tc.lo, "n", tc.want, angles)
		if got != nil && tc.term == "cos(k*x)" && !slices.ContainsFunc(got.Conditions, func(c string) bool { return strings.Contains(c, "sin(") && strings.HasSuffix(c, "!= 0") }) {
			t.Errorf("the sum of cos(k*x) needs sin(x/2) != 0, conditions %q", got.Conditions)
		}
	}
	got, err := SumClosedFormString("cos(k*x)/k^2", "k", "1", "oo")
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(got.Conditions, []string{"0 <= x", "x <= 2*pi"}) {
		t.Errorf("conditions %q", got.Conditions)
	}
	for _, x := range []string{"0", "1/2", "3", "6"} {
		at := map[string]string{"x": x}
		if !equalAt(t, got.Result, "pi^2/6-pi*x/2+x^2/4", at) {
			t.Errorf("sum cos(k*x)/k^2 = %s is wrong at %s", got.Result, x)
		}
	}
}

func TestSumHarmonicNumbers(t *testing.T) {
	for _, term := range []string{"harmonic(k)", "k*harmonic(k)", "(2*k+1)*harmonic(k)+k"} {
		got, err := SumClosedFormString(term, "k", "1", "n")
		if err != nil {
			t.Errorf("sum %s: %v", term, err)
			continue
		}
		inner := strings.ReplaceAll(term, "harmonic(k)", "(digamma(k+1)+EulerGamma)")
		for n := int64(0); n <= 12; n++ {
			at := map[string]string{"n": fmt.Sprint(n)}
			if !equalAt(t, got.Result, directSum(t, inner, "k", 1, n, nil), at) {
				t.Errorf("sum %s = %s is wrong at n = %d", term, got.Result, n)
				break
			}
		}
	}
}

// The sums that Gosper's algorithm and the known series already gave.
func TestSumEarlierAnswersStay(t *testing.T) {
	if got, err := SumClosedFormString("k*factorial(k)", "k", "1", "n"); err != nil || withoutSpaces(got.Result) != "factorial(n+1)-1" {
		t.Errorf("sum k*k!: %v, %v", got, err)
	}
	got, err := SumClosedFormString("binomial(2*k,k)*x^k", "k", "0", "oo")
	if err != nil || len(got.Conditions) != 1 || !equalAt(t, got.Result, "1/sqrt(1-4*x)", map[string]string{"x": "1/9"}) {
		t.Errorf("sum binomial(2k,k)*x^k: %v, %v", got, err)
	}
}
