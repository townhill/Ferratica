package polynomial

import (
	"math"
	"math/big"
	"slices"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// seriesByTerms adds terms of the summand at x until they no longer count. It suits series that converge
// like a geometric one or faster.
func seriesByTerms(t *testing.T, term string, lo int64, env map[string]*big.Rat) float64 {
	t.Helper()
	e, err := parseStandaloneExpr(term)
	if err != nil {
		t.Fatal(err)
	}
	at := map[string]*big.Rat{}
	for k, v := range env {
		at[k] = v
	}
	total := 0.0
	for k := lo; k < lo+120; k++ {
		at["k"] = big.NewRat(k, 1)
		v, err := sumEvalExact(e, at)
		if err != nil {
			t.Fatalf("%s at k = %d: %v", term, k, err)
		}
		f, _ := v.Float64()
		total += f
	}
	return total
}

func TestSumKnownSeries(t *testing.T) {
	for _, c := range []struct {
		term       string
		lo         int64
		want       string
		conditions []string
		fast       bool // compare with the terms added here; the slow ones have the value beside them
		value      float64
	}{
		{"1/factorial(k)", 0, "e", nil, true, 0},
		{"x^k/factorial(k)", 0, "exp(x)", nil, true, 0},
		{"3^k/factorial(k)", 1, "exp(3)-1", nil, true, 0},
		{"(-1)^(k+1)/k", 1, "log(2)", nil, false, math.Ln2},
		{"(-1)^k/(2*k+1)", 0, "1/4*pi", nil, false, math.Pi / 4},
		{"factorial(k)^2/factorial(2*k)", 1, "1/3+2/27*sqrt(3)*pi", nil, true, 0},
		{"(-1)^(k+1)*factorial(k+1)/(4^k*factorial(k)^2)", 1, "1-3/4*exp(-1/4)", nil, true, 0},
		{"2^k*factorial(k)^2/factorial(2*k+1)", 0, "1/2*pi", nil, true, 0},
		{"x^k/k", 1, "-log(1-x)", []string{"abs(x) < 1"}, true, 0},
		{"x^(2*k+1)/(2*k+1)", 0, "arctanh(x)", []string{"abs(x) < 1"}, true, 0},
		{"(-1)^k*x^(2*k+1)/(2*k+1)", 0, "arctan(x)", []string{"abs(x) < 1"}, true, 0},
		{"(-1)^k*x^(2*k+1)/factorial(2*k+1)", 0, "sin(x)", nil, true, 0},
		{"(-1)^k*x^(2*k)/factorial(2*k)", 0, "cos(x)", nil, true, 0},
		{"x^(2*k)/factorial(2*k)", 0, "cosh(x)", nil, true, 0},
		{"k^2/factorial(k)", 0, "2*e", nil, true, 0},
		{"x^k/(k+2)", 0, "(-log(1-x)-x)/x^2", []string{"abs(x) < 1", "x != 0"}, true, 0},
		{"x^k/(2*k+1)", 0, "arctanh(sqrt(x))/sqrt(x)", []string{"abs(x) < 1", "x != 0"}, true, 0},
		{"1/binomial(2*k,k)", 0, "4/3+2/27*sqrt(3)*pi", nil, true, 0},
		{"1/(k*binomial(2*k,k))", 1, "1/9*sqrt(3)*pi", nil, true, 0},
		{"binomial(2*k,k)*x^k", 0, "1/sqrt(1-4*x)", []string{"abs(4*x) < 1"}, false, math.NaN()},
		{"binomial(2*k,k)/(4^k*(2*k+1))", 0, "1/2*pi", nil, false, math.Pi / 2},
		{"1/(k*(2*k+1))", 1, "2-2*log(2)", nil, false, 2 - 2*math.Ln2},
		{"1/(2*k+1)^2", 0, "1/8*pi^2", nil, false, math.Pi * math.Pi / 8},
		{"(-1)^k/k^2", 1, "-(1/12)*pi^2", nil, false, -math.Pi * math.Pi / 12},
		{"1/(k*2^k)", 1, "log(2)", nil, true, 0},
	} {
		got, err := SumClosedFormString(c.term, "k", big.NewInt(c.lo).String(), "oo")
		if err != nil {
			t.Errorf("%s: %v", c.term, err)
			continue
		}
		if got.Result != c.want || !slices.Equal(got.Conditions, c.conditions) || got.Convergence != SumConvergent {
			t.Errorf("%s: %q with %q (%s), want %q with %q", c.term, got.Result, got.Conditions, got.Convergence, c.want, c.conditions)
		}
		want, x := c.value, big.NewRat(-2, 5)
		if !strings.Contains(c.term, "x") {
			x = new(big.Rat)
		}
		for range 2 {
			if c.fast {
				want = seriesByTerms(t, c.term, c.lo, map[string]*big.Rat{"x": x})
			}
			at, _ := x.Float64()
			value, ok := systemValue(got.Result, map[string]complex128{"x": complex(at, 0)})
			if !math.IsNaN(want) && (!ok || math.Abs(real(value)-want) > 1e-12*(1+math.Abs(want)) || math.Abs(imag(value)) > 1e-12) {
				t.Errorf("%s at x = %v: %s is %v, and the terms add up to %v", c.term, x, got.Result, value, want)
			}
			if x.Sign() != 0 {
				x = big.NewRat(1, 2)
			}
		}
	}
}

func TestSumSeriesThatStayDeclined(t *testing.T) {
	for _, term := range []string{"1/k^3", "1/(k^2+1)", "1/((3*k+1)*(3*k+2))", "x^k/k^2", "1/(k*factorial(k))", "1/factorial(3*k)", "sin(k)"} {
		if got, err := SumClosedFormString(term, "k", "1", "oo"); err == nil {
			t.Errorf("%s: %q", term, got.Result)
		}
	}
}

// The check against the terms refuses a wrong value.
func TestSumKnownSeriesIsChecked(t *testing.T) {
	p := &sumProblem{k: "k", termText: "x^k/factorial(k)"}
	p.term, _ = parseStandaloneExpr(p.termText)
	p.lo, _ = parseStandaloneExpr("0")
	p.loInt = sumIntegerLiteral(p.lo)
	p.z = newSumNormalizer("k", p.term, p.lo)
	p.norm, _ = p.z.normalize(p.term)
	if err := p.verifyKnown("exp(x)"); err != nil {
		t.Errorf("exp(x): %v", err)
	}
	if err := p.verifyKnown("exp(x) + x^9/10^6"); err == nil {
		t.Error("exp(x) + x^9/10^6 passed")
	}
}

func TestSumListedTerms(t *testing.T) {
	for _, c := range []struct{ term, lo, hi, want string }{
		{"x^k/factorial(k)", "0", "3", "1 + x + x^2/2 + x^3/6"},
		{"sin(k*x)/k", "1", "3", "sin(x) + sin(2*x)/2 + sin(3*x)/3"},
		{"k^k", "1", "5", "3413"},
		{"sqrt(k)", "1", "9", "6 + 3*sqrt(2) + sqrt(3) + sqrt(5) + sqrt(6) + sqrt(7)"},
		{"sin(k*pi/2)*x^k", "0", "5", "x - x^3 + x^5"},
		{"-f*k/(k+f)", "0", "1", "-f/(f+1)"},
	} {
		got, err := SumClosedFormString(c.term, "k", c.lo, c.hi)
		if err != nil || got.Result != c.want {
			t.Errorf("%s: %+v, %v, want %s", c.term, got, err, c.want)
		}
	}
	for _, c := range []struct{ term, lo, hi, why string }{
		{"log(k)", "0", "3", "no value at k = 0"},
		{"1/(k-2)", "0", "5", "k = 2"},
		{"x^k/factorial(k)", "0", "150", "at most 100 terms"},
	} {
		if got, err := SumClosedFormString(c.term, "k", c.lo, c.hi); err == nil || !strings.Contains(err.Error(), c.why) {
			t.Errorf("%s: %+v, %v, want %s", c.term, got, err, c.why)
		}
	}
}

// The value stands when the limit command does not find the limit of the partial sums, (-1)^n*n/n!, in time
// (sumLimitCheckBudget).
func TestSumLimitCheckHasATimeOfItsOwn(t *testing.T) {
	for _, from := range []string{"0", "1"} {
		start := time.Now()
		rep, err := SumClosedFormString("k^2*(-1)^k/factorial(k)", "k", from, "oo")
		if err != nil || rep.Result != "0" || rep.Convergence != SumConvergent {
			t.Errorf("from %s: %+v, %v", from, rep, err)
		}
		if took := time.Since(start); took > loadbudget.Scale(8*time.Second) {
			t.Errorf("from %s: %v", from, took)
		}
	}
	if limit, ok := limitWithin(time.Minute, "n/(n+1)", "n", "oo"); !ok || limit != "1" {
		t.Errorf("n/(n+1): %q, %v", limit, ok)
	}
	if limit, ok := limitWithin(time.Nanosecond, "(-1)^n*n/factorial(n)", "n", "oo"); ok {
		t.Errorf("no time for the limit: %q", limit)
	}
}
