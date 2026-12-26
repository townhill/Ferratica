package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

func TestIterateDecimals(t *testing.T) {
	for _, c := range []struct{ f, start, n, variable, digits, want string }{
		{"x+2.5*x*(1-x)", "1.201", "200", "x", "10", "1.224996169"},
		{"x^2+1/4", "0", "101", "x", "10", "0.4906925008"}, // 0.49069250080876...
		{"x^2+1/4", "0", "101", "x", "25", "0.4906925008087623977384968"},
		{"3.9*x*(1-x)", "0.5", "100", "x", "10", "0.2264275257"},
		{"x/2+1/x", "1", "6", "x", "30", "1.41421356237309504880168872421"},
		{"cos(x)", "1", "100", "x", "15", "0.739085133215161"},
		{"1-2*abs(x-1/2)", "0.3", "50", "x", "10", "0.8"},
		{"x^2", "1/2", "10", "x", "5", "5.5627*10^(-309)"},
		{"x-0.1", "0.1", "1", "x", "5", "0"},
		{"z^2+i", "0", "5", "z", "10", "-i"},
		{"z^2+i/2", "0", "50", "z", "10", "-0.1359873877 + 0.3930673606*i"},
		{"z^2+0.5i", "0", "50", "z", "10", "-0.1359873877 + 0.3930673606*i"},
	} {
		got, err := IterateString(c.f, c.start, c.n, c.variable, c.digits)
		if err != nil || got != c.want {
			t.Errorf("iterate(%s, %s, %s, %s, %s) = %q, %v, want %s", c.f, c.start, c.n, c.variable, c.digits, got, err, c.want)
		}
	}
	if got, err := OrbitString("x^2+1/4", "0", "3", "x", "10"); err != nil || got != "[0, 0.25, 0.3125, 0.34765625]" {
		t.Errorf("orbit: %q, %v", got, err)
	}
}

// The chaotic map again in plain arithmetic with far more digits than the errors can use up.
func TestIterateChaoticMapAgainstLongArithmetic(t *testing.T) {
	const prec, steps = 6000, 1500
	number := func(text string) *big.Float { v, _ := new(big.Float).SetPrec(prec).SetString(text); return v }
	x, rate, one := number("0.5"), new(big.Float).SetPrec(prec).SetRat(big.NewRat(39, 10)), number("1")
	for range steps {
		rest := new(big.Float).SetPrec(prec).Sub(one, x)
		x = new(big.Float).SetPrec(prec).Mul(rate, x)
		x.Mul(x, rest)
	}
	got, err := IterateString("3.9*x*(1-x)", "0.5", "1500", "x", "20")
	if want := x.Text('g', 20); err != nil || got != want {
		t.Errorf("got %q, %v, want %s", got, err, want)
	}
}

func TestIterateExact(t *testing.T) {
	for _, c := range []struct{ f, start, n, want string }{
		{"x^2+1/4", "0", "3", "89/256"},
		{"x+1", "0", "2000", "2000"},
		{"x^2+c", "0", "3", "c^4 + 2*c^3 + c^2 + c"},
		{"sqrt(x)+1", "2", "2", "sqrt(sqrt(2) + 1) + 1"},
	} {
		if got, err := IterateString(c.f, c.start, c.n, "x"); err != nil || got != c.want {
			t.Errorf("iterate(%s, %s, %s) = %q, %v, want %s", c.f, c.start, c.n, got, err, c.want)
		}
	}
}

func TestIterateDeclines(t *testing.T) {
	for _, c := range []struct {
		f, start, n string
		digits      []string
		why         string
	}{
		{"x^2+1/4", "0", "22", nil, "a last argument with a number of digits"},
		{"x^2+c", "0", "14", nil, "a last argument with a number of digits"},
		{"a*x", "1", "3", []string{"5"}, "a has no value"},
		{"x^2", "2", "100", []string{"10"}, "range of the numbers"},
		{"1/x", "0", "1", []string{"5"}, "containing zero"},
		{"pi-x", "pi", "1", []string{"5"}, "cannot be told from 0"},
	} {
		begin := time.Now()
		got, err := IterateString(c.f, c.start, c.n, "x", c.digits...)
		if !IsDeclined(err) || !strings.Contains(err.Error(), c.why) {
			t.Errorf("iterate(%s, %s, %s, %v) = %.60q, %v, want it declined with %q", c.f, c.start, c.n, c.digits, got, err, c.why)
		}
		if spent := time.Since(begin); spent > 30*time.Second {
			t.Errorf("iterate(%s, %s, %s): declined after %v", c.f, c.start, c.n, spent)
		}
	}
	for _, digits := range []string{"0", "-3", "1001", "x"} {
		if got, err := IterateString("x+1", "0", "2", "x", digits); err == nil || IsDeclined(err) {
			t.Errorf("%s digits: %q, %v, want an error", digits, got, err)
		}
	}
}

// A complex start with a long binary fraction is taken exactly, and so is a short decimal.
func TestIterateReadsComplexNumbersExactly(t *testing.T) {
	power := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), 100)).FloatString(100)
	for _, steps := range []string{"0", "1"} {
		got, err := IterateString("x^2+x", power+"i", steps, "x", "60")
		want, err2 := IterateString("x^2+x", "2^(-100)*i", steps, "x", "60")
		if err != nil || err2 != nil || got != want {
			t.Errorf("%s steps: %s, %v, want %s, %v", steps, got, err, want, err2)
		}
	}
	if got, err := IterateString("x^2", "0.74i", "0", "x", "30"); err != nil || got != "0.74*i" {
		t.Errorf("0.74i: %s, %v", got, err)
	}
}
