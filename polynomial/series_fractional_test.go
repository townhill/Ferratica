package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

func TestSeriesInFractionalPowers(t *testing.T) {
	for _, c := range []struct {
		expr, point string
		order, q    int
		want        string
	}{
		{"sqrt(x-x^2)", "0", 9, 2, "x^(1/2) - 1/2*x^(3/2) - 1/8*x^(5/2) - 1/16*x^(7/2) - 5/128*x^(9/2) - 7/256*x^(11/2) - 21/1024*x^(13/2) - 33/2048*x^(15/2) - 429/32768*x^(17/2)"},
		{"sqrt(x)*exp(x)", "0", 4, 2, "x^(1/2) + x^(3/2) + 1/2*x^(5/2) + 1/6*x^(7/2)"},
		{"sin(sqrt(x))", "0", 4, 2, "x^(1/2) - 1/6*x^(3/2) + 1/120*x^(5/2) - 1/5040*x^(7/2)"},
		{"1/sqrt(sin(x))", "0", 4, 2, "x^(-1/2) + 1/12*x^(3/2) + 1/160*x^(7/2)"},
		{"x^(1/3)", "0", 3, 3, "x^(1/3)"},
		{"sqrt(x)*x^(1/3)", "0", 2, 6, "x^(5/6)"},
		{"sqrt(x-1)", "1", 3, 2, "(x - 1)^(1/2)"},
		{"sqrt(4*x+x^2)", "0", 2, 2, "2*x^(1/2) + 1/4*x^(3/2)"},
		{"sqrt(2*x+x^2)", "0", 1, 2, "(sqrt(2))*x^(1/2)"},
		{"sqrt(x+a*x^2)", "0", 3, 2, "x^(1/2) + 1/2*a*x^(3/2) - 1/8*a^2*x^(5/2)"},
		{"asin(1-x)", "0", 0, 1, "1/2*pi"},
		// The roots cancel, and the exponents are integers.
		{"cos(sqrt(x))", "0", 2, 1, "1 - 1/2*x + 1/24*x^2"},
		{"atan(sqrt(x))/sqrt(x)", "0", 2, 1, "1 - 1/3*x + 1/5*x^2"},
		{"sqrt(x^4+x^5)", "0", 4, 1, "x^2 + 1/2*x^3 - 1/8*x^4"},
		{"exp(x)", "0", 2, 1, "1 + x + 1/2*x^2"},
	} {
		got, q, err := SeriesFractionalString(c.expr, "x", c.point, fmt.Sprint(c.order))
		if err != nil || got != c.want || q != c.q {
			t.Errorf("series of %s: %s in powers of 1/%d, %v; want %s in powers of 1/%d", c.expr, got, q, err, c.want, c.q)
		}
	}
}

// The series is the function on both sides of the point, or there is none.
func TestSeriesInFractionalPowersDeclines(t *testing.T) {
	for _, c := range [][2]string{
		{"sqrt(x^2+x^3)", "0"}, // x*sqrt(1+x) for x > 0 only
		{"sqrt(x^3)", "0"},     // -x^(3/2) for x < 0
		{"sqrt(-x)", "0"}, {"sqrt(1-x)", "1"}, {"sqrt(x^2-1)", "-1"},
		{"sqrt(x)*sqrt(-x)", "0"},
		{"sqrt(sqrt(x)-1)", "0"}, // on the cut of the outer root for x > 0, below it for x < 0
		{"sqrt(a-sqrt(x))", "0"}, // the same for a < 0
		{"sqrt(a*x)", "0"},
		{"log(x)*exp(x)", "0"}, {"sqrt(x)*log(x)", "0"}, {"x^x", "0"}, {"x^pi", "0"}, {"x^a", "0"},
		{"abs(sqrt(x))", "0"}, {"asin(2+sqrt(x))", "0"},
	} {
		if got, q, err := SeriesFractionalString(c[0], "x", c[1], "3"); err == nil {
			t.Errorf("series of %s at %s: %s in powers of 1/%d, want none", c[0], c[1], got, q)
		}
	}
	// Residues and Laurent series are about poles, and have no fractional powers.
	if got, err := LaurentSeriesString("sqrt(x)*exp(x)", "x", "0", "0", "3"); err == nil {
		t.Errorf("Laurent series of sqrt(x)*exp(x): %s, want none", got)
	}
	if got, err := ResidueString("1/sqrt(x)", "x", "0"); err == nil {
		t.Errorf("residue of 1/sqrt(x): %s, want none", got)
	}
}

// The error of the series through the order n is O(h^(n+1/q)): it is compared on both sides at h and h/64.
func TestSeriesInFractionalPowersNumerically(t *testing.T) {
	const order = 3
	outer := []string{"%s", "exp(%s)", "sin(%s)", "1/(2+%s)", "cosh(%s)", "(1+%s)^(1/3)", "log(1+%s)", "atan(%s)", "sqrt(3+%s)"}
	inner := []string{"sqrt(x+x^2)", "sqrt(3*x)", "x^(1/3)*(1-x)", "sqrt(sin(x))", "x^(2/3)", "sqrt(x)+x^(1/3)", "sqrt(5*x-x^3)", "sqrt(x*exp(x))", "x/sqrt(tan(x))"}
	point := mustParseExpr(t, "0")
	for _, f := range outer {
		for _, u := range inner {
			expr := fmt.Sprintf(f, "("+u+")")
			got, q, err := SeriesFractionalString(expr, "x", "0", fmt.Sprint(order))
			if err != nil || q < 2 && !strings.Contains(f, "cosh") {
				t.Errorf("series of %s: %s in powers of 1/%d, %v", expr, got, q, err)
				continue
			}
			for _, side := range []int64{5, -5} {
				var size [2]float64
				for i, bits := range []uint{14, 20} {
					difference, _, ok := seriesErrorNear(mustParseExpr(t, expr), mustParseExpr(t, got), "x", point, [2]int64{side, 0}, bits)
					if !ok {
						t.Fatalf("no value of %s or %s", expr, got)
					}
					size[i], _ = difference.Float64()
				}
				if size[1] > size[0]/float64(int64(1)<<(6*order)) && size[1] > 1e-60 {
					t.Errorf("series of %s: %s is off by %g and %g on side %d", expr, got, size[0], size[1], side)
				}
			}
		}
	}
}

func TestPowerOfNumber(t *testing.T) {
	for _, c := range [][3]string{
		{"4", "1/2", "2"}, {"8", "-2/3", "1/4"}, {"2", "-1/2", "1/2*(sqrt(2))"}, {"2/3", "1/2", "1/3*(sqrt(6))"}, {"2", "4/3", "2*(2^(1/3))"},
	} {
		number, _ := new(big.Rat).SetString(c[0])
		exponent, _ := new(big.Rat).SetString(c[1])
		engine := &tsEngine{g: newSpGens(), ramification: 1}
		p, ok, err := engine.powerOfNumber(spConst(number), exponent)
		if err != nil || !ok {
			t.Errorf("(%s)^(%s): %v, %v", c[0], c[1], ok, err)
			continue
		}
		if got, _ := p.format(engine.g); got != c[2] {
			t.Errorf("(%s)^(%s) = %s, want %s", c[0], c[1], got, c[2])
		}
	}
}
