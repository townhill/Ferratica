package polynomial

import (
	"math/big"
	"slices"
	"strings"
	"testing"
)

func TestSolveInequalities(t *testing.T) {
	for _, c := range []struct {
		conditions, want string // separated by ";"
	}{
		{"s-11*s^2/10 > 0; (9-11*s)*s/(10*(s-1)) > 0", "9/11 < s < 10/11"},
		{"s^2 > 1", "s < -1; s > 1"},
		{"s^2 >= 1; s <= 1", "s <= -1; s = 1"},
		{"s^2 >= 2", "s <= -sqrt(2); s >= sqrt(2)"},
		{"s^2 < 0", ""},
		{"s^2 <= 0", "s = 0"},
		{"s^2 >= 0", "s real"},
		{"s^2 > 0", "s < 0; s > 0"},
		{"s/s > 0", "s < 0; s > 0"}, // no value at 0
		{"s^0 > 0", "s < 0; s > 0"},
		{"(s^2-1)/(s-1) >= 2", "s > 1"},
		{"1/s < 1/2", "s < 0; s > 2"},
		{"0 < s < 1", "0 < s < 1"},
		{"s < 0 or s >= 3", "s < 0; s >= 3"},
		{"s^2 = 1; s > 0", "s = 1"},
		{"s^2-s-1 <= 0; s != 0", "1/2 - 1/2*sqrt(5) <= s < 0; 0 < s <= 1/2 + 1/2*sqrt(5)"},
		{"s^2-2 > 0; s^2-3 < 0; s-7/5 > 0", "sqrt(2) < s < sqrt(3)"}, // 7/5 lies close to sqrt(2)
		{"s^5-s-1 > 0; s > 2", "s > 2"},                              // the zero that has no radicals is no bound
	} {
		got, err := SolveInequalitiesString(strings.Split(c.conditions, "; "), "s")
		if text := strings.Join(got, "; "); err != nil || text != c.want {
			t.Errorf("%s: %q, %v, want %q", c.conditions, text, err, c.want)
		}
	}
}

// Every point of a grid lies in the solution exactly when the conditions hold there, put in as they are written.
func TestSolveInequalitiesOnAGrid(t *testing.T) {
	compare := func(sign string, order int) bool {
		switch sign {
		case "<":
			return order < 0
		case "<=":
			return order <= 0
		case ">":
			return order > 0
		case ">=":
			return order >= 0
		}
		return order == 0
	}
	for _, c := range [][3]string{
		{"x^3-3*x+1", "<", "0"}, {"x^3-4*x+1", ">=", "0"}, {"8*x^3-6*x-1", ">", "0"}, {"x^3-x-1", ">", "0"},
		{"x^4-10*x^2+1", "<", "0"}, {"(x-1)^2*(x+2)/(x^2-3)", "<=", "0"}, {"1/(x-1)", ">", "x"}, {"(x^2-4)/(x-2)", "<", "5"},
		{"x^3+3*x^2-3", ">", "0"}, {"1/x+1/(x-1)", ">=", "1"}, {"x^4", "<=", "x^2"},
	} {
		got, err := SolveInequalitiesString([]string{strings.Join(c[:], " ")}, "x")
		if err != nil {
			t.Errorf("%v: %v", c, err)
			continue
		}
		left, _ := parseStandaloneExpr(c[0])
		right, _ := parseStandaloneExpr(c[2])
		for i := int64(-60); i <= 60; i++ {
			x := big.NewRat(i, 12)
			at := map[string]*big.Rat{"x": x}
			l, err1 := sumEvalExact(left, at)
			r, err2 := sumEvalExact(right, at)
			want := err1 == nil && err2 == nil && compare(c[1], l.Cmp(r))
			inside := slices.ContainsFunc(got, func(piece string) bool {
				if piece == "x real" {
					return true
				}
				words := strings.Fields(piece)
				where := slices.Index(words, "x")
				number := func(text string) int { // the order of x and the bound
					v, ok := systemValue(text, nil)
					if !ok {
						t.Fatalf("%v: the bound %s has no value", c, text)
					}
					at, _ := x.Float64()
					switch d := at - real(v); {
					case d < -1e-12:
						return -1
					case d > 1e-12:
						return 1
					}
					return 0
				}
				holds := true
				if where > 0 {
					holds = compare(words[where-1], -number(strings.Join(words[:where-1], " ")))
				}
				if where < len(words)-1 {
					holds = holds && compare(words[where+1], number(strings.Join(words[where+2:], " ")))
				}
				return holds
			})
			if inside != want {
				t.Errorf("%v: x = %s is in %q: %v, want %v", c, x.RatString(), got, inside, want)
			}
		}
	}
}

func TestSolveInequalitiesDeclines(t *testing.T) {
	for _, c := range []struct{ condition, why string }{
		{"a*x > 1", "also has a"},
		{"sin(x) > 0", "quotients of polynomials"},
		{"sqrt(2)*x > 1", "quotients of polynomials"},
		{"x^5-x-1 > 0", "not written with roots"},
		{"x^99 > 1", "a degree above"},
	} {
		if got, err := SolveInequalitiesString([]string{c.condition}, "x"); !IsDeclined(err) || !strings.Contains(err.Error(), c.why) {
			t.Errorf("%s: %q, %v, want it declined with %q", c.condition, got, err, c.why)
		}
	}
	for _, text := range []string{"x >", "x > 1, 2", "x"} {
		if err := CheckInequality(text); err == nil || IsDeclined(err) {
			t.Errorf("%q: %v, want an error", text, err)
		}
	}
}

func TestNthPrimeAndHermite(t *testing.T) {
	for n, want := range map[string]string{"1": "2", "2": "3", "100": "541", "25000": "287117", "295947": "4194301", "295948": "4194319"} {
		got, err := NthPrimeString(n)
		if err != nil || got != want {
			t.Errorf("nth_prime(%s) = %s, %v, want %s", n, got, err, want)
			continue
		}
		if count, err := PrimePiString(got); err != nil || count != n {
			t.Errorf("prime_pi(%s) = %s, %v, want %s", got, count, err, n)
		}
	}
	if _, err := NthPrimeString("0"); err == nil || IsDeclined(err) {
		t.Errorf("nth_prime(0): %v, want an error", err)
	}
	if _, err := NthPrimeString("1000000000"); !IsDeclined(err) {
		t.Errorf("nth_prime(1000000000): %v, want it declined", err)
	}
	for n, want := range map[string]string{"0": "1", "1": "2*x", "3": "8*x^3 - 12*x", "4": "16*x^4 - 48*x^2 + 12"} {
		if got, err := HermiteHString(n, "x"); err != nil || got != want {
			t.Errorf("hermite_h(%s, x) = %q, %v, want %q", n, got, err, want)
		}
	}
	// y'' - 2*x*y' + 2*n*y = 0.
	h, err := HermiteHString("9")
	if err != nil {
		t.Fatal(err)
	}
	first, _ := DiffExprString(h, "x")
	second, _ := DiffExprString(first, "x")
	if !symbolicIsZero("(" + second + ")-2*x*(" + first + ")+18*(" + h + ")") {
		t.Errorf("hermite_h(9) = %s does not solve its equation", h)
	}
}

func TestHasInequality(t *testing.T) {
	for text, want := range map[string]bool{
		"x > 1": true, "(x+1)*(x-2)<0": true, "x != 6": true, "x!=6": false, "x = 1": false,
		"piecewise(1, x < 0, x) = 2": false, "piecewise(1, (x) < 0, x) > 2": true, "x*(1 < x)": true,
	} {
		if got := HasInequality(text); got != want {
			t.Errorf("%q: %v, want %v", text, got, want)
		}
	}
}
