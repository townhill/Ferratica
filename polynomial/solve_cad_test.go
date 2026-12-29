package polynomial

import (
	"math/big"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

func TestSolveInequalitiesInSeveralUnknowns(t *testing.T) {
	for _, c := range []struct {
		conditions, unknowns string
		want                 []string
	}{
		{"x^2+y^2 < 1; x+y > 1", "x,y", []string{"0 < x < 1 and 1 - x < y < sqrt(1 - x^2)"}},
		{"x^2+y^2 >= 2*x*y", "x,y", []string{"x real and y real"}},
		{"x^2+y^2 > 2*x*y", "x,y", []string{"x real and y < x", "x real and y > x"}},
		{"x^2+y^2 <= 1", "x,y", []string{"-1 <= x <= 1 and -sqrt(1 - x^2) <= y <= sqrt(1 - x^2)"}},
		{"x^2+y^2 < 1", "y,x", []string{"-1 < y < 1 and -sqrt(1 - y^2) < x < sqrt(1 - y^2)"}},
		{"x^2+y^2 = 1; y > 0", "x,y", []string{"-1 < x < 1 and y = sqrt(1 - x^2)"}},
		{"x^2+y^2 < 0", "x,y", nil},
		{"x^2+y^2 <= 0", "x,y", []string{"x = 0 and y = 0"}},
		{"x*y > 1", "x,y", []string{"x < 0 and y < 1/x", "x > 0 and y > 1/x"}},
		{"x/y > 1", "x,y", []string{"x < 0 and x < y < 0", "x > 0 and 0 < y < x"}},
		{"x^2 > y^3", "x,y", []string{"x real and y < (x^2)^(1/3)"}},
		{"y^2 < 2; x > 1", "x,y", []string{"x > 1 and -sqrt(2) < y < sqrt(2)"}},
		{"x > 1", "x,y", []string{"x > 1 and y real"}},
		// x*z - y vanishes for every z at x = y = 0 (Lazard's evaluation).
		{"x*z > y", "x,y,z", []string{"x < 0 and y real and z < y/x", "x = 0 and y < 0 and z real", "x > 0 and y real and z > y/x"}},
		{"x^2+y^2+z^2 < 1", "x,y,z", []string{
			"-1 < x < 1 and -sqrt(1 - x^2) < y < sqrt(1 - x^2) and -sqrt(1 - x^2 - y^2) < z < sqrt(1 - x^2 - y^2)"}},
	} {
		got, err := SolveInequalitiesInSeveralUnknowns(strings.Split(c.conditions, "; "), strings.Split(c.unknowns, ","))
		if err != nil || !slices.Equal(got, c.want) {
			t.Errorf("%s: %q, %v, want %q", c.conditions, got, err, c.want)
		}
	}
}

// cadTestOrder compares two values, with an allowance for rounding.
func cadTestOrder(a, b float64) int {
	switch {
	case a < b-1e-9:
		return -1
	case a > b+1e-9:
		return 1
	}
	return 0
}

func cadTestCompare(sign string, order int) bool {
	switch sign {
	case "<":
		return order < 0
	case "<=":
		return order <= 0
	case ">":
		return order > 0
	case ">=":
		return order >= 0
	case "!=":
		return order != 0
	}
	return order == 0
}

// cadTestInside evaluates a conjunction such as "0 < x < 1 and y > x" at a point, from left to right.
func cadTestInside(t *testing.T, solution string, at map[string]complex128) bool {
	for _, part := range strings.Split(solution, " and ") {
		if strings.HasSuffix(part, " real") {
			continue
		}
		var values []float64
		var signs []string
		start, words := 0, strings.Fields(part)
		take := func(end int) {
			v, ok := systemValue(strings.Join(words[start:end], " "), at)
			if !ok {
				t.Fatalf("%s: %q has no value at %v", solution, strings.Join(words[start:end], " "), at)
			}
			if imag(v) > 1e-9 || imag(v) < -1e-9 {
				t.Fatalf("%s: %q is not real at %v", solution, part, at)
			}
			values = append(values, real(v))
		}
		for i, word := range words {
			if slices.Contains([]string{"<", "<=", ">", ">=", "="}, word) {
				take(i)
				signs, start = append(signs, word), i+1
			}
		}
		take(len(words))
		for i, sign := range signs {
			if !cadTestCompare(sign, cadTestOrder(values[i], values[i+1])) {
				return false
			}
		}
	}
	return true
}

// Every point of a grid lies in the solution exactly when the conditions hold there, put in as they are written.
func TestSolveInequalitiesInSeveralUnknownsOnAGrid(t *testing.T) {
	type comparison [3]string
	for _, c := range []struct {
		unknowns    string
		comparisons []comparison
	}{
		{"x,y", []comparison{{"x^2+y^2", "<=", "1"}, {"x*y", ">", "0"}}},
		{"x,y", []comparison{{"x^2-y^2", ">=", "1"}}},
		{"x,y", []comparison{{"(x-y)*(x+y-1)", "<=", "0"}}},
		{"x,y", []comparison{{"x*y^2+y", ">", "x"}}},
		{"x,y", []comparison{{"x^2+x*y+y^2", "<", "3"}, {"y", "!=", "x"}}},
		{"x,y", []comparison{{"1/(x^2+y^2-1)", ">", "0"}, {"x^2+y^2", "<=", "2"}}},
		{"x,y", []comparison{{"x^2", "<=", "2"}, {"y^2", "=", "x^2"}}},
		{"x,y", []comparison{{"y^3", ">=", "x"}, {"x", ">", "-1"}}},
		{"x,y", []comparison{{"(x^2-2)*y", ">=", "1"}}},
		{"x,y,z", []comparison{{"x+y+z", "<=", "1"}, {"x", ">=", "0"}, {"y", ">=", "0"}, {"z", ">=", "0"}}},
		{"x,y,z", []comparison{{"x^2+y^2", "<", "z"}}},
		{"x,y,z", []comparison{{"x*y*z", ">=", "1"}}},
		{"x,y,z", []comparison{{"z^2", "=", "x*y"}, {"x+y", ">", "0"}}},
	} {
		var conditions []string
		for _, part := range c.comparisons {
			conditions = append(conditions, strings.Join(part[:], " "))
		}
		unknowns := strings.Split(c.unknowns, ",")
		solutions, err := SolveInequalitiesInSeveralUnknowns(conditions, unknowns)
		if err != nil {
			t.Errorf("%q: %v", conditions, err)
			continue
		}
		steps := int64(8) // from -2 to 2
		if len(unknowns) == 3 {
			steps = 4
		}
		total := 1
		for range unknowns {
			total *= int(steps) + 1
		}
		for n := 0; n < total; n++ {
			exact, at := map[string]*big.Rat{}, map[string]complex128{}
			for i, rest := 0, int64(n); i < len(unknowns); i++ {
				q := big.NewRat(4*(rest%(steps+1))-2*steps, steps)
				value, _ := q.Float64()
				exact[unknowns[i]], at[unknowns[i]] = q, complex(value, 0)
				rest /= steps + 1
			}
			want := true
			for _, part := range c.comparisons {
				left, _ := parseStandaloneExpr(part[0])
				right, _ := parseStandaloneExpr(part[2])
				l, err1 := sumEvalExact(left, exact)
				r, err2 := sumEvalExact(right, exact)
				want = want && err1 == nil && err2 == nil && cadTestCompare(part[1], l.Cmp(r))
			}
			count := 0
			for _, solution := range solutions {
				if cadTestInside(t, solution, at) {
					count++
				}
			}
			if want != (count > 0) { // closed pieces may share a boundary point
				t.Errorf("%q: %v lies in %d pieces of %q, and the conditions hold: %v", conditions, at, count, solutions, want)
				break
			}
		}
	}
}

func TestSolveInequalitiesInSeveralUnknownsDeclines(t *testing.T) {
	for _, c := range []struct{ condition, unknowns, why string }{
		{"a*x+y > 1", "x,y", "also has a"},
		{"sin(x) > y", "x,y", "quotients of polynomials"},
		{"y^5-y > x", "x,y", "not written with roots"},
		{"x+y > 0", "x,x", "given twice"},
		{"x+y > 0", "x,y,z,w", "up to 3 unknowns"},
	} {
		got, err := SolveInequalitiesInSeveralUnknowns([]string{c.condition}, strings.Split(c.unknowns, ","))
		if !IsDeclined(err) || !strings.Contains(err.Error(), c.why) {
			t.Errorf("%s: %q, %v, want it declined with %q", c.condition, got, err, c.why)
		}
	}
}

func TestCadNumbers(t *testing.T) {
	// sqrt(2)*sqrt(3) - sqrt(6) is 0, and with 2.4494897 in place of sqrt(6) it is not.
	root := func(n int64) *cadNumber {
		return cadRealRoots([]*big.Rat{big.NewRat(-n, 1), new(big.Rat), big.NewRat(1, 1)})[1]
	}
	product := cadSymbol(0).times(cadSymbol(1))
	point := []*cadNumber{root(2), root(3), root(6)}
	if s := cadSign(product.plus(cadSymbol(2), big.NewRat(-1, 1)), point); s != 0 {
		t.Errorf("sqrt(2)*sqrt(3) - sqrt(6) has the sign %d", s)
	}
	if s := cadSign(product.plus(cadConstant(big.NewRat(24494897, 10000000)), big.NewRat(-1, 1)), point); s != 1 {
		t.Errorf("sqrt(2)*sqrt(3) - 2.4494897 has the sign %d", s)
	}
	source := rand.New(rand.NewSource(1))
	for i := 0; i < 300; i++ {
		a := big.NewRat(source.Int63n(200)-100, source.Int63n(30)+1)
		b := new(big.Rat).Add(a, big.NewRat(source.Int63n(50)+1, source.Int63n(900)+1))
		if q := cadBetween(a, b); q.Cmp(a) <= 0 || q.Cmp(b) >= 0 {
			t.Fatalf("%s does not lie between %s and %s", q, a, b)
		}
	}
}
