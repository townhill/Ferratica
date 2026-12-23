package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// solveAssuming is solve with --assume.
func solveAssuming(t *testing.T, equation, variable string, statements ...string) *SolveResult {
	t.Helper()
	ClearAssumptions()
	defer ClearAssumptions()
	var stated []string
	for _, s := range statements {
		read, err := AssumeStatements(s)
		if err != nil {
			t.Fatalf("%s: %v", s, err)
		}
		stated = append(stated, read...)
	}
	ForgetAssumptions(variable)
	res, err := SolveEquationString(equation, variable)
	if err != nil {
		t.Fatalf("%s: %v", equation, err)
	}
	ForgetAssumptions(res.Parameters...)
	res.Assume(variable, stated)
	return res
}

func TestSolveUnderAssumptionsAboutTheUnknown(t *testing.T) {
	for _, tc := range []struct{ equation, assume, want string }{
		{"x^2 = 4", "x > 0", "2"},
		{"x^2 = 4", "x > 5", ""},
		{"x^2 = 4", "x >= 2", "2"},
		{"x^2 = 4", "x > 2", ""},
		{"x^2 = 4", "x != 2", "-2"},
		{"x^2 = 4", "x integer", "-2; 2"},
		{"x^2 = 4", "x negative", "-2"},
		{"x^2 = 4", "y > 0", "-2; 2"},
		{"x^2 = 4", "x > a", "-2 [a < -2]; 2 [a < 2]"},
		{"x^2 = 2", "x integer", ""},
		{"x^2 = 2", "x > sqrt(2)", ""},
		{"x^2 = 2", "x >= sqrt(2)", "sqrt(2)"},
		{"x^4 = 1", "x real", "-1; 1"},
		{"x^4 = 1", "x < 5", "-1; 1"}, // an order compares real numbers
		{"x^2 = -1", "x > 0", ""},
		{"exp(x) = 2", "x real", "log(2)"},
		{"exp(x) = 2", "x < 0", ""},
		{"sin(x) = 0", "x > 0", "2*n*pi [n >= 1]; 2*n*pi + pi [n >= 0]"},
		{"sin(x) = 0", "0 < x < 7", "pi; 2*pi"},
		{"sin(x) = 0", "0 <= x and x <= 2*pi", "0; pi; 2*pi"},
		{"sin(x) = 0", "0 < x < 3", ""},
	} {
		res := solveAssuming(t, tc.equation, "x", tc.assume)
		var got []string
		for i, s := range res.Solutions {
			if res.Conditions[i] != "" {
				s += " [" + res.Conditions[i] + "]"
			}
			got = append(got, s)
		}
		if text := strings.Join(got, "; "); text != tc.want {
			t.Errorf("%s under %s: %s, want %s", tc.equation, tc.assume, text, tc.want)
		}
	}
}

// Every assumption counts, however many there are.
func TestSolveUnderManyAssumptions(t *testing.T) {
	bounds := make([]string, 120)
	for i := range bounds {
		bounds[i] = fmt.Sprintf("x < %d", 1000-i)
	}
	many := strings.Join(bounds, " and ")
	for _, tc := range []struct{ equation, last, want string }{
		{"x^2 = 4", "x < 0", "-2"},
		{"x^2 = 4", "x < -5", ""},
		{"x^2 = 4", "x < a", "-2 [a > -2]; 2 [a > 2]"},
		{"x^4 = 1", "x > 0", "1"},
		{"sin(x) = 0", "0 < x < 7", "pi; 2*pi"},
	} {
		res := solveAssuming(t, tc.equation, "x", many+" and "+tc.last)
		var got []string
		for i, s := range res.Solutions {
			if res.Conditions[i] != "" {
				s += " [" + res.Conditions[i] + "]"
			}
			got = append(got, s)
		}
		if text := strings.Join(got, "; "); text != tc.want {
			t.Errorf("%s with %s last: %s, want %s", tc.equation, tc.last, text, tc.want)
		}
	}
}

// Of every member of every family, and for several values of the other symbols, the assumption holds at the
// number exactly when the solution is listed and its conditions hold.
func TestSolveUnderAssumptionsAgainstNumbers(t *testing.T) {
	for _, tc := range []struct{ equation, assume string }{
		{"sin(x) = 1/2", "x > 0"}, {"sin(x) = 1/2", "x < 1"}, {"sin(x) = 1/2", "-20 < x < 200"},
		{"cos(3*x) = 1/3", "x >= 1"}, {"cos(x) = 0", "0 < x < 30"}, {"tan(x) = 1", "x <= -2"},
		{"tan(x^2) = 1", "x > 1"}, {"sin(-2*x+1) = 1/4", "x > 3"}, {"x^2 = a", "x > 1"}, {"x^2 = a^2", "x > 2"},
		{"exp(x) = a", "x > 1"}, {"abs(x-1) = a", "x > 1/2"}, {"x^2-3*a*x+2*a^2 = 0", "x < 2"},
	} {
		number := func(x float64) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).SetFloat64(x)) }
		all := solveAssuming(t, tc.equation, "x")
		some := solveAssuming(t, tc.equation, "x", tc.assume)
		for _, a := range []float64{-2.3, 0.4, 1.7, 3.9} {
			list := func(res *SolveResult, keep func(float64) bool) map[int64]bool {
				out := map[int64]bool{}
				for i, s := range res.Solutions {
					for n := -40; n <= 40; n++ {
						at := map[string]ast.Expr{"a": number(a), "n": number(float64(n))}
						value := func(text string) (float64, error) {
							e, err := parseStandaloneExpr(text)
							if err != nil {
								return 0, err
							}
							for name, v := range at {
								e = substituteSymbolAST(e, name, v)
							}
							return NumericRealConstantString(ast.Format(e))
						}
						x, err := value(s)
						if err != nil || !keep(x) {
							continue
						}
						holds := true
						if res.Conditions != nil && res.Conditions[i] != "" {
							for _, c := range splitConditions(res.Conditions[i]) {
								sides, ops := splitComparisons(c)
								l, errL := value(sides[0])
								r, errR := value(sides[1])
								holds = holds && errL == nil && errR == nil && numberCompares(l, ops[0], r)
							}
						}
						if holds {
							out[int64(math.Round(x*1e6))] = true
						}
					}
				}
				return out
			}
			window := func(x float64) bool { return math.Abs(x) < 12 }
			sides, ops := splitComparisons(tc.assume)
			want := list(all, func(x float64) bool {
				if !window(x) {
					return false
				}
				for i, op := range ops {
					side := func(text string) float64 {
						if text = strings.TrimSpace(text); text == "x" {
							return x
						}
						v, err := NumericRealConstantString(text)
						if err != nil {
							t.Fatal(err)
						}
						return v
					}
					if !numberCompares(side(sides[i]), op, side(sides[i+1])) {
						return false
					}
				}
				return true
			})
			got := list(some, window)
			for x := range want {
				if !got[x] {
					t.Errorf("%s under %s, a = %g: %g is missing from %v %v", tc.equation, tc.assume, a, float64(x)/1e6, some.Solutions, some.Conditions)
				}
			}
			for x := range got {
				if !want[x] {
					t.Errorf("%s under %s, a = %g: %g is excluded, in %v %v", tc.equation, tc.assume, a, float64(x)/1e6, some.Solutions, some.Conditions)
				}
			}
		}
	}
}

func numberCompares(a float64, op string, b float64) bool {
	switch op {
	case "<":
		return a < b
	case "<=":
		return a <= b
	case ">":
		return a > b
	case ">=":
		return a >= b
	case "!=":
		return a != b
	}
	return a == b
}

func TestAssumeStatementsWords(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	for _, tc := range []struct{ statement, want string }{
		{"x > 0 and y > 0", "x > 0; y > 0"},
		{"x > 0 AND y > 0 and n integer", "x > 0; y > 0; n integer"},
		{"(x > 0) && ((y < 3))", "x > 0; y < 3"},
		{"0 < x < 1 and band > 2", "0 < x < 1; band > 2"},
		{"(x+1)*(y+1) > 0", "(x+1)*(y+1) > 0"},
	} {
		ClearAssumptions()
		read, err := AssumeStatements(tc.statement)
		if got := strings.Join(read, "; "); err != nil || got != tc.want {
			t.Errorf("%s: %q, %v, want %q", tc.statement, got, err, tc.want)
		}
	}
	for _, bad := range []string{"x > 0 or y", "x > 0 or y > 0", "not x > 0", "x > 0 and not y > 0", "x > 0 and",
		"and x > 0", "x > 0 and and y > 0", "(x > 0 and y > 0)", "x > 0 and x < 0", "x > 0 and y banana"} {
		ClearAssumptions()
		if read, err := AssumeStatements(bad); err == nil || AssumptionsString() != "assumptions = none" {
			t.Errorf("%s: read as %q, leaving %s", bad, read, AssumptionsString())
		}
	}
}
