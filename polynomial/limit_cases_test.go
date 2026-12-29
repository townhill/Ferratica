package polynomial

import (
	"fmt"
	"math"
	"strings"
	"testing"
	"time"
)

// limitCasesText is the cases as "condition: result; ...", with "; more" when they do not cover everything.
func limitCasesText(t *testing.T, expr, variable, point string, until time.Time) string {
	t.Helper()
	_, err := LimitString(expr, variable, point, "")
	if err == nil {
		t.Errorf("the limit of %s needs no condition", expr)
		return ""
	}
	var parts []string
	if !LimitCases(expr, variable, point, "", err, until, func(c LimitCase) { parts = append(parts, c.Condition+": "+c.Result) }) {
		parts = append(parts, "more")
	}
	return strings.Join(parts, "; ")
}

func TestLimitCases(t *testing.T) {
	for _, c := range [][4]string{
		{"(1+k)*(-1+x)/1000", "k", "oo", "x > 1: Infinity; x < 1: -Infinity; x = 1: 0"},
		{"a*x", "x", "oo", "a > 0: Infinity; a < 0: -Infinity; a = 0: 0"},
		{"a*x", "x", "-oo", "a > 0: -Infinity; a < 0: Infinity; a = 0: 0"},
		{"exp(a*x)", "x", "oo", "a > 0: Infinity; a < 0: 0; a = 0: 1"},
		{"x^a", "x", "oo", "a > 0: Infinity; a < 0: 0; a = 0: 1"},
		{"a*x+b*x^2", "x", "oo", "b > 0: Infinity; b < 0: -Infinity; b = 0 and a > 0: Infinity; b = 0 and a < 0: -Infinity; b = 0 and a = 0: 0"},
		{"abs(a)*x", "x", "oo", "a != 0: Infinity; a = 0: 0"},
		{"(a-b)*x", "x", "oo", "b > a: -Infinity; b < a: Infinity; b = a: 0"},
		{"(a^2-1)*x", "x", "oo", "a^2 > 1: Infinity; a^2 < 1: -Infinity; a^2 = 1: 0"},
		{"a*b*x", "x", "oo", "a*b > 0: Infinity; a*b < 0: -Infinity; a*b = 0: 0"},
		// a^2 = 1 and a*b = 0 give no symbol a value, and the limit needs one; their factors give it.
		{"(a^2-1)*x+(a-1)*sqrt(x)", "x", "oo", "a^2 > 1: Infinity; a^2 < 1: -Infinity; a = -1: -Infinity; a = 1: 0"},
		{"a*b*x^2+a*x", "x", "oo", "a*b > 0: Infinity; a*b < 0: -Infinity; a = 0: 0; b = 0 and a > 0: Infinity; b = 0 and a < 0: -Infinity; b = 0 and a = 0: 0"},
		// sqrt(a)*x is not real for a < 0, and no infinity is its limit.
		{"sqrt(a*x^2+1)", "x", "oo", "a > 0: Infinity; a = 0: 1; more"},
		// No condition is known.
		{"a/x", "x", "0", "more"},
	} {
		if got := limitCasesText(t, c[0], c[1], c[2], time.Time{}); got != c[3] {
			t.Errorf("%s as %s -> %s:\n got %s\nwant %s", c[0], c[1], c[2], got, c[3])
		}
	}
}

// The assumptions in force hold in every case, are not repeated, and are in force again afterwards.
func TestLimitCasesUnderAssumptions(t *testing.T) {
	defer ClearAssumptions()
	for _, c := range [][3]string{
		{"a*x", "a >= 0", "a > 0: Infinity; a = 0: 0"},
		{"a*x+b*x^2", "b = 0", "a > 0: Infinity; a < 0: -Infinity; a = 0: 0"},
		{"a*x+b*x^2", "b < 1", "b > 0: Infinity; b < 0: -Infinity; b = 0 and a > 0: Infinity; b = 0 and a < 0: -Infinity; b = 0 and a = 0: 0"},
	} {
		ClearAssumptions()
		if _, err := AssumeStatement(c[1]); err != nil {
			t.Fatal(err)
		}
		before := AssumptionsString()
		if got := limitCasesText(t, c[0], "x", "oo", time.Time{}); got != c[2] {
			t.Errorf("%s for %s: got %s, want %s", c[0], c[1], got, c[2])
		}
		if after := AssumptionsString(); after != before {
			t.Errorf("the assumptions were %s and are %s", before, after)
		}
	}
	ClearAssumptions()
	if got := limitCasesText(t, "a*x", "x", "oo", time.Now().Add(-time.Second)); got != "more" {
		t.Errorf("after the time: %s", got)
	}
}

// At sample values of the symbols, the case that applies has the limit of the function: its value far out, against its result.
func TestLimitCasesNumerically(t *testing.T) {
	values := []float64{-2, -1, -0.5, 0, 0.5, 1, 2}
	for _, expr := range []string{"a*x+b*x^2+3", "(a-1)*x+b", "exp(a*x)+b", "(a-b)*x^2+a*x", "(a*x+1)*exp(b*x)", "(a^2-b^2)*x", "(2*a+b)*x/5+a", "x^a+b"} {
		_, err := LimitString(expr, "x", "oo")
		var cases []LimitCase
		if !LimitCases(expr, "x", "oo", "", err, time.Time{}, func(c LimitCase) { cases = append(cases, c) }) {
			t.Errorf("the cases of %s do not cover everything: %v", expr, cases)
		}
		for _, a := range values {
			for _, b := range values {
				point := map[string]complex128{"a": complex(a, 0), "b": complex(b, 0)}
				applied := 0
				for _, c := range cases {
					holds := true
					for _, part := range strings.Split(c.Condition, " and ") {
						sides, ops := splitComparisons(part)
						left, _ := systemValue(sides[0], point)
						right, _ := systemValue(sides[1], point)
						holds = holds && numberCompares(real(left), ops[0], real(right))
					}
					if !holds {
						continue
					}
					applied++
					far := map[string]complex128{"a": point["a"], "b": point["b"], "x": 300}
					if strings.HasPrefix(expr, "x^a") {
						far["x"] = 1e80
					}
					value, ok := systemValue(expr, far)
					if !ok {
						t.Fatalf("%s has no value at %v", expr, far)
					}
					switch c.Result {
					case "Infinity":
						ok = real(value) > 25
					case "-Infinity":
						ok = real(value) < -25
					default:
						want, known := systemValue(c.Result, point)
						ok = known && math.Abs(real(value)-real(want)) < 1e-6
					}
					if !ok {
						t.Errorf("%s at %v is %v, and the case %s gives %s", expr, far, value, c.Condition, c.Result)
					}
				}
				if applied == 0 {
					t.Errorf("no case of %s applies at %v: %v", expr, fmt.Sprint(point), cases)
				}
			}
		}
	}
}
