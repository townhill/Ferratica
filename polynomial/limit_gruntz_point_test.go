package polynomial

import (
	"math/big"
	"testing"

	"ferratica/ast"
)

// limitSides are the two-sided limit at a point and the limits from the left and from the right, the
// last two as the limit command asks for them. "" is a decline.
type limitSides struct{ expr, point, both, left, right string }

func checkLimitSides(t *testing.T, cases []limitSides) {
	t.Helper()
	for _, c := range cases {
		for _, side := range []struct{ dir, want string }{{"", c.both}, {"left", c.left}, {"right", c.right}} {
			got, err := "", error(nil)
			if side.dir == "" {
				got, err = LimitString(c.expr, "x", c.point)
			} else {
				got, err = LimitStringNoSeriesFallback(c.expr, "x", c.point, side.dir)
			}
			if side.want == "" {
				if err == nil {
					t.Errorf("limit of %s at %s %s: %q, want a decline", c.expr, c.point, side.dir, got)
				}
				continue
			}
			if err != nil || got != side.want && !sameLimitValue(got, side.want) {
				t.Errorf("limit of %s at %s %s: %q, %v, want %q", c.expr, c.point, side.dir, got, err, side.want)
			}
		}
	}
}

// Limits at a point that Gruntz's algorithm finds with x = p + 1/s and x = p - 1/s.
func TestLimitGruntzAtPoint(t *testing.T) {
	const none = limitDoesNotExist
	checkLimitSides(t, []limitSides{
		{"1/(1+e^(1/x))", "0", none, "1", "0"},
		{"e^(1/x)/(1+e^(1/x))", "0", none, "0", "1"},
		{"atan(1/x)", "0", none, "-pi/2", "pi/2"},
		{"tanh(1/x)", "0", none, "-1", "1"},
		{"x*atan(1/x)", "0", "0", "0", "0"},
		{"atan(1/x^2)", "0", "pi/2", "pi/2", "pi/2"},
		{"atan(1/x)^2", "0", "pi^2/4", "pi^2/4", "pi^2/4"},
		{"(e-(1+x)^(1/x))/x", "0", "e/2", "e/2", "e/2"},
		{"(e^(log(1+x)/x)-e)/x", "0", "-e/2", "-e/2", "-e/2"},
		{"((1+x)^(1/x)-e+e*x/2)/x^2", "0", "11*e/24", "11*e/24", "11*e/24"},
		{"1/(1+e^(1/(x-1)))", "1", none, "1", "0"},
		// The same at other points, and other functions with a jump.
		{"atan(1/(x-pi))", "pi", none, "-pi/2", "pi/2"},
		{"atan(1/(x+2))", "-2", none, "-pi/2", "pi/2"},
		{"atan(1/(x^2-2))", "sqrt(2)", none, "-pi/2", "pi/2"},
		{"erf(1/x)", "0", none, "-1", "1"},
		{"2^(1/x)/(3+2^(1/x))", "0", none, "0", "1"},
		{"exp(exp(1/x))/exp(exp(1/x+x))", "0", none, "1", "0"},
	})
}

// The left side of these is not real, or not found: nothing is claimed for it, and the right side does
// not stand for both.
func TestLimitGruntzAtPointFromOneSide(t *testing.T) {
	checkLimitSides(t, []limitSides{
		{"(x^x-1)/(x*log(x))", "0", "", "", "1"},
		{"log(x)*atan(1/x)", "0", "", "", "-Infinity"},
		{"sqrt(x)*atan(1/x)", "0", "", "", "0"},
		{"gamma(1/x)", "0", "", "", "Infinity"},
	})
}

// Functions that oscillate, are unknown, or need the sign of a parameter.
func TestLimitGruntzAtPointDeclines(t *testing.T) {
	checkLimitSides(t, []limitSides{
		{"1/(2+sin(1/x))", "0", "", "", ""},
		{"atan(1/x)*sin(1/x)", "0", "", "", ""},
		{"x*tan(1/x)", "0", "", "", ""},
		{"f(x)/x", "0", "", "", ""},
		{"atan(a/x)", "0", "", "", ""},
	})
}

// Limits that other rules find keep their answers.
func TestLimitGruntzAtPointKeepsAnswers(t *testing.T) {
	for _, c := range []struct{ expr, want string }{
		{"e^(1/x)", limitDoesNotExist}, {"e^(-1/x^2)", "0"}, {"sin(1/x)", limitDoesNotExist}, {"x*sin(1/x)", "0"},
		{"abs(x)/x", limitDoesNotExist}, {"(cos(x))^(1/x^2)", "exp(-1/2)"}, {"(1+x)^(1/x)", "exp(1)"}, {"x*log(x)", "0"},
	} {
		if got, err := LimitString(c.expr, "x", "0"); err != nil || got != c.want {
			t.Errorf("limit of %s: %q, %v, want %q", c.expr, got, err, c.want)
		}
	}
}

// Two sides that are found but not proved equal or different give no answer.
func TestLimitGruntzAtPointNeedsProof(t *testing.T) {
	parsed, err := parseStandaloneExpr("a*sign(x)")
	if err != nil {
		t.Fatal(err)
	}
	zero := ast.NewNumberLiteral(new(big.Rat))
	for _, dir := range []string{"+", "-"} {
		if _, err := limitByGruntzAt(parsed, zero, "x", dir); err != nil {
			t.Fatalf("side %s: %v", dir, err)
		}
	}
	if got, err := limitByGruntzAt(parsed, zero, "x", ""); err == nil {
		t.Errorf("limit of a*sign(x): %q, but a may be 0", got)
	}
}
