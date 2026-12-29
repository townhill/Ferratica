package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

// A root of a perfect power is a locally constant multiple of the base, and the constant changes at the zero of the base.
// The answers below read ((x+c)^n)^(1/n) as x+c. They were shipped when -c lies outside the fixed samples of the refuter.

// requireNoWrongAnswer integrates expr and compares D(answer) with it on every interval between the zeros of the factors. It
// reports whether there is an answer.
func requireNoWrongAnswer(t *testing.T, expr string, factors, params []string, bindings ...map[string]complex128) bool {
	t.Helper()
	out := g9bqrIntegrateWithParams(t, expr, params)
	if out.Status == IntegrationStatusNonElementary {
		t.Errorf("%s: %s", expr, out.Formatted)
	}
	if outcomeHasNoAntiderivative(out) {
		return false
	}
	if bindings == nil {
		bindings = []map[string]complex128{nil}
	}
	for _, binding := range bindings {
		checkBetweenRealRoots(t, expr, out.Formatted, factors, binding)
	}
	return true
}

func TestRootOfAPerfectPowerIsRightOnBothSidesOfItsKink(t *testing.T) {
	for _, shift := range []string{"x+7", "x+20", "x+100", "x-20", "x+3"} {
		for n := 3; n <= 5; n++ {
			root := fmt.Sprintf("((%s)^%d)^(1/%d)", shift, n, n)
			// An answer with the locally constant factor root/(x+c) exists for these and is found.
			for _, form := range []string{"R", "x+R", "x*R", "exp(x)*R", "R/x", "1/R", "log(1+R)"} {
				expr := strings.ReplaceAll(form, "R", root)
				if !requireNoWrongAnswer(t, expr, []string{shift}, nil) {
					t.Errorf("%s: no answer", expr)
				}
			}
			for _, form := range []string{"1/(x+R)", "1/(1+R)", "1/(2*x+R)", "atan(R)", "1/(x^3+1+R)", "1/(1+x^2+R)", "sqrt(1+R)"} {
				requireNoWrongAnswer(t, strings.ReplaceAll(form, "R", root), []string{shift}, nil)
			}
		}
	}
}

func TestRootOfAPerfectPowerWithAParameterInTheShift(t *testing.T) {
	bindings := []map[string]complex128{{"c": 2.3}, {"c": -1.3}, {"c": 31.7}}
	for n := 3; n <= 5; n++ {
		for _, shift := range []string{"x+c+10", "x+c-10", "x+9*c", "x+c"} {
			root := fmt.Sprintf("((%s)^%d)^(1/%d)", shift, n, n)
			for _, form := range []string{"R", "x+R", "1/(x+R)", "1/(1+R)", "log(1+R)"} {
				requireNoWrongAnswer(t, strings.ReplaceAll(form, "R", root), []string{shift}, []string{"c"}, bindings...)
			}
		}
	}
}

func TestRootsOfOtherRadicandsWithARepeatedFactor(t *testing.T) {
	for _, c := range []struct {
		expr    string
		factors []string
	}{
		{"1/(x-(8*(x+7)^3)^(1/3))", []string{"x+7"}},
		{"1/(1+(-(x-20)^3)^(1/3))", []string{"x-20"}},
		{"((x+20)^3)^(2/3)", []string{"x+20"}},
		{"((x+20)^4)^(-3/4)", []string{"x+20"}},
		{"(1/(x+20)^3)^(1/3)", []string{"x+20"}},
		{"1/((x+20)^2)^(1/3)", []string{"x+20"}},
		{"sqrt(sqrt((x+20)^4))", []string{"x+20"}},
		{"sqrt(x+7)*((x+7)^4)^(1/4)", []string{"x+7"}},
		{"((x+7)^4)^(1/4)*((x+7)^3)^(1/3)", []string{"x+7"}},
		{"(x+20)^(2/3)*((x+20)^4)^(1/3)", []string{"x+20"}},
		{"((x+7)^3*(x+30)^3)^(1/3)", []string{"x+7", "x+30"}},
		{"((x+7)^3/(x+30)^3)^(1/3)", []string{"x+7", "x+30"}},
		{"((x+7)^4*(x+71/10)^4)^(1/4)", []string{"x+7", "x+71/10"}},
		{"(x^3+21*x^2+147*x+343)^(1/3)", []string{"x+7"}},
		{"x+(x^4+28*x^3+294*x^2+1372*x+2401)^(1/4)", []string{"x+7"}}, // no sign change of the radicand
		{"1/(1+(x^4+28*x^3+294*x^2+1372*x+2401)^(1/4))", []string{"x+7"}},
		{"((x+5000)^4)^(1/4)", []string{"x+5000"}},
	} {
		requireNoWrongAnswer(t, c.expr, c.factors, nil)
	}
}

// The refuter itself, on answers that are right and wrong beyond the kink.
func TestRefutedBetweenTheZerosOfARadicand(t *testing.T) {
	for _, c := range []struct {
		expr, answer string
		wrong        bool
	}{
		{"1/(x+((x+7)^4)^(1/4))", "(1/2)*log(x+7/2)", true},
		{"x+((x+7)^3)^(1/3)", "x^2+7*x", true},
		{"((x+c+10)^5)^(1/5)", "x^2/2+(c+10)*x", true},
		{"x+(x^4+28*x^3+294*x^2+1372*x+2401)^(1/4)", "x^2+7*x", true},
		{"((x+7)^4*(x+71/10)^4)^(1/4)", "x^3/3+(141/20)*x^2+(497/10)*x", true}, // wrong between -7.1 and -7 only
		{"exp(x)*((x+800)^3)^(1/3)", "(x+799)*exp(x)", true},
		{"1/(1+x^2+((x+100)^3)^(1/3))", "2/sqrt(403)*arctan((2*x+1)/sqrt(403))", true}, // wrong by 0.2 percent
		{"1/(1+x^2+((x+20)^4)^(1/4))", "Σ_{z: 83*z^2 + 1 = 0} z*log(x + 1/2 + 83*z/2)", true},
		{"((x+7)^3)^(1/3)", "((x+7)^3)^(1/3)/(x+7)*(x^2/2+7*x)", false},
		{"((x+c+10)^5)^(1/5)", "((x+c+10)^5)^(1/5)*(x+c+10)/2", false},
		{"((x+20)^6)^(1/3)", "(x+20)^3/3", false},
		{"sqrt((x+20)^4)", "(x+20)^3/3", false},
		{"((x+20)^3*(x+2))^(1/3)*0+x", "x^2/2", false},
		{"((x+7)^3)^(1/3)*sign(x+7)", "((x+7)^3)^(1/3)*abs(x+7)/2", false},
	} {
		refuted, detail := preExactIndependentRefutation(c.expr, c.answer, "x", nil)
		if refuted != c.wrong {
			t.Errorf("%s, %s: refuted=%v (%s), want %v", c.expr, c.answer, refuted, detail, c.wrong)
		}
	}
}

// The zeros of a polynomial above maxKinkRadicandDegree are not sought, however it is spelled. The search on degree 20000 would
// take minutes.
func TestZerosOfRadicandsAboveTheDegreeCap(t *testing.T) {
	for _, c := range []struct {
		expr      string
		intervals int
	}{
		{"sqrt(x^20000+1)", 0},
		{"sqrt((x^20000-1)*(x+1))", 0},
		{"sqrt(x^20000-1)*((x+7)^3)^(1/3)", 2},
		{"sqrt((x^20000-1)^3)*((x+7)^3)^(1/3)", 2},
		{"sqrt(1/(x^49-2)+1)*((x+7)^3)^(1/3)", 2},
		{"sqrt(1/(x^3-2)+1)*((x+7)^3)^(1/3)", 4}, // a rational radicand within the cap
		{"sqrt(x^47-2)*((x+7)^3)^(1/3)", 3},
	} {
		if got := len(radicandKinkIntervals(parse55txl(t, c.expr), "x", nil)); got != c.intervals {
			t.Errorf("%s: %d intervals, want %d", c.expr, got, c.intervals)
		}
	}
}

func TestZerosOfRadicandsWithARepeatedFactor(t *testing.T) {
	for _, c := range []struct {
		expr      string
		intervals int
	}{
		{"((x+7)^3)^(1/3)", 2},
		{"exp(x)/(1+cbrt((x-400)^3))", 2},
		{"((x+7)^4*(x+71/10)^4)^(1/4)", 3},
		{"((x+7)^3*(x-2))^(1/3)", 3},
		{"(x^4+28*x^3+294*x^2+1372*x+2401)^(1/4)", 2},
		{"((x^2-2)^4)^(1/4)+((x+7)^3)^(1/3)", 4},
		{"sqrt(sqrt((x+20)^4))", 2},
		{"((a*x+b)^3)^(1/3)", 2},
		{"((x^2+1)^3)^(1/3)", 0}, // no real zero
		{"(x+20)^(1/3)+sqrt(x^2-400)", 0},
		{"(x+20)^3+log((x+7)^2)", 0},
	} {
		if got := len(radicandKinkIntervals(parse55txl(t, c.expr), "x", map[string]complex128{"a": 2.3, "b": 37})); got != c.intervals {
			t.Errorf("%s: %d intervals, want %d", c.expr, got, c.intervals)
		}
	}
}
