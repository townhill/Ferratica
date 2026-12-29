package polynomial

// Finite-point limits of abs and sign, and the standalone sqrt normalizer.
//
//   - Ferratica-w8caq: direct substitution returned the VALUE sign(0) = 0 for
//     sign(x) at 0 (the sides are 1 and -1), sign(x^2) at 0 (true limit 1), sign(x-1) at 1 and
//     sign(x)^2 at 0 (true limit 1); abs(x) at 5 and abs(x)*x at 5 ground through the Taylor
//     series fallback for minutes (it differentiates abs 16 times); abs(x-5) at 5 and abs(x)
//     at 0 were undetermined although both are 0 by continuity.
//   - Ferratica-jr29g (follow-up): normalizeStandaloneExpr rewrote sqrt(1/z) -> 1/sqrt(z)
//     and sqrt(p/q) -> sqrt(p)/sqrt(q), which are wrong when the radicand is a negative real
//     (Corless-Jeffrey p.32, Aslaksen test 3), so limit(sqrt(1/x), x, -1) was 1/sqrt(-1) = -i
//     for the true value +i. A zero-denominator constant also made the reciprocal trig builders
//     (cot, csc, sec) PANIC, which the same rewrite had been hiding for sqrt(cot x) at 0.
//
// Semantics (decided by the project): variables and parameters are REAL, functions take their
// principal complex values (sqrt(-1) = +i).

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/internal/loadbudget"
)

// w8caqLimit runs LimitString under a wall-clock bound that scales with the shard parallelism
// (internal/loadbudget). A bound hit is reported as such: the old behaviour for abs was a hang.
func w8caqLimit(t *testing.T, expr, variable, point string, dir ...string) (string, error) {
	t.Helper()
	type result struct {
		out string
		err error
		pan any
	}
	done := make(chan result, 1)
	go func() {
		defer func() {
			if r := recover(); r != nil {
				done <- result{pan: r}
			}
		}()
		out, err := LimitString(expr, variable, point, dir...)
		done <- result{out: out, err: err}
	}()
	select {
	case r := <-done:
		if r.pan != nil {
			t.Fatalf("LimitString(%q, %q, %q, %v) panicked: %v", expr, variable, point, dir, r.pan)
		}
		return r.out, r.err
	case <-time.After(loadbudget.Scale(10 * time.Second)):
		t.Fatalf("LimitString(%q, %q, %q, %v) did not finish within %v", expr, variable, point, dir, loadbudget.Scale(10*time.Second))
		return "", nil
	}
}

func Test578c_w8caq_AbsSignLimitsAtFinitePoints(t *testing.T) {
	cases := []struct {
		expr, point string
		dir         string
		want        string
	}{
		// The reported rows.
		{"sign(x)", "0", "", limitDoesNotExist},
		{"sign(x^2)", "0", "", "1"},
		{"sign(x-1)", "1", "", limitDoesNotExist},
		{"sign(x)^2", "0", "", "1"},
		{"abs(x)", "5", "", "5"},
		{"abs(x)", "-5", "", "5"},
		{"abs(x)*x", "5", "", "25"},
		{"abs(x-5)", "5", "", "0"},
		{"abs(x)", "0", "", "0"},
		{"abs(x)/x", "0", "", limitDoesNotExist},
		{"abs(x)/x", "0", "+", "1"},
		{"abs(x)/x", "0", "-", "-1"},
		{"abs(sign(x))", "0", "", "1"},
		{"sign(x^3-x)", "0", "", limitDoesNotExist},
		{"abs(x^2-4)/(x-2)", "2", "", limitDoesNotExist},
		{"(x-2)*sign(x-2)", "2", "", "0"},
		// Correct before the fix, and must stay.
		{"sign(x)", "5", "", "1"},
		{"x*sign(x)", "0", "", "0"},
		{"sign(x)*x^2", "0", "", "0"},
		{"abs(x)/x", "2", "", "1"},
		{"x^2", "5", "", "25"},
		// One-sided sign: the old value sgn(0) = 0 was wrong on both sides.
		{"sign(x)", "0", "+", "1"},
		{"sign(x)", "0", "-", "-1"},
		{"sign(1-x)", "1", "+", "-1"},
		{"sign(1-x)", "1", "-", "1"},
		{"abs(x^2-4)/(x-2)", "2", "+", "4"},
		{"abs(x^2-4)/(x-2)", "2", "-", "-4"},
	}
	for _, c := range cases {
		name := fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir)
		t.Run(name, func(t *testing.T) {
			var got string
			var err error
			if c.dir == "" {
				got, err = w8caqLimit(t, c.expr, "x", c.point)
			} else {
				got, err = w8caqLimit(t, c.expr, "x", c.point, c.dir)
			}
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s, %q): %v; want %q", c.expr, c.point, c.dir, err, c.want)
			}
			if got != c.want {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, want %q", c.expr, c.point, c.dir, got, c.want)
			}
		})
	}
}

// The general family: abs/sign of a rational function of x at a zero, a pole, a nonzero value, a
// zero of odd and of even order, a parametric point, nested calls, and calls inside other
// functions. The value of every row is derived by hand from the sign of the leading term.
func Test578c_w8caq_AbsSignLimitFamilies(t *testing.T) {
	cases := []struct {
		expr, point, dir string
		want             string
	}{
		{"abs(1/x)", "0", "", limitPositiveInfinity},
		{"abs(x^3)", "0", "", "0"},
		{"sign(-x)", "0", "", limitDoesNotExist},
		{"sign(x)*sign(x)", "0", "", "1"},
		{"sqrt(abs(x))", "0", "", "0"},
		{"sign(x-a)", "a", "", limitDoesNotExist},
		{"abs(x-a)", "a", "", "0"},
		{"sign(x^2-1)", "1", "", limitDoesNotExist},
		{"sign(x^2-1)", "-1", "", limitDoesNotExist},
		{"sign(x^2-1)", "0", "", "-1"},
		{"abs(x-1)/(x-1)", "1", "", limitDoesNotExist},
		{"abs(x)*sin(1/x)", "0", "", "0"},
		{"sign(x)*abs(x)", "0", "", "0"},
		{"abs(x)^2", "0", "", "0"},
		{"sign(x)/x", "0", "", limitPositiveInfinity},
		{"sign(x^3)/x^3", "0", "", limitPositiveInfinity},
		{"abs(x)/x^2", "0", "", limitPositiveInfinity},
		{"abs(x-1)*sign(x-1)", "1", "", "0"},
		{"1/abs(x)", "0", "", limitPositiveInfinity},
		{"1/sign(x)", "0", "", limitDoesNotExist},
		{"abs(x)", "1/2", "", "1/2"},
		{"sign(2*x-1)", "1/2", "", limitDoesNotExist},
		{"sign(x^2-1)", "-3", "", "1"},
		{"sign(1-x^2)", "3", "", "-1"},
		{"abs(x^2-9)", "3", "", "0"},
		{"abs(x^2-9)/(x-3)", "3", "+", "6"},
		{"abs(x^2-9)/(x-3)", "3", "-", "-6"},
		{"abs(x^2-9)/(x-3)", "3", "", limitDoesNotExist},
		{"abs(x^2-9)/(x-3)^2", "3", "", limitPositiveInfinity},
	}
	for _, c := range cases {
		name := fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir)
		t.Run(name, func(t *testing.T) {
			var got string
			var err error
			if c.dir == "" {
				got, err = w8caqLimit(t, c.expr, "x", c.point)
			} else {
				got, err = w8caqLimit(t, c.expr, "x", c.point, c.dir)
			}
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s, %q): %v; want %q", c.expr, c.point, c.dir, err, c.want)
			}
			if got != c.want {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, want %q", c.expr, c.point, c.dir, got, c.want)
			}
		})
	}
}

// A call whose argument is not a rational function of x, or whose sign cannot be decided, is
// left alone. The engine must then decline QUICKLY (no series grind through the kink) and must
// never answer with a wrong value: "unable" or the true value are the only acceptable results.
func Test578c_w8caq_UnresolvedAbsSignDeclinesQuicklyAndNeverLies(t *testing.T) {
	cases := []struct {
		expr, point string
		truth       []string // the only values the true limit allows; "" entry = decline
	}{
		{"abs(sin(x))", "1", []string{"sin(1)"}},
		{"abs(exp(x)-1)", "0", []string{"0"}},
		{"abs(a*x)", "2", []string{"2*abs(a)"}},
		{"abs(x)", "a", []string{"abs(a)"}},
		{"x^2*sign(sin(x))", "0", []string{"0"}},
		{"abs(x)+abs(sin(x))", "5", []string{"5-sin(5)"}}, // sin(5) < 0
		{"sign(abs(x))", "0", []string{"1"}},
		{"sign(sqrt(x^2))", "0", []string{"1"}},
		{"abs(sqrt(x^2))", "0", []string{"0"}},
	}
	for _, c := range cases {
		t.Run(c.expr+"@"+c.point, func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				if !strings.Contains(err.Error(), "unable to determine") {
					t.Fatalf("unexpected error %v", err)
				}
				return
			}
			// An answer is allowed only if it is the true value; compare numerically at the
			// real point so a spelling difference is not mistaken for a wrong value.
			for _, want := range c.truth {
				if w8caqSameConstant(t, got, want, c.point) {
					return
				}
			}
			t.Fatalf("LimitString(%q, x, %s) = %q, which is not the true limit %v", c.expr, c.point, got, c.truth)
		})
	}
}

// w8caqSameConstant compares two constant texts by principal-value evaluation, with a (a real
// parameter) read as 3 and x as the limit point.
func w8caqSameConstant(t *testing.T, got, want, point string) bool {
	t.Helper()
	eval := func(text string) (complex128, bool) {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			return 0, false
		}
		parsed = substituteSymbolAST(parsed, "a", ast.NewNumberLiteral(big.NewRat(3, 1)))
		v, err := ve7d1Eval(parsed, 0)
		return v, err == nil
	}
	g, okG := eval(got)
	w, okW := eval(want)
	return okG && okW && cmplx.Abs(g-w) < 1e-9
}

func Test578c_jr29g_SqrtReciprocalLimitsFollowThePrincipalBranch(t *testing.T) {
	cases := []struct {
		expr, point string
		x0          float64
	}{
		// The reported rows: true value +i, the old answer 1/sqrt(-1) = -i.
		{"sqrt(1/x)", "-1", -1},
		{"sqrt(1/(x-1))", "0", 0},
		{"sqrt(1/x)", "4", 4},
		// The family: a negative real radicand at the point, in several spellings.
		{"sqrt(1/x)", "-4", -4},
		{"sqrt(1/(x+1))", "-3", -3},
		{"sqrt(1/(x-2))", "0", 0},
		{"sqrt(1/(2*x))", "-1", -1},
		{"sqrt(1/(x^2-1))", "0", 0},
		{"sqrt(x/(x+1))", "-2", -2},
		{"sqrt(x/(x+1))", "-1/2", -0.5},
		{"sqrt((x+1)/x)", "-1/2", -0.5},
		{"sqrt(1/x)*x", "-1", -1},
		{"1+sqrt(1/x)", "-1", -1},
	}
	for _, c := range cases {
		t.Run(c.expr+"@"+c.point, func(t *testing.T) {
			got, err := w8caqLimit(t, c.expr, "x", c.point)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s): %v", c.expr, c.point, err)
			}
			parsed, perr := parseStandaloneExpr(c.expr)
			if perr != nil {
				t.Fatal(perr)
			}
			want, werr := ve7d1Eval(parsed, complex(c.x0, 0))
			if werr != nil {
				t.Fatalf("reference evaluation: %v", werr)
			}
			parsedGot, gerr := parseStandaloneExpr(got)
			if gerr != nil {
				t.Fatalf("answer %q does not parse: %v", got, gerr)
			}
			gotVal, eerr := ve7d1Eval(parsedGot, 0)
			if eerr != nil {
				t.Fatalf("answer %q cannot be evaluated: %v", got, eerr)
			}
			if cmplx.Abs(gotVal-want) > 1e-9*math.Max(1, cmplx.Abs(want)) {
				t.Fatalf("LimitString(%q, x, %s) = %q = %v, want the principal value %v", c.expr, c.point, got, gotVal, want)
			}
		})
	}
}

func Test578c_jr29g_StandaloneNormalizerKeepsBranchSensitiveSqrts(t *testing.T) {
	norm := func(src string) string {
		parsed, err := parseStandaloneExpr(src)
		if err != nil {
			t.Fatal(err)
		}
		return formatExpr(normalizeStandaloneExpr(parsed, "x"))
	}
	// Left as typed: each of these differs from the rewrite by -1 on a negative real radicand.
	for _, src := range []string{"sqrt(1/x)", "sqrt(cot(x))", "sqrt(1/(x-1))", "sqrt(1/tan(x))", "sqrt(x/(x+1))"} {
		if got := norm(src); got != formatExprOf(t, src) {
			t.Errorf("normalizeStandaloneExpr(%q) = %q, want it left as typed (%q)", src, got, formatExprOf(t, src))
		}
	}
	// The split with a positive numeric denominator holds on every branch and is still applied.
	if got := norm("sqrt(x/4)"); strings.Contains(got, "/4)") {
		t.Errorf("sqrt(x/4) should split into sqrt(x)/sqrt(4), got %q", got)
	}
}

func formatExprOf(t *testing.T, src string) string {
	t.Helper()
	parsed, err := parseStandaloneExpr(src)
	if err != nil {
		t.Fatal(err)
	}
	return formatExpr(parsed)
}

// The reciprocal trig builders divided by a zero constant and panicked (cot(0), csc(0)); the
// normalizer's sqrt(cot u) -> 1/sqrt(tan u) rewrite had been hiding it for sqrt(cot(x)).
func Test578c_jr29g_ReciprocalTrigAtAZeroDoesNotPanic(t *testing.T) {
	cases := []struct {
		expr, point, dir string
		want             string // "" = any non-panicking answer (a decline is fine)
	}{
		{"cot(x)", "0", "+", limitPositiveInfinity},
		{"cot(x)", "0", "-", limitNegativeInfinity},
		{"cot(x)", "0", "", limitDoesNotExist},
		{"csc(x)", "0", "+", limitPositiveInfinity},
		{"csc(x)", "0", "-", limitNegativeInfinity},
		{"x*cot(x)", "0", "", "1"},
		{"1+cot(x)", "0", "+", limitPositiveInfinity},
		{"cot(x)^2", "0", "", limitPositiveInfinity},
		{"sqrt(cot(x))", "0", "+", ""},
		{"sqrt(x)*cot(x)", "0", "+", ""},
		{"sec(x)", "0", "", "1"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir), func(t *testing.T) {
			var got string
			var err error
			if c.dir == "" {
				got, err = w8caqLimit(t, c.expr, "x", c.point)
			} else {
				got, err = w8caqLimit(t, c.expr, "x", c.point, c.dir)
			}
			if c.want == "" {
				return
			}
			if err != nil || got != c.want {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, %v; want %q", c.expr, c.point, c.dir, got, err, c.want)
			}
		})
	}
}

// Dropping the unconditional sqrt(1/z) -> 1/sqrt(z) rewrite must not lose the limits it reached at
// infinity, where the radicand is eventually positive and the two sides agree.
func Test578c_jr29g_SqrtReciprocalAtInfinityKeepsItsLimits(t *testing.T) {
	zero := []string{
		"sqrt(1/(x+1))", "sqrt(1/(x^2+1))", "sqrt(1/(2*x+1))", "sqrt(1/(x-1))", "sqrt(1/(x^3+x))",
	}
	for _, expr := range zero {
		t.Run(expr+"@inf", func(t *testing.T) {
			got, err := w8caqLimit(t, expr, "x", "inf")
			if err != nil || got != "0" {
				t.Fatalf("LimitString(%q, x, inf) = %q, %v; want 0", expr, got, err)
			}
		})
	}
	// A radicand that is negative near infinity keeps its branch: the answer may be a decline,
	// but never the value of the rewritten 1/sqrt(z) (which is not even real there).
	for _, expr := range []string{"sqrt(1/(1-x))", "sqrt(1/(-x))"} {
		t.Run(expr+"@inf", func(t *testing.T) {
			got, err := w8caqLimit(t, expr, "x", "inf")
			if err == nil && got != "0" {
				t.Fatalf("LimitString(%q, x, inf) = %q; the true limit is 0", expr, got)
			}
		})
	}
}

// rationalize used the same unconditional sqrt(1/z) -> 1/sqrt(z) rewrite and returned the NEGATIVE
// of its input on a negative radicand (rationalize(sqrt(1/x)) = sqrt(x)/x). The output must equal
// the input on principal branches at every sample, negative ones included.
func Test578c_jr29g_RationalizeKeepsThePrincipalValue(t *testing.T) {
	inputs := []string{
		"sqrt(1/x)", "1/sqrt(1/x)", "sqrt(1/(x+1))/sqrt(x)", "1/(1+sqrt(1/x))", "sqrt(cot(x))",
		"x/sqrt(1/x)", "1/(sqrt(1/x)+sqrt(2))", "sqrt(1/(x-1))", "1/sqrt(x)", "1/(1+sqrt(x))",
		"1/(sqrt(2)+sqrt(3))",
	}
	samples := []float64{-3, -1.5, -0.5, 0.5, 1.7, 4}
	for _, src := range inputs {
		t.Run(src, func(t *testing.T) {
			out, err := RationalizeString(src, "x")
			if err != nil {
				t.Fatalf("RationalizeString(%q): %v", src, err)
			}
			orig, perr := parseStandaloneExpr(src)
			got, gerr := parseStandaloneExpr(out)
			if perr != nil || gerr != nil {
				t.Fatalf("parse: %v / %v (output %q)", perr, gerr, out)
			}
			checked := 0
			for _, x0 := range samples {
				want, e1 := ve7d1Eval(orig, complex(x0, 0))
				have, e2 := ve7d1Eval(got, complex(x0, 0))
				if e1 != nil || e2 != nil {
					continue
				}
				checked++
				if cmplx.Abs(want-have) > 1e-9*(1+cmplx.Abs(want)) {
					t.Fatalf("rationalize(%s) = %s: at x = %v the input is %v but the output is %v", src, out, x0, want, have)
				}
			}
			if checked < 3 {
				t.Fatalf("only %d samples were evaluable for %q -> %q", checked, src, out)
			}
		})
	}
}

// w8caqLimitWithin is w8caqLimit with an explicit (load-scaled) wall-clock bound, for the compound
// trig-pole rows whose decline takes several seconds.
func w8caqLimitWithin(t *testing.T, bound time.Duration, expr, variable, point string, dir ...string) (string, error) {
	t.Helper()
	type result struct {
		out string
		err error
		pan any
	}
	done := make(chan result, 1)
	go func() {
		defer func() {
			if r := recover(); r != nil {
				done <- result{pan: r}
			}
		}()
		out, err := LimitString(expr, variable, point, dir...)
		done <- result{out: out, err: err}
	}()
	select {
	case r := <-done:
		if r.pan != nil {
			t.Fatalf("LimitString(%q, %q, %q, %v) panicked: %v", expr, variable, point, dir, r.pan)
		}
		return r.out, r.err
	case <-time.After(loadbudget.Scale(bound)):
		t.Fatalf("LimitString(%q, %q, %q, %v) did not finish within %v", expr, variable, point, dir, loadbudget.Scale(bound))
		return "", nil
	}
}

// w8caqRun runs one table row (expr, point, optional direction).
func w8caqRun(t *testing.T, expr, point, dir string) (string, error) {
	t.Helper()
	if dir == "" {
		return w8caqLimit(t, expr, "x", point)
	}
	return w8caqLimit(t, expr, "x", point, dir)
}

// The field builder reads sqrt(s^2) as s (algebraic semantics), and the abs/sign normalization
// leaves an abs as the modulus sqrt(s^2 + 0^2). For real s the principal root of s^2 is |s|
// (Corless-Jeffrey p.32, Aslaksen test 2), so sqrt(s^(2k)) is rewritten to abs(s)^k before the
// engine reads it, and every builder the limit engine runs refuses a radical identification that
// holds only up to a root of unity. The sqrt(x^2)/x row at 0 from the left was 1 (true -1).
func Test578c_w8caq_SqrtOfSquaresIsAbsInLimits(t *testing.T) {
	cases := []struct {
		expr, point, dir string
		want             string
	}{
		{"sqrt(x^2)/x", "0", "-", "-1"},
		{"sqrt(x^2)/x", "0", "+", "1"},
		{"sqrt(x^2)/x", "0", "", limitDoesNotExist},
		{"sqrt(x^2)", "-3", "", "3"},
		{"sqrt(x^2)", "3", "", "3"},
		{"sqrt(x^2)", "0", "", "0"},
		{"sqrt((x-2)^2)/(x-2)", "2", "", limitDoesNotExist},
		{"sqrt((x-2)^2)/(x-2)", "2", "+", "1"},
		{"sqrt((x-2)^2)/(x-2)", "2", "-", "-1"},
		{"sign(abs(x))", "0", "", "1"},
		{"abs(abs(x)-1)", "1", "", "0"},
		{"sqrt(x^4)/x^2", "0", "", "1"},
		{"sqrt(4*x^2)/x", "0", "-", "-2"},
		{"sqrt(4*x^2)/x", "0", "+", "2"},
		{"sqrt(x^6)/x^3", "0", "-", "-1"},
		{"sqrt(x^6)/x^3", "0", "+", "1"},
		{"(x^2)^(1/2)/x", "0", "-", "-1"},
		{"sqrt(x^2)*x", "-2", "", "-4"},
		{"sqrt(x^2)*x", "2", "", "4"},
		// A perfect square written as a polynomial, not as a power.
		{"sqrt(x^2+2*x+1)/(x+1)", "-1", "+", "1"},
		{"sqrt(x^2+2*x+1)/(x+1)", "-1", "-", "-1"},
		{"sqrt(x^2+2*x+1)", "-3", "", "2"},
		{"sqrt(x^2+2*x+1)", "-1", "", "0"},
		// A reciprocal square.
		{"sqrt(1/x^2)", "0", "", limitPositiveInfinity},
		{"x*sqrt(1/x^2)", "0", "-", "-1"},
		{"x*sqrt(1/x^2)", "0", "+", "1"},
		{"sqrt(1/x^2)", "-3", "", "1/3"},
		// At infinity.
		{"sqrt(x^2)", "-inf", "", limitPositiveInfinity},
		{"sqrt(x^2)", "inf", "", limitPositiveInfinity},
		{"sqrt(x^2)/x", "-inf", "", "-1"},
		{"sqrt(x^2)/x", "inf", "", "1"},
		// A parameter is real: sqrt(a^2) is |a| and is a constant of the limit.
		{"sqrt(a^2)", "1", "", "abs(a)"},
		{"sqrt(a^2*x^2)", "0", "+", "0"},
		{"sqrt(a^2*x^2)/x", "0", "-", "-abs(a)"},
		{"sqrt(a^2*x^2)/x", "0", "+", "abs(a)"},
		{"abs(a)*x", "2", "", "2*abs(a)"},
		{"sign(a)*x", "2", "", "2*sgn(a)"},
		// Unchanged and correct: radicals whose argument is positive.
		{"sqrt(x^2+1)/sqrt(x^2+4)", "inf", "", "1"},
		{"(x^2)^(1/3)", "-1", "", "1"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir), func(t *testing.T) {
			got, err := w8caqRun(t, c.expr, c.point, c.dir)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s, %q): %v; want %q", c.expr, c.point, c.dir, err, c.want)
			}
			if got != c.want {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, want %q", c.expr, c.point, c.dir, got, c.want)
			}
		})
	}
}

// Values that are not real or not a plain string: compared by principal evaluation at the point.
func Test578c_w8caq_PrincipalValuesOfRadicalLimits(t *testing.T) {
	cases := []struct {
		expr string
		x0   float64
	}{
		{"sqrt(x)*sqrt(x+1)", -2},   // sqrt(-2)*sqrt(-1) = -sqrt(2), not the sqrt(2) of sqrt(x^2+x)
		{"sqrt(x)*sqrt(x+1)", -0.5}, // sqrt(x^2+x) = i*sqrt(1/4); the product is i*sqrt(1/2)*... branch product
		{"sqrt(x)*sqrt(x+1)", 3},
		{"sqrt(x*(x+1))", -2},
		{"(x^3)^(1/3)", -2}, // the principal cube root of -8 is 1 + i*sqrt(3), not -2
		{"x^(1/3)", -8},
		{"(x^2)^(1/3)", -1},
		{"sqrt(1/x)*x", -2},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%v", c.expr, c.x0), func(t *testing.T) {
			point := strings.TrimSuffix(fmt.Sprintf("%v", c.x0), ".0")
			got, err := w8caqLimit(t, c.expr, "x", point)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s): %v", c.expr, point, err)
			}
			orig, perr := parseStandaloneExpr(c.expr)
			if perr != nil {
				t.Fatal(perr)
			}
			want, werr := ve7d1Eval(orig, complex(c.x0, 0))
			if werr != nil {
				t.Fatalf("reference evaluation: %v", werr)
			}
			parsedGot, gerr := parseStandaloneExpr(got)
			if gerr != nil {
				t.Fatalf("answer %q does not parse: %v", got, gerr)
			}
			gotVal, eerr := ve7d1Eval(parsedGot, 0)
			if eerr != nil {
				t.Fatalf("answer %q cannot be evaluated: %v", got, eerr)
			}
			if cmplx.Abs(gotVal-want) > 1e-9*math.Max(1, cmplx.Abs(want)) {
				t.Fatalf("LimitString(%q, x, %s) = %q = %v, want the principal value %v", c.expr, point, got, gotVal, want)
			}
		})
	}
}

// tan, sec, cot, csc, coth and csch have a simple pole where their denominator vanishes. Direct
// substitution declined there, but the series engine's Taylor reading and the tower's rational
// valuation (which cannot see that 1 - tan(pi/4)^2 is 0) returned a VALUE: sec(x) at pi/2 was
// "sec((1/2)*pi)". The exact rule is N/D with D(p) = 0, N(p) != 0, D'(p) != 0.
func Test578c_w8caq_TrigPolesNeverReturnAValue(t *testing.T) {
	cases := []struct {
		expr, point, dir string
		want             string
	}{
		{"sec(x)", "pi/2", "", limitDoesNotExist},
		{"sec(x)", "pi/2", "-", limitPositiveInfinity},
		{"sec(x)", "pi/2", "+", limitNegativeInfinity},
		{"sec(x)", "3*pi/2", "+", limitPositiveInfinity},
		{"sec(x)", "3*pi/2", "-", limitNegativeInfinity},
		{"tan(x)", "pi/2", "", limitDoesNotExist},
		{"tan(x)", "pi/2", "-", limitPositiveInfinity},
		{"tan(x)", "pi/2", "+", limitNegativeInfinity},
		{"tan(x)", "-pi/2", "+", limitNegativeInfinity},
		{"csc(x)", "pi", "", limitDoesNotExist},
		{"csc(x)", "pi", "+", limitNegativeInfinity},
		{"csc(x)", "pi", "-", limitPositiveInfinity},
		{"csc(x)", "0", "+", limitPositiveInfinity},
		{"csc(x)", "0", "-", limitNegativeInfinity},
		{"cot(x)", "0", "", limitDoesNotExist},
		{"cot(x)", "0", "+", limitPositiveInfinity},
		{"cot(x)", "0", "-", limitNegativeInfinity},
		{"coth(x)", "0", "", limitDoesNotExist},
		{"coth(x)", "0", "+", limitPositiveInfinity},
		{"coth(x)", "0", "-", limitNegativeInfinity},
		{"csch(x)", "0", "+", limitPositiveInfinity},
		{"csch(x)", "0", "-", limitNegativeInfinity},
		{"tan(2*x)", "pi/4", "", limitDoesNotExist},
		{"tan(2*x)", "pi/4", "-", limitPositiveInfinity},
		{"-tan(x)", "pi/2", "-", limitNegativeInfinity},
		{"2*sec(x)", "pi/2", "+", limitNegativeInfinity},
		{"sec(x)/2", "pi/2", "-", limitPositiveInfinity},
		// Away from the poles nothing changes.
		{"sec(x)", "0", "", "1"},
		{"tan(x)*cos(x)", "pi/2", "", "1"}, // sin(pi/2), read exactly (Ferratica-jv44s)
		{"x*cot(x)", "0", "", "1"},
		{"tan(x)/x", "0", "", "1"},
		{"sin(x)/x", "0", "", "1"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir), func(t *testing.T) {
			got, err := w8caqRun(t, c.expr, c.point, c.dir)
			if err != nil {
				t.Fatalf("LimitString(%q, x, %s, %q): %v; want %q", c.expr, c.point, c.dir, err, c.want)
			}
			if got != c.want {
				t.Fatalf("LimitString(%q, x, %s, %q) = %q, want %q", c.expr, c.point, c.dir, got, c.want)
			}
		})
	}
	// tan(pi/4) is 1: the value is allowed to be any correct spelling.
	got, err := w8caqLimit(t, "tan(x)", "x", "pi/4")
	if err != nil {
		t.Fatalf("tan(x) at pi/4: %v", err)
	}
	parsed, perr := parseStandaloneExpr(got)
	if perr != nil {
		t.Fatalf("answer %q does not parse: %v", got, perr)
	}
	if v, eerr := ve7d1Eval(parsed, 0); eerr != nil || cmplx.Abs(v-1) > 1e-12 {
		t.Fatalf("tan(x) at pi/4 = %q = %v, %v; want 1", got, v, eerr)
	}
}

// Compound expressions with a trig pole are not covered by the exact simple-pole rule. They must
// decline or answer with an infinity / "Does not exist": never a finite value, which is what the
// tower's rational valuation and the series Taylor reading produced for every one of them.
func Test578c_w8caq_CompoundTrigPolesNeverReturnAFiniteValue(t *testing.T) {
	cases := []struct {
		expr, point, dir string
		slow             bool
	}{
		{"sec(x)^2", "pi/2", "", false},
		// Each decline takes several seconds (the whole fallback chain runs): opt-in.
		{"tan(x)+sec(x)", "pi/2", "-", true},
		{"sin(x)*tan(x)", "pi/2", "", true},
		{"1/cos(x)^2", "pi/2", "+", true},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s@%s%s", c.expr, c.point, c.dir), func(t *testing.T) {
			if c.slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("set BL_SLOW_TESTS=1: this decline takes several seconds")
			}
			var got string
			var err error
			if c.dir == "" {
				got, err = w8caqLimitWithin(t, 90*time.Second, c.expr, "x", c.point)
			} else {
				got, err = w8caqLimitWithin(t, 90*time.Second, c.expr, "x", c.point, c.dir)
			}
			if err != nil {
				if !strings.Contains(err.Error(), "unable to determine") {
					t.Fatalf("unexpected error %v", err)
				}
				return
			}
			switch got {
			case limitPositiveInfinity, limitNegativeInfinity, limitDoesNotExist:
			default:
				t.Fatalf("LimitString(%q, x, %s, %q) = %q: a finite value at a pole", c.expr, c.point, c.dir, got)
			}
		})
	}
}

// The coefficient guard: a leading coefficient that still contains the shift variable (the
// builder's hyperbolic placeholders) or is zero to 9 digits without being recognised as zero by the
// field is refused, not read as the leading term.
func Test578c_w8caq_LeadingTermRefusesUntrustworthyCoefficients(t *testing.T) {
	for _, c := range []struct{ expr, point string }{
		{"coth(x)", "0"},
		{"csch(x)", "0"},
	} {
		t.Run(c.expr+"@"+c.point, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(c.expr)
			if err != nil {
				t.Fatal(err)
			}
			point, err := parseStandaloneExpr(c.point)
			if err != nil {
				t.Fatal(err)
			}
			parsed = normalizeStandaloneExpr(parsed, "x")
			point = normalizeStandaloneExpr(point, "x")
			if lead, ok, lerr := finitePointLeadingTerm(parsed, "x", point); lerr == nil && ok {
				t.Fatalf("finitePointLeadingTerm(%s, %s) = %+v: an untrustworthy coefficient was read as the leading term", c.expr, c.point, lead)
			}
		})
	}
}

// The tower keeps tan(pi/4) as a generator, so the denominator of sec(x)^2 at pi/2 in half-angle
// form, (1 - t^2)^2 with t = sin(pi/2)/(1 + cos(pi/2)), is not recognised as zero. The leading-term
// reader must refuse such a constant: it is a number whose denominator is zero to 9 digits.
func Test578c_w8caq_LeadingTermRefusesAConstantWhoseDenominatorIsNumericallyZero(t *testing.T) {
	const tHalf = "(sin(pi/2)/(1 + cos(pi/2)))"
	for _, src := range []string{
		"(" + tHalf + "^4 + 2*" + tHalf + "^2 + 1)/(" + tHalf + "^4 - 2*" + tHalf + "^2 + 1)",
		"(" + tHalf + "^2 + 1)/(" + tHalf + "^2 - 1)",
		"1/(" + tHalf + " - 1)",
	} {
		t.Run(src, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(src)
			if err != nil {
				t.Fatal(err)
			}
			parsed = normalizeStandaloneExpr(parsed, "x")
			zero := zeroExprAST()
			if lead, ok, lerr := finitePointLeadingTerm(parsed, "x", zero); lerr == nil && ok && !lead.zero {
				t.Fatalf("finitePointLeadingTerm(%s) = %+v: a constant with a zero denominator was read as a finite leading term", src, lead)
			}
		})
	}
}

// w8caq-round2-begin
// limitRewriteSqrtOfSquares in isolation: which radicands are rewritten, and to what.
func Test578c_w8caq_RewriteSqrtOfSquaresShapes(t *testing.T) {
	cases := []struct{ in, want string }{
		{"sqrt(x^2)", "abs(x)"},
		{"sqrt(x^4)", "abs(x)^2"},
		{"sqrt(x^6)", "abs(x)^3"},
		{"(x^2)^(1/2)", "abs(x)"},
		{"sqrt((x-2)^2)", "abs(x - 2)"},
		{"sqrt(x^2 + 0^2)", "abs(x)"},
		{"sqrt(4*x^2)", "2*abs(x)"},
		{"sqrt(2*x^2)", "sqrt(2)*abs(x)"},
		{"sqrt(x^2/4)", "(1/2)*abs(x)"},
		{"sqrt(x^2*(x+1))", "abs(x)*sqrt(x + 1)"},
		{"sqrt(a^2*x^2)", "abs(a)*abs(x)"},
		{"sqrt(x^(-2))", "abs(x)^(-1)"},
		{"sqrt(x^2+2*x+1)", "abs(x + 1)"},
		{"sqrt(sin(x)^2)", "abs(sin(x))"},
		// Not rewritten: the base is not provably real, the exponent is odd, or the radicand is
		// not a square.
		{"sqrt(x^3)", "sqrt(x^3)"},
		{"sqrt(sqrt(x)^2)", "sqrt(sqrt(x)^2)"},
		{"sqrt(-x^2)", "sqrt(-x^2)"},
		{"sqrt(x^2+1)", "sqrt(x^2 + 1)"},
		{"sqrt(x)", "sqrt(x)"},
		{"x^2", "x^2"},
	}
	for _, c := range cases {
		t.Run(c.in, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(c.in)
			if err != nil {
				t.Fatal(err)
			}
			got := formatExpr(limitRewriteSqrtOfSquares(parsed, "x"))
			want := formatExpr(w8caqParse(t, c.want))
			// A rational literal prints parenthesised ((1/2)*abs(x)); a parsed quotient does not.
			if got != want && got != c.want {
				t.Fatalf("limitRewriteSqrtOfSquares(%s) = %s, want %s", c.in, got, want)
			}
		})
	}
}

func w8caqParse(t *testing.T, src string) ast.Expr {
	t.Helper()
	parsed, err := parseStandaloneExpr(src)
	if err != nil {
		t.Fatalf("parse %q: %v", src, err)
	}
	return parsed
}

// limitTrigPoleAtPoint: the exact vanishing test of the denominator.
func Test578c_w8caq_TrigPoleDetection(t *testing.T) {
	cases := []struct {
		expr, point string
		want        bool
	}{
		{"sec(x)", "pi/2", true},
		{"tan(x)", "pi/2", true},
		{"tan(x)", "pi/4", false},
		{"csc(x)", "pi", true},
		{"cot(x)", "0", true},
		{"cot(x)", "pi/2", false},
		{"coth(x)", "0", true},
		{"csch(x)", "1", false},
		{"1+tan(2*x)", "pi/4", true},
		{"sin(x)", "pi/2", false},
		{"sec(x)", "0", false},
		{"sec(a*x)", "0", false}, // a free parameter: not decided, not reported
	}
	for _, c := range cases {
		t.Run(c.expr+"@"+c.point, func(t *testing.T) {
			parsed := w8caqParse(t, c.expr)
			point := limitNormalize(w8caqParse(t, c.point), "x")
			if got := limitTrigPoleAtPoint(parsed, "x", point); got != c.want {
				t.Fatalf("limitTrigPoleAtPoint(%s, x=%s) = %v, want %v", c.expr, c.point, got, c.want)
			}
		})
	}
}

// w8caq-round2-end

// w8caq-guard-begin
// Direct substitution of the point is a limit only where each jump call is continuous there.
func Test578c_w8caq_JumpCallsBlockDirectSubstitution(t *testing.T) {
	cases := []struct {
		expr, point string
		blocks      bool
	}{
		{"sgn(x)", "0", true},
		{"sgn(x)", "5", false},
		{"sgn(x)", "-5", false},
		{"sgn(x^2)", "0", true},
		{"sgn(x-1)", "1", true},
		{"sgn(x-1)", "2", false},
		{"x*sgn(x)", "0", true},
		{"sgn(sgn(x))", "0", true},
		{"sgn(sgn(x))", "3", false},
		{"sgn(a)", "0", false},    // constant in x: continuous
		{"sgn(x+a)", "0", true},   // a free parameter may be 0: not provably nonzero
		{"sgn(x+a)", "1", true},   // likewise
		{"sgn(x*a)", "2", true},   // likewise
		{"sgn(x+pi)", "0", false}, // a closed form in pi and e is certified nonzero
		{"sgn(x-pi)", "pi", true}, // zero
		{"heaviside(x)", "0", true},
		{"heaviside(x)", "2", false},
		{"floor(x)", "0", true},
		{"floor(x)", "1/2", false},
		{"floor(x)", "-3/2", false},
		{"ceiling(x)", "3", true},
		{"ceiling(x)", "7/3", false},
		{"trunc(x)", "2", true},
		{"trunc(x)", "5/2", false},
		{"round(x)", "1/2", true},
		{"round(x)", "3/2", true},
		{"round(x)", "1", false},
		{"round(x)", "1/3", false},
		{"floor(sgn(x))", "5", true}, // value not an exact rational: continuity unproven
		{"floor(sin(x))", "1", true}, // value not a rational: continuity unproven
		{"abs(x)", "0", false},       // abs is continuous
		{"x^2+1", "0", false},
	}
	for _, c := range cases {
		t.Run(c.expr+"@"+c.point, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(c.expr)
			if err != nil {
				t.Fatal(err)
			}
			point, err := parseStandaloneExpr(c.point)
			if err != nil {
				t.Fatal(err)
			}
			if got := limitJumpCallBlocksSubstitution(parsed, "x", point); got != c.blocks {
				t.Fatalf("limitJumpCallBlocksSubstitution(%s, x=%s) = %v, want %v", c.expr, c.point, got, c.blocks)
			}
		})
	}
}

func Test578c_jr29g_EventuallyPositiveAtInfinity(t *testing.T) {
	cases := []struct {
		expr   string
		negInf bool
		want   bool
	}{
		{"x+1", false, true},
		{"-x+1", false, false},
		{"x", false, true},
		{"x", true, false},
		{"-x", true, true},
		{"x^2-1", true, true},
		{"x^2-1", false, true},
		{"x^3", true, false},
		{"x^3", false, true},
		{"1/x", false, true},
		{"1/x", true, false},
		{"(x+1)/(x-1)", false, true},
		{"(x+1)/(x-1)", true, true},
		{"a*x", false, false}, // a free parameter: sign unknown
		{"sin(x)", false, false},
		{"sqrt(x)", false, false},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("%s/neg=%v", c.expr, c.negInf), func(t *testing.T) {
			parsed, err := parseStandaloneExpr(c.expr)
			if err != nil {
				t.Fatal(err)
			}
			if got := limitEventuallyPositiveAtInfinity(parsed, "x", c.negInf); got != c.want {
				t.Fatalf("limitEventuallyPositiveAtInfinity(%s, neg=%v) = %v, want %v", c.expr, c.negInf, got, c.want)
			}
		})
	}
}

// w8caq-guard-end
