package polynomial

import (
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// ellipticProbe decomposes expr in mode and returns the decomposition key, the work of the decomposition and
// the work of the whole answered run (it fails the test when the mode does not answer).
func ellipticProbe(t *testing.T, expr string, mode ellipticMode) (key [32]byte, decomposeWork, totalWork int64) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	params := ellipticTestParams(expr)
	cx := newEkCtx()
	parts, err := ellipticDecompose(cx, parsed, "x", mode)
	if err != nil {
		t.Fatalf("%q does not decompose in mode %d: %v", expr, mode, err)
	}
	key, decomposeWork = parts.exhaustKey(params), cx.work
	_, ok, total := ellipticAnswerInMode(parsed, "x", params, nil, mode)
	if !ok {
		t.Fatalf("%q is not answered in mode %d", expr, mode)
	}
	return key, decomposeWork, total
}

// The premise of the memo: the charged work of the answer phase depends on the decomposition alone. Two
// written forms of one integrand (the forms the radical splits and the merged-square-root transport submit)
// have the same key and the same answer-phase work, although their decompositions cost differently.
func TestTrigEllipticExhaustKeyIdentifiesTheAnswerPhase(t *testing.T) {
	for _, pair := range [][2]string{
		{"((g*sin(x)*cos(x))/d)^(1/2)/(sin(x)*(a+b*sin(x)))", "(g/d*cos(x))^(1/2)*sin(x)^(-1/2)/(a+b*sin(x))"},
		{"((g*sin(x)*cos(x))/d)^(1/2)/sin(x)^2", "(g/d*cos(x))^(1/2)*sin(x)^(-3/2)"},
		{"((g*sin(x)*cos(x))/d)^(1/2)/(sin(x)^2*(a+b*sin(x)))", "(g/d*cos(x))^(1/2)*sin(x)^(-3/2)/(a+b*sin(x))"},
	} {
		k1, d1, w1 := ellipticProbe(t, pair[0], ellipticModeShift)
		k2, d2, w2 := ellipticProbe(t, pair[1], ellipticModeShift)
		if k1 != k2 {
			t.Errorf("%q and %q: different keys", pair[0], pair[1])
		}
		if w1-d1 != w2-d2 {
			t.Errorf("%q and %q: answer-phase work %d and %d", pair[0], pair[1], w1-d1, w2-d2)
		}
	}
	// Different decompositions must not collide: a rescaled radicand, another pole, another mode's integrand.
	distinct := []struct {
		expr string
		mode ellipticMode
	}{
		{"((g*sin(x)*cos(x))/d)^(1/2)/(sin(x)*(a+b*sin(x)))", ellipticModeShift},
		{"sqrt(g*cos(x)*d*sin(x))/(sin(x)*(a+b*sin(x)))", ellipticModeShift},
		{"((g*sin(x)*cos(x))/d)^(1/2)/sin(x)^2", ellipticModeShift},
		{"sqrt(a+b*sin(x))/(c+d*sin(x))", ellipticModeSin},
		{"(a+b*sin(x))^(3/2)/(c+d*sin(x))^2", ellipticModeSin},
	}
	seen := map[[32]byte]string{}
	for _, d := range distinct {
		k, _, _ := ellipticProbe(t, d.expr, d.mode)
		if other, dup := seen[k]; dup {
			t.Errorf("%q and %q share a key", d.expr, other)
		}
		seen[k] = d.expr
	}
}

// A run that exhausts the limit is not repeated within the request on the same decomposition and a budget
// no larger; a larger budget, another decomposition and another request are not affected.
func TestTrigEllipticExhaustedRunIsNotRepeated(t *testing.T) {
	for _, tc := range []struct {
		first, second string // two forms with the same decomposition (possibly the same text)
		other         string // a different decomposition
		mode          ellipticMode
	}{
		{"((g*sin(x)*cos(x))/d)^(1/2)/(sin(x)*(a+b*sin(x)))", "(g/d*cos(x))^(1/2)*sin(x)^(-1/2)/(a+b*sin(x))",
			"((g*sin(x)*cos(x))/d)^(1/2)/sin(x)^2", ellipticModeShift},
		{"((g*sin(x)*cos(x))/d)^(1/2)/sin(x)^2", "(g/d*cos(x))^(1/2)*sin(x)^(-3/2)",
			"sqrt(g*cos(x)*d*sin(x))/(sin(x)*(a+b*sin(x)))", ellipticModeShift},
		{"sqrt(a+b*sin(x))/(c+d*sin(x))", "sqrt(a+b*sin(x))/(c+d*sin(x))", "(a+b*sin(x))^(3/2)/(c+d*sin(x))^2", ellipticModeSin},
		{"(a+b*sin(x))^(3/2)/(c+d*sin(x))^2", "(a+b*sin(x))^(3/2)/(c+d*sin(x))^2", "sqrt(a+b*sin(x))/(c+d*sin(x))", ellipticModeSin},
	} {
		_, d1, w1 := ellipticProbe(t, tc.first, tc.mode)
		_, d2, w2 := ellipticProbe(t, tc.second, tc.mode)
		// One unit short of the first form's need, and the same remaining budget for the second form.
		limit1 := w1 - 1
		limit2 := d2 + (limit1 - d1)
		run := func(expr string, opts *IntegrateOptions, limit int64) (bool, int64) {
			parsed, _ := parser.Parse(expr)
			_, ok, work := ellipticAnswerInModeWithLimit(parsed, "x", ellipticTestParams(expr), opts, tc.mode, limit)
			return ok, work
		}
		opts := &IntegrateOptions{}
		if ok, work := run(tc.first, opts, limit1); ok || work <= limit1 {
			t.Fatalf("%q: limit %d not exhausted (ok=%v work=%d)", tc.first, limit1, ok, work)
		}
		memo := opts.ellipticExhaust
		if memo == nil || memo.skipped != 0 {
			t.Fatalf("%q: exhaustion not recorded", tc.first)
		}
		// Same decomposition, same remaining budget: declined at the end of the decomposition.
		if ok, work := run(tc.second, opts, limit2); ok || work != d2 || memo.skipped != 1 {
			t.Errorf("%q: not skipped (ok=%v work=%d, decomposition %d, skipped=%d)", tc.second, ok, work, d2, memo.skipped)
		}
		// A smaller remaining budget is covered too.
		if ok, _ := run(tc.second, opts, limit2-1); ok || memo.skipped != 2 {
			t.Errorf("%q: smaller budget not skipped (ok=%v skipped=%d)", tc.second, ok, memo.skipped)
		}
		// A larger remaining budget is NOT covered: the run happens, and here it answers.
		if ok, work := run(tc.second, opts, w2); !ok || work != w2 || memo.skipped != 2 {
			t.Errorf("%q: larger budget ok=%v work=%d (want answered with %d), skipped=%d", tc.second, ok, work, w2, memo.skipped)
		}
		// Another decomposition in the same request runs normally.
		_, _, wOther := ellipticProbe(t, tc.other, tc.mode)
		if ok, work := run(tc.other, opts, limit1+wOther); !ok || work != wOther || memo.skipped != 2 {
			t.Errorf("%q: other decomposition ok=%v work=%d skipped=%d", tc.other, ok, work, memo.skipped)
		}
		// Another request has no memory of it, and no request means no memo: both exhaust the limit again.
		if ok, work := run(tc.second, &IntegrateOptions{}, limit2); ok || work <= limit2 {
			t.Errorf("%q: a fresh request did not run (ok=%v work=%d)", tc.second, ok, work)
		}
		for i := 0; i < 2; i++ {
			if ok, work := run(tc.first, nil, limit1); ok || work <= limit1 {
				t.Errorf("%q: run %d without a request did not run (ok=%v work=%d)", tc.first, i, ok, work)
			}
		}
		// An inner request given the parent's memo (shareEllipticExhaustMemo) is covered as well.
		inner := &IntegrateOptions{}
		shareEllipticExhaustMemo(opts)(inner)
		if ok, work := run(tc.second, inner, limit2); ok || work != d2 || memo.skipped != 3 {
			t.Errorf("%q: inner request not skipped (ok=%v work=%d skipped=%d)", tc.second, ok, work, memo.skipped)
		}
	}
	if shareEllipticExhaustMemo(nil) != nil {
		t.Errorf("a nil parent must give no adjustment")
	}
}

// An exhaustion during the decomposition has no key and records nothing.
func TestTrigEllipticExhaustionInDecompositionIsNotRecorded(t *testing.T) {
	expr := "((g*sin(x)*cos(x))/d)^(1/2)/(sin(x)*(a+b*sin(x)))"
	_, d, _ := ellipticProbe(t, expr, ellipticModeShift)
	parsed, _ := parser.Parse(expr)
	opts := &IntegrateOptions{}
	for i := 0; i < 2; i++ {
		if _, ok, work := ellipticAnswerInModeWithLimit(parsed, "x", ellipticTestParams(expr), opts, ellipticModeShift, d-1); ok || work <= d-1 {
			t.Errorf("run %d: ok=%v work=%d", i, ok, work)
		}
	}
	if m := opts.ellipticExhaust; m != nil && (len(m.insufficient) != 0 || m.skipped != 0) {
		t.Errorf("recorded %d, skipped %d", len(m.insufficient), m.skipped)
	}
}

// RUBI 4.1.2.2 :1427 and :1428 (BL_SLOW_TESTS=1, minutes): the shift mode exhausted the limit four times on two
// decompositions; the repeats are now declined from the memo, and the answer is unchanged.
func TestTrigEllipticExhaustMemoOnRubiSine4122(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("set BL_SLOW_TESTS=1")
	}
	for _, expr := range []string{
		"(g*cos(e+f*x))^(5/2)/((d*sin(e+f*x))^(9/2)*(a+b*sin(e+f*x)))",
		"(g*cos(e+f*x))^(5/2)/((d*sin(e+f*x))^(11/2)*(a+b*sin(e+f*x)))",
	} {
		// The pipeline works on a copy of the options: the memo is set here so that the test can read it.
		memo := newEllipticExhaustMemo()
		opts := &IntegrateOptions{Params: []string{"a", "b", "d", "e", "f", "g"}, AllowSplit: true, AllowHeuristics: true, Verify: true, ellipticExhaust: memo}
		out, err := IntegrateExpr(expr, "x", opts)
		if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
			t.Fatalf("%q: %v %+v", expr, err, out)
		}
		if !strings.Contains(out.Formatted, "AppellF1") && !strings.Contains(out.Formatted, "elliptic_") {
			t.Errorf("%q: unexpected answer %s", expr, out.Formatted)
		}
		if out.Certificate == nil || !out.Certificate.Verified {
			t.Errorf("%q: answer not certified", expr)
		}
		// Two distinct decompositions exhaust the limit, each once; their two repeats are declined from the memo.
		if len(memo.insufficient) != memo.skipped {
			t.Errorf("%q: %d exhausted decompositions, %d repeats skipped", expr, len(memo.insufficient), memo.skipped)
		}
		t.Logf("%q: %d exhausted decompositions, %d repeats skipped", expr, len(memo.insufficient), memo.skipped)
	}
}
