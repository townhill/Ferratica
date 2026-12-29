package polynomial

// Ferratica-d0i8: the pipeline merges sqrt(A)*sqrt(B) into sqrt(A*B), splits sqrt(p/q)
// into sqrt(p)/sqrt(q) and pulls squares out of sqrt(S^2*Q); by Corless-Jeffrey Thm 5 (pdf/,
// SIGSAM Bull. 30(2) p.31) each is off by the locally constant factor (-1)^K outside its
// clearcut region, so answers written in the rewritten radicals had the wrong sign on whole
// regions of x (or of a parameter). transportAnswerRadicalsToIntegrand writes them back in the
// integrand's own radicals. Every answer here is checked by principal-branch complex AD on both
// sides of the real axis over both signs of x, and at parameter values of both signs.

import (
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

var radicalTransportTestXs = []complex128{
	complex(0.7, 0.1), complex(0.7, -0.1), complex(-0.5, 0.1), complex(-0.5, -0.1),
	complex(-1.7, 0.1), complex(-1.7, -0.1), complex(2.3, 0.1), complex(2.3, -0.1),
	complex(0.2, 1.5), complex(-0.3, -1.5),
}

func requireCorrectOnAllRegions(t *testing.T, expr, answer string, params []map[string]complex128) {
	t.Helper()
	requireCorrectAt(t, expr, answer, params, radicalTransportTestXs)
}

// requireCorrectAt is requireCorrectOnAllRegions with explicit sample points, for tests that need
// samples straddling a specific pole pair (e.g. a shifted sqrt(x+100)*sqrt(x+99)) rather than the
// family test's generic window. Samples are always off the real axis (Im = +-0.1 or more): a
// principal-branch radicand can sit exactly on its cut at a real sample (complex_ad_verifier.go's
// own header comment explains why), which would measure the sampling instead of the answer.
func requireCorrectAt(t *testing.T, expr, answer string, params []map[string]complex128, xs []complex128) {
	t.Helper()
	if strings.TrimSpace(answer) == "" || IsNoElementaryAnswerOutput(answer) {
		t.Fatalf("%s: expected an elementary answer, got %q", expr, answer)
	}
	if len(params) == 0 {
		params = []map[string]complex128{nil}
	}
	for _, p := range params {
		v, err := verifyByComplexADAtRootSumAware(answer, expr, "x", p, xs)
		if err != nil || v.checked < len(xs)/2 || v.worst > 1e-8 {
			t.Fatalf("%s = %q is wrong somewhere (params=%v checked=%d worst=%v err=%v excluded=%v)",
				expr, answer, p, v.checked, v.worst, err, v.excluded)
		}
	}
}

func TestRadicalBranchTransportFamily(t *testing.T) {
	signs := []map[string]complex128{{"a": 2.3}, {"a": -1.3}}
	for _, tc := range []struct {
		expr   string
		params []map[string]complex128
	}{
		// merges sqrt(A)*sqrt(B) -> sqrt(A*B)
		{"sqrt(a)*sqrt(a*x)", signs},
		{"1/(sqrt(x)*sqrt(x+1))", nil},
		{"sqrt(x)*sqrt(x+2)/(x+1)", nil},
		{"sqrt(x+1)/sqrt(x-1)", nil},
		// square extraction sqrt(S^2*Q) -> S*sqrt(Q)
		{"sqrt(x^3)", nil},
		{"sqrt(x^3)/(1+x)", nil},
		{"sqrt(x^5)/(x^2+1)", nil},
		// rational-argument split sqrt(p/q) -> sqrt(p)/sqrt(q)
		{"sqrt((x+1)/x)", nil},
		{"sqrt(x/(x+1))/(x^2+1)", nil},
		// the affine-product closed form, formerly corrupted by the display paren stripper
		{"sqrt(1-x)*sqrt(1+x)", nil},
		{"sqrt(2-x)*sqrt(3+x)", nil},
		// already right before: must stay right
		{"sqrt(1-x)/sqrt(1+x)", nil},
		{"sqrt(x-1)*sqrt(x+1)", nil},
		{"sqrt(x)*sqrt(x+1)/x", nil},
	} {
		answer := sqrtCompositumIntegrateOrFail(t, tc.expr, "x", 120*time.Second)
		requireCorrectOnAllRegions(t, tc.expr, answer, tc.params)
	}
}

func TestTransportAnswerRadicalsToIntegrand(t *testing.T) {
	// A merged answer is written back through the integrand's radicals.
	out, ok := transportAnswerRadicalsToIntegrand("log(x + 1/2 + sqrt(x^2 + x))", "1/(sqrt(x)*sqrt(x+1))", "x")
	if !ok || !strings.Contains(out, "sqrt(x)*sqrt(x + 1)") || strings.Contains(out, "x^2") {
		t.Fatalf("merged radical not transported: ok=%v out=%q", ok, out)
	}
	// An extracted radical sqrt(x) from sqrt(x^3) becomes sqrt(x^3)/x.
	out, ok = transportAnswerRadicalsToIntegrand("(2/5)*x^2*sqrt(x)", "sqrt(x^3)", "x")
	if !ok || !strings.Contains(out, "sqrt(x^3)") || strings.Contains(out, "sqrt(x)") {
		t.Fatalf("extracted radical not transported: ok=%v out=%q", ok, out)
	}

	// A merged radical is transported even when the merged answer happens to be right: here
	// sqrt(1-x)*sqrt(1+x) = sqrt(1-x^2) does hold on all of C (opposite slopes, never both
	// negative), but deciding K == 0 over a region is not something the code can do (Corless-
	// Jeffrey §7 calls it open), and "it agrees at the samples" is exactly the shortcut that
	// shipped wrong answers for shifted radicands (Ferratica-34h2). The transported form
	// is equally right, and right for a reason.
	out, ok = transportAnswerRadicalsToIntegrand("sqrt(1 - x^2) + arcsin(x)", "sqrt(1-x)/sqrt(1+x)", "x")
	if !ok {
		t.Fatalf("sqrt(1-x^2) was not rewritten into the integrand's own radicals")
	}
	if strings.Contains(out, "x^2") {
		t.Fatalf("transported answer still carries the merged radical: %q", out)
	}
	requireCorrectAt(t, "sqrt(1-x)/sqrt(1+x)", out, nil, radicalTransportTestXs)

	// A radical with no square relation to the integrand's is left alone.
	if out, ok := transportAnswerRadicalsToIntegrand("sqrt(x^2 + 1)", "x/sqrt(x^2+1)", "x"); ok {
		t.Fatalf("an unrelated answer was rewritten: %q", out)
	}
	// Non-answers are never touched.
	for _, s := range []string{"Non-elementary integral", UndecidedIntegralText, ""} {
		if _, ok := transportAnswerRadicalsToIntegrand(s, "sqrt(x)*sqrt(x+1)", "x"); ok {
			t.Fatalf("%q was rewritten", s)
		}
	}

	// Declines: Kummer-DEPENDENT integrand radicals (sqrt(x), sqrt(x^3): x*x^3 = x^4 is a
	// perfect square) have no single correct transport, per the file header -- this is the
	// residual case Ferratica-8p61, not a bug to patch around here.
	if out, ok := transportAnswerRadicalsToIntegrand("sqrt(x^5)", "sqrt(x)*sqrt(x^3)", "x"); ok {
		t.Fatalf("dependent integrand radicals were transported instead of declined: %q", out)
	}
	// Declines: a non-square-root algebraic power (x^(1/3)) is outside the exponent-2 Kummer
	// analysis this file implements.
	if out, ok := transportAnswerRadicalsToIntegrand("sqrt(x^2 + x)", "sqrt(x)*sqrt(x+1)*x^(1/3)", "x"); ok {
		t.Fatalf("a cube-root integrand was transported instead of declined: %q", out)
	}

	t.Run("shifted-merge", func(t *testing.T) {
		integrand := "1/(sqrt(x+100)*sqrt(x+99))"
		answer := "log(2*x + 199 + 2*sqrt((x+100)*(x+99)))"
		out, exact, ok := transportAnswerRadicalsToIntegrandDetailed(answer, integrand, "x")
		if !ok {
			t.Fatalf("shifted merge was not transported")
		}
		if !strings.Contains(out, "sqrt(x + 100)") || !strings.Contains(out, "sqrt(x + 99)") || strings.Contains(out, "x^2") {
			t.Fatalf("shifted merge did not split into the integrand's own radicals: %q", out)
		}
		if !exact {
			t.Fatalf("shifted merge: expected an exact field certificate, got none (out=%q)", out)
		}
		xs := []complex128{
			complex(-103, 0.1), complex(-103, -0.1), complex(-99.7, 0.1), complex(-99.7, -0.1),
			complex(-50, 0.1), complex(-50, -0.1), complex(1.3, 0.1), complex(1.3, -0.1),
		}
		requireCorrectAt(t, integrand, out, nil, xs)
	})

	t.Run("shifted-merge-variation", func(t *testing.T) {
		integrand := "1/(sqrt(x-50)*sqrt(x-51))"
		answer := "log(2*x - 101 + 2*sqrt((x-50)*(x-51)))"
		out, ok := transportAnswerRadicalsToIntegrand(answer, integrand, "x")
		if !ok {
			t.Fatalf("shifted merge (variation) was not transported")
		}
		if !strings.Contains(out, "sqrt(x - 50)") || !strings.Contains(out, "sqrt(x - 51)") {
			t.Fatalf("shifted merge (variation) did not split into the integrand's own radicals: %q", out)
		}
		xs := []complex128{complex(20, 0.1), complex(20, -0.1), complex(60, 0.1), complex(60, -0.1)}
		requireCorrectAt(t, integrand, out, nil, xs)
	})

	t.Run("triple-radical", func(t *testing.T) {
		integrand := "(3*x^2+6*x+2)/(2*(sqrt(x)*sqrt(x+1)*sqrt(x+2)))"
		answer := "sqrt(x*(x+1)*(x+2))"
		out, ok := transportAnswerRadicalsToIntegrand(answer, integrand, "x")
		if !ok {
			t.Fatalf("triple-radical merge was not transported")
		}
		xs := []complex128{
			complex(-1.5, 0.1), complex(-1.5, -0.1), complex(-3.1, 0.1), complex(-3.1, -0.1),
			complex(-0.5, 0.1), complex(-0.5, -0.1), complex(1.3, 0.1), complex(1.3, -0.1),
		}
		requireCorrectAt(t, integrand, out, nil, xs)
	})

	t.Run("quadruple-radical", func(t *testing.T) {
		integrand := "(4*x^3+18*x^2+22*x+6)/(2*sqrt(x)*sqrt(x+1)*sqrt(x+2)*sqrt(x+3))"
		answer := "sqrt(x*(x+1)*(x+2)*(x+3))"
		out, ok := transportAnswerRadicalsToIntegrand(answer, integrand, "x")
		if !ok {
			t.Fatalf("quadruple-radical merge was not transported")
		}
		xs := []complex128{
			complex(-1.5, 0.1), complex(-1.5, -0.1), complex(-3.1, 0.1), complex(-3.1, -0.1),
			complex(-0.5, 0.1), complex(-0.5, -0.1), complex(1.3, 0.1), complex(1.3, -0.1),
		}
		requireCorrectAt(t, integrand, out, nil, xs)
	})

	t.Run("more-than-three-params", func(t *testing.T) {
		// Ferratica-34h2 defect 3: with four declared parameters the old code bound
		// only the first three, leaving the fourth symbolic and every sample unevaluable.
		integrand := "b*c*d*sqrt(z)*sqrt(z*x)"
		answer := "(2/3)*b*c*d*z*x^(3/2)"
		out, ok := transportAnswerRadicalsToIntegrand(answer, integrand, "x")
		if !ok {
			t.Fatalf(">3-param answer was not transported")
		}
		params := []map[string]complex128{
			{"b": 2.3, "c": 1.7, "d": 0.9, "z": -1.3},
			{"b": -1.1, "c": 2.9, "d": -0.6, "z": 2.1},
		}
		xs := []complex128{complex(1.3, 0.1), complex(1.3, -0.1), complex(-1.7, 0.1), complex(-1.7, -0.1)}
		requireCorrectAt(t, integrand, out, params, xs)
	})
}

// TestRadicalBranchTransportReview34h2 exercises the repaired transport end to end through the
// integration pipeline (Ferratica-34h2's three reproduced defects), rather than by
// calling transportAnswerRadicalsToIntegrand directly on a hand-written answer.
func TestRadicalBranchTransportReview34h2(t *testing.T) {
	t.Run("shifted-merge-defect-1", func(t *testing.T) {
		expr := "1/(sqrt(x+100)*sqrt(x+99))"
		answer := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		xs := []complex128{complex(-103, 0.1), complex(-103, -0.1), complex(1.3, 0.1), complex(1.3, -0.1)}
		requireCorrectAt(t, expr, answer, nil, xs)
	})
	t.Run("shifted-merge-defect-1-variation", func(t *testing.T) {
		expr := "1/(sqrt(x-50)*sqrt(x-51))"
		answer := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		xs := []complex128{
			complex(20, 0.1), complex(20, -0.1), complex(49, 0.2), complex(49, -0.2),
			complex(60, 0.1), complex(60, -0.1),
		}
		requireCorrectAt(t, expr, answer, nil, xs)
	})
	t.Run("triple-radical-defect-2", func(t *testing.T) {
		expr := "(3*x^2+6*x+2)/(2*(sqrt(x)*sqrt(x+1)*sqrt(x+2)))"
		answer := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		xs := []complex128{complex(-1.5, 0.1), complex(-1.5, -0.1), complex(-3.1, 0.1), complex(-3.1, -0.1), complex(1.3, 0.1), complex(1.3, -0.1)}
		requireCorrectAt(t, expr, answer, nil, xs)
	})
	t.Run("quadruple-radical-defect-2-variation", func(t *testing.T) {
		expr := "(4*x^3+18*x^2+22*x+6)/(2*sqrt(x)*sqrt(x+1)*sqrt(x+2)*sqrt(x+3))"
		answer := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		xs := []complex128{
			complex(-0.5, 0.1), complex(-0.5, -0.1), complex(-1.5, 0.1), complex(-1.5, -0.1),
			complex(-2.5, 0.1), complex(-2.5, -0.1), complex(-4.1, 0.1), complex(-4.1, -0.1),
			complex(1.3, 0.1), complex(1.3, -0.1),
		}
		requireCorrectAt(t, expr, answer, nil, xs)
	})
	t.Run("more-than-three-params-defect-3", func(t *testing.T) {
		xs := []complex128{complex(1.3, 0.1), complex(1.3, -0.1), complex(-1.7, 0.1), complex(-1.7, -0.1)}
		for _, expr := range []string{
			"sqrt(a)*sqrt(a*x) + b + c + d",
			"sqrt(z)*sqrt(z*x) + b*x + c*x^2 + d",
			// five parameters (f, not e: the builder reads e as Euler's number)
			"sqrt(a)*sqrt(a*x) + b + c + d + f",
		} {
			answer := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
			radicalParam := "a"
			if strings.Contains(expr, "sqrt(z)") {
				radicalParam = "z"
			}
			params := []map[string]complex128{
				{radicalParam: 2.3, "b": 1.7, "c": 0.9, "d": -1.3, "f": 0.4},
				{radicalParam: -1.1, "b": 2.9, "c": -0.6, "d": 2.1, "f": -2.2},
			}
			requireCorrectAt(t, expr, answer, params, xs)
		}
	})
}

func TestStripParensAroundNumericCoeffKeepsExpressions(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		// an expression that merely evaluates to an integer keeps its parentheses
		{"(1/4*(-1 - 1)*sqrt(1 + x))/(-1)", "(1/4*(-1 - 1)*sqrt(1 + x))/(-1)"},
		{"x*(2 - 5)*y", "x*(2 - 5)*y"},
		// a lone integer literal is still unwrapped
		{"(-2)*x", "-2*x"},
		{"(3)*sqrt(x)", "3*sqrt(x)"},
	} {
		if got := stripParensAroundNumericCoeff(tc.in); got != tc.want {
			t.Fatalf("stripParensAroundNumericCoeff(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

// The public simplify command is read as an identity, so it may merge or split square roots
// only where the rewrite holds on every branch: its output must equal its input as a function.
func TestPublicSimplifyKeepsBranches(t *testing.T) {
	signs := []map[string]complex128{{"a": 2.3}, {"a": -1.3}}
	for _, tc := range []struct {
		in, mustContain string
	}{
		{"sqrt(x)*sqrt(x+1)", ""},
		{"sqrt(x)/sqrt(x+1)", ""},
		{"sqrt((x+1)/x)", ""},
		{"sqrt(a)*sqrt(a*x)", ""},
		{"sqrt(x^3)", ""},
		// branch-safe merges still happen
		{"sqrt(1-x)*sqrt(1+x)", "sqrt(1 - x^2)"},
		{"sqrt(2)*sqrt(x)", "sqrt(2*x)"},
	} {
		out, err := SimplifyStringWithRenderMode(tc.in, "x", OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", tc.in, err)
		}
		if tc.mustContain != "" && !strings.Contains(out, tc.mustContain) {
			t.Fatalf("%s: expected the branch-safe merge %q, got %q", tc.in, tc.mustContain, out)
		}
		inAST, _ := parserParseOrFail(t, tc.in)
		outAST, _ := parserParseOrFail(t, out)
		for _, p := range signs {
			for _, x := range radicalTransportTestXs {
				env := map[string]complex128{"x": x, "a": p["a"]}
				want, e1 := cdEval(inAST, "x", env)
				got, e2 := cdEval(outAST, "x", env)
				if e1 != nil || e2 != nil {
					continue
				}
				if d := got.v - want.v; real(d)*real(d)+imag(d)*imag(d) > 1e-18 {
					t.Fatalf("simplify(%s) = %q differs at x=%v a=%v: %v vs %v", tc.in, out, x, p["a"], got.v, want.v)
				}
			}
		}
	}
}

func TestSqrtMergeIsBranchSafe(t *testing.T) {
	for _, tc := range []struct {
		a, b string
		want bool
	}{
		{"1-x", "1+x", true},   // opposite slopes, never negative together
		{"2-x", "3+x", true},   // negative on (2,inf) and (-inf,-3)
		{"2", "x", true},       // positive number
		{"x", "x+1", false},    // same slope: both negative for x < -1
		{"x-5", "-x-5", false}, // opposite slopes but both negative on (-5,5)
		{"a", "a*x", false},    // parameter of unknown sign
		{"x^2+1", "x", false},  // not linear: undecided, so not merged
	} {
		a, _ := parserParseOrFail(t, tc.a)
		b, _ := parserParseOrFail(t, tc.b)
		if got := sqrtMergeIsBranchSafe(a, b, "x"); got != tc.want {
			t.Fatalf("sqrtMergeIsBranchSafe(%s, %s) = %v, want %v", tc.a, tc.b, got, tc.want)
		}
	}
}

func parserParseOrFail(t *testing.T, s string) (ast.Expr, bool) {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return e, true
}

// requireExprEquivalent checks, by complex AD (values only, not derivatives -- these two
// expressions are meant to be the SAME function, not antiderivative/integrand pairs), that
// inStr and outStr agree at every sample and every parameter binding for which both are
// evaluable, and that at least one sample was evaluable for each binding.
func requireExprEquivalent(t *testing.T, inStr, outStr, variable string, paramSets []map[string]complex128, xs []complex128) {
	t.Helper()
	inAST, errs := parser.Parse(inStr)
	if len(errs) > 0 || inAST == nil {
		t.Fatalf("parse input %q: %v", inStr, errs)
	}
	outAST, errs := parser.Parse(outStr)
	if len(errs) > 0 || outAST == nil {
		t.Fatalf("parse output %q: %v", outStr, errs)
	}
	if len(paramSets) == 0 {
		paramSets = []map[string]complex128{nil}
	}
	for _, p := range paramSets {
		checked := 0
		for _, x := range xs {
			env := map[string]complex128{}
			for k, v := range p {
				env[strings.ToLower(k)] = v
			}
			env[strings.ToLower(variable)] = x
			want, e1 := cdEval(inAST, variable, env)
			got, e2 := cdEval(outAST, variable, env)
			if e1 != nil || e2 != nil {
				continue
			}
			checked++
			if d := got.v - want.v; real(d)*real(d)+imag(d)*imag(d) > 1e-16 {
				t.Fatalf("%q and %q differ at %s=%v (params=%v): got %v want %v", inStr, outStr, variable, x, p, got.v, want.v)
			}
		}
		if checked == 0 {
			t.Fatalf("%q vs %q: no evaluable sample points for params=%v", inStr, outStr, p)
		}
	}
}

// TestCancelSameRadicandFactors is the direct AST in/out coverage for Ferratica-34h2's
// cancelSameRadicandFactors: every case is checked both for the expected substrings (does/does not
// contain) and, by requireExprEquivalent, that the rewrite did not change the value of the
// expression -- the function is display-only and must be exact.
func TestCancelSameRadicandFactors(t *testing.T) {
	for _, tc := range []struct {
		name          string
		in            string
		variable      string
		params        []string
		mustContain   []string
		mustNotHave   []string
		wantUnchanged bool
		paramSets     []map[string]complex128
		xs            []complex128
	}{
		{
			// The measured defect from the file header: substituting the kept generator
			// sqrt(1+u) back into the answer leaves it multiplying its own reciprocal (through
			// the "^1" wrapper substituteSqrtRadicals now also collapses), which cancels exactly.
			name:        "kept generator cancels against its own reciprocal",
			in:          "((-2)*sqrt(1 + u))/((sqrt(u + u^2)*sqrt(1 + u))/(u + 1))^1",
			variable:    "u",
			mustContain: []string{"sqrt(u + u^2)"},
			mustNotHave: []string{"sqrt(1 + u)", "^1"},
			xs: []complex128{
				complex(-2.3, 0.1), complex(-2.3, -0.1), complex(-0.4, 0.1), complex(-0.4, -0.1),
				complex(1.7, 0.1), complex(1.7, -0.1),
			},
		},
		{
			name:        "same radicand squared has no sqrt left",
			in:          "sqrt(x)*sqrt(x)",
			variable:    "x",
			mustNotHave: []string{"sqrt"},
			xs:          []complex128{complex(1.3, 0.1), complex(1.3, -0.1), complex(-0.7, 0.1), complex(-0.7, -0.1)},
		},
		{
			// Different radicands (x vs x+1): nothing combines, so the quotient is untouched.
			name:          "different radicands in a quotient are untouched",
			in:            "sqrt(x)/sqrt(x+1)",
			variable:      "x",
			wantUnchanged: true,
			xs:            []complex128{complex(1.3, 0.1), complex(1.3, -0.1), complex(-0.3, 0.1), complex(-0.3, -0.1)},
		},
		{
			// x and a*x are different radicands for unknown-sign a: they must NOT be merged into
			// a*sqrt(x^2)-style square, unlike the sqrt(A)*sqrt(B)->sqrt(A*B) rewrite this whole
			// file exists to undo (file header, Ferratica-d0i8/34h2).
			name:          "different radicands sharing a parameter are not merged",
			in:            "sqrt(a)*sqrt(a*x)",
			variable:      "x",
			params:        []string{"a"},
			wantUnchanged: true,
			paramSets:     []map[string]complex128{{"a": 2.3}, {"a": -1.7}},
			xs:            []complex128{complex(1.3, 0.1), complex(1.3, -0.1), complex(-0.7, 0.1), complex(-0.7, -0.1)},
		},
		{
			// (x^3)^(1/3)/x is a cube root of 1 that depends on x: exp(-2*pi*i/3) at -1.7 + 0.1*i.
			name:        "a root of a perfect power is not its base",
			in:          "(x^3)^(1/3)*x^2/x",
			variable:    "x",
			mustContain: []string{"(x^3)^(1/3)"},
			xs:          []complex128{complex(1.3, 0.1), complex(-1.7, 0.1), complex(-1.7, -0.1), complex(0.2, 1.4)},
		},
		{
			// Integer powers of the identical non-radical factor x cancel across the division
			// (x^1 * x^-1 = x^0, dropped), leaving just the radical.
			name:        "integer powers of the same factor cancel across a division",
			in:          "x*sqrt(x)/x",
			variable:    "x",
			mustContain: []string{"sqrt(x)"},
			mustNotHave: []string{"/x"},
			xs:          []complex128{complex(1.3, 0.1), complex(1.3, -0.1), complex(-0.7, 0.1), complex(-0.7, -0.1)},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			inAST, errs := parser.Parse(tc.in)
			if len(errs) > 0 || inAST == nil {
				t.Fatalf("parse %q: %v", tc.in, errs)
			}
			outAST := cancelSameRadicandFactors(inAST, tc.variable, tc.params)
			out := formatExpr(outAST)
			if tc.wantUnchanged {
				if want := formatExpr(inAST); out != want {
					t.Fatalf("cancelSameRadicandFactors(%q) = %q, want unchanged %q", tc.in, out, want)
				}
			}
			for _, s := range tc.mustContain {
				if !strings.Contains(out, s) {
					t.Fatalf("cancelSameRadicandFactors(%q) = %q, missing %q", tc.in, out, s)
				}
			}
			for _, s := range tc.mustNotHave {
				if strings.Contains(out, s) {
					t.Fatalf("cancelSameRadicandFactors(%q) = %q, still contains %q", tc.in, out, s)
				}
			}
			requireExprEquivalent(t, tc.in, out, tc.variable, tc.paramSets, tc.xs)
		})
	}
}

// TestCancelSameRadicandFactorsEndToEnd is the motivating case from the file header run through
// the full pipeline: the kept generator sqrt(1+u) that transportAnswerRadicalsToIntegrandDetailed
// introduces for 1/(u*sqrt(u+u^2)) cancels exactly against its own reciprocal, and
// cancelSameRadicandFactors is what makes that visible in the printed answer instead of leaving a
// "^1" wrapper and a spurious extra sqrt(1+u).
func TestCancelSameRadicandFactorsEndToEnd(t *testing.T) {
	const expr = "1/(u*sqrt(u+u^2))"
	answer, err := IntegrateString(expr, "u")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if strings.Contains(answer, "sqrt(1 + u)") || strings.Contains(answer, "^1") {
		t.Fatalf("IntegrateString(%q) = %q still carries the uncancelled kept generator or a bare ^1", expr, answer)
	}
	// requireCorrectAt itself hardcodes the differentiation variable "x" (every OTHER case in
	// this file integrates w.r.t. x); this integrand is w.r.t. u, so the same
	// verifyByComplexADAtRootSumAware check it wraps is called directly here instead.
	xs := []complex128{
		complex(-2, 0.1), complex(-2, -0.1), complex(-0.5, 0.1), complex(-0.5, -0.1),
		complex(1.3, 0.1), complex(1.3, -0.1),
	}
	v, err := verifyByComplexADAtRootSumAware(answer, expr, "u", nil, xs)
	if err != nil || v.checked < len(xs)/2 || v.worst > 1e-8 {
		t.Fatalf("%s = %q is wrong somewhere (checked=%d worst=%v err=%v excluded=%v)",
			expr, answer, v.checked, v.worst, err, v.excluded)
	}
}

// TestCancelSameRadicandFactorsDoesNotDefeatComplexityGuard is a regression test for a hang
// cancelSameRadicandFactors introduced as a side effect of doing its job correctly
// (Ferratica-34h2): verificationASTFieldBuildTooLarge (verification.go) estimates how
// expensive an exact field-build certificate would be from a cheap syntactic proxy that keys
// repeated radicals by their formatExpr STRING. transportAnswerRadicalsToIntegrandDetailed used
// to run that estimate on the CANCELLED candidate; cancelSameRadicandFactors legitimately removes
// redundant same-radicand copies, so the estimate read artificially low and let
// radicalTransportCertifiesExactly attempt an exact certificate that was genuinely expensive to
// build (not a bug in the certificate, just uncosted), hanging for over a minute on
// x^2*sqrt((-a+x)/(b-x)) alone. The fix evaluates the guard on the PRE-cancellation form instead
// (radical_branch_transport.go, transportAnswerRadicalsToIntegrandDetailed). Every case here must
// finish well inside the tight (unscaled) 15s per-case budget; before the fix, the reproducing
// case ran past 60s.
func TestCancelSameRadicandFactorsDoesNotDefeatComplexityGuard(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"x*sqrt((-a+x)/(b-x))", []string{"a", "b"}},
		{"sqrt((-a+x)/(b-x))", []string{"a", "b"}},
		{"x^2*sqrt((-a+x)/(b-x))", []string{"a", "b"}}, // the measured reproducer
		{"x^3*sqrt((-a+x)/(b-x))", []string{"a", "b"}}, // one power further into the same family
		{"x*sqrt((x-a)/(2-x))", []string{"a"}},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateParamOrTimeout(t, tc.expr, "x", tc.params, 15*time.Second)
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", tc.expr, got)
			}
		})
	}
}

// Radicands over transcendental constants are outside F = Q(params)(x): the builder names pi
// "c1" internally, and a coefficient built from it used to print that name into an answer.
func TestSqrtRadicandRationalRejectsTranscendentalConstants(t *testing.T) {
	for _, s := range []string{"pi/2", "pi*x", "exp(1)*x", "2/pi"} {
		e, errs := parser.Parse(s)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", s, errs)
		}
		if rf := sqrtRadicandRational(e, "x", nil); rf != nil {
			t.Fatalf("sqrtRadicandRational(%q) = %s, want nil (not in Q(x))", s, rf)
		}
	}
	for _, s := range []string{"a*x", "x^2+1", "2*x/3"} {
		e, _ := parser.Parse(s)
		if rf := sqrtRadicandRational(e, "x", []string{"a"}); rf == nil {
			t.Fatalf("sqrtRadicandRational(%q) = nil, want a rational radicand", s)
		}
	}
	// The builder reads these roots as x, -x or -2, which is not their principal value everywhere.
	for _, s := range []string{"(x^3)^(1/3)", "cbrt(x^3)", "sqrt(x^2)", "((x+1)^2)^(1/2)*x", "x+(-8)^(1/3)", "cbrt(-1)*x",
		"exp(log(x^3)/3)", "exp((1/2)*log(x^2))"} {
		e, _ := parser.Parse(s)
		if rf := sqrtRadicandRational(e, "x", nil); rf != nil {
			t.Fatalf("sqrtRadicandRational(%q) = %s, which is another value for some x", s, rf)
		}
	}
	for _, s := range []string{"sqrt(4)*x", "8^(1/3)+x", "exp(2*log(x))", "exp(-log(x))"} {
		e, _ := parser.Parse(s)
		if rf := sqrtRadicandRational(e, "x", nil); rf == nil {
			t.Fatalf("sqrtRadicandRational(%q) = nil, want the rational value it has for every x", s)
		}
	}
	// No answer may carry the builder's internal constant names.
	out, _ := transportAnswerRadicalsToIntegrand("sqrt(pi/2)*FresnelS(sqrt(2/pi)*x)", "sin(x^2)", "x")
	if strings.Contains(out, "c1") {
		t.Fatalf("an internal constant name leaked into a transported answer: %q", out)
	}
}

func TestRadicalTransportSingleHigherDegreeTrace(t *testing.T) {
	for _, r := range []string{"(x^4+exp(x))^(1/4)", "(x^4+exp(2*x))^(1/4)"} {
		answer := "log((" + r + "-x)/(" + r + "+x))-2*arctan(x/" + r + ")"
		f := "(x-4)/" + r
		if strings.Contains(r, "2*x") {
			f = "(2*x-4)/" + r
		}
		if !radicalTransportCertifiesExactlyWith(answer, f, "x", true) {
			t.Errorf("missed %s", answer)
		}
		if radicalTransportCertifiesExactlyWith(answer+"+x", f, "x", true) {
			t.Error("accepted altered derivative")
		}
	}
	for _, bad := range []string{"(x^4)^(1/4)", "((x+exp(x))^2)^(1/4)", "(-4*x^4)^(1/4)"} {
		if radicalTransportCertifiesExactlyWith(bad, "1", "x", true) {
			t.Errorf("accepted %s as x", bad)
		}
	}
}
