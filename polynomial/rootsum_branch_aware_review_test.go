package polynomial

// Ferratica-bv3j, review round: five defects of the first branch-aware rendered verifier,
// each reproduced before it was fixed and pinned here with the family it belongs to.
//
//	R1  the cancellation guard was measured against |D(answer)| and ran BEFORE the 256-bit arbiter,
//	    so a WRONG answer whose derivative nearly vanished on a component was discarded instead of
//	    refuted and the verdict was Match.
//	R2  the cut guard discarded every sample of a binding in which a parameter-only radical sits on
//	    its cut (sqrt(b), b < 0), so a parametric answer was never tested at the sign that
//	    separates sqrt(a*x) from sqrt(a)*sqrt(x), and rsVerdictOf skipped that binding silently.
//	R3  the 22 samples missed the disagreement sectors of a merged radicand of degree >= 8.
//	R4  (documentation) one confirmed sample anywhere in C is a Mismatch, including a sample on a
//	    remote component for an answer that is a correct REAL antiderivative.
//	R5  256-bit confirmation inherits the float64 rounding of the lifted transcendental values, so a
//	    correct identity between lifted values times a huge coefficient looked like a confirmed
//	    mismatch.
//
// Every expected sign below was cross-checked with the independent 110-digit Python oracle (no
// shared code with the Go evaluators) when this file was written.

import (
	"fmt"
	"math"
	"math/cmplx"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// rsReviewAverageAnswer is (1/2)*(wrong) + (1/2)*(right) for the two Sigma answers of the same
// integrand: its derivative is the mean of the two derivatives, which is the integrand where the
// wrong one agrees and EXACTLY ZERO where the wrong one is minus the integrand (D wrong = -f and
// D right = f on a component where the merge has unwinding number K != 0). A derivative that
// vanishes on a component is the situation the old cancellation guard mistook for noise.
func rsReviewAverageAnswer(wrong, right string) string {
	return "(1/2)*(" + wrong + ") + (1/2)*(" + right + ")"
}

// R1. A wrong answer whose derivative vanishes (or nearly vanishes) on a component is refuted.
func TestRenderedRootSumVanishingDerivativeIsRefutedNotDiscarded(t *testing.T) {
	type tc struct{ name, integrand, wrong, right string }
	cases := []tc{
		{"numeric c=1", "1/(x*sqrt(-1+x)*sqrt(1+x))",
			"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)",
			"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)"},
		{"numeric c=2", "1/(x*sqrt(-2+x)*sqrt(2+x))",
			"Σ_{z: 4*z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 4) + 4*z)",
			"Σ_{z: 4*z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-2 + x)*sqrt(2 + x) + 4*z)"},
		{"numeric c=3", "1/(x*sqrt(-3+x)*sqrt(3+x))",
			"Σ_{z: 9*z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 9) + 9*z)",
			"Σ_{z: 9*z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-3 + x)*sqrt(3 + x) + 9*z)"},
		{"leading coefficient 2", "1/(x*sqrt(-1+2*x)*sqrt(1+2*x))",
			"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(4*x^2 - 1) + z)",
			"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + 2*x)*sqrt(1 + 2*x) + z)"},
		{"parametric (x+c)", "1/((x+c)*sqrt(x-1)*sqrt(x+1))",
			"Σ_{z: (c^2 - 1)*z^2 - 1 = 0} z*log(z*sqrt(x^2 - 1) - z*c - z*x - 1)",
			"Σ_{z: (c^2 - 1)*z^2 - 1 = 0} z*log(z*sqrt(x - 1)*sqrt(x + 1) - z*c - z*x - 1)"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			// Controls: the wrong answer is a Mismatch, the right one a Match.
			if got := verifyRenderedRootSumNumeric(c.integrand, c.wrong, "x"); got != renderedMismatch {
				t.Fatalf("control: the merged answer has verdict %v, want Mismatch", got)
			}
			if got := verifyRenderedRootSumNumeric(c.integrand, c.right, "x"); got != renderedMatch {
				t.Fatalf("control: the transported answer has verdict %v, want Match", got)
			}
			avg := rsReviewAverageAnswer(c.wrong, c.right)
			if got := verifyRenderedRootSumNumeric(c.integrand, avg, "x"); got != renderedMismatch {
				t.Errorf("answer whose derivative vanishes on a component: verdict %v, want Mismatch\n  %s", got, avg)
			}
		})
	}

	// The same answer with the two blocks weighted 1/4 + eps and 1/4 - eps: D(answer) is eps*f
	// instead of exactly zero on the component, so whether float64 returns exactly 0 or ~1e-17 there
	// (and so whether the old guard's `got.d != 0` clause was skipped) is rounding luck. Both
	// the one-block form and the split form must be refuted for every eps.
	for _, eps := range []string{"1/200000000000", "1/2000000", "0"} {
		wrong := fmt.Sprintf("Σ_{z: z^2 + 1 = 0} ((1/4 + %s)*z)*log(sqrt(x^2 - 1) + z) + Σ_{z: z^2 + 1 = 0} ((1/4 - %s)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)", eps, eps)
		if got := verifyRenderedRootSumNumeric("1/(x*sqrt(-1+x)*sqrt(1+x))", wrong, "x"); got != renderedMismatch {
			t.Errorf("eps=%s: verdict %v, want Mismatch", eps, got)
		}
	}
	oneBlock := "Σ_{z: z^2 + 1 = 0} ((1/4)*z)*log((sqrt(x^2 - 1) + z)*(sqrt(-1 + x)*sqrt(1 + x) + z))"
	if got := verifyRenderedRootSumNumeric("1/(x*sqrt(-1+x)*sqrt(1+x))", oneBlock, "x"); got != renderedMismatch {
		t.Errorf("single-block product form: verdict %v, want Mismatch", got)
	}
}

// R1, at the level of one sample: with the derivative at ~1e-17 against an integrand of size 1, the
// state is Mismatch (not unusable), and it does not depend on whether got.d is exactly 0.
func TestRsClassifySampleVanishingDerivativeIsMismatchNotUnusable(t *testing.T) {
	const integrand = "1/(x*sqrt(-1+x)*sqrt(1+x))"
	for _, eps := range []string{"1/200000000000", "0"} {
		answer := fmt.Sprintf("Σ_{z: z^2 + 1 = 0} ((1/4 + %s)*z)*log(sqrt(x^2 - 1) + z) + Σ_{z: z^2 + 1 = 0} ((1/4 - %s)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)", eps, eps)
		aExpr, blocks, err := rsBuildEnvExpr(answer)
		if err != nil {
			t.Fatal(err)
		}
		iExpr, _ := parser.Parse(integrand)
		roots, ok := rsRecoverBindingRoots(blocks, nil, "x")
		if !ok {
			t.Fatal("root recovery declined")
		}
		for _, x := range []complex128{complex(-6.3, 0.1), complex(-3.1, -0.1), complex(-1.7, 0.1)} {
			st, rel := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", x)
			if st != rsSampleMismatch || rel < 0.5 {
				t.Errorf("eps=%s x=%v: state %d rel %.3g, want a confirmed mismatch of size ~1", eps, x, st, rel)
			}
		}
		// The right half-plane is where the merge is right: those samples still match.
		if st, _ := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", complex(2.3, 0.1)); st != rsSampleMatch {
			t.Errorf("eps=%s: right half-plane sample state %d, want match", eps, st)
		}
	}
}

// R1 (the other side of the same rule): a float64 AGREEMENT that is noise-dominated is still not
// evidence. The guard is measured against |integrand| and applies to agreements.
//
// The two blocks below are the same function of x written two ways, with coefficients +K and -K, so
// the exact derivative of their difference is 0 and float64 leaves a rounding residue of size
// ~1e-16*K. At K = 1e7 the residue is ~1e-9, far inside the 1e-6 match tolerance, so float64
// "agrees" -- yet the largest term is 1e7 against an integrand of size 0.2 (ratio ~5e7 >
// rsMaxCancellation), the regime in which an agreement to 1e-6 says nothing. At K = 1e3 the same
// construction is an honest Match.
func TestRsClassifySampleNoiseDominatedAgreementIsUnusable(t *testing.T) {
	const integrand = "1/(x^2+1)"
	build := func(k string) (aExpr ast.Expr, blocks []numericRootSumBlock, roots []rsBlockRoots) {
		answer := "Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + Σ_{z: z^2 - 1 = 0} " + k + "*log((x + z)*(x + 2)/(x + 2)) - Σ_{z: z^2 - 1 = 0} " + k + "*log(x + z)"
		aExpr, blocks, err := rsBuildEnvExpr(answer)
		if err != nil {
			t.Fatal(err)
		}
		roots, ok := rsRecoverBindingRoots(blocks, nil, "x")
		if !ok {
			t.Fatal("root recovery declined")
		}
		return aExpr, blocks, roots
	}
	iExpr, _ := parser.Parse(integrand)
	x := complex(2.3, 0.1)

	// The construction is in the regime it claims to be in.
	aExpr, blocks, roots := build("10000000")
	aEnv, iEnv := newRsEnv(blocks, rsRoots64(roots), "x"), newRsEnv(nil, nil, "x")
	aEnv.syms["x"], iEnv.syms["x"] = rsDual{x, 1}, rsDual{x, 1}
	got, ok1 := aEnv.rsEval(aExpr)
	want, ok2 := iEnv.rsEval(iExpr)
	if !ok1 || !ok2 {
		t.Fatal("evaluation failed")
	}
	if r := cmplx.Abs(got.d-want.v) / cmplx.Abs(want.v); r > rsMatchTol {
		t.Fatalf("float64 does not agree (%.3g): the construction is not in the noise-dominated regime", r)
	}
	if ratio := aEnv.maxTermMag / cmplx.Abs(want.v); ratio <= rsMaxCancellation {
		t.Fatalf("maxTermMag/|integrand| = %.3g, not noise-dominated", ratio)
	}
	if st, _ := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", x); st != rsSampleUnusable {
		t.Errorf("noise-dominated float64 agreement: state %d, want unusable", st)
	}

	// The honest version of the same answer matches.
	aExpr, blocks, roots = build("1000")
	if st, _ := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", x); st != rsSampleMatch {
		t.Errorf("K = 1e3: state %d, want match", st)
	}
}

func rsRoots64(roots []rsBlockRoots) [][]complex128 {
	out := make([][]complex128, len(roots))
	for i := range roots {
		out[i] = roots[i].r64
	}
	return out
}

// R2. A parameter-only radical on its cut (sqrt(b), b < 0) no longer voids the binding.
func TestRenderedRootSumNegativeParameterConstantRadicalIsTested(t *testing.T) {
	const (
		integrand = "sqrt(a*x)/(x*sqrt(x)*sqrt(-1+x)*sqrt(1+x))"
		// sqrt(a*x) = sqrt(a)*sqrt(x) only where the unwinding number of the split vanishes: for
		// a > 0 everywhere, for a < 0 on NO component in the right half-plane (the oracle gives
		// rel = 2.000 at a = -0.55, x = 2.3+0.1i and ~1e-109 at a = 0.3).
		split   = "sqrt(a)*Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)"
		correct = "(sqrt(a*x)/sqrt(x))*Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z)"
	)
	if got := verifyRenderedRootSumNumeric(integrand, split, "x"); got != renderedMismatch {
		t.Errorf("sqrt(a)*Sigma for sqrt(a*x): verdict %v, want Mismatch (wrong for a < 0)", got)
	}
	if got := verifyRenderedRootSumNumeric(integrand, correct, "x"); got != renderedMatch {
		t.Errorf("(sqrt(a*x)/sqrt(x))*Sigma: verdict %v, want Match", got)
	}

	// Every binding is exercised: no binding is skipped because sqrt(a) sits on its cut.
	for _, tc := range []struct{ integrand, answer string }{
		{"sqrt(a)/(x*sqrt(-1+x)*sqrt(1+x))", "(sqrt(a))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z))"},
		{"1/(x*sqrt(a)*sqrt(-1+x)*sqrt(1+x))", "((1)/(sqrt(a)))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z))"},
		{"sqrt(-a)/(x*sqrt(-1+x)*sqrt(1+x))", "(sqrt(-a))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z))"},
		{"log(b)/(x*sqrt(-1+x)*sqrt(1+x))", "(log(b))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z))"},
		{"b^(3/2)/(x*sqrt(-1+x)*sqrt(1+x))", "(b^(3/2))*(Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(-1 + x)*sqrt(1 + x) + z))"},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			iExpr, _ := parser.Parse(tc.integrand)
			aExpr, blocks, err := rsBuildEnvExpr(tc.answer)
			if err != nil {
				t.Fatal(err)
			}
			params := rsVerifyParams(iExpr, "x")
			bindings := rsVerifyBindings(params)
			res, err := rsAgreementOn(iExpr, aExpr, blocks, "x", bindings, rsVerifySamples)
			if err != nil {
				t.Fatal(err)
			}
			for bi, r := range res {
				if r.mismatch || r.usable != len(rsVerifySamples) || r.agree != r.usable {
					t.Errorf("binding %d %v: %+v, want every one of %d samples usable and agreeing", bi, bindings[bi], r, len(rsVerifySamples))
				}
			}
			if got := verifyRenderedRootSumNumeric(tc.integrand, tc.answer, "x"); got != renderedMatch {
				t.Errorf("verdict %v, want Match", got)
			}
		})
	}
}

// R2. The sheet of a pure-constant argument on the cut is the closed top, in BOTH evaluators and
// whatever the sign of the zero imaginary part that produced it.
func TestRsConstantOnCutTakesTheClosedTopSheetInBothEvaluators(t *testing.T) {
	negZero := math.Copysign(0, -1)
	if got := rsCanon(complex(-2, negZero)); math.Signbit(imag(got)) {
		t.Errorf("rsCanon kept a -0 imaginary part: %v", got)
	}
	// "-a" for a = 2: float64 negation gives (-2, -0); math/cmplx alone would return -i*sqrt(2).
	for _, tc := range []struct {
		src       string
		wantFirst complex128
	}{
		{"sqrt(-a)", complex(0, math.Sqrt(2))},
		{"log(-a)", complex(math.Log(2), math.Pi)},
		{"(-a)^(1/2)", complex(0, math.Sqrt(2))},
		{"(-a)^(1/3)", complex(math.Cbrt(2)/2, math.Cbrt(2)*math.Sqrt(3)/2)},
	} {
		tc := tc
		t.Run(tc.src, func(t *testing.T) {
			e, errs := parser.Parse(tc.src)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			binding := map[string]complex128{"a": complex(2, 0)}
			env := newRsEnv(nil, nil, "x")
			env.syms["a"] = rsConst(binding["a"])
			got, ok := env.rsEval(e)
			if !ok {
				t.Fatal("float64 evaluation failed")
			}
			if cmplx.Abs(got.v-tc.wantFirst) > 1e-12 {
				t.Errorf("float64: %v, want %v", got.v, tc.wantFirst)
			}
			if env.minCut < rsCutTol {
				t.Errorf("a pure-constant argument with an exactly zero imaginary part was guarded (minCut %g)", env.minCut)
			}
			big, ok := newRsBigEnv(binding)
			if !ok {
				t.Fatal("big env")
			}
			bv, ok := big.evalTop(e)
			if !ok {
				t.Fatal("256-bit evaluation failed")
			}
			c, _ := bv.v.c128()
			if cmplx.Abs(c-tc.wantFirst) > 1e-12 {
				t.Errorf("256-bit: %v, want %v (the same sheet)", c, tc.wantFirst)
			}
		})
	}

	// The guard stays for everything that is not an exact real constant: an argument that depends
	// on the variable or on a bound root (Newton noise in x or in a root decides the sheet), a
	// constant with a merely SMALL imaginary part, and a cut that is not the negative real axis.
	for _, tc := range []struct {
		name, src string
		bindZ     bool // bind the block variable z to the negative real -2 and declare the block
		x         complex128
		guarded   bool
	}{
		{"exact real constant", "sqrt(-a)", false, complex(2, 0), false},
		{"exact real constant under log", "log(-a)", false, complex(2, 0), false},
		{"exact real constant, fractional power", "(-a)^(1/3)", false, complex(2, 0), false},
		{"depends on the variable", "sqrt(-x)", false, complex(2, 0), true},
		{"mentions the variable", "sqrt(a*x - 6)", false, complex(2, 0), true},
		{"depends on a bound root", "sqrt(z)", true, complex(2, 0), true},
		{"root inside a constant expression", "sqrt(a*z + 2)", true, complex(2, 0), true},
		{"constant with a small imaginary part", "sqrt(-a + i/1000000000000)", false, complex(2, 0), true},
		{"asin on its cut is not exempt", "asin(a + 1)", false, complex(2, 0), true},
	} {
		e, errs := parser.Parse(tc.src)
		if len(errs) > 0 {
			t.Fatalf("%q: %v", tc.src, errs)
		}
		var blocks []numericRootSumBlock
		if tc.bindZ {
			blocks = []numericRootSumBlock{{zVar: "z"}}
		}
		env := newRsEnv(blocks, nil, "x")
		env.syms["a"] = rsConst(complex(2, 0))
		env.syms["x"] = rsDual{tc.x, 1}
		if tc.bindZ {
			env.syms["z"] = rsConst(complex(-2, 0))
		}
		if _, ok := env.rsEval(e); !ok {
			t.Fatalf("%s %q: evaluation failed", tc.name, tc.src)
		}
		if guarded := env.minCut < rsCutTol; guarded != tc.guarded {
			t.Errorf("%s %q: guarded = %v (minCut %g), want %v", tc.name, tc.src, guarded, env.minCut, tc.guarded)
		}
	}
}

// R2. The verdict does not rest on one sign: a Match needs every parameter exercised at both.
func TestRsSignCoverage(t *testing.T) {
	params := []string{"a", "b"}
	bindings := []map[string]complex128{
		{"a": 0.3, "b": 0.7}, {"a": -0.55, "b": -1.4}, {"a": 1.9, "b": -0.45},
	}
	agree := func(n ...int) []rsBindingAgreement {
		out := make([]rsBindingAgreement, len(n))
		for i, v := range n {
			out[i] = rsBindingAgreement{agree: v, usable: v}
		}
		return out
	}
	for _, tc := range []struct {
		name string
		res  []rsBindingAgreement
		want bool
	}{
		{"all bindings agree", agree(5, 5, 5), true},
		{"the all-negative binding was skipped, b still has both signs through binding 3", agree(5, 0, 5), false},
		{"only the all-positive binding agrees", agree(5, 0, 0), false},
		{"only negative bindings agree", agree(0, 5, 0), false},
		{"nothing agrees", agree(0, 0, 0), false},
	} {
		if got := rsSignCoverage(params, bindings, tc.res); got != tc.want {
			t.Errorf("%s: coverage %v, want %v", tc.name, got, tc.want)
		}
	}
	if !rsSignCoverage(nil, []map[string]complex128{nil}, agree(1)) {
		t.Errorf("a parameter-free problem is covered trivially")
	}
	// The five standard bindings give every parameter index both signs among bindings 1..4.
	for n := 1; n <= 12; n++ {
		names := make([]string, n)
		for i := range names {
			names[i] = fmt.Sprintf("p%02d", i)
		}
		bs := rsVerifyBindings(names)
		if !rsSignCoverage(names, bs, agree(1, 1, 1, 1, 1)) {
			t.Errorf("n=%d: the standard bindings do not cover both signs of every parameter", n)
		}
	}
}

// R2, at the verdict level: an answer that could only be tested with its parameter positive is not
// a Match. sqrt(a + i*1e-12) is a constant with a SMALL imaginary part, so for a < 0 it sits within
// 1e-12 of its cut and the guard (rightly) discards every such sample: the two negative bindings
// are skipped, the three positive ones agree, and the old verdict was Match for an identity that was
// never examined for a < 0. The same answer with sqrt(a) (exactly real, exempt from the guard) is
// tested at both signs and Matches.
func TestRenderedRootSumOneSignOnlyIsNotAMatch(t *testing.T) {
	const sigma = "Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z)"
	oneSign := func(f string) (string, string) {
		return f + "/(x^2+1)", "(" + f + ")*" + sigma
	}
	integrand, answer := oneSign("sqrt(a + i/1000000000000)")
	iExpr, _ := parser.Parse(integrand)
	aExpr, blocks, err := rsBuildEnvExpr(answer)
	if err != nil {
		t.Fatal(err)
	}
	params := rsVerifyParams(iExpr, "x")
	bindings := rsVerifyBindings(params)
	res, err := rsAgreementOn(iExpr, aExpr, blocks, "x", bindings, rsVerifySamples)
	if err != nil {
		t.Fatal(err)
	}
	for bi, r := range res {
		neg := real(bindings[bi]["a"]) < 0
		if neg && r.agree != 0 || !neg && r.agree == 0 {
			t.Fatalf("binding %d (a = %v): %+v; the construction expects exactly the negative bindings to be skipped", bi, bindings[bi]["a"], r)
		}
	}
	if rsVerdictOf(res) != renderedMatch {
		t.Fatalf("rsVerdictOf = %v: the construction expects the positive bindings alone to give a Match", rsVerdictOf(res))
	}
	if rsSignCoverage(params, bindings, res) {
		t.Errorf("rsSignCoverage accepted a parameter that was only ever positive")
	}
	if got := verifyRenderedRootSumNumeric(integrand, answer, "x"); got != renderedDecline {
		t.Errorf("verdict %v, want Decline (a was never exercised negative)", got)
	}
	integrand, answer = oneSign("sqrt(a)")
	if got := verifyRenderedRootSumNumeric(integrand, answer, "x"); got != renderedMatch {
		t.Errorf("sqrt(a): verdict %v, want Match (tested at both signs)", got)
	}
}

// R3. The samples visit narrow disagreement sectors. For the merged radicand sqrt(x^(2m) - 1) =
// sqrt(x^m - 1)*sqrt(x^m + 1) the unwinding number is nonzero on sectors of 180/m degrees, which
// the strip and four far points miss from m = 4 on.
func TestRenderedRootSumSamplesVisitNarrowDisagreementSectors(t *testing.T) {
	for m := 1; m <= 8; m++ {
		m := m
		t.Run(fmt.Sprintf("m=%d", m), func(t *testing.T) {
			integrand := fmt.Sprintf("%d/(x*sqrt(x^%d-1)*sqrt(x^%d+1))", m, m, m)
			answer := fmt.Sprintf("Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^%d - 1) + z)", 2*m)
			if got := verifyRenderedRootSumNumeric(integrand, answer, "x"); got != renderedMismatch {
				t.Errorf("verdict %v, want Mismatch (D(answer) = -integrand on sectors of %g degrees)", got, 180/float64(m))
			}
			right := fmt.Sprintf("Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^%d - 1)*sqrt(x^%d + 1) + z)", m, m)
			if got := verifyRenderedRootSumNumeric(integrand, right, "x"); got != renderedMatch {
				t.Errorf("the integrand's own radicals: verdict %v, want Match", got)
			}
		})
	}

	// The sweep is what catches m = 4: the original 22 samples alone return no mismatch.
	integrand := "4/(x*sqrt(x^4-1)*sqrt(x^4+1))"
	answer := "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^8 - 1) + z)"
	iExpr, _ := parser.Parse(integrand)
	aExpr, blocks, _ := rsBuildEnvExpr(answer)
	old, err := rsAgreementOn(iExpr, aExpr, blocks, "x", rsVerifyBindings(nil), radicalTransportSamples)
	if err != nil || len(old) != 1 || old[0].mismatch || old[0].agree != len(radicalTransportSamples) {
		t.Fatalf("the original samples were expected to miss the sectors: %+v, %v", old, err)
	}
	full, err := rsAgreementOn(iExpr, aExpr, blocks, "x", rsVerifyBindings(nil), rsVerifySamples)
	if err != nil || len(full) != 1 || !full[0].mismatch {
		t.Fatalf("the sweep must find the sectors: %+v, %v", full, err)
	}
	// The pinned witness of the reproduction: x = 2 + 0.83i (the oracle gives rel = 2.000 there).
	roots, _ := rsRecoverBindingRoots(blocks, nil, "x")
	if st, rel := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", complex(2, 0.83)); st != rsSampleMismatch || math.Abs(rel-2) > 1e-9 {
		t.Errorf("x=2+0.83i: state %d rel %.12g, want a mismatch of relative error 2", st, rel)
	}
}

// R3. The sweep: contains the original samples, no sweep sample lies on a real or imaginary axis or
// a diagonal (all multiples of 15 degrees), and every 15-degree sector of the plane holds a sample
// at each of three radii.
func TestRsVerifySamplesSweepCoversEverySector(t *testing.T) {
	if len(rsVerifySamples) != len(radicalTransportSamples)+72 {
		t.Fatalf("%d samples, want the %d original ones plus 72", len(rsVerifySamples), len(radicalTransportSamples))
	}
	for i, x := range radicalTransportSamples {
		if rsVerifySamples[i] != x {
			t.Fatalf("rsVerifySamples[%d] = %v, want the original sample %v", i, rsVerifySamples[i], x)
		}
	}
	radii := map[int]map[int]bool{}
	for _, x := range rsVerifySamples[len(radicalTransportSamples):] {
		ri := int(math.Round(cmplx.Abs(x) * 100))
		if radii[ri] == nil {
			radii[ri] = map[int]bool{}
		}
		deg := math.Atan2(imag(x), real(x)) * 180 / math.Pi
		if deg < 0 {
			deg += 360
		}
		if off := math.Mod(deg, 15); off < 1 || off > 14 {
			t.Errorf("%v (%.2f degrees) is within a degree of an axis or diagonal", x, deg)
		}
		radii[ri][int(deg/15)] = true
	}
	if len(radii) != 3 {
		t.Fatalf("expected 3 radii, got %d", len(radii))
	}
	for r, sectors := range radii {
		if len(sectors) != 24 {
			t.Errorf("radius %g covers %d of 24 sectors of 15 degrees", float64(r)/100, len(sectors))
		}
	}
}

// R4. Mismatch means "wrong at a point of C", not "wrong on R". sqrt(x^2+1)*sqrt(x^2+4) merged into
// sqrt(x^4+5*x^2+4) has radicands positive on R, so the answer is a correct REAL antiderivative
// (RUBI's criterion), but it differs by a sign on a remote component of C. The verdict says so, and
// the documented consequence holds: the disagreement is NOT on the real line or in the strip.
func TestRenderedRootSumMismatchIsAStatementAboutTheComplexPlane(t *testing.T) {
	const (
		integrand = "(4*x^3+10*x)/(2*sqrt(x^2+1)*sqrt(x^2+4)*(x^4+5*x^2+5))"
		answer    = "Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^4 + 5*x^2 + 4) + z)"
	)
	if got := verifyRenderedRootSumNumeric(integrand, answer, "x"); got != renderedMismatch {
		t.Fatalf("verdict %v, want Mismatch (a sign on a remote component of C)", got)
	}
	iExpr, _ := parser.Parse(integrand)
	aExpr, blocks, _ := rsBuildEnvExpr(answer)
	// On the real axis and in the whole strip Im = +-0.1 the answer is right.
	var real, strip []complex128
	for _, x := range []float64{-6.3, -3.1, -1.7, -0.55, 0.35, 2.3, 7.9} {
		real = append(real, complex(x, 0))
	}
	strip = append(strip, radicalTransportSamples[:18]...)
	for name, samples := range map[string][]complex128{"real axis": real, "strip": strip} {
		res, err := rsAgreementOn(iExpr, aExpr, blocks, "x", rsVerifyBindings(nil), samples)
		if err != nil || len(res) != 1 || res[0].mismatch || res[0].agree != len(samples) {
			t.Errorf("%s: %+v, %v, want agreement at every sample", name, res, err)
		}
	}
	// The disagreement lives at a far point, where the oracle gives rel = 2.000.
	roots, _ := rsRecoverBindingRoots(blocks, nil, "x")
	if st, rel := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", complex(1.1, 3)); st != rsSampleMismatch || math.Abs(rel-2) > 1e-9 {
		t.Errorf("x=1.1+3i: state %d rel %.12g, want a mismatch of relative error 2", st, rel)
	}
}

// R5. A correct identity between transcendental values times a huge coefficient is not a confirmed
// mismatch. Since Ferratica-mdz9k the 256-bit evaluator computes exp, log, sin, cos (and tan,
// the hyperbolics) EXACTLY, so identities among them are now decided outright (Match); asin, atan,
// atanh and arccos are still lifted from complex128, so an identity through a LIFTED value differs
// from the integrand by (rounding of the lift) x (coefficient) and is adjudicated as ambiguous
// (Decline). A genuine error of the same answer is still refuted.
func TestRenderedRootSumLiftedValueIdentityIsNotAMismatch(t *testing.T) {
	const integrand = "1/(x^2+1)"
	for _, tc := range []struct {
		name, answer string
		want         renderedVerdict
	}{
		{"sin^2 + cos^2 = 1, coefficient 1e11",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 100000000000*x*(sin(x)^2 + cos(x)^2) - 100000000000*x", renderedMatch},
		{"sin^2 + cos^2 = 1, coefficient 1e9",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 1000000000*x*(sin(x)^2 + cos(x)^2) - 1000000000*x", renderedMatch},
		{"exp(x)*exp(-x) = 1, coefficient 1e11",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 100000000000*x*exp(x)*exp(-x) - 100000000000*x", renderedMatch},
		// At these sizes the lifting error alone exceeds the 1e-2 mismatch threshold (the old
		// verifier confirmed a mismatch at all 22 samples of each): only the sensitivity of the
		// 256-bit result to the lifted values keeps them from being refuted.
		{"sin^2 + cos^2 = 1, coefficient 1e20",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 100000000000000000000*x*(sin(x)^2 + cos(x)^2) - 100000000000000000000*x", renderedMatch},
		{"exp(x)*exp(-x) = 1, coefficient 1e16",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 10000000000000000*x*exp(x)*exp(-x) - 10000000000000000*x", renderedMatch},
		{"log(x) + log(2) = log(2*x), coefficient 1e18",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 1000000000000000000*x*(log(x) + log(2) - log(2*x))", renderedMatch},
		// An identity through a LIFTED value (asin) times 1e11: sin(asin(z)) = z for every z, but the
		// lifted asin carries ~1e-16 relative error, which the coefficient amplifies.
		{"sin(asin(x/3)) = x/3 through a lifted asin, coefficient 1e11",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 100000000000*x*(sin(asin(x/3)) - x/3)", renderedDecline},
		// Genuinely wrong answers with the same huge terms are still refuted: the error is far
		// larger than anything the lifting could produce.
		{"sin^2 + cos^2 with a real error of 1",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 100000000000*x*(sin(x)^2 + cos(x)^2) - 100000000001*x", renderedMismatch},
		{"sin^2 + cos^2 with a real error of 1e10",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 100000000000*x*(sin(x)^2 + cos(x)^2) - 50000000000*x", renderedMismatch},
		{"a plain wrong answer",
			"Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + x", renderedMismatch},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := verifyRenderedRootSumNumeric(integrand, tc.answer, "x")
			if tc.want == renderedDecline {
				// The lifted-value row: the contract is "never a Mismatch"; Decline is expected.
				if got == renderedMismatch {
					t.Errorf("verdict Mismatch, want not Mismatch")
				}
				return
			}
			if got != tc.want {
				t.Errorf("verdict %v, want %v", got, tc.want)
			}
		})
	}
}

// R5, at the level of one sample and of the sensitivity itself.
func TestRsBigLiftSensitivity(t *testing.T) {
	const integrand = "1/(x^2+1)"
	x := complex(2.3, 0.1)
	sens := func(answer string) float64 {
		aExpr, blocks, err := rsBuildEnvExpr(answer)
		if err != nil {
			t.Fatal(err)
		}
		iExpr, _ := parser.Parse(integrand)
		roots, ok := rsRecoverBindingRoots(blocks, nil, "x")
		if !ok {
			t.Fatal("root recovery declined")
		}
		s, ok := rsBigLiftSensitivity(aExpr, iExpr, blocks, roots, nil, "x", x)
		if !ok {
			t.Fatal("sensitivity evaluation failed")
		}
		return s
	}
	// A root sum with constant coefficients sees log only through v'/v: no sensitivity at all.
	if s := sens("Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z)"); s != 0 {
		t.Errorf("constant-coefficient root sum: sensitivity %g, want exactly 0", s)
	}
	// sin and cos are exact since Ferratica-mdz9k: an identity among them has no sensitivity.
	if s := sens("Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 100000000000*x*(sin(x)^2 + cos(x)^2) - 100000000000*x"); s != 0 {
		t.Errorf("exact sin/cos identity: sensitivity %g, want exactly 0", s)
	}
	// asin is exact off its cuts since RUBI batch 24 (rootsum_highprec_inverse_cuts.go): no sensitivity.
	if s := sens("Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 10000000000000*x*(sin(asin(x/3)) - x/3)"); s != 0 {
		t.Errorf("exact asin identity: sensitivity %g, want exactly 0", s)
	}
	// An identity through the LIFTED atan, times 1e13, responds to a 1e-13 perturbation of the lift.
	big := sens("Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 10000000000000*x*(tan(atan(x/3)) - x/3)")
	// (about 2*1e-13*1e11*|x| / |integrand| = 0.2; far above the 1e-6 match tolerance)
	if big < 0.05 {
		t.Errorf("1e13*(tan(atan(x/3))-x/3): sensitivity %g, want >= 0.05", big)
	}
	// And the sensitivity is deterministic.
	if again := sens("Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z) + 10000000000000*x*(tan(atan(x/3)) - x/3)"); again != big {
		t.Errorf("sensitivity not deterministic: %g vs %g", big, again)
	}
	// The lift weights are in (-1, 1) and differ call to call.
	seen := map[float64]bool{}
	for k := 0; k < 64; k++ {
		for p := 0; p < 2; p++ {
			w := rsLiftWeight(p, k)
			if w < -1 || w >= 1 {
				t.Fatalf("weight(%d,%d) = %g out of range", p, k, w)
			}
			seen[w] = true
		}
	}
	if len(seen) < 120 {
		t.Errorf("only %d distinct lift weights in 128", len(seen))
	}
}
