package polynomial

// Ferratica-bv3j: the rendered root-sum verifier is branch-aware, deterministic and
// well-conditioned. Section tags (B1..B5) follow the bead's test plan; B6 is the unchanged
// existing suite in rootsum_rendered_verify_test.go and negative_constant_radical_test.go.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"math/rand"
	"strings"
	"testing"

	"ferratica/parser"
)

// rsTestPinned returns the pinned answer with the given corpus index.
func rsTestPinned(t *testing.T, list []rsPinnedAnswer, idx int) rsPinnedAnswer {
	t.Helper()
	for _, p := range list {
		if p.idx == idx {
			return p
		}
	}
	t.Fatalf("no pinned answer with idx %d", idx)
	return rsPinnedAnswer{}
}

// rsTestBlock parses a one-block root-sum string and returns its block.
func rsTestBlock(t *testing.T, src string) numericRootSumBlock {
	t.Helper()
	_, blocks, err := extractNumericRootSums(src)
	if err != nil || len(blocks) != 1 {
		t.Fatalf("extractNumericRootSums(%q): %d blocks, err=%v", src, len(blocks), err)
	}
	return blocks[0]
}

// --- B1 ---------------------------------------------------------------------------------------

// mergedRadicalRootSumCases are untransported pipeline answers in which the integrand's
// sqrt(A)*sqrt(B) was merged into sqrt(A*B). Each differentiates to the integrand only where
// the unwinding number of the merge vanishes (Corless-Jeffrey 1996, Thm 3); on the other
// component it differentiates to MINUS the integrand. The strings are pinned literally: they are
// what IntegrateString returned before the radical transport (bead mx1l) existed, and each was
// checked at 110 digits by an independent oracle (rel = 2.0 at the offending samples).
var mergedRadicalRootSumCases = []struct{ name, integrand, answer string }{
	{"RUBI 1.1.1.3 #838", "1/(x*sqrt(-1+x)*sqrt(1+x))",
		"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)"},
	{"RUBI 1.1.1.3 #843 (merged radical in the template)", "sqrt(-1+x)*sqrt(1+x)/x",
		"sqrt(x^2 - 1) + Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) - z)"},
	{"RUBI 1.1.1.3 #847", "1/((-1+x)^(3/2)*x*(1+x)^(3/2))",
		"(-sqrt(x^2 - 1))/(x^2 - 1) + Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) - z)"},
	{"c = 2", "1/(x*sqrt(-2+x)*sqrt(2+x))",
		"Σ_{z: 4*z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 4) + 4*z)"},
	{"c = 3", "1/(x*sqrt(-3+x)*sqrt(3+x))",
		"Σ_{z: 9*z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 9) + 9*z)"},
	{"c = 4", "1/(x*sqrt(-4+x)*sqrt(4+x))",
		"Σ_{z: 16*z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 16) + 16*z)"},
	{"leading coefficient 2", "1/(x*sqrt(-1+2*x)*sqrt(1+2*x))",
		"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(4*x^2 - 1) + z)"},
	{"factors written x-1, x+1", "1/(x*sqrt(x-1)*sqrt(x+1))",
		"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)"},
	{"factors in the other order", "1/(x*sqrt(1+x)*sqrt(-1+x))",
		"Σ_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)"},
	{"parametric (x+c)", "1/((x+c)*sqrt(x-1)*sqrt(x+1))",
		"Σ_{z: (c^2 - 1)*z^2 - 1 = 0} z*log(z*sqrt(x^2 - 1) - z*c - z*x - 1)"},
	{"rational radicand sqrt(a+b/x)", "sqrt(a+b/x)",
		"sqrt(x^2*a + x*b) + Σ_{z: 4*a*z^2 - b^2 = 0} z*log((2*z / x)*sqrt(x^2*a + x*b) + b)"},
	{"rational radicand 1/(x*sqrt(a+b/x))", "1/(x*sqrt(a+b/x))",
		"Σ_{z: a*z^2 - 1 = 0} z*log(1 + (z / x)*sqrt(x^2*a + x*b))"},
	{"Euler variable inside the log, degree 6", "x/((x^3+2)*sqrt(-1+x)*sqrt(1+x))",
		"(1/2)*(Σ_{z: -2187*z^6 + 972*z^4 + 16 = 0} z*log((-486*z^5 - 1296*z^4 - 1674*z^3 - 144*z^2 + 192*z - 128)*((sqrt(1*x^2 + 0*x + (-1)) - 1*x)) + 3159*z^5 + 486*z^4 - 756*z^3 + 288*z^2 - 8))"},
}

func TestRenderedRootSumBranchAwareRejectsMergedRadical(t *testing.T) {
	check := func(name, integrand, answer string) {
		t.Run(name, func(t *testing.T) {
			if got := verifyRenderedRootSumNumeric(integrand, answer, "x"); got != renderedMismatch {
				t.Errorf("verdict = %v, want Mismatch\nintegrand: %s\nanswer: %s", got, integrand, answer)
			}
			if RubiResultEquivalent(integrand, "x", answer, "x") {
				t.Errorf("RubiResultEquivalent = true for a branch-wrong answer\nintegrand: %s\nanswer: %s", integrand, answer)
			}
		})
	}
	for _, c := range mergedRadicalRootSumCases {
		check(c.name, c.integrand, c.answer)
	}
	// The sqrt(a+b/x^n) / x^k*sqrt(a+b/x) family of RUBI 1.1.3.x (harvested from the RUBI logs).
	for _, p := range rsPinnedBranchWrongAnswers {
		check(fmt.Sprintf("corpus %d %s", p.idx, p.integrand), p.integrand, p.answer)
	}
}

// TestRenderedRootSumRealAxisSamplingWasBlind documents the defect bv3j closes: the #838 answer
// differentiates to the integrand at every real x > 1 -- the only samples the old verifier took --
// and to its negative for Re x < -1.
func TestRenderedRootSumRealAxisSamplingWasBlind(t *testing.T) {
	c := mergedRadicalRootSumCases[0]
	aExpr, blocks, err := rsBuildEnvExpr(c.answer)
	if err != nil {
		t.Fatal(err)
	}
	iExpr, _ := parser.Parse(c.integrand)
	roots, ok := rsRecoverBindingRoots(blocks, nil, "x")
	if !ok {
		t.Fatal("root recovery declined")
	}
	for _, tc := range []struct {
		x    complex128
		want rsSampleState
	}{
		{complex(2.3, 0), rsSampleMatch}, // the old verifier's region: Match
		{complex(7.9, 0.1), rsSampleMatch},
		{complex(1.3, -0.1), rsSampleMatch},
		{complex(-3.1, 0.1), rsSampleMismatch}, // the other component of the function algebra
		{complex(-6.3, -0.1), rsSampleMismatch},
		{complex(-1.2, -3.0), rsSampleMismatch},
	} {
		st, rel := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", tc.x)
		if st != tc.want {
			t.Errorf("x=%v: state %d rel %.3g, want %d", tc.x, st, rel, tc.want)
		}
		if st == rsSampleMismatch && math.Abs(rel-2) > 1e-9 {
			t.Errorf("x=%v: mismatch rel %.12g, want 2 (D(answer) = -integrand)", tc.x, rel)
		}
	}
}

// --- B2 ---------------------------------------------------------------------------------------

// The rgft answer merges sqrt(1-2x)*sqrt(3+5x) into sqrt(-10x^2-x+3), but the leading
// coefficients -2 and 5 have opposite signs, so the unwinding number of the merge is 0 off the
// real axis (a CLEARCUT merge): the answer is correct everywhere and must still Match.
func TestRenderedRootSumBranchAwareAcceptsClearcutMerge(t *testing.T) {
	if got := verifyRenderedRootSumNumeric(rgftIntegrandRootSum, rgftAnswerRootSum, "x"); got != renderedMatch {
		t.Fatalf("clearcut merge: verdict %v, want Match", got)
	}
	// And the verifier is not simply accepting everything near this shape.
	for name, bad := range map[string]string{
		"log coefficient":  strings.Replace(rgftAnswerRootSum, "((1/2)*z)", "((1/3)*z)", 1),
		"rational part":    strings.Replace(rgftAnswerRootSum, "(-2/5)*", "(-3/5)*", 1),
		"defining polynom": strings.Replace(rgftAnswerRootSum, "z^2 + 7 = 0", "z^2 + 8 = 0", 1),
	} {
		if bad == rgftAnswerRootSum {
			t.Fatalf("%s: corruption did not change the string", name)
		}
		if got := verifyRenderedRootSumNumeric(rgftIntegrandRootSum, bad, "x"); got == renderedMatch {
			t.Errorf("%s: corrupted clearcut answer accepted", name)
		}
	}
}

// --- B3 ---------------------------------------------------------------------------------------

// Correct RUBI-log answers that the float64 verifier refuted or declined for numerical reasons.
func TestRenderedRootSumNoConditioningFalseMismatch(t *testing.T) {
	if len(rsPinnedCorrectAnswers) < 20 {
		t.Fatalf("pin table shrank to %d entries", len(rsPinnedCorrectAnswers))
	}
	for _, p := range rsPinnedCorrectAnswers {
		p := p
		t.Run(fmt.Sprintf("corpus %d %s", p.idx, p.integrand), func(t *testing.T) {
			if got := verifyRenderedRootSumNumeric(p.integrand, p.answer, "x"); got != renderedMatch {
				t.Errorf("verdict = %v, want Match (a correct antiderivative)", got)
			}
		})
	}
}

// TestRsClassifySampleFloat64NoiseCannotDecide: float64 disagreement is evidence of nothing until
// the same sample survives a 256-bit re-evaluation, in BOTH directions.
//
// The correct antiderivative of 1/(x^2+1) is padded with 1e20*(x^2+x)/(x+1) - 1e20*x, which is
// identically 0 but whose float64 derivative is noise of size ~1e4 (1e20 times a rounding error):
// float64 alone would report a gross mismatch of a CORRECT answer. At 256 bits the cancellation is
// exact to 1e-57, so every sample is a Match. Padding the same answer with a genuine error of 0.5
// in the derivative is invisible to float64 under that noise, but the 256-bit re-evaluation sees it:
// Mismatch.
func TestRsClassifySampleFloat64NoiseCannotDecide(t *testing.T) {
	const integrand = "1/(x^2+1)"
	const good = "Σ_{z: 4*z^2 + 1 = 0} z*log(x + 2*z)"
	const noise = " + 100000000000000000000*(x^2 + x)/(x + 1) - 100000000000000000000*x"
	if got := verifyRenderedRootSumNumeric(integrand, good, "x"); got != renderedMatch {
		t.Fatalf("baseline: verdict %v, want Match", got)
	}
	samples := radicalTransportSamples
	for _, c := range []struct {
		name, answer string
		want         rsSampleState
	}{
		{"correct answer under float64 noise", good + noise, rsSampleMatch},
		{"real error under float64 noise", good + noise + " + (1/2)*x", rsSampleMismatch},
	} {
		aExpr, blocks, err := rsBuildEnvExpr(c.answer)
		if err != nil {
			t.Fatal(err)
		}
		iExpr, _ := parser.Parse(integrand)
		roots, ok := rsRecoverBindingRoots(blocks, nil, "x")
		if !ok {
			t.Fatal("root recovery declined")
		}
		r64 := [][]complex128{roots[0].r64}
		float64Noisy := 0
		for _, x := range samples {
			st, rel := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", x)
			if st != c.want {
				t.Errorf("%s at %v: state %d rel %.3g, want %d", c.name, x, st, rel, c.want)
			}
			// the premise: float64 alone is far from the truth at this sample
			aEnv, iEnv := newRsEnv(blocks, r64, "x"), newRsEnv(nil, nil, "x")
			aEnv.syms["x"], iEnv.syms["x"] = rsDual{x, 1}, rsDual{x, 1}
			got, ok1 := aEnv.rsEval(aExpr)
			want, ok2 := iEnv.rsEval(iExpr)
			if ok1 && ok2 && cmplx.Abs(got.d-want.v)/cmplx.Abs(want.v) > rsMismatchTol {
				float64Noisy++
			}
			if c.want == rsSampleMatch && st == rsSampleMatch && rel > 1e-40 {
				t.Errorf("%s at %v: rescued sample has 256-bit rel %.3g, want < 1e-40", c.name, x, rel)
			}
		}
		if float64Noisy < len(samples)/2 {
			t.Errorf("%s: float64 was only noisy at %d of %d samples; the premise of the test is gone", c.name, float64Noisy, len(samples))
		}
		verdict := verifyRenderedRootSumNumeric(integrand, c.answer, "x")
		wantV := renderedMatch
		if c.want == rsSampleMismatch {
			wantV = renderedMismatch
		}
		if verdict != wantV {
			t.Errorf("%s: verdict %v, want %v", c.name, verdict, wantV)
		}
	}
}

// --- B4 ---------------------------------------------------------------------------------------

func TestRsRecoverRootsWideDynamicRange(t *testing.T) {
	blk := rsTestBlock(t, "Σ_{z: -6499837226778624*d^5*b^13*z^6 + 117649 = 0} z*log(x - z)")
	const b, d = 3.1, 1.7
	r64, r256, ok := rsRecoverRoots(blk, map[string]complex128{"b": b, "d": d}, "x")
	if !ok || len(r64) != 6 || len(r256) != 6 {
		t.Fatalf("roots: ok=%v n=%d", ok, len(r64))
	}
	// z^6 = 117649 / (6499837226778624 d^5 b^13), exactly, in rationals of the float64 bindings.
	rb, rd := new(big.Rat).SetFloat64(b), new(big.Rat).SetFloat64(d)
	den := new(big.Rat).SetInt64(6499837226778624)
	for i := 0; i < 5; i++ {
		den.Mul(den, rd)
	}
	for i := 0; i < 13; i++ {
		den.Mul(den, rb)
	}
	target := rsBFloat().SetRat(new(big.Rat).Quo(big.NewRat(117649, 1), den))
	for i, z := range r256 {
		z6, _ := rsBigPowInt(z, 6)
		rel := rsBFloat().Quo(rsBigAbs(rsBigSub(z6, rsBigReal(target))), target)
		if rel.Cmp(rsPow2(200)) > 0 {
			t.Errorf("root %d: |z^6 - target|/target = %s, want < 2^-200", i, rel.Text('g', 5))
		}
		if a := cmplx.Abs(r64[i]); math.Abs(a-8.97e-4) > 5e-6 {
			t.Errorf("root %d: |z| = %.6g, want about 8.97e-4 (the float64 interpolation gave 2.2e-3)", i, a)
		}
	}

	// A genuine zero root: z*(a + b*z^3) at a = 0.3, b = 0.7 has roots {0, three cube roots of -a/b}.
	zero := rsTestBlock(t, "Σ_{z: z*(a + b*z^3) = 0} z*log(x - z)")
	r64, r256, ok = rsRecoverRoots(zero, map[string]complex128{"a": 0.3, "b": 0.7}, "x")
	if !ok || len(r256) != 4 {
		t.Fatalf("zero-root polynomial: ok=%v n=%d (the residual floor must admit a root at 0)", ok, len(r256))
	}
	zeros, cubes := 0, 0
	want := -0.3 / 0.7
	for i, z := range r256 {
		if a, _ := rsBigAbs(z).Float64(); a < 1e-50 {
			zeros++
			continue
		}
		z3, _ := rsBigPowInt(z, 3)
		if f, _ := z3.re.Float64(); math.Abs(f-want) < 1e-14 && math.Abs(cmplx.Abs(r64[i])-math.Cbrt(-want)) < 1e-14 {
			cubes++
		}
	}
	if zeros != 1 || cubes != 3 {
		t.Errorf("zero-root polynomial: %d zero roots and %d cube roots, want 1 and 3 (roots %v)", zeros, cubes, r64)
	}
}

func TestRsRecoverRootsDeclines(t *testing.T) {
	bind := map[string]complex128{"a": 0.3}
	for _, c := range []struct{ name, src string }{
		{"repeated root", "Σ_{z: z^2 = 0} z*log(x - z)"},
		{"triple root", "Σ_{z: z^3 = 0} z*log(x - z)"},
		// Relative to the roots' scale (rsMinRootSeparatio*max|z|): 1 +- 3.2e-7 collide, while +-3.2e-7 alone
		// are well separated and recovered (TestRsRecoverRootsTinyWellSeparatedRoots).
		{"near-colliding roots", "Σ_{z: z^2 - 2*z + 1 - 0.0000000000001 = 0} z*log(x - z)"},
		{"constant polynomial", "Σ_{z: 1 = 0} z*log(x - z)"},
		{"degree drop", "Σ_{z: 0*z^3 + z + 1 = 0} z*log(x - z)"},
		{"not a polynomial", "Σ_{z: z^2 + 1/z = 0} z*log(x - z)"},
		{"unbound parameter", "Σ_{z: z^2 - q = 0} z*log(x - z)"},
		{"degree above the cap", fmt.Sprintf("Σ_{z: z^%d - 2 = 0} z*log(x - z)", rsMaxRootDegree+1)},
		{"involves the variable", "Σ_{z: z^2 + x = 0} z*log(x - z)"},
	} {
		blk := rsTestBlock(t, c.src)
		if _, _, ok := rsRecoverRoots(blk, bind, "x"); ok {
			t.Errorf("%s: roots recovered, want a decline", c.name)
		}
	}
	// Positive controls: the same shapes with distinct roots are recovered.
	for _, src := range []string{
		"Σ_{z: z^2 - 0.3 = 0} z*log(x - z)",
		"Σ_{z: a*z^5 - 2*z - 1 = 0} z*log(x - z)",
		fmt.Sprintf("Σ_{z: z^%d - 2 = 0} z*log(x - z)", rsMaxRootDegree), // the cap itself is recovered
	} {
		if r, _, ok := rsRecoverRoots(rsTestBlock(t, src), bind, "x"); !ok || len(r) == 0 {
			t.Errorf("%s: roots not recovered", src)
		}
	}
}

// --- B5 ---------------------------------------------------------------------------------------

func TestRenderedRootSumDeterministicAndCaseExact(t *testing.T) {
	// 4 parameters: A, B, a, b. The old verifier lower-cased symbols, so A and a (and B and b) were
	// one parameter, the defining polynomial degenerated ((b*A - a*B)^4 = 0) and the Match was a
	// verdict on a degenerate slice. Case-exact binding makes it a genuine verification.
	p := rsTestPinned(t, rsPinnedCorrectAnswers, 229) // x^(7/2)*(A+B*x^2)/(a+b*x^2)
	if !strings.Contains(p.answer, "A^4") || !strings.Contains(p.answer, "a^5") {
		t.Fatalf("pin does not carry both cases of the parameters: %s", p.answer)
	}
	first := verifyRenderedRootSumNumeric(p.integrand, p.answer, "x")
	if first != renderedMatch {
		t.Fatalf("A/B/a/b answer: verdict %v, want Match", first)
	}
	for i := 0; i < 20; i++ {
		if got := verifyRenderedRootSumNumeric(p.integrand, p.answer, "x"); got != first {
			t.Fatalf("run %d: verdict %v differs from %v: the verdict is not deterministic", i, got, first)
		}
	}
	// Determinism of a Mismatch and of the same answers in a different map-iteration life: the
	// parameters are sorted, so the bound values cannot depend on iteration order.
	bad := rsTestPinned(t, rsPinnedBranchWrongAnswers, 597)
	for i := 0; i < 20; i++ {
		if got := verifyRenderedRootSumNumeric(bad.integrand, bad.answer, "x"); got != renderedMismatch {
			t.Fatalf("run %d: branch-wrong answer verdict %v, want Mismatch", i, got)
		}
	}

	// A and a must really be bound independently: a binding that gives them one value makes the
	// defining polynomial degenerate, and the roots are then refused.
	aExpr, blocks, err := rsBuildEnvExpr(p.answer)
	if err != nil {
		t.Fatal(err)
	}
	_ = aExpr
	same := map[string]complex128{"A": 0.7, "a": 0.7, "B": 1.3, "b": 1.3}
	if _, _, ok := rsRecoverRoots(blocks[0], same, "x"); ok {
		t.Error("roots recovered on the degenerate slice A=a, B=b (b*A - a*B = 0)")
	}
	distinct := map[string]complex128{"A": 0.3, "a": 0.7, "B": 1.3, "b": 0.9}
	if _, _, ok := rsRecoverRoots(blocks[0], distinct, "x"); !ok {
		t.Error("roots not recovered with distinct values for A, a, B, b")
	}
}

// A symbol that is bound only up to case is refused, never silently conflated with the bound one.
func TestRsRenderedAgreementRefusesCaseConflation(t *testing.T) {
	samples := []complex128{complex(0.3, 0.1)}
	binds := []map[string]complex128{{"a": 2.5}}
	// integrand a/(x^2-1); the answer says A, the binding only has a.
	_, err := rsRenderedAgreement("a/(x^2-1)", "Σ_{z: z^2 - 1 = 0} ((A/2)*z)*log(x - z)", "x", binds, samples)
	if err == nil || !strings.Contains(err.Error(), `"A"`) {
		t.Errorf("err = %v, want a refusal naming the unbound symbol A", err)
	}
	// The same answer in the integrand's own case is accepted (and is a correct antiderivative).
	res, err := rsRenderedAgreement("a/(x^2-1)", "Σ_{z: z^2 - 1 = 0} ((a/2)*z)*log(x - z)", "x", binds, samples)
	if err != nil || len(res) != 1 || res[0].agree != 1 || res[0].mismatch {
		t.Errorf("exact-case answer: res=%+v err=%v, want one agreeing sample", res, err)
	}
}

func TestRsVerifyBindingsDistinctDeterministicBothSigns(t *testing.T) {
	if got := rsVerifyBindings(nil); len(got) != 1 || len(got[0]) != 0 {
		t.Errorf("no parameters: %v, want exactly one empty binding", got)
	}
	for n := 1; n <= 14; n++ {
		params := make([]string, n)
		for i := range params {
			params[i] = fmt.Sprintf("p%02d", i)
		}
		a, b := rsVerifyBindings(params), rsVerifyBindings(params)
		if len(a) != 5 {
			t.Fatalf("n=%d: %d bindings, want 5", n, len(a))
		}
		pos, neg := make([]bool, n), make([]bool, n)
		for bi, m := range a {
			seen := map[float64]string{}
			for i, p := range params {
				v := m[p]
				if v != b[bi][p] {
					t.Fatalf("n=%d: binding %d parameter %s not deterministic", n, bi, p)
				}
				if imag(v) != 0 {
					t.Errorf("n=%d: parameter %s bound to the non-real %v", n, p, v)
				}
				f := real(v)
				if f == 1 || f == -1 || f == 0 {
					t.Errorf("n=%d: binding %d gives %s the degenerate value %v", n, bi, p, f)
				}
				if other, dup := seen[f]; dup {
					t.Errorf("n=%d: binding %d gives %s and %s the same value %v", n, bi, other, p, f)
				}
				seen[f] = p
				if f > 0 {
					pos[i] = true
				} else {
					neg[i] = true
				}
			}
		}
		for i := range params {
			if !pos[i] || !neg[i] {
				t.Errorf("n=%d: parameter index %d is not bound with both signs across the bindings", n, i)
			}
		}
	}
}

func TestRsVerifySamplesAreOffAxisOnBothSides(t *testing.T) {
	neg, pos := 0, 0
	for _, x := range radicalTransportSamples {
		if imag(x) == 0 {
			t.Errorf("sample %v lies on the real axis, where every merged radical pair agrees", x)
		}
		if real(x) < -1 {
			neg++
		}
		if real(x) > 1 {
			pos++
		}
	}
	if neg < 4 || pos < 4 {
		t.Errorf("samples cover Re x < -1 (%d) and Re x > 1 (%d) too thinly", neg, pos)
	}
}

// --- agreement core / classification --------------------------------------------------------------

func TestRsCutDistance(t *testing.T) {
	for _, c := range []struct {
		kind rsCutKind
		v    complex128
		want float64
	}{
		{rsCutNegReal, complex(2, 0), 1}, // right half-plane: no cut
		{rsCutNegReal, complex(-2, 0.1), 0.1 / math.Hypot(2, 0.1)},
		{rsCutNegReal, complex(-2, 0), 0},    // on the cut
		{rsCutNegReal, complex(0, 0), 0},     // branch point
		{rsCutNegReal, complex(0, 3), 1},     // imaginary axis is not the cut
		{rsCutOutsideRe, complex(0.5, 0), 1}, // asin/atanh are analytic on (-1, 1)
		{rsCutOutsideRe, complex(2, 0), 0},   // on the cut
		{rsCutOutsideRe, complex(-3, 0.3), 0.3 / math.Hypot(3, 0.3)},
		{rsCutImagAxis, complex(0, 0.5), 1}, // atan is analytic on (-i, i)
		{rsCutImagAxis, complex(0, 2), 0},   // on the cut
		{rsCutImagAxis, complex(0.2, -3), 0.2 / math.Hypot(0.2, 3)},
	} {
		if got := rsCutDistance(c.kind, c.v); math.Abs(got-c.want) > 1e-15 {
			t.Errorf("rsCutDistance(%d, %v) = %v, want %v", c.kind, c.v, got, c.want)
		}
	}
}

// A sample on the principal cut of a radical of the answer is unusable, not a match or a mismatch:
// sqrt(x^2 - 1) at x = 0.5 has the argument -0.75 exactly on the cut.
func TestRsClassifySampleCutGuard(t *testing.T) {
	c := mergedRadicalRootSumCases[0]
	aExpr, blocks, _ := rsBuildEnvExpr(c.answer)
	iExpr, _ := parser.Parse(c.integrand)
	roots, ok := rsRecoverBindingRoots(blocks, nil, "x")
	if !ok {
		t.Fatal("root recovery declined")
	}
	if st, _ := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", complex(0.5, 0)); st != rsSampleUnusable {
		t.Errorf("on-cut sample: state %d, want unusable", st)
	}
	if st, _ := rsClassifySample(aExpr, iExpr, blocks, roots, nil, "x", complex(0.5, 0.01)); st == rsSampleUnusable {
		t.Errorf("off-cut sample 0.01 from the axis: state unusable, want a decision")
	}
}

func TestRsRenderedAgreementContract(t *testing.T) {
	good := mergedRadicalRootSumCases[0]
	samples := []complex128{complex(2.3, 0.1), complex(4.7, -0.1), complex(-3.1, 0.1), complex(-6.3, -0.1)}

	// Errors: the question cannot be posed.
	for _, c := range []struct{ name, integrand, answer string }{
		{"not a root sum", good.integrand, "log(x)"},
		{"integrand does not parse", "1/(x*", good.answer},
		{"block variable is the variable", "1/(x^2+1)", "Σ_{x: x^2 + 1 = 0} x*log(x + 1)"},
		{"block variable occurs in the integrand", "z/(x^2+1)", "Σ_{z: z^2 + 1 = 0} z*log(x - z)"},
		{"defining polynomial involves the variable", "1/(x^2+1)", "Σ_{z: z^2 + x = 0} z*log(x + z)"},
		{"unbound symbol in the answer", "1/(x^2+1)", "Σ_{z: z^2 + 1 = 0} (q*z)*log(x - z)"},
		{"block variable shadows a parameter up to case", "Z/(x^2+1)", "Σ_{z: z^2 + 1 = 0} z*log(x - z)"},
	} {
		if _, err := rsRenderedAgreement(c.integrand, c.answer, "x", []map[string]complex128{{"Z": 2}}, samples); err == nil {
			t.Errorf("%s: no error", c.name)
		}
	}

	// Per-sample accounting on the branch-wrong answer: two samples agree, then a confirmed
	// mismatch stops the evaluation and leaves later bindings zero.
	res, err := rsRenderedAgreement(good.integrand, good.answer, "x", []map[string]complex128{nil, nil}, samples)
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 2 || res[0].agree != 2 || res[0].usable != 3 || !res[0].mismatch || res[0].ambiguous != 0 {
		t.Errorf("first binding = %+v, want agree 2, usable 3 (2 agreeing + the mismatch), mismatch", res[0])
	}
	if res[1] != (rsBindingAgreement{}) {
		t.Errorf("second binding = %+v, want zero (evaluation stops at the first confirmed mismatch)", res[1])
	}

	// A binding whose roots cannot be recovered is skipped, not refuted.
	deg := "Σ_{z: z^2 = 0} z*log(x + z + 2)"
	res, err = rsRenderedAgreement("1/(x^2+1)", deg, "x", []map[string]complex128{nil}, samples)
	if err != nil || res[0] != (rsBindingAgreement{}) {
		t.Errorf("degenerate roots: res=%+v err=%v, want a zero entry", res, err)
	}

	// No samples, no bindings: nothing to say.
	if res, err := rsRenderedAgreement(good.integrand, good.answer, "x", nil, samples); err != nil || len(res) != 0 {
		t.Errorf("no bindings: res=%v err=%v", res, err)
	}
}

// The verdict policy: a mismatch dominates; an unexplained disagreement or too few agreeing
// samples is a Decline; otherwise Match.
func TestRsVerdictOf(t *testing.T) {
	for _, c := range []struct {
		name string
		res  []rsBindingAgreement
		want renderedVerdict
	}{
		{"empty", nil, renderedDecline},
		{"enough", []rsBindingAgreement{{agree: 4, usable: 4}, {agree: 2, usable: 2}}, renderedMatch},
		{"too few", []rsBindingAgreement{{agree: 5, usable: 5}}, renderedDecline},
		{"mismatch dominates", []rsBindingAgreement{{agree: 50, usable: 50}, {agree: 1, usable: 2, mismatch: true}}, renderedMismatch},
		{"ambiguous poisons a match", []rsBindingAgreement{{agree: 50, usable: 50, ambiguous: 1}}, renderedDecline},
	} {
		if got := rsVerdictOf(c.res); got != c.want {
			t.Errorf("%s: %v, want %v", c.name, got, c.want)
		}
	}
}

// --- the 256-bit evaluator -------------------------------------------------------------------------

// rsBigEnv mirrors rsEnv node for node: they must agree to float64 accuracy on every function the
// float64 path supports, at points on both sides of the cuts.
func TestRsBigEnvMirrorsFloat64Evaluator(t *testing.T) {
	exprs := []string{
		"x^2 + a*x - b", "(x^2+a)/(x+b)", "sqrt(x^2 + a)", "sqrt(x)*sqrt(x+1)", "(x^2+a)^(3/2)",
		"(x+b)^(1/3)", "(x+b)^(-5/3)*a", "(a*x+b)^(7/6)", "(x+b)^(1/6)/(a+x)^(1/6)", "x^(-3)", "x^4",
		"log(x^2+1)/sqrt(x+a*a)", "exp(a*x)", "sin(x)*cos(x) + tan(x)", "atan(x/a)", "atanh(x/4)",
		"asin(x/4)", "pi*x + e", "-x + (+a)", "x^(1/2) + x^(3/2) + x^(-1/2)",
	}
	binds := map[string]complex128{"a": 0.7, "b": -1.3}
	for _, src := range exprs {
		e, errs := parser.Parse(src)
		if len(errs) > 0 || e == nil {
			t.Fatalf("parse %q: %v", src, errs)
		}
		for _, x := range []complex128{complex(0.3, 0.4), complex(-1.7, 0.2), complex(2.1, -0.6), complex(-0.55, -0.1)} {
			fe := newRsEnv(nil, nil, "x")
			be, _ := newRsBigEnv(binds)
			for k, v := range binds {
				fe.syms[k] = rsConst(v)
			}
			fe.syms["x"] = rsDual{x, 1}
			bx, _ := rsBigFromComplex(x)
			be.syms["x"] = rsBigDual{bx, rsBigOne()}
			f, ok1 := fe.rsEval(e)
			g, ok2 := be.evalTop(e)
			if !ok1 || !ok2 {
				t.Errorf("%s at %v: float64 ok=%v, 256-bit ok=%v", src, x, ok1, ok2)
				continue
			}
			gv, _ := g.v.c128()
			gd, _ := g.d.c128()
			if cmplx.Abs(f.v-gv) > 1e-11*(1+cmplx.Abs(f.v)) || cmplx.Abs(f.d-gd) > 1e-11*(1+cmplx.Abs(f.d)) {
				t.Errorf("%s at %v: float64 (%v, %v) vs 256-bit (%v, %v)", src, x, f.v, f.d, gv, gd)
			}
		}
	}
}

// The derivative factors are computed at 256 bits, not lifted from float64: d/dx sqrt(x^2-1) and
// d/dx (x^2+a)^(7/3) agree with their closed forms to 2^-240.
func TestRsBigEnvDerivativeIsExactAtPrecision(t *testing.T) {
	binds := map[string]complex128{"a": 0.7}
	for _, c := range []struct{ f, df string }{
		{"sqrt(x^2-1)", "x/sqrt(x^2-1)"},
		{"(x^2+a)^(7/3)", "(14/3)*x*(x^2+a)^(4/3)"},
		{"(x^2+a)^(-1/6)", "(-1/3)*x*(x^2+a)^(-7/6)"},
		{"(x+a)^(1/2)*(x+2)^(3/2)", "(1/2)*(x+a)^(-1/2)*(x+2)^(3/2) + (3/2)*(x+a)^(1/2)*(x+2)^(1/2)"},
		{"1/(x^3+a)", "-3*x^2/(x^3+a)^2"},
		{"atan(x^2)", "2*x/(1+x^4)"},
	} {
		f, _ := parser.Parse(c.f)
		df, _ := parser.Parse(c.df)
		for _, x := range []complex128{complex(0.3, 0.4), complex(-1.7, 0.2), complex(2.1, -0.6)} {
			be, _ := newRsBigEnv(binds)
			bx, _ := rsBigFromComplex(x)
			be.syms["x"] = rsBigDual{bx, rsBigOne()}
			fv, ok1 := be.evalTop(f)
			dv, ok2 := be.evalTop(df)
			if !ok1 || !ok2 {
				t.Fatalf("%s at %v: evaluation failed", c.f, x)
			}
			rel := rsBFloat().Quo(rsBigAbs(rsBigSub(fv.d, dv.v)), rsBigAbs(dv.v))
			if rel.Cmp(rsPow2(240)) > 0 {
				t.Errorf("%s at %v: |d - closed form|/|closed form| = %s, want < 2^-240", c.f, x, rel.Text('g', 5))
			}
		}
	}
}

func TestRsBigRootIsPrincipal(t *testing.T) {
	for _, q := range []int{3, 4, 5, 6, 12} {
		for _, a := range []complex128{complex(2, 0.1), complex(-2, 0.1), complex(-2, -0.1), complex(0.01, -3), complex(1e5, 1e-3)} {
			ba, _ := rsBigFromComplex(a)
			w, ok := rsBigRoot(ba, q)
			if !ok {
				t.Fatalf("q=%d a=%v: no root", q, a)
			}
			wq, _ := rsBigPowInt(w, q)
			rel := rsBFloat().Quo(rsBigAbs(rsBigSub(wq, ba)), rsBigAbs(ba))
			if rel.Cmp(rsPow2(240)) > 0 {
				t.Errorf("q=%d a=%v: |w^q - a|/|a| = %s", q, a, rel.Text('g', 5))
			}
			wc, _ := w.c128()
			if want := cmplx.Pow(a, complex(1/float64(q), 0)); cmplx.Abs(wc-want) > 1e-12*cmplx.Abs(want) {
				t.Errorf("q=%d a=%v: root %v is not the principal root %v", q, a, wc, want)
			}
		}
	}
	// principal square root on the cut: sqrt of a negative real is +i*sqrt|a| (closed on top).
	s := rsBigSqrt(rsBigReal(rsBFloat().SetInt64(-4)))
	if re, _ := s.re.Float64(); re != 0 {
		t.Errorf("Re sqrt(-4) = %v", re)
	}
	if im, _ := s.im.Float64(); im != 2 {
		t.Errorf("Im sqrt(-4) = %v, want +2", im)
	}
}

// Overflow, NaN and division by zero in the 256-bit evaluator are declines, never panics.
func TestRsBigEnvDeclinesInsteadOfPanicking(t *testing.T) {
	be, _ := newRsBigEnv(map[string]complex128{"a": 0})
	for _, src := range []string{"1/a", "a^(-2)", "x^(1/a)", "x^y", "tan(1/a)", "foo(x)", "x^(1/100)", "x^9999"} {
		e, errs := parser.Parse(src)
		if len(errs) > 0 {
			continue
		}
		be.syms["x"] = rsBigDual{rsBigReal(rsBFloat().SetInt64(2)), rsBigOne()}
		if v, ok := be.evalTop(e); ok {
			t.Errorf("%s: evaluated to %v, want a decline", src, v)
		}
	}
	if _, ok := newRsBigEnv(map[string]complex128{"a": cmplx.NaN()}); ok {
		t.Error("a NaN binding was accepted")
	}
}

// TestRsRecoverRootsRandomWideRangePolynomials: for random real-coefficient polynomials of degree
// 2..12 whose roots (real, and conjugate pairs) have moduli spread over six decades -- the shape
// that sank the float64 unit-circle interpolation -- every root is recovered to 1e-12 of its own
// size. The polynomials are built exactly in rationals from decimal roots, so the expected roots
// are known without any numerical root finder.
func TestRsRecoverRootsRandomWideRangePolynomials(t *testing.T) {
	rng := rand.New(rand.NewSource(20261002))
	tested := 0
	for trial := 0; trial < 80; trial++ {
		deg := 2 + rng.Intn(11)
		type root struct{ re, im *big.Rat }
		var roots []root
		poly := []*big.Rat{big.NewRat(1, 1)} // monic, ascending powers
		mulLinear := func(a, b *big.Rat) {   // poly *= (a*z + b)
			next := make([]*big.Rat, len(poly)+1)
			for i := range next {
				next[i] = new(big.Rat)
			}
			for i, c := range poly {
				next[i+1].Add(next[i+1], new(big.Rat).Mul(c, a))
				next[i].Add(next[i], new(big.Rat).Mul(c, b))
			}
			poly = next
		}
		mulQuad := func(re, im *big.Rat) {
			// quadratic z^2 - 2 re z + (re^2 + im^2)
			q := []*big.Rat{
				new(big.Rat).Add(new(big.Rat).Mul(re, re), new(big.Rat).Mul(im, im)),
				new(big.Rat).Mul(big.NewRat(-2, 1), re),
				big.NewRat(1, 1),
			}
			next := make([]*big.Rat, len(poly)+2)
			for i := range next {
				next[i] = new(big.Rat)
			}
			for i, c := range poly {
				for j, qc := range q {
					next[i+j].Add(next[i+j], new(big.Rat).Mul(c, qc))
				}
			}
			poly = next
		}
		decimal := func(mod float64, sign int) *big.Rat {
			v := int64(math.Round(mod * 1000))
			if v == 0 {
				v = 1
			}
			return big.NewRat(int64(sign)*v, 1000)
		}
		left := deg
		for left > 0 {
			mod := math.Pow(10, -3+6*rng.Float64()) // 1e-3 .. 1e3
			if left >= 2 && rng.Intn(2) == 0 {
				re := decimal(mod*math.Cos(1), 1-2*rng.Intn(2))
				im := decimal(mod*math.Sin(1)+0.002, 1)
				mulQuad(re, im)
				roots = append(roots, root{re, im}, root{re, new(big.Rat).Neg(im)})
				left -= 2
			} else {
				re := decimal(mod, 1-2*rng.Intn(2))
				mulLinear(big.NewRat(1, 1), new(big.Rat).Neg(re))
				roots = append(roots, root{re, new(big.Rat)})
				left--
			}
		}
		// print: sum (c_k)*z^k, as an integer polynomial after clearing denominators
		lcm := big.NewInt(1)
		for _, c := range poly {
			d := c.Denom()
			g := new(big.Int).GCD(nil, nil, lcm, d)
			lcm.Mul(lcm, new(big.Int).Quo(d, g))
		}
		var sb strings.Builder
		for k := len(poly) - 1; k >= 0; k-- {
			num := new(big.Int).Mul(poly[k].Num(), new(big.Int).Quo(lcm, poly[k].Denom()))
			if num.Sign() == 0 {
				continue
			}
			if sb.Len() > 0 {
				sb.WriteString(" + ")
			}
			fmt.Fprintf(&sb, "(%s)*z^%d", num.String(), k)
		}
		src := fmt.Sprintf("Σ_{z: %s = 0} z*log(x - z)", sb.String())
		_, blocks, err := extractNumericRootSums(src)
		if err != nil || len(blocks) != 1 {
			t.Fatalf("trial %d: %v", trial, err)
		}
		// polynomials whose true roots nearly collide may legitimately decline (rsMinRootSeparatio): skip them
		maxAbs := 1.0
		fr := make([]complex128, len(roots))
		for i, r := range roots {
			re, _ := r.re.Float64()
			im, _ := r.im.Float64()
			fr[i] = complex(re, im)
			if a := cmplx.Abs(fr[i]); a > maxAbs {
				maxAbs = a
			}
		}
		separated := true
		for i := range fr {
			for j := i + 1; j < len(fr); j++ {
				if cmplx.Abs(fr[i]-fr[j]) < rsMinRootSeparatio*maxAbs*10 {
					separated = false
				}
			}
		}
		r64, _, ok := rsRecoverRoots(blocks[0], nil, "x")
		if !separated {
			continue
		}
		if !ok || len(r64) != len(roots) {
			t.Errorf("trial %d (deg %d): roots not recovered (ok=%v, n=%d)\n%s", trial, deg, ok, len(r64), src)
			continue
		}
		used := make([]bool, len(r64))
		for _, want := range fr {
			best, bi := math.Inf(1), -1
			for i, got := range r64 {
				if !used[i] {
					if d := cmplx.Abs(got - want); d < best {
						best, bi = d, i
					}
				}
			}
			if bi < 0 || best > 1e-12*math.Max(cmplx.Abs(want), 1e-300) {
				t.Errorf("trial %d (deg %d): root %v recovered as %v (err %.3g)\n%s", trial, deg, want, r64[bi], best, src)
				break
			}
			used[bi] = true
		}
		tested++
	}
	if tested < 50 {
		t.Fatalf("only %d random polynomials exercised", tested)
	}
	t.Logf("%d random wide-range polynomials recovered", tested)
}
