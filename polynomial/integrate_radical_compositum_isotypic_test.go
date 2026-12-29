package polynomial

// Tests for integrate_radical_compositum_isotypic.go: the general-index (not just
// square-root) Trager App. A.1 monomial split for a compositum of independent simple
// radical extensions.
//
// bd Ferratica-feyj: these printed "Non-elementary integral" although they
// are elementary:
//   (a+b/x)^(1/3)*x^(1/3)     = (ax+b)^(1/3)      ; integral 3(ax+b)^(4/3)/(4a)
//   1/((a+b/x)^(2/3)*x^(2/3)) = (ax+b)^(-2/3)     ; integral 3(ax+b)^(1/3)/a
//   sqrt(2*x)*sqrt(x)/(1+x)   -- w = sqrt(2x)*sqrt(x) has w^2 = 2x^2, so w/x is the
//                                CONSTANT sqrt(2); integral (w/x)*(x - log(1+x))
//
// The test helpers (sqrtCompositumIntegrateOrFail, sqrtCompositumRequireVerifies,
// sqrtCompositumRequireVerifiesNoParams, sqrtCompositumParamSets,
// sqrtCompositumSampleXs, buildIsotypicTestTower, sqrtCompositumWithTimeout,
// verifyByComplexADAtRootSumAware) are shared with
// integrate_sqrt_compositum_isotypic_test.go (same package, same required parameter
// sets of both signs and off-branch-cut sample points).

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// ─── the three goal integrands from bd Ferratica-feyj ─────────────────

func TestRadicalCompositum_CubicOneThird(t *testing.T) {
	expr := "(a+b/x)^(1/3)*x^(1/3)"
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 90*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer for %s, got: %q", expr, res)
	}
	sqrtCompositumRequireVerifies(t, res, expr)
}

func TestRadicalCompositum_CubicNegativeTwoThirds(t *testing.T) {
	expr := "1/((a+b/x)^(2/3)*x^(2/3))"
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 90*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer for %s, got: %q", expr, res)
	}
	sqrtCompositumRequireVerifies(t, res, expr)
}

// TestRadicalCompositum_ConstantFieldTerm exercises Trager's own worked example
// directly against the function (rather than through IntegrateString), on the tower
// built by NewFieldBuilder; radical_constant_field_term_test.go covers the pipeline.
func TestRadicalCompositum_ConstantFieldTerm(t *testing.T) {
	expr := "sqrt(2*x)*sqrt(x)/(1+x)"
	fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)

	type directOutcome struct {
		res     *IntegrationResult
		handled bool
		err     error
	}
	direct := sqrtCompositumWithTimeout(t, 60*time.Second, func() directOutcome {
		r, h, e := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
		return directOutcome{r, h, e}
	})
	if direct.err != nil {
		t.Fatalf("unexpected error for %s: %v", expr, direct.err)
	}
	if !direct.handled {
		t.Fatalf("expected handled==true for %s (Trager's own constant-field worked example)", expr)
	}
	if direct.res == nil || !direct.res.IsElementary {
		t.Fatalf("expected an elementary result for %s, got %+v", expr, direct.res)
	}
	ver := VerifyIntegrationResult(direct.res, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
	if ver == nil || !ver.Valid || ver.IsSkipped() {
		details := ""
		if ver != nil {
			details = ver.Details
		}
		t.Fatalf("verification failed for %s: %s", expr, details)
	}
}

// ─── the RUBI-style family: numeric twin plus generalizations ─────────────────

func TestRadicalCompositum_NumericCubicOneThird(t *testing.T) {
	expr := "(2+3/x)^(1/3)*x^(1/3)"
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 90*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer for %s, got: %q", expr, res)
	}
	sqrtCompositumRequireVerifiesNoParams(t, res, expr)
}

func TestRadicalCompositum_CubicTwoThirds(t *testing.T) {
	expr := "(a+b/x)^(2/3)*x^(2/3)"
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 90*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer for %s, got: %q", expr, res)
	}
	sqrtCompositumRequireVerifies(t, res, expr)
}

func TestRadicalCompositum_QuarticOverX(t *testing.T) {
	expr := "(a+b/x)^(1/4)*x^(1/4)/x"
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 90*time.Second)
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary answer for %s, got: %q", expr, res)
	}
	sqrtCompositumRequireVerifies(t, res, expr)
}

// TestRadicalCompositum_CubicProductOverBoth: w^3 = x(1+x). Trager App. A.1 only
// promises a COMPLETE decision (elementary and verified, or a certified
// non-elementary verdict) for this term, not that it must be elementary. Either
// outcome is accepted; an elementary answer must verify.
func TestRadicalCompositum_CubicProductOverBoth(t *testing.T) {
	expr := "x^(1/3)*(1+x)^(1/3)/(x*(1+x))"
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 90*time.Second)
	if res == "" {
		t.Fatalf("expected either an elementary or a certified non-elementary answer for %s, got empty", expr)
	}
	if IsNoElementaryAnswerOutput(res) {
		return
	}
	sqrtCompositumRequireVerifiesNoParams(t, res, expr)
}

// ─── normal-form unit test ─────────────────────────────────────────────────

// TestRadicalCompositum_NormalForm checks the general-index normal-form/algebra-
// inversion step (radicalAlgebraNormalForm) directly against a hand-computed
// coefficient: 1/((a+b/x)^(2/3)*x^(2/3)) reduces, in the compositum algebra
// generated by y1^3=(a+b/x)^2 (the field builder's own generator for the (.)^(2/3)
// factor, R1=((ax+b)/x)^2) and y2^3=x, to g_{(2,1)} = x/(ax+b)^2 (the algebra-inverse
// of y1^2*y2^2 times the trivial numerator 1).
func TestRadicalCompositum_NormalForm(t *testing.T) {
	expr := "1/((a+b/x)^(2/3)*x^(2/3))"
	fNum, fDen, field := buildIsotypicTestTower(t, expr, []string{"a", "b"})

	gens, _, ok := radicalCompositumApplicableGens(field)
	if !ok {
		t.Fatalf("expected the tower for %s to be applicable", expr)
	}
	if len(gens) != 2 {
		t.Fatalf("expected 2 generators, got %d", len(gens))
	}

	integrandRF, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		t.Fatalf("polyOverFieldFracToRationalFuncMultivariate error: %v", err)
	}

	gcoef, nfErr := radicalAlgebraNormalForm(integrandRF.Num, integrandRF.Den, gens)
	if nfErr != nil {
		t.Fatalf("radicalAlgebraNormalForm error: %v", nfErr)
	}

	moduli := make([]int, len(gens))
	for i, g := range gens {
		moduli[i] = g.N
	}

	support := make([]int, 0, len(gcoef))
	for idx, c := range gcoef {
		if c != nil && !c.IsZero() {
			support = append(support, idx)
		}
	}
	if len(support) != 1 {
		t.Fatalf("expected exactly one nonzero monomial term, got %v", support)
	}
	e := expOfIndexRadical(support[0], moduli)
	if len(e) != 2 || e[0] != 2 || e[1] != 1 {
		t.Fatalf("expected the nonzero term at exponent (2,1), got %v", e)
	}

	// Expected g_e = x/(a*x+b)^2.
	expectedExpr, eerrs := parser.Parse("x/(a*x+b)^2")
	if len(eerrs) > 0 || expectedExpr == nil {
		t.Fatalf("parse error for expected value: %v", eerrs)
	}
	expectedBuilder := NewFieldBuilderWithParams("x", []string{"a", "b"})
	expected, eErr := expectedBuilder.BuildNormalized(expectedExpr)
	if eErr != nil {
		t.Fatalf("BuildNormalized error for expected value: %v", eErr)
	}

	got := gcoef[support[0]]
	diff := got.Sub(expected).Simplify()
	if diff == nil || !diff.IsZero() {
		t.Fatalf("g_e mismatch: got %s, want %s (diff=%s)", got.String(), expected.String(), diff.String())
	}
}

// ─── negative/decline check ────────────────────────────────────────────────

// TestRadicalCompositum_DeclinesOnMixedNonElementary builds an integrand whose
// normal-form decomposition has (at least) two nonzero monomial terms in a
// mixed-index (cube root + square root) compositum, one of which -- 1/sqrt(1-x^4),
// the classical lemniscatic elliptic integral -- is non-elementary. A non-elementary
// verdict on one term of several must NOT be transferred to the whole integrand
// (that requires [G:F]=prod(n_i), which this file does not prove), so
// integrateRadicalCompositumByIsotypicComponents must decline (handled=false)
// rather than report the sum "Non-elementary" on its own authority.
// x^(1/3) is elementary and 1/sqrt(1-x^4) is not (genus 1). The radicands x and 1-x^4 are coprime, so the
// radicals are independent over K(x) and the certified term decides the sum (Ferratica-5rze).
// Before the independence proof the route declined here.
func TestRadicalCompositum_ProvesMixedNonElementaryWithIndependence(t *testing.T) {
	expr := "x^(1/3)+1/sqrt(1-x^4)"
	fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)

	gens, _, ok := radicalCompositumApplicableGens(field)
	if !ok || len(gens) != 2 {
		t.Fatalf("expected a 2-generator mixed-index compositum tower for %s, got ok=%v gens=%v", expr, ok, gens)
	}

	type directOutcome struct {
		res     *IntegrationResult
		handled bool
		err     error
	}
	direct := sqrtCompositumWithTimeout(t, 60*time.Second, func() directOutcome {
		r, h, e := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
		return directOutcome{r, h, e}
	})
	if direct.err != nil || !direct.handled || direct.res == nil || direct.res.IsElementary {
		t.Fatalf("%s: want a proof, got handled=%v err=%v result=%+v", expr, direct.handled, direct.err, direct.res)
	}
	if !strings.Contains(direct.res.NonElementaryReason, "the radicals are independent over K(x)") {
		t.Fatalf("%s: the verdict does not rest on the independence of the radicals: %s", expr, direct.res.NonElementaryReason)
	}
}
