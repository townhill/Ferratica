package polynomial

import (
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// rationalImageTestResult integrates the exp-substitution image src over Q(params)(u) the way
// integrateRationalImageWholeOverConstantField does, up to the verification step.
func rationalImageTestResult(t *testing.T, src string) (*IntegrationResult, []string) {
	t.Helper()
	parsed, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", src, errs)
	}
	params := collectFreeParams(parsed, "u")
	builder := NewFieldBuilderWithParams("u", params)
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", src, err)
	}
	if k := newKArith(builder.Field, "u"); k != nil {
		if num, den, ok := k.monicFraction(fNum, fDen); ok {
			fNum, fDen = num, den
		}
	}
	res, err := Integrate(fNum, fDen, builder.Field)
	if err != nil || res == nil {
		t.Fatalf("integrate %s: %v", src, err)
	}
	return res, params
}

// The exp-substitution image of 1/(a+b*sinh(x)^8) integrates in under a second to a log part with 8
// residues and quadratic log arguments (norm degree 16). Its trace-based verification over Q(a,b) ran
// for hours in RUBI batch 16, so the route declines it (CLAUDE.md section 7 override), while the
// 10-residue, linear-argument log part of 1/(a-b*cosh(x)^5) (norm degree 10) stays verified.
func TestRationalImageTraceBudgetShapesB16(t *testing.T) {
	sinh8 := "1/((a+b*((u-1/u)/2)^8)*u)"
	cosh5 := "1/((a-b*((u+1/u)/2)^5)*u)"

	res, params := rationalImageTestResult(t, sinh8)
	if len(params) != 2 {
		t.Fatalf("params of %s = %v, want a and b", sinh8, params)
	}
	if len(res.LogParts) != 1 || res.LogParts[0].CoeffPoly.Degree() != 8 || res.LogParts[0].ArgPoly.Degree() != 2 {
		t.Fatalf("%s: unexpected log-part shape %+v", sinh8, res.LogParts)
	}
	if !rationalImageLogPartExceedsTraceBudget(res, true) {
		t.Errorf("%s: norm degree 16 over Q(a,b) must exceed the trace budget", sinh8)
	}
	if rationalImageLogPartExceedsTraceBudget(res, false) {
		t.Errorf("%s: a parameter-free log part must never be declined", sinh8)
	}

	res, _ = rationalImageTestResult(t, cosh5)
	if len(res.LogParts) != 1 || res.LogParts[0].CoeffPoly.Degree() != 10 || res.LogParts[0].ArgPoly.Degree() != 1 {
		t.Fatalf("%s: unexpected log-part shape %+v", cosh5, res.LogParts)
	}
	if rationalImageLogPartExceedsTraceBudget(res, true) {
		t.Errorf("%s: norm degree 10 stays within the trace budget", cosh5)
	}
}

// The route itself declines the sinh^8 image quickly instead of grinding in the verifier. The decline
// is "not handled": no answer, no verdict.
func TestRationalImageDeclinesNormDegree16QuicklyB16(t *testing.T) {
	src := "1/((a+b*((u-1/u)/2)^8)*u)"
	parsed, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	start := time.Now()
	out, ok := integrateRationalImageWholeOverConstantField(parsed, "u")
	if ok || out != "" {
		t.Fatalf("expected a decline, got ok=%v out=%q", ok, out)
	}
	if elapsed := time.Since(start); elapsed > 60*time.Second {
		t.Errorf("decline took %v, want well under a minute", elapsed)
	}
}

// The cosh^5 image stays within the budget and is certified by the trace check (51 s): opt in.
func TestRationalImageCosh5StillVerifiedB16(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: the trace verification of the 10-residue log part takes about a minute")
	}
	parsed, errs := parser.Parse("1/((a-b*((u+1/u)/2)^5)*u)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	out, ok := integrateRationalImageWholeOverConstantField(parsed, "u")
	if !ok || !strings.Contains(out, "log(") {
		t.Fatalf("expected a certified log answer, got ok=%v out=%q", ok, out)
	}
}
