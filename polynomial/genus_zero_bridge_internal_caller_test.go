package polynomial

// Ferratica-v33p, piece A2: the algebraic bridge's genus-0 restore applies only to the
// request's TOP-LEVEL field.
//
// The defect. (1-2*x)^(3/2)*sqrt(3+5*x)/(2+3*x) printed "integration failed: ... residue
// polynomial coefficients are not constants". The exact core's Trager App. A.1 split
// (integrate_sqrt_compositum_isotypic.go; Trager/images/Appendix/page_286.png and page_287.png,
// printed pp.289-290) descends to the simple radical field F_e = Q(x)(y3), y3^2 = -10x^2-x+3,
// term ((1-2x)/(3x+2))*y3, and calls Integrate on it. There the generic algebraic pipeline fails,
// the genus-0 pullback (algebraic/conic_rational_pullback.go) integrates and verifies the term
// exactly, and restoreGenusZeroPriorForBridge threw that answer away in favour of the generic
// pipeline's non-elementary outcome, because its comment assumes the public cascade's conic route
// runs afterwards. That is true only for the request's top-level field; nothing runs it on a
// descended term inside the split. The split then declined on an uncertified non-elementary term
// and the two-generator field reached integrateAlgebraicWrapper with y1 in the coefficients.
//
// The fix is DifferentialField.TopLevelRequest, set by exactly the two top-level Integrate calls
// and never copied. These tests pin all three sides of it: a descended (internal) field gets the
// verified pullback; the top-level field keeps the old generic outcome ON PURPOSE (the cascade
// answers it afterwards); and the flag is not inherited by the fields a route builds for a
// descended integrand.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// v33pTopLevelStyleTower builds expr's field the way integrateExprExactCore does for a request's
// integrand (BuildNormalized, cloneDifferentialField, reorderFieldAndPolynomials) and returns the
// builder too, because the exact core formats with it. TopLevelRequest is left false: the caller
// decides, exactly as the two top-level call sites do right before Integrate.
func v33pTopLevelStyleTower(t *testing.T, expr string) (fNum, fDen *PolyOverField, field *DifferentialField, builder *FieldBuilder) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse error for %q: %v", expr, errs)
	}
	builder = NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized(%q): %v", expr, err)
	}
	field = cloneDifferentialField(builder.Field)
	top := field.GetTopVariable()
	fNum, e1 := PolyMVToPolyOverFieldSafe(rf.Num, top)
	fDen, e2 := PolyMVToPolyOverFieldSafe(rf.Den, top)
	if e1 != nil || e2 != nil {
		t.Fatalf("PolyMVToPolyOverFieldSafe(%q): num=%v den=%v", expr, e1, e2)
	}
	fNum, fDen = reorderFieldAndPolynomials(field, fNum, fDen)
	if field.TopLevelRequest {
		t.Fatalf("%q: a freshly cloned field must not carry TopLevelRequest", expr)
	}
	return fNum, fDen, field, builder
}

// v33pFormatLikeExactCore renders res with the formatter the exact core uses for its public
// surface form (formatExactCoreForService), so the printed generators are the integrand's own
// radicals rather than internal y_k names.
func v33pFormatLikeExactCore(res *IntegrationResult, builder *FieldBuilder, field *DifferentialField) string {
	core := &integrationExactCore{Result: res, Field: field, Builder: builder}
	return formatExactCoreForService(core, "x", DefaultIntegrateOptions())
}

// v33pBranchSamples are points with Im(x) = +-0.1 on both sides of each real branch point of
// sqrt(1-2x) and sqrt(3+5x) (x = 1/2 and x = -3/5): inside the real domain -3/5 < x < 1/2 with both
// signs of Re(x), and outside it on both flanks. Off the real axis the principal branches are
// chosen continuously (Corless-Jeffrey 1996, p.28), so a mismatch is a wrong answer and not a
// sampling artifact. None sits near the pole x = -2/3.
var v33pBranchSamples = []complex128{
	complex(-0.4, 0.1), complex(-0.2, -0.1), complex(0.2, 0.1), complex(0.4, -0.1),
	complex(0.9, 0.1), complex(1.3, -0.1), complex(-0.8, -0.1), complex(-1.2, 0.1),
}

func v33pRequireDifferentiatesTo(t *testing.T, answer, integrand string) {
	t.Helper()
	v, err := verifyByComplexADAt(answer, integrand, "x", nil, v33pBranchSamples)
	if err != nil {
		t.Fatalf("complex AD error: %v\nanswer: %s", err, answer)
	}
	if v.checked < len(v33pBranchSamples)-1 || v.worst > 1e-8 {
		t.Fatalf("D(answer) != integrand off the real axis: worst=%.3e checked=%d/%d excluded=%v\nanswer: %s\nintegrand: %s",
			v.worst, v.checked, len(v33pBranchSamples), v.excluded, answer, integrand)
	}
}

// A descended field is an INTERNAL caller: nothing downstream runs the sqrt-quadratic decomposition
// for it, so it must receive the verified genus-0 pullback. Before the fix this returned the generic
// pipeline's reasonless non-elementary outcome.
func TestGenusZeroBridge_InternalCallerGetsVerifiedPullback(t *testing.T) {
	const expr = "(1-2*x)*sqrt(-10*x^2-x+3)/(2+3*x)"
	fNum, fDen, field, builder := v33pTopLevelStyleTower(t, expr)
	if n := len(field.Extensions); n != 1 {
		t.Fatalf("%s: expected the one-generator field F_e = Q(x)(y), got %d extensions", expr, n)
	}

	res, err := Integrate(fNum, fDen, field, NoOpTracer{})
	if err != nil {
		t.Fatalf("Integrate on a non-top-level field: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("a non-top-level field must receive the verified genus-0 pullback, got res=%+v", res)
	}
	answer := v33pFormatLikeExactCore(res, builder, field)
	if answer == "" || strings.Contains(answer, "Non-elementary") {
		t.Fatalf("elementary result rendered as %q", answer)
	}
	v33pRequireDifferentiatesTo(t, answer, expr)

	// Negative control: the same answer must NOT verify against 2f, so the check above measures
	// the answer rather than passing vacuously.
	if v, verr := verifyByComplexADAt(answer, "2*("+expr+")", "x", nil, v33pBranchSamples); verr == nil && v.worst < 1e-3 {
		t.Fatalf("negative control failed: the answer also verifies against 2*integrand (worst=%.3e)", v.worst)
	}
}

// PIN, on purpose. On the request's top-level field the restore stays: the public cascade's conic
// route (the Bronstein Ch. 5 sqrt-quadratic decomposition) runs after the core and answers this
// integrand in Rubi's shape, so the core hands back the generic pipeline's own outcome, exactly as
// before the genus-0 completion existed. Do not "fix" this assertion to IsElementary: the flag's
// whole purpose is that this one field, and no other, keeps the old contract.
func TestGenusZeroBridge_TopLevelFieldKeepsGenericOutcome(t *testing.T) {
	const expr = "(1-2*x)*sqrt(-10*x^2-x+3)/(2+3*x)"
	fNum, fDen, field, _ := v33pTopLevelStyleTower(t, expr)
	field.TopLevelRequest = true

	res, err := Integrate(fNum, fDen, field, NoOpTracer{})
	if err != nil {
		t.Fatalf("Integrate on the top-level field: %v", err)
	}
	if res == nil {
		t.Fatalf("nil result")
	}
	if res.IsElementary {
		t.Fatalf("top-level field: the restore must hand back the generic outcome (the cascade's conic route answers afterwards), got an elementary result")
	}
	if res.NonElementaryReason != "" {
		t.Fatalf("the restored outcome is an UNCERTIFIED decline and must carry no reason, got %q", res.NonElementaryReason)
	}

	// And the public pipeline, which runs the cascade after the core, still answers it.
	got, ierr := IntegrateString(expr, "x")
	if ierr != nil || strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("top-level request not answered by the public cascade: %q (%v)", got, ierr)
	}
	v33pRequireDifferentiatesTo(t, got, expr)
}

// The Trager App. A.1 split itself: (1-2x)*sqrt(1-2x)*sqrt(3+5x)/(2+3x) is a two-generator
// compositum (y1^2 = 1-2x, y2^2 = 3+5x; BuildNormalized is called directly, so the AST rewrites
// that would merge the radicals do not run). Its only isotypic term is the descended
// ((1-2x)/(3x+2))*y3 above. Before the fix the split saw an uncertified non-elementary term and
// returned handled=false, and Integrate then failed in integrateAlgebraicWrapper with y1 in the
// coefficient field (ErrResidueCoefficientsNotConstant, outside Trager's hypotheses, Ch.1 printed
// p.237). Now it is handled, and the pushed-forward result differentiates back to the integrand.
func TestGenusZeroBridge_SplitDescendsAndPushesForward(t *testing.T) {
	const expr = "(1-2*x)*sqrt(1-2*x)*sqrt(3+5*x)/(2+3*x)"
	fNum, fDen, field, builder := v33pTopLevelStyleTower(t, expr)
	if n := len(field.Extensions); n != 2 {
		t.Fatalf("%s: expected the two-generator compositum, got %d extensions", expr, n)
	}

	res, handled, err := integrateSqrtCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
	if !handled {
		t.Fatalf("the App. A.1 split must handle the compositum (err=%v res=%+v)", err, res)
	}
	if err != nil {
		t.Fatalf("split error: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("the split must return the elementary push-forward of the descended term, got %+v", res)
	}
	answer := v33pFormatLikeExactCore(res, builder, field)
	if answer == "" || strings.Contains(answer, "Non-elementary") {
		t.Fatalf("elementary result rendered as %q", answer)
	}
	v33pRequireDifferentiatesTo(t, answer, expr)

	// The same through Integrate (what the exact core calls), with the flag TRUE: the split runs
	// before any algebraic stage of the two-generator field, and the descended term's field is
	// built by the split itself, so the flag on the outer field must not change the outcome.
	field.TopLevelRequest = true
	full, ferr := Integrate(fNum, fDen, field, NoOpTracer{})
	if ferr != nil || full == nil || !full.IsElementary {
		t.Fatalf("Integrate on the top-level two-generator field: res=%+v err=%v", full, ferr)
	}
	v33pRequireDifferentiatesTo(t, v33pFormatLikeExactCore(full, builder, field), expr)
}

// The flag is a property of ONE field object. GetSubField and cloneDifferentialField build new
// structs and must never copy it, so a route that clones or restricts the top-level field for a
// descended or transformed integrand is internal, not top-level.
func TestTopLevelRequestIsNeverCopied(t *testing.T) {
	_, _, field, _ := v33pTopLevelStyleTower(t, "(1-2*x)*sqrt(1-2*x)*sqrt(3+5*x)/(2+3*x)")
	field.TopLevelRequest = true

	if sub := field.GetSubField(); sub == nil {
		t.Fatalf("expected a subfield of the two-generator field")
	} else if sub.TopLevelRequest {
		t.Fatalf("GetSubField copied TopLevelRequest")
	}
	if clone := cloneDifferentialField(field); clone.TopLevelRequest {
		t.Fatalf("cloneDifferentialField copied TopLevelRequest")
	}
}

// The exact core is one of the two places that set the flag; the field it returns is the one it
// handed to Integrate.
func TestExactCoreMarksItsIntegrationFieldTopLevel(t *testing.T) {
	core, err := integrateExprExactCore("(1-2*x)*sqrt(-10*x^2-x+3)/(2+3*x)", "x", DefaultIntegrateOptions(), NoOpTracer{})
	if err != nil {
		t.Fatalf("core error: %v", err)
	}
	if core == nil || core.Field == nil {
		t.Fatalf("no core field")
	}
	if !core.Field.TopLevelRequest {
		t.Fatalf("integrateExprExactCore must mark the field it hands to Integrate as TopLevelRequest")
	}
	if core.Builder != nil && core.Builder.Field != nil && core.Builder.Field.TopLevelRequest {
		t.Fatalf("the builder's own field (cloned FROM, never marked) must stay non-top-level")
	}
}

// Ferratica-v33p, piece D: the R(z)-in-K[z] guard is a DECLINE, not a fatal error.
//
// Link (c) of the defect. When the App. A.1 split declines, Integrate falls through to
// integrateAlgebraicWrapper on the top generator y2 of the two-generator field with the lower
// generator y1 (y1^2 = 1-2x, NOT a constant) still in the coefficient field. That is outside
// Trager's hypotheses (Ch.1 printed p.237: the coefficient field of the extension is K = the
// constants' field extended by x, and the residue polynomial R(z) must lie in K[z]), so
// algebraic/log_part.go raises ErrResidueCoefficientsNotConstant ("residue polynomial
// coefficients are not constants: variable x appears in a coefficient of R(z) = ...").
// integrateFromPolynomial did not map that error to a decline, so the wrapper returned it and the
// public answer was "integration failed" for an elementary integrand.
//
// This calls the wrapper directly on the two-generator field, which is exactly link (c): the
// split is bypassed, y1 is in the coefficients. BEFORE the fix this call returned
// "algebraic integration failed: IntegrateLogPart failed: residue polynomial coefficients are not
// constants: variable x appears in a coefficient of R(z) = -216*x^3 - 432*x^2 - 288*x - 64"; now
// it is a reasonless non-elementary remainder (not decided here, so the cascade's other routes may
// still answer), never a certified verdict (CLAUDE.md: declining is not a proof).
func TestIntegrateAlgebraicWrapper_ResidueCoefficientsNotConstantDeclines(t *testing.T) {
	const expr = "(1-2*x)*sqrt(1-2*x)*sqrt(3+5*x)/(2+3*x)"
	fNum, fDen, field, _ := v33pTopLevelStyleTower(t, expr)
	if n := len(field.Extensions); n != 2 {
		t.Fatalf("%s: expected the two-generator compositum, got %d extensions", expr, n)
	}
	topExt := field.GetTopExtension()
	if topExt == nil || topExt.Type != ExtensionAlgebraic {
		t.Fatalf("expected an algebraic top extension, got %+v", topExt)
	}

	res, err := integrateAlgebraicWrapper(fNum, fDen, topExt, field, NoOpTracer{})
	if err != nil {
		t.Fatalf("a leftover non-constant generator in R(z) is a decline, not an error: %v", err)
	}
	if res == nil {
		t.Fatalf("nil result")
	}
	if res.IsElementary {
		t.Fatalf("the decline must not claim an elementary answer, got %+v", res)
	}
	if res.NonElementaryReason != "" {
		t.Fatalf("the decline is UNCERTIFIED and must carry no reason, got %q", res.NonElementaryReason)
	}
	if res.NonElementaryPart == nil {
		t.Fatalf("the decline must carry the integrand as the non-elementary remainder")
	}
}

// The general family behind link (c): every two-linear-radicand compositum whose App. A.1 term
// descends to a genus-0 simple radical field but is handed to the wrapper with y1 in the
// coefficients. Each of these returned the ErrResidueCoefficientsNotConstant error before the
// fix (measured: R(z) = -216*x^3 - ..., x^3 + 12*x^2 + ..., -x^3 - 15*x^2 - ..., and so on), and
// each must now be the same reasonless, integrand-carrying decline. Varying the radicand
// positions, the cofactor and the squared factor guards against a fix keyed to one spelling.
func TestIntegrateAlgebraicWrapper_ResidueCoefficientsNotConstantFamily(t *testing.T) {
	for _, expr := range []string{
		"(1+x)*sqrt(1+x)*sqrt(2-3*x)/(x+3)",
		"(1-x)*sqrt(1-x)*sqrt(2+3*x)/(x+5)",
		"(2-x)*sqrt(2-x)*sqrt(1+x)/(x+4)",
		"(1-2*x)*sqrt(1-2*x)*(3+5*x)*sqrt(3+5*x)/(2+3*x)",
		"x*sqrt(1-2*x)*sqrt(3+5*x)/(2+3*x)",
	} {
		t.Run(expr, func(t *testing.T) {
			fNum, fDen, field, _ := v33pTopLevelStyleTower(t, expr)
			if n := len(field.Extensions); n != 2 {
				t.Fatalf("expected the two-generator compositum, got %d extensions", n)
			}
			res, err := integrateAlgebraicWrapper(fNum, fDen, field.GetTopExtension(), field, NoOpTracer{})
			if err != nil {
				t.Fatalf("a leftover non-constant generator in R(z) is a decline, not an error: %v", err)
			}
			if res == nil || res.IsElementary || res.NonElementaryReason != "" || res.NonElementaryPart == nil {
				t.Fatalf("expected the reasonless decline carrying the integrand, got %+v", res)
			}
		})
	}
}
