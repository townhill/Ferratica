package polynomial

import (
	"errors"
	"testing"

	"ferratica/parser"
)

// Regression tests for Ferratica-rhzgu: the hypertangent case (Bronstein §5.10,
// IntegrateHypertangent printed p.172, Bronstein/Chapter 5/page_188.png) must return
// g1 + g2 + q1 + q2 + c*log(t^2+1) AND integrate the remainder f - Dg in k (p.171). The review
// (docs/reviews/2026-10-10-bronstein-trager, findings T1-T5) found that the log part g2 was dropped
// (T1), that Hermite reduction ran on the special part (t^2+1)^m and its failure became a
// "non-elementary" verdict (T2), that every h - Dg2 with a denominator was rejected and reported
// non-elementary (T3), that the pure-(t^2+1)^m branch dropped q2 and the k-remainder -- silently
// discarding a non-elementary exp(x^2) term while claiming elementary (T4), and that an exact
// cancellation in IntegrateHypertangentReduced was reported as non-elementary (T5).
//
// Every core test checks the EXACT derivative identity with VerifyIntegrationResult, the repo's
// exact verifier: rational parts by exact differentiation, log parts by root substitution or the
// residue-field trace (verification.go, verification_quadratic.go, verification_trace.go), and
// the final comparison by cross-multiplication in k[t] with an in-field zero certificate.

func rhzguBuild(t *testing.T, fb *FieldBuilder, src string) *RationalFunc {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	r, err := fb.Build(e)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return r
}

// rhzguTanFieldArg builds k(t) with t = tan(arg): k is Q(x) extended by whatever building `pre`
// adjoins (e.g. "exp(x^2)", "log(x)", "tan(x)"), then t is adjoined explicitly with
// Dt = D(arg)*(1+t^2), and f is built over the result. It returns the integrand as a fraction in t.
func rhzguTanFieldArg(t *testing.T, pre, arg, f string) (*DifferentialField, *PolyOverField, *PolyOverField) {
	t.Helper()
	fb := NewFieldBuilder("x")
	if pre != "" {
		rhzguBuild(t, fb, pre)
	}
	argRF := rhzguBuild(t, fb, arg)
	if _, _, err := fb.Field.AddTanExtension(argRF, "t"); err != nil {
		t.Fatalf("AddTanExtension(%s): %v", arg, err)
	}
	r := rhzguBuild(t, fb, f)
	v := fb.Field.GetTopVariable()
	if v != "t" {
		t.Fatalf("top variable is %q, want t", v)
	}
	return fb.Field, PolyMVToPolyOverField(r.Num, v), PolyMVToPolyOverField(r.Den, v)
}

func rhzguTanField(t *testing.T, pre, f string) (*DifferentialField, *PolyOverField, *PolyOverField) {
	t.Helper()
	return rhzguTanFieldArg(t, pre, "x", f)
}

func rhzguExactOpts() *VerificationOptions {
	return &VerificationOptions{SkipNonElementary: false, SkipAlgebraic: false}
}

// rhzguVerifySplit checks an IntegrateHypertangent result exactly, in two fields: the t-part
// g1 + g2 + q1 + q2 + c*log(t^2+1) against f - s in k(t), and BaseResult against s in k.
// (VerifyIntegrationResult cannot check the merged wrapper output when the k-part carries log
// terms: liftIntegrationResultAsConstant keeps their arguments as polynomials in a LOWER variable,
// and the verifier's single-carrier arithmetic then reads them as polynomials in t.)
func rhzguVerifySplit(t *testing.T, f string, field *DifferentialField, num, den *PolyOverField, hr *IntegrateHypertangentResult) {
	t.Helper()
	main := &IntegrationResult{
		RationalPartNum: hr.GNum,
		RationalPartDen: hr.GDen,
		LogParts:        append([]LogPart(nil), hr.LogParts...),
		IsElementary:    true,
	}
	if hr.LogCoeff != nil && !hr.LogCoeff.IsZero() {
		main.LogParts = append(main.LogParts, LogPart{CoeffPoly: NewPolyOverFieldConst(hr.LogCoeff), ArgPoly: createTSquaredPlusOne("t")})
	}
	tNum, tDen := num, den
	if hr.BaseIntegrandNum != nil && !hr.BaseIntegrandNum.IsZero() {
		tNum, tDen = addRationalFunctions(num, den, hr.BaseIntegrandNum.Neg(), hr.BaseIntegrandDen)
	}
	if ver := VerifyIntegrationResult(main, tNum, tDen, field, rhzguExactOpts()); ver == nil || !ver.Valid {
		t.Fatalf("%s: D(t-part %s) != f - s: %v", f, FormatIntegrationResult(main, "t"), ver)
	}
	if hr.BaseIntegrandNum == nil || hr.BaseIntegrandNum.IsZero() {
		if hr.BaseResult != nil {
			t.Fatalf("%s: BaseResult without a base integrand", f)
		}
		return
	}
	if hr.BaseResult == nil {
		t.Fatalf("%s: base integrand %s left unintegrated", f, hr.BaseIntegrandNum)
	}
	sub := cloneFieldWithoutTopExtension(field)
	subTop := sub.GetTopVariable()
	rf, err := polyOverFieldFracToRationalFuncMultivariate(hr.BaseIntegrandNum, hr.BaseIntegrandDen)
	if err != nil {
		t.Fatal(err)
	}
	sNum, err1 := polyMVToPolyOverFieldInVar(rf.Num, subTop)
	sDen, err2 := polyMVToPolyOverFieldInVar(rf.Den, subTop)
	if err1 != nil || err2 != nil {
		t.Fatalf("%s: converting the base integrand: %v %v", f, err1, err2)
	}
	if ver := VerifyIntegrationResult(hr.BaseResult, sNum, sDen, sub, rhzguExactOpts()); ver == nil || !ver.Valid {
		t.Fatalf("%s: D(k-part %s) != s = %s: %v", f, FormatIntegrationResult(hr.BaseResult, subTop), rf, ver)
	}
}

// rhzguRequireElementary requires an elementary result from IntegrateHypertangent, checked
// exactly piece by piece, and an elementary result from the wrapper (the T1 defect site) and the
// Integrate dispatcher, checked exactly as a whole whenever the k-part has no log terms.
func rhzguRequireElementary(t *testing.T, pre, arg, f string) {
	t.Helper()
	field, num, den := rhzguTanFieldArg(t, pre, arg, f)

	hr, err := IntegrateHypertangent(num, den, field, "t")
	if err != nil {
		t.Fatalf("IntegrateHypertangent(%s): %v", f, err)
	}
	if !hr.IsElementary {
		t.Fatalf("IntegrateHypertangent(%s): elementary=false, want an elementary integral", f)
	}
	rhzguVerifySplit(t, f, field, num, den, hr)
	wholeCheckable := hr.BaseResult == nil || len(hr.BaseResult.LogParts) == 0

	wrapped, err := integrateHypertanWrapper(num, den, field, "t")
	if err != nil {
		t.Fatalf("integrateHypertanWrapper(%s): %v", f, err)
	}
	if !wrapped.IsElementary {
		t.Fatalf("integrateHypertanWrapper(%s): elementary=false, want an elementary integral", f)
	}
	if wholeCheckable {
		if ver := VerifyIntegrationResult(wrapped, num, den, field, rhzguExactOpts()); ver == nil || !ver.Valid {
			t.Fatalf("integrateHypertanWrapper(%s) = %s fails the exact derivative check: %v",
				f, FormatIntegrationResult(wrapped, "t"), ver)
		}
	}

	res, err := Integrate(num, den, field)
	if err != nil {
		t.Fatalf("Integrate(%s): %v", f, err)
	}
	if !res.IsElementary {
		t.Fatalf("Integrate(%s): elementary=false, want an elementary integral", f)
	}
	if wholeCheckable {
		if ver := VerifyIntegrationResult(res, num, den, field, rhzguExactOpts()); ver == nil || !ver.Valid {
			t.Fatalf("Integrate(%s) = %s fails the exact derivative check: %v", f, FormatIntegrationResult(res, "t"), ver)
		}
	}
}

// rhzguRequireNotElementary requires IntegrateHypertangent to return IsElementary=false together
// with an exact remainder: D(elementary part) + remainder == f, with the remainder nonzero. Whether
// that is a PROOF depends on where it came from (see IntegrateHypertangentResult.RemainderNum);
// the caller checks that separately.
func rhzguRequireNotElementary(t *testing.T, pre, arg, f string) *IntegrateHypertangentResult {
	t.Helper()
	field, num, den := rhzguTanFieldArg(t, pre, arg, f)
	hr, err := IntegrateHypertangent(num, den, field, "t")
	if err != nil {
		t.Fatalf("IntegrateHypertangent(%s): %v", f, err)
	}
	if hr.IsElementary {
		t.Fatalf("IntegrateHypertangent(%s): elementary=true, want a non-elementary verdict or residual", f)
	}
	if hr.RemainderNum == nil || hr.RemainderDen == nil || hr.RemainderNum.IsZero() {
		t.Fatalf("IntegrateHypertangent(%s): non-elementary verdict without an exact nonzero remainder", f)
	}
	elem := &IntegrationResult{
		RationalPartNum: hr.GNum,
		RationalPartDen: hr.GDen,
		LogParts:        hr.LogParts,
		IsElementary:    true,
	}
	if hr.BaseResult != nil && hr.BaseResult.IsElementary {
		elem = combineIntegrationResults(elem, liftIntegrationResultAsConstant(hr.BaseResult))
	}
	gNum, gDen := addRationalFunctions(num, den, hr.RemainderNum.Neg(), hr.RemainderDen)
	if ver := VerifyIntegrationResult(elem, gNum, gDen, field, rhzguExactOpts()); ver == nil || !ver.Valid {
		t.Fatalf("IntegrateHypertangent(%s): D(elementary part) + remainder != integrand: %v", f, ver)
	}

	// The dispatcher must agree: never elementary.
	res, err := Integrate(num, den, field)
	if err == nil && res != nil && res.IsElementary {
		t.Fatalf("Integrate(%s) claims elementary = %s", f, FormatIntegrationResult(res, "t"))
	}
	return hr
}

// T1: the ResidueReduce log part g2 was dropped by the wrapper (core returned 0).
func TestRhzguHypertangentKeepsResidueLogParts(t *testing.T) {
	for _, f := range []string{
		"(2+t^2)/(x+t)",           // log(x+t)
		"(2*x+1+t^2)/(x^2+t)",     // log(x^2+t)
		"(2+t^2)/(x+1+t)",         // log(x+1+t)
		"3*(2+t^2)/(x+t)",         // 3 log(x+t)
		"t+(2+t^2)/(x+t)",         // log(x+t) + (1/2) log(t^2+1): c != 0 together with g2
		"(2+t^2)/((x+t)^2+1)",     // arctan(x+t): RootSum over z^2+1/4, trace-verified D(g2)
		"(2+t^2)/(x+t)-x/(1+t^2)", // log part together with a special part
	} {
		t.Run(f, func(t *testing.T) { rhzguRequireElementary(t, "", "x", f) })
	}
}

// T2: the special part (t^2+1)^m must not reach Hermite reduction (Bronstein p.139).
func TestRhzguHypertangentSpecialPartSkipsHermite(t *testing.T) {
	for _, f := range []string{
		"(t^5+t^3+x^2*t+1)/(t^2+1)^3", // Bronstein Example 5.10.3 (p.170-171)
		"x/(t^2+1)^2",
		"(x*t+1)/(t^2+1)^2",
		"1/(t^2+1)^3",
		"(2+t^2)/(x+t)+x/(t^2+1)^2",    // normal and special part together (Bezout split)
		"-(2+t^2)/(x+t)^2+1/(t^2+1)^2", // repeated normal factor (D[1/(x+t)]) next to a special one
	} {
		t.Run(f, func(t *testing.T) { rhzguRequireElementary(t, "", "x", f) })
	}
}

// T3: h - Dg2 with a nontrivial cross-multiplied denominator, plus a k-remainder.
func TestRhzguHypertangentLogPartWithRemainderInK(t *testing.T) {
	for _, f := range []string{
		"(2+t^2)/(x+t)+1",       // log(x+t) + x
		"(2+t^2)/(x+t)+1/x",     // log(x+t) + log(x)
		"(2+t^2)/(x+t)+x^2",     // log(x+t) + x^3/3
		"(2+t^2)/((x+t)^2+1)+1", // arctan(x+t) + x
	} {
		t.Run(f, func(t *testing.T) { rhzguRequireElementary(t, "", "x", f) })
	}
}

// T4: the polynomial correction q2 and the k-remainder of the pure (t^2+1)^m case.
func TestRhzguHypertangentPolynomialAndRemainder(t *testing.T) {
	for _, f := range []string{
		"x*t^2+t+x",             // x*t
		"(x+1)*t^2+t+x+1",       // (x+1)*t
		"x/(t^2+1)",             // remainder x/2 must be integrated (x^2/4)
		"x^2/(t^2+1)",           // remainder x^2/2
		"1/(t^2+1)+1/x",         // remainder 1/2 + 1/x
		"x/(t^2+1)+t",           // with c*log(t^2+1), c = 1/2
		"(x*t^2+x+1)/(t^2+1)^2", // m = 2, polynomial correction and remainder
	} {
		t.Run(f, func(t *testing.T) { rhzguRequireElementary(t, "", "x", f) })
	}
}

// T5: exact cancellation in IntegrateHypertangentReduced is success (p.169: m <= 0 returns beta = 1).
func TestRhzguHypertangentReducedExactCancellation(t *testing.T) {
	for _, f := range []string{
		"(1/x-t^2/x-t/x^2)/(t^2+1)", // D[t/(x(t^2+1))]
		"(1-t^2)/(t^2+1)",           // D[t/(t^2+1)]
		"(t^3+t+x-x*t^2)/(t^2+1)",   // D[x*t/(t^2+1)]
	} {
		t.Run(f, func(t *testing.T) { rhzguRequireElementary(t, "", "x", f) })
	}

	field, num, den := rhzguTanField(t, "", "(1/x-t^2/x-t/x^2)/(t^2+1)")
	p, err := ReducedElementFromFraction(num, den, "t")
	if err != nil {
		t.Fatal(err)
	}
	res, err := IntegrateHypertangentReducedRE(p, field)
	if err != nil {
		t.Fatalf("IntegrateHypertangentReducedRE: %v", err)
	}
	if !res.IsElementary {
		t.Fatalf("IntegrateHypertangentReducedRE: p - Dq = 0 must give beta = 1")
	}
}

// Nested towers: t = tan(tan(x)) over k = Q(x)(tan(x)).
func TestRhzguHypertangentNestedTower(t *testing.T) {
	for _, f := range []string{
		"(1+tan(x)^2)*(1+t^2)/(1+t)", // log(1+t)
		"(1+tan(x)^2)*t^2",           // t - tan(x)
		"(1+tan(x)^2)*(t^2+2)/(t+tan(x))",
	} {
		t.Run(f, func(t *testing.T) { rhzguRequireElementary(t, "tan(x)", "tan(x)", f) })
	}
}

// A remainder in k that has no elementary integral must make the whole result non-elementary,
// never be dropped (T4 silently discarded exp(x^2) and reported elementary).
func TestRhzguHypertangentNonElementaryRemainderInK(t *testing.T) {
	cases := []struct{ pre, f string }{
		{"exp(x^2)", "x/(t^2+1)+exp(x^2)"},
		{"exp(x^2)", "(2+t^2)/(x+t)+exp(x^2)"},
		{"exp(x^2)", "x*t^2+t+x+exp(x^2)"},
		{"log(x)", "x/(t^2+1)+1/log(x)"},
		{"log(x)", "(2+t^2)/(x+t)+1/log(x)"},
	}
	for _, c := range cases {
		t.Run(c.f, func(t *testing.T) {
			hr := rhzguRequireNotElementary(t, c.pre, "x", c.f)
			// The recursive verdicts on exp(x^2) and 1/log(x) carry no certified reason, so the
			// k-remainder is an unintegrated residual, not a proof (no BaseResult is attached).
			if hr.BaseResult != nil && hr.BaseResult.NonElementaryReason == "" {
				t.Fatalf("%s: an uncertified k-part verdict was attached as a proof", c.f)
			}
		})
	}
}

// Sound negatives that come from a completed proof inside the hypertangent algorithm.
func TestRhzguHypertangentProvedNegatives(t *testing.T) {
	// Example 5.10.1 (p.167): Dc = 1/2 != 0.
	rhzguRequireNotElementary(t, "", "x", "t^2+x*t+1")
	// Example 5.10.2 (pp.169-170): sin(x)/x with t = tan(x/2); CoupledDESystem(0, 1, 2/x, 0) has
	// no solution in Q(x).
	rhzguRequireNotElementary(t, "", "x/2", "(2*t/x)/(t^2+1)")
	// Dc != 0 next to a log part.
	rhzguRequireNotElementary(t, "", "x", "x*t+(2+t^2)/(x+t)")
}

// A failing sub-step is a typed decline, never IsElementary:false.
func TestRhzguHypertangentSubstepFailureDeclines(t *testing.T) {
	origCoupled := coupledDESystemHypertanFn
	defer func() { coupledDESystemHypertanFn = origCoupled }()
	coupledDESystemHypertanFn = func(f1, f2, g1, g2 *PolyOverField, field *DifferentialField, fieldVar string, n int) (*CoupledDESystemResult, error) {
		return nil, errors.New("forced CoupledDESystem failure")
	}
	field, num, den := rhzguTanField(t, "", "x/(t^2+1)")
	res, err := IntegrateHypertangent(num, den, field, "t")
	if err == nil {
		t.Fatalf("CoupledDESystem failure must decline, got elementary=%v", res.IsElementary)
	}
	if !errors.Is(err, errHypertangentDeclined) {
		t.Fatalf("CoupledDESystem failure must be a typed decline, got %v", err)
	}
}

// rhzguNumericOnly are the user-level spellings of TestRhzguHypertangentUserLevel whose only evidence
// is the real-axis finite difference of the dependent-trig verifier (Ferratica-x3lna).
//
// On origin/main their record read "verified by real-axis numeric finite difference (dependent trig
// reduction not symbolically reducible)" and that sample alone set Certificate.Verified. Since x3lna
// the same record is VerdictNumericallyConsistent ("numerically consistent by real-axis finite
// difference (not a certificate) ... dependent trig reduction not symbolically reducible"): the
// answers are unchanged and correct, and now ship labelled elementary_pending_review. They are
// accepted through rjcsrVerifiedOrNumericallyConsistent, which still rejects a refuted record; every
// other spelling in the test must still be Verified.
var rhzguNumericOnly = map[string]bool{
	"(1+tan(x)^2)*(1+tan(tan(x))^2)/(1+tan(tan(x)))": true,
	"(1+tan(x)^2)*tan(tan(x))^2":                     true,
}

// User-level spellings: a verified answer or a decline, never a wrong answer or a false negative.
func TestRhzguHypertangentUserLevel(t *testing.T) {
	for _, e := range []string{
		"(2+tan(x)^2)/(x+tan(x))",
		"(2+tan(x)^2)/(x+tan(x))+1",
		"(2+tan(x)^2)/(x+tan(x))+1/x",
		"(1+tan(x)^2)*(1+tan(tan(x))^2)/(1+tan(tan(x)))",
		"(2+tan(x)^2)/((x+tan(x))^2+1)",
		"(1+tan(x)^2)*tan(tan(x))^2",
		"x*tan(a*x)^2",
		"x*tan(x)^2+tan(x)+x",
		"x/(tan(x)^2+1)",
		"x/(tan(x)^2+1)^2",
		"(tan(x)^5+tan(x)^3+x^2*tan(x)+1)/(tan(x)^2+1)^3",
		"(1/x-tan(x)^2/x-tan(x)/x^2)/(tan(x)^2+1)",
	} {
		t.Run(e, func(t *testing.T) {
			out, err := IntegrateExpr(e, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%s): %v", e, err)
			}
			if out.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%s): status %s (%s), want a verified elementary answer", e, out.Status, out.Formatted)
			}
			if out.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("IntegrateExpr(%s) = %s was labelled proved non-elementary", e, out.Formatted)
			}
			if rhzguNumericOnly[e] {
				if !rjcsrVerifiedOrNumericallyConsistent(out) {
					t.Fatalf("IntegrateExpr(%s) = %s is neither verified nor numerically consistent (semantics %s)", e, out.Formatted, out.Semantics)
				}
				return
			}
			if out.Certificate == nil || !out.Certificate.Verified {
				t.Fatalf("IntegrateExpr(%s) = %s is not verified", e, out.Formatted)
			}
		})
	}
	// Elementary part plus a non-elementary term: never success, never a false "elementary".
	for _, e := range []string{"x/(tan(x)^2+1)+exp(x^2)"} {
		out, err := IntegrateExpr(e, "x", nil)
		if err != nil {
			continue
		}
		if out.Status == IntegrationStatusSuccess && (out.Certificate == nil || !out.Certificate.Verified) {
			t.Fatalf("IntegrateExpr(%s) = %s reported success without verification", e, out.Formatted)
		}
	}
}

// Lead review of Ferratica-rhzgu: an uncertified "non-elementary" from the recursive
// integration of the k-remainder must not become a hypertangent proof. sqrt(x+sqrt(x)) is
// elementary (x = u^2 gives 2u*sqrt(u^2+u)), but the exact algebraic core misses it (nested
// radicals), returning a bare NonElementaryPart with no reason.
func TestRhzguHypertangentUncertifiedRemainderIsResidualNotProof(t *testing.T) {
	for _, f := range []string{"sqrt(x+sqrt(x))+t", "sqrt(x+sqrt(x))+x/(t^2+1)", "sqrt(x+sqrt(x))*t"} {
		t.Run(f, func(t *testing.T) {
			field, num, den := rhzguTanFieldArg(t, "sqrt(x+sqrt(x))", "x", f)
			hr, err := IntegrateHypertangent(num, den, field, "t")
			if err != nil {
				t.Logf("declined: %v", err) // A decline is acceptable; a proof is not.
				return
			}
			if hr.IsElementary {
				t.Fatalf("%s: unexpectedly elementary", f)
			}
			if hr.BaseResult != nil && hr.BaseResult.NonElementaryReason == "" {
				t.Fatalf("%s: uncertified k-part verdict attached to the result", f)
			}
			res, err := integrateHypertanWrapper(num, den, field, "t")
			if err != nil {
				return
			}
			if res.NonElementaryPart != nil && !res.NonElementaryPart.IsZero() {
				t.Fatalf("%s: wrapper reports NonElementaryPart %v from an uncertified sub-verdict", f, res.NonElementaryPart)
			}
			if res.NonElementaryReason != "" {
				t.Fatalf("%s: wrapper reports a certified reason %q", f, res.NonElementaryReason)
			}
		})
	}
}

// A typed decline of IntegrateHypertangent reaches Integrate's callers as the UNDECIDED encoding
// (IsElementary=false, no NonElementaryPart, no reason), not as an error that would abort the
// string cascade, and never as a proof.
func TestRhzguHypertangentWrapperDeclineIsUndecided(t *testing.T) {
	orig := integrateHypertangentPolynomialMainFn
	defer func() { integrateHypertangentPolynomialMainFn = orig }()
	integrateHypertangentPolynomialMainFn = func(p *PolyOverField, D *DiffOperator, fieldVar string) (*IntegrateHypertangentPolynomialResult, error) {
		return nil, errors.New("forced polynomial-step failure")
	}
	field, num, den := rhzguTanField(t, "", "x/(t^2+1)")
	res, err := integrateHypertanWrapper(num, den, field, "t")
	if err != nil {
		t.Fatalf("decline must not surface as an error: %v", err)
	}
	if res.IsElementary || res.NonElementaryPart != nil || res.NonElementaryReason != "" {
		t.Fatalf("decline must be undecided: elementary=%v part=%v reason=%q", res.IsElementary, res.NonElementaryPart, res.NonElementaryReason)
	}
}

// The service names the extension the core integrated over, not the tower top: an integrand free
// of the top generator is integrated in the subfield (Integrate recursion), so its verdict belongs
// to that subfield's algorithm.
func TestRhzguServiceMethodNamesTheIntegratedExtension(t *testing.T) {
	field, _, _ := rhzguTanFieldArg(t, "sqrt(x+sqrt(x))", "x", "t")
	var algVar string
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic {
			algVar = ext.Var
		}
	}
	if algVar == "" {
		t.Fatalf("expected an algebraic extension below t")
	}
	yOnly := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(algVar), polyOne))
	one := NewPolyOverFieldConst(rationalOne)
	if got := describeIntegrationServiceMethod(field, yOnly, one); got != "algebraic" {
		t.Fatalf("integrand free of t: method %q, want algebraic", got)
	}
	if got := describeIntegrationServiceMethod(field, NewPolyOverFieldVar("t"), one); got != "hypertangent-risch" {
		t.Fatalf("integrand in t: method %q, want hypertangent-risch", got)
	}
	xOnly := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne))
	if got := describeIntegrationServiceMethod(field, xOnly, one); got != "rational-base-case" {
		t.Fatalf("integrand in Q(x): method %q, want rational-base-case", got)
	}
}

// Lead review repros: never a public proof of non-elementarity for an elementary k-part that the
// core merely failed on.
func TestRhzguHypertangentNestedRadicalSumsAreNotProved(t *testing.T) {
	for _, e := range []string{
		"sqrt(x+sqrt(x))+cos(x)",
		"sqrt(x+sqrt(x))*cos(x)^2+sqrt(x+sqrt(x))*sin(x)^2",
		"sqrt(x+sqrt(x))+tan(x)",
		"sqrt(x+sqrt(x))+sin(x)",
		"sqrt(x+sqrt(x))*cos(x)",
	} {
		t.Run(e, func(t *testing.T) {
			out, err := IntegrateExpr(e, "x", nil)
			if err != nil {
				return
			}
			if out.Status == IntegrationStatusNonElementary || out.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("IntegrateExpr(%s): status %s / %s -- a false proof (the integral is elementary)", e, out.Status, out.Semantics)
			}
			if out.Status == IntegrationStatusSuccess && (out.Certificate == nil || !out.Certificate.Verified) {
				if ver := VerifyByDifferentiation(e, out.Formatted, "x"); ver == nil || !ver.Valid {
					t.Fatalf("IntegrateExpr(%s) = %s: success without a valid derivative", e, out.Formatted)
				}
			}
		})
	}
	// Still never elementary.
	out, err := IntegrateExpr("x/(tan(x)^2+1)+exp(x^2)", "x", nil)
	if err == nil && out.Status == IntegrationStatusSuccess && !containsNamedSpecialFunction(out.Formatted) {
		t.Fatalf("x/(tan(x)^2+1)+exp(x^2) reported as an elementary success: %s", out.Formatted)
	}
}
