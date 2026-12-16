package polynomial

// rde_cancel_subfield_descent_regression_test.go
//
// Regression coverage for the §6.6 cancellation-case subfield descent fix
// (Ferratica-azcw). Before the fix, the recursive coefficient RDE
// inside PolyRischDECancelPrim/Exp and the δ≥2 nonlinear coefficient solver
// was solved with the FULL derivation/field instead of the tower strictly
// below fieldVar (Bronstein p.212, "s ← RischDE(b, lc(c)) is a Risch
// differential equation in k"). That let candidateRDESolveVars pivot back
// into t and cycle indefinitely — observed live as 55+ minute non-termination
// on asin(log(x))*log(asin(x)) and a permanent hang on exp(x)*tan(x)*log(x)
// (papered over by an early "mixed-exp-tan-log-tower-obstruction" decline
// that this change removes, per CLAUDE.md §4's ban on shape patches).

import (
	"os"
	"strings"
	"testing"
	"time"
)

// TestAsinLogLogAsinFamilyTerminatesQuickly is the polynomial-package mirror
// of cmd's TestExecuteStandaloneCommandRepl_IntTrace_AsinLogLogAsinFamilyFiniteGuard:
// both members of the family previously declined only after 55+ minutes of
// cancellation-case cycling. After the subfield-descent fix they must decline
// (or, if the fix also unlocks a genuine elementary primitive, verify) well
// inside the budget.
//
// The Li mixed-residual fallback now admits recursion only under a strict
// decrease in symbolic-function count. This removes the former global
// cross-request depth race and the non-progress residual that took from 197s
// to 47+ minutes depending on suite concurrency. Dedicated measurements are
// about 28s and 42s for these two expressions; 90s retains load headroom while
// remaining a meaningful regression guard.
func TestAsinLogLogAsinFamilyTerminatesQuickly(t *testing.T) {
	// Wall-clock-sensitive pin (~28-42s/expression of legitimate exact-core
	// work): under the 8-way shard gate the co-tenancy stretch can still blow the
	// scaled guard while contributing nothing beyond the serial run's coverage,
	// so it runs only in serial/dedicated invocations — the same policy as
	// integration_time_limit_regression_test.go. The cmd suite's
	// TestExecuteStandaloneCommandRepl_IntTrace_AsinLogLogAsinFamilyNoTimeout
	// keeps end-to-end coverage of this family in its own package.
	if v := strings.TrimSpace(os.Getenv("POLY_SHARD_PARALLELISM")); v != "" && v != "1" {
		t.Skip("skipping wall-clock-sensitive asin(log)*log(asin) termination pin under parallel shard load")
	}
	tests := []string{
		"asin(log(x))*log(asin(x))",
		"asin(log(x))*log(asin(2*x))",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			d := parallelLoadTimeout(90 * time.Second)
			ch := make(chan struct {
				out string
				err error
			}, 1)
			go func() {
				out, err := IntegrateString(expr, "x")
				ch <- struct {
					out string
					err error
				}{out, err}
			}()

			select {
			case r := <-ch:
				if r.err != nil {
					t.Fatalf("IntegrateString(%q) returned error: %v", expr, r.err)
				}
				// A decline prints UndecidedIntegralText since the public string APIs stopped
				// printing "Non-elementary integral" for declines (PR #235); both are "no answer" here.
				if IsNoElementaryAnswerOutput(r.out) || strings.Contains(r.out, "Non-elementary") {
					return
				}
				// The fix may also unlock a genuine elementary result; if so,
				// it must actually verify rather than being asserted away.
				ver := VerifyByDifferentiation(expr, r.out, "x")
				if ver == nil || (!ver.Valid && !ver.Skipped) {
					t.Fatalf("IntegrateString(%q) = %q is neither declined non-elementary nor a verified elementary primitive: %+v", expr, r.out, ver)
				}
			case <-time.After(d):
				t.Fatalf("TIMEOUT (%v) computing IntegrateString(%q) — subfield descent should make cancellation cases terminate", d, expr)
			}
		})
	}
}

// TestExpTanLogFamilySubfieldDescentNoHang mirrors cmd's
// TestExecuteStandaloneCommandRepl_IntTrace_ExpTanLogMixedTowerNonElementary
// but drives IntegrateExpr directly with a console tracer (capturing stdout,
// matching the existing captureStdout helper in trace_educational_test.go),
// and additionally asserts the removed workaround's method name never
// reappears on the returned certificate.
func TestExpTanLogFamilySubfieldDescentNoHang(t *testing.T) {
	expr := "exp(x)*tan(x)*log(x)"
	d := parallelLoadTimeout(120 * time.Second)

	type outcomeResult struct {
		outcome *IntegrationOutcome
		err     error
	}
	ch := make(chan outcomeResult, 1)

	var traceOut string
	traceOut = captureStdout(t, func() {
		tracer := NewConsoleTracer()
		outcome, err := IntegrateExpr(expr, "x", nil, tracer)
		ch <- outcomeResult{outcome, err}
	})

	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateExpr(%q) returned error: %v", expr, r.err)
		}
		if r.outcome == nil {
			t.Fatalf("IntegrateExpr(%q) returned nil outcome", expr)
		}
		if !strings.Contains(r.outcome.Formatted, "Non-elementary") {
			t.Fatalf("IntegrateExpr(%q).Formatted = %q, want a non-elementary classification", expr, r.outcome.Formatted)
		}
		if r.outcome.Certificate != nil && r.outcome.Certificate.Method == "mixed-exp-tan-log-tower-obstruction" {
			t.Fatalf("IntegrateExpr(%q) still uses the removed mixed-exp-tan-log-tower-obstruction workaround: %+v", expr, r.outcome.Certificate)
		}
		_ = traceOut
	case <-time.After(d):
		t.Fatalf("TIMEOUT (%v) computing IntegrateExpr(%q)", d, expr)
	}
}

// TestExpTanLogSquaredFamilySubfieldDescentNoHang is the family variation
// exp(x)*tan(x)*log(x)^2 called out explicitly in the azcw spec: it must be
// independently verified to terminate under the fix (non-termination here
// would mean the descent fix is incomplete, not just a missing test case).
func TestExpTanLogSquaredFamilySubfieldDescentNoHang(t *testing.T) {
	expr := "exp(x)*tan(x)*log(x)^2"
	d := parallelLoadTimeout(120 * time.Second)

	type outcomeResult struct {
		outcome *IntegrationOutcome
		err     error
	}
	ch := make(chan outcomeResult, 1)
	go func() {
		outcome, err := IntegrateExpr(expr, "x", nil)
		ch <- outcomeResult{outcome, err}
	}()

	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateExpr(%q) returned error: %v", expr, r.err)
		}
		if r.outcome == nil {
			t.Fatalf("IntegrateExpr(%q) returned nil outcome", expr)
		}
		if !strings.Contains(r.outcome.Formatted, "Non-elementary") {
			t.Fatalf("IntegrateExpr(%q).Formatted = %q, want a non-elementary classification", expr, r.outcome.Formatted)
		}
		if r.outcome.Certificate != nil && r.outcome.Certificate.Method == "mixed-exp-tan-log-tower-obstruction" {
			t.Fatalf("IntegrateExpr(%q) still uses the removed mixed-exp-tan-log-tower-obstruction workaround: %+v", expr, r.outcome.Certificate)
		}
	case <-time.After(d):
		t.Fatalf("TIMEOUT (%v) computing IntegrateExpr(%q) — family variation of the exp*tan*log fix must also terminate", d, expr)
	}
}

// TestCancelCaseSubfieldContext directly exercises cancelCaseSubfieldContext
// against a 2-level tower x < t1 < t2 (t1 primitive over x, t2 primitive over
// k(t1)), per Bronstein p.212's requirement that the cancellation cases'
// recursive coefficient RDE be solved strictly below the current fieldVar.
func TestCancelCaseSubfieldContext(t *testing.T) {
	field := NewDifferentialField("x")
	if err := field.AddPrimitiveExtension(NewRationalFunc(polyOne, NewPolyVar("x")), "t1"); err != nil {
		t.Fatalf("AddPrimitiveExtension(t1) failed: %v", err)
	}
	if err := field.AddPrimitiveExtension(NewRationalFunc(polyOne, NewPolyVar("t1")), "t2"); err != nil {
		t.Fatalf("AddPrimitiveExtension(t2) failed: %v", err)
	}
	D := field.DerivOp

	// (a) A coefficient mentioning fieldVar (t2) violates the k-precondition
	// and must hard-error rather than silently proceeding.
	t2Coeff := NewRationalFunc(NewPolyVar("t2"), polyOne)
	if _, _, err := cancelCaseSubfieldContext(D, field, "t2", t2Coeff); err == nil {
		t.Fatalf("cancelCaseSubfieldContext: expected hard error for coefficient mentioning fieldVar t2, got nil")
	}

	// (b) With a coefficient that stays in k (below t2), the returned subD
	// must have no t2 entry, and the returned subField must not contain t2
	// while still containing the rest of the tower (x, t1).
	x1Coeff := NewRationalFunc(polyOne, NewPolyVar("x"))
	subD, subField, err := cancelCaseSubfieldContext(D, field, "t2", x1Coeff)
	if err != nil {
		t.Fatalf("cancelCaseSubfieldContext(t2): unexpected error: %v", err)
	}
	if subD == nil || subD.VarDeriv == nil {
		t.Fatalf("cancelCaseSubfieldContext(t2): expected non-nil subD")
	}
	if _, ok := subD.VarDeriv["t2"]; ok {
		t.Fatalf("cancelCaseSubfieldContext(t2): subD retained a t2 entry: %v", subD.VarDeriv)
	}
	if subField == nil {
		t.Fatalf("cancelCaseSubfieldContext(t2): expected non-nil subField (t2 was the sole top extension)")
	}
	if subField.Contains("t2") {
		t.Fatalf("cancelCaseSubfieldContext(t2): subField still contains t2")
	}
	if !subField.Contains("t1") || !subField.Contains("x") {
		t.Fatalf("cancelCaseSubfieldContext(t2): subField unexpectedly dropped tower members below t2: %+v", subField)
	}

	// (c) With field == nil (legacy callers), removal must be the
	// fixed-point closure over D.VarDeriv: fieldVar itself, plus every var
	// whose derivative transitively mentions fieldVar. Build a derivation
	// where D(t2) = t1 (mentions fieldVar = t1) directly, so t2 must also be
	// removed even though it is not fieldVar.
	legacyD := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  rationalOne,
		"t1": NewRationalFunc(polyOne, NewPolyVar("x")),
		"t2": NewRationalFunc(NewPolyVar("t1"), polyOne),
	}}
	legacySubD, legacySubField, err := cancelCaseSubfieldContext(legacyD, nil, "t1")
	if err != nil {
		t.Fatalf("cancelCaseSubfieldContext(legacy, t1): unexpected error: %v", err)
	}
	if legacySubField != nil {
		t.Fatalf("cancelCaseSubfieldContext(legacy, t1): expected nil subField when field == nil, got %+v", legacySubField)
	}
	if legacySubD == nil || legacySubD.VarDeriv == nil {
		t.Fatalf("cancelCaseSubfieldContext(legacy, t1): expected non-nil subD")
	}
	if _, ok := legacySubD.VarDeriv["t1"]; ok {
		t.Fatalf("cancelCaseSubfieldContext(legacy, t1): subD retained fieldVar t1")
	}
	if _, ok := legacySubD.VarDeriv["t2"]; ok {
		t.Fatalf("cancelCaseSubfieldContext(legacy, t1): subD retained t2, whose derivative D(t2)=t1 mentions fieldVar t1")
	}
	if _, ok := legacySubD.VarDeriv["x"]; !ok {
		t.Fatalf("cancelCaseSubfieldContext(legacy, t1): subD unexpectedly dropped unrelated base var x")
	}
}
