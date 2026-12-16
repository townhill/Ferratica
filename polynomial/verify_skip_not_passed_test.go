package polynomial

import "testing"

// TestIntegrateString_AlgebraicSkippedVerificationIsLabeledSkippedNotPassed is Guard 3
// (Ferratica-27ri close-out): integrate_string.go's post-integration verification step
// called ver.Valid alone "Passed", but VerifyIntegrationResult reports Valid=true on a SKIPPED
// check too (see VerificationResult.Skipped's doc comment: "For backwards compatibility some
// callers still see Valid=true on skips"). verificationOptionsForStringResult's default carries
// SkipAlgebraic=true, so EVERY algebraic-extension result reaching this block was reported
// "Passed" -- claiming a differentiation check that never ran. That is exactly the false
// "verified" label that let int(1/((a+b/x)^(3/2)*x^(3/2)),x) (the 27ri regression) look checked
// when it shipped a wrong answer.
//
// This exercises the real fallback string route (integrateStringInternalWithWork) through the
// PUBLIC IntegrateString API with a tracer, rather than a synthetic VerificationResult, so it
// catches a regression in either VerifyIntegrationResult's Skipped signal or in how
// integrate_string.go reads it. "1/((1-x^2)^(1/3)*(3+x^2))" (Welz line 78, also pinned in
// algebraic/cubic_flex_tangent_regression_test.go) is a genuinely elementary algebraic integrand
// that reaches exactly this block: shouldSkipStringResultVerification does NOT take its early
// "Skipped" exit (field.GetTopExtension() != nil path 1327-1329 is bypassed, since it only fires
// for high log-coefficient degree), so it flows into VerifyIntegrationResult with the default
// options, where SkipAlgebraic=true trips the skip.
func TestIntegrateString_AlgebraicSkippedVerificationIsLabeledSkippedNotPassed(t *testing.T) {
	tracer := NewStructuredTracer("x")
	res, err := IntegrateString("1/((1-x^2)^(1/3)*(3+x^2))", "x", tracer)
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if res == "" || IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected an elementary result, got %q", res)
	}

	var verificationEntries []IntegrationTraceEntry
	for _, e := range tracer.Entries() {
		if e.Title != "Passed" && e.Title != "Skipped" && e.Title != "Mismatch" {
			continue
		}
		for _, p := range e.Path {
			if p == "Verification" {
				verificationEntries = append(verificationEntries, e)
				break
			}
		}
	}
	if len(verificationEntries) == 0 {
		t.Fatalf("expected at least one Verification-section trace entry, got none among %d entries", len(tracer.Entries()))
	}

	sawSkipped := false
	for _, e := range verificationEntries {
		if e.Title == "Passed" {
			t.Fatalf(`verification step reported "Passed" for a check VerifyIntegrationResult SKIPPED (SkipAlgebraic=true) -- entry: %+v`, e)
		}
		if e.Title == "Skipped" {
			sawSkipped = true
			if e.Description == "" {
				t.Fatalf("expected a non-empty Skipped reason, got %+v", e)
			}
		}
	}
	if !sawSkipped {
		t.Fatalf("expected a Skipped verification entry (algebraic extension), got %+v", verificationEntries)
	}
}
