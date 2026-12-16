package algebraic

import (
	"testing"
)

// TestWelzDownstreamCompletionScope is the scoping probe for Ferratica-ci6k.
//
// After G13 the log part VERIFIES on the 0e20 target, yet the integral still returns
// non-elementary. The decline is downstream. This probe pins exactly which downstream test
// disagrees, by asking the same question two ways: unreduced (what the code does today) and
// reduced modulo the coefficient field (what K actually requires).
//
// Diagnostic only: it reports and does not assert a fix, so it stays informative whether or not
// the completion path has been threaded yet.
func TestWelzDownstreamCompletionScope(t *testing.T) {
	if !relativeEmissionEnabled() {
		t.Skip("relative emission is disabled (BL_RELATIVE_EMISSION=0); this probe needs it on")
	}
	_, h, basis, D, field, _ := welzTargetLogPartInputs(t)

	logTerms, err := IntegrateLogPart(h, basis, D, field, &recordingTracer{})
	if err != nil {
		t.Fatalf("IntegrateLogPart failed; ci6k assumes it now succeeds: %v", err)
	}
	t.Logf("IntegrateLogPart returned %d terms", len(logTerms))

	// Field-less, as production called it before ci6k: RootSum terms carrying c(z) over K cannot
	// be differentiated without knowing K, so this declines. Kept as a live pin -- if it ever
	// starts succeeding, the relative encoding changed and this diagnosis needs revisiting.
	if _, okNoField := logPartRemainderAfterTerms(h, logTerms, basis, D); okNoField {
		t.Logf("NOTE: the field-less call now SUCCEEDS; ci6k's original diagnosis no longer holds")
	} else {
		t.Logf("field-less logPartRemainderAfterTerms declines, as ci6k diagnosed")
	}

	// The production call shape after ci6k.
	remainder, okRem := logPartRemainderAfterTerms(h, logTerms, basis, D, field)
	if !okRem {
		t.Fatal("logPartRemainderAfterTerms declined WITH the field; ci6k's fix is not in effect")
	}

	unreduced := algebraicFunctionIsZero(remainder)
	reduced := algebraicFunctionIsZeroInField(remainder, field)
	t.Logf("remainder zero, UNREDUCED (what completeLogPartWithExactRemainder tests today): %v", unreduced)
	t.Logf("remainder zero, REDUCED mod the constant (what K requires):                     %v", reduced)

	// The completion entry point as production calls it.
	G, okComplete := completeLogPartWithExactRemainder(h, logTerms, basis, D, field)
	t.Logf("completeLogPartWithExactRemainder ok=%v (G nil: %v)", okComplete, G == nil)

	switch {
	case reduced && !unreduced:
		t.Logf("SCOPE CONFIRMED: the remainder is ZERO over K but the unreduced test says otherwise, " +
			"so the completion path cannot take its own G=0 short circuit (integrate.go:5091) and " +
			"falls through to RischDEAlgebraic on what is actually the zero differential. This is " +
			"the same defect class as G13, at a different gate.")
	case reduced && unreduced:
		t.Logf("The remainder is zero by BOTH tests, so ci6k's decline is NOT this gate; look " +
			"further downstream.")
	default:
		t.Logf("The remainder is NOT zero over K (reduced=%v). The completion path is being asked a "+
			"genuine question and ci6k is not merely an unreduced-zero-test bug.", reduced)
	}
}
