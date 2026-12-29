package polynomial

import "strings"

// certifySkippedAnswerExactly upgrades an outcome whose verification was genuinely SKIPPED by trying
// the exact field certificate of the shipped string (Ferratica-x6img). The exact core
// integrates through an algebraic tower, and VerifyIntegrationResult skips algebraic fields, so a
// correct answer such as arcsin(x) for 1/(sqrt(1+x)*sqrt(1-x)) used to ship with Status unsupported.
//
// Soundness. exactFieldCertificateForShippedString checks the EXACT string that ships against the
// raw parse tree of the input: both sides are built in one differential field, the answer is
// differentiated, and the difference is certified zero. The builder is branch-safe
// (radicalTransportCertifiesExactlyWith; Corless-Jeffrey Thm 5), so a radical merge valid only up to a
// root of unity is refused, and a certificate is for every real x. Only a record that is a genuine
// skip is replaced: never a refuted, sampled, pending or route-recomputation record. An answer with a
// root sum is excluded (outcomeIsUncertifiedCoreAnswer concerns only those, so this does not reorder
// any route). Declining changes nothing: it is "not handled", never a negative verdict.
//
// It returns true when the outcome was upgraded, so the caller can clear its pending-review flag.
// The certificate is traced to the structured tracer AND the user's tracer: on the exact-core path the
// structured trace was already replayed to the user (replayStructuredTraceToUserTracer) before this
// runs, so without the second sink a --trace run would end on the core's "Skipped" step.
func certifySkippedAnswerExactly(outcome *IntegrationOutcome, expr, variable string, verify bool, structured *StructuredTracer, user Tracer) bool {
	if !verify || outcome == nil || outcome.Certificate == nil {
		return false
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || answerHasRootSum(formatted) {
		return false
	}
	if !outcome.Certificate.Verification.IsSkipped() {
		return false
	}
	cert, how, ok := exactFieldCertificateForShippedString(expr, formatted, variable)
	if !ok {
		// An integrand with a log or asinh call (log(x+sqrt(x^2+1))): the same
		// certificate with those calls admitted on the integrand's side as free generators.
		if cert, ok = preExactExactFieldCertificateWith(expr, formatted, variable, true); ok {
			how = exactFieldCertificateTower(expr, formatted)
		}
	}
	if !ok && formalGeneratorCertifies(formatted, expr, variable) {
		// exp, log and tangent towers over square roots (formal_generator_certificate.go).
		cert, how, ok = newVerified(preExactExactCertDetails), "formal generators, Bronstein Corollary 9.2.2 with Kummer theory", true
	}
	if !ok || !cert.Certifies() {
		return false
	}
	outcome.Certificate.Verification = cert
	outcome.Certificate.Verified = cert.Certifies()
	outcome.Certificate.Reason = "skipped verification replaced by an exact field certificate of the shipped string (" + how + ")"
	if structured != nil {
		appendServiceVerificationTrace(structured, cert)
	}
	if user != nil {
		appendServiceVerificationTrace(user, cert)
	}
	return true
}
