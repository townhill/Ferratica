package polynomial

// preExactAcceptanceReason builds Certificate.Reason of a pre-exact family route from the acceptance
// decision (Ferratica-x6img). The routes used to write a fixed "accepted as ... family"
// sentence whatever the decision was, which contradicted a pending-review record: a pending
// acceptance (VerificationResult.Unreviewed) says so, and only a record that Certifies() says
// "verified". reason is the acceptance decision's own Reason.
func preExactAcceptanceReason(family string, ver *VerificationResult, reason string) string {
	switch {
	case ver.Certifies():
		return family + " accepted before exact-core integration and verified: " + reason
	case ver.Unreviewed():
		return family + " accepted before exact-core integration PENDING REVIEW (unchecked): " + reason
	default:
		return family + " accepted before exact-core integration: " + reason
	}
}
