package polynomial

// CertifiesSpecialFunctionAntiderivative reports whether answer is a special-function antiderivative of integrand
// that the branch-aware complex-AD certificate confirms: the answer names a special function
// (containsNamedSpecialFunction: Legendre elliptic integrals, 2F1, Appell F1, Ei, ...) and
// verifyHypergeometricAnswerByComplexAD certifies d/dvariable answer = integrand.
//
// Since RUBI batches 20 and 21 the full pipeline may follow the exact core's PROOF that no elementary
// antiderivative exists with such an answer (the post-failure special-function routes run after the core), except
// the quartic elliptic, even-quartic and quadratic-power routes, which decline after a proof (user decision 2026-11-25,
// Ferratica-d3ix8). The end-to-end tests of other packages pin the proof at the core level and accept this
// answer from the full pipeline, so the check is exported for them.
func CertifiesSpecialFunctionAntiderivative(integrand, answer, variable string) bool {
	return containsNamedSpecialFunction(answer) && verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Certifies()
}
