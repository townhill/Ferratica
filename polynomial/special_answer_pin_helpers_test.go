package polynomial

// Helpers for tests that pin "the engine does not claim an ELEMENTARY antiderivative". Since RUBI batch 22
// several of those integrands (arctan(x)^2, x*tan(x), tan(sqrt(x)), log(x)/(1+sqrt(x)), sqrt(sin(x)), ...)
// get a certified special-function answer in polylogarithms or Legendre elliptic integrals. Such an
// answer satisfies the pin only when it names a special function AND the branch-aware complex-AD
// certificate confirms it against the integrand.

// specialAnswerCertifies reports a special-function answer that the complex-AD certificate confirms.
func specialAnswerCertifies(expr, res string) bool {
	return CertifiesSpecialFunctionAntiderivative(expr, res, "x")
}

// coreLevelOptions are the options of a CORE-level run: IntegrateExpr without the pre-exact heuristics, the
// post-failure chain and the special-function routes (AllowHeuristics off). The non-elementarity proofs are made
// there; the full pipeline may follow one with a certified special-function answer (CertifiesSpecialFunction
// Antiderivative), so tests that pin a proof pin it at this level.
func coreLevelOptions() *IntegrateOptions {
	opts := DefaultIntegrateOptions()
	opts.AllowHeuristics = false
	return opts
}

// noElementaryClaim reports an output that is a non-elementary verdict, an undecided decline, or a
// certified special-function answer.
func noElementaryClaim(expr, res string) bool {
	return IsNoElementaryAnswerOutput(res) || specialAnswerCertifies(expr, res)
}
