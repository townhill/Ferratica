package polynomial

// Acceptance gate for pre-exact "theorem" routes (Ferratica-23vv).
//
// THE DEFECT. A pre-exact route builds a closed form from a recognizer and ships it as Status
// Success / Certificate.Verified = true BEFORE the exact core runs. The verdict it ships was never
// an independent check of the string it ships:
//
//   - tryElementary / tryElementaryString replaced an INVALID verification (which can be a genuine
//     refutation) and a SKIPPED one with the route's own theorem text, so only declineHard was ever
//     respected; with no theorem text a skipped check still shipped.
//   - tryElementaryTheoremOnly, tryRootSum, trySpecialTheoremOnly, tryRationalizedElementary and
//     the service-level handlers never checked the answer at all.
//   - preExactCandidateVerify's Valid=false MIXES refutations ("rejected by real-axis numeric finite
//     difference", a component witness "refuted: ...") with inconclusive results (a parse or Build
//     failure, ZeroInFieldUnknown, the 2^d component guardrail, an unrealized component, a symbolic
//     "difference is non-zero" that numericRescueOrKeep documents as a possible false negative), and
//     every answer containing a rendered root sum "Σ_" is SKIPPED up front.
//   - Several "verified" results are themselves circular (a VerifyByDifferentiation theorem
//     shortcut re-runs the route that produced the answer) or branch-blind (normalizeForVerification
//     merges sqrt(A)*sqrt(B) into sqrt(A*B)).
//
// Measured on the base: (2*log(x)+2)/(2*log(x)+3)^2 shipped x/(2*log(x)+3); 3/cosh(x) shipped
// 2*arctan(exp(x)); sqrt(1+cos(x)) shipped 2*sqrt(2)*sin(x/2) (wrong for cos(x/2) < 0);
// x^x*(log(x^2)/2+1) shipped x^x (log(x^2)/2 and log(x) differ by i*pi for Re x < 0); and so on
// (preexact_acceptance_23vv_test.go pins every one).
//
// THE GATE. acceptPreExactCandidate decides, for one candidate, in this order:
//
//  1. The route's own verification is classified TRI-STATE (classifyPreExactVerification):
//     verified, refuted, or inconclusive. Only a decisive witness is a refutation.
//  2. A refutation declines the candidate.
//  3. An INDEPENDENT REFUTER (preExactIndependentRefutation) then examines the exact string that
//     would ship, whatever step 1 said. It can only refute, never verify. A refutation declines.
//     When it examined NOTHING for some parameter binding, because the string has no value at any
//     sample where the integrand has one, the candidate declines too, before anything below can accept
//     it (step (2c) in the code; Ferratica-r5fpp; see WHY "NO COUNTEREXAMPLE" NEEDS AN EXAMINED
//     SAMPLE).
//  4. A verification that was genuinely successful (Valid and not skipped) is kept as it is.
//     Before this, an exact field certificate of the shipped string counts as a verification
//     (preExactExactFieldCertificate, preExactTranscendentalFieldCertificate; hyperbolic calls are
//     excluded from both, Ferratica-cllv). A SAMPLE (VerificationResult.Sampled: the pass at
//     two fixed parameter tuples, VerdictInstantiated, Ferratica-ngb1i, or the numeric
//     finite-difference pass, VerdictNumericallyConsistent, Ferratica-x3lna) is not a
//     verification: it is classified inconclusive, so the exact certificate comes first, steps 5 and 6
//     apply as to any inconclusive check, and a route with no theorem text ships the sampled record
//     itself, pending review (4c).
//  5. An inconclusive one from a route on the reviewed allowlist soundPreExactTheorems ships with a
//     record that says exactly what it is: a theorem certificate with the independent verification
//     inconclusive.
//  6. PENDING REVIEW BY DEFAULT (CLAUDE.md section 7 override, Ferratica-4wco): EVERY route
//     not on the allowlist ships its legacy theorem text for an inconclusive verdict, recorded as
//     "legacy theorem text accepted pending review", AFTER every refutation above (including a
//     refutation recorded for the same pair earlier on the request). A route with no theorem text
//     still needs a genuine verification. The record is Valid (the answer ships, coverage is
//     unchanged) but PendingReview: it does not Certify(), so the outcome reports
//     Certificate.Verified=false and Semantics elementary_pending_review, never proved_elementary
//     (pending_review.go, Ferratica-6mvdk). Step 5 (the allowlist) is reviewed and keeps
//     Verified=true.
//
// A decline is "not handled": the candidate walk continues and the exact core runs. It is never a
// verdict about the integral, so it can never become a non-elementary claim.
//
// WHY A REFUTATION IS NEVER RESCUED. The old fallback replaced an invalid check with the route's
// theorem text. A theorem whose hypotheses hold does not coexist with a confirmed principal-branch
// witness against the exact shipped string: the theorem is an identity in a differential field
// (or on an interval of R) for the route's INTERNAL representation; the witness is an evaluation
// of the string that actually ships, branch by branch (Corless-Jeffrey 1996, p.28). When they
// disagree, either a hypothesis (a sign, a branch, a nonvanishing denominator) does not hold at the
// witness, or the route's transcription of the theorem into text is wrong. Either way the text is
// not an antiderivative of the integrand there, and no appeal to the theorem changes what the
// string evaluates to.
//
// WHY INCONCLUSIVE IS NOT EVIDENCE. A skipped, undecided or failed-to-build check says only that
// the verifier could not decide. Treating that as agreement (the old Valid-on-skip spelling) is
// exactly how every wrong answer above shipped. So an inconclusive candidate has NO verification,
// and the only thing that can still carry it is a reviewed, per-route statement that the theorem
// behind the route is sound (the allowlist), recorded as such and not as a verification.
//
// WHY "NO COUNTEREXAMPLE" NEEDS AN EXAMINED SAMPLE (Ferratica-r5fpp). The refuter skips a sample
// where either side is undefined, which is right for a pole or a cut it happens to meet. But an answer
// undefined at EVERY sample of a binding where the integrand is defined skips them all, and "the refuter
// found no counterexample" then describes a search that looked at nothing. Measured on the base: for
// 1/(x+a), log(x+a) + log(x+b)/(exp(a)*exp(b) - exp(a+b)) shipped as an allowlisted theorem certificate,
// and log(x+a) + log(x+b)/(log(exp(a)) - a) on the exact field certificate, which normalizes the answer
// before it differentiates. occw3 (identical_zero_divisor.go) proves such a divisor 0 when it is 0 as a
// RATIONAL function; a non-rational identity, or a divisor 0 for one sign of a parameter (sqrt(a^2) + a),
// needs this. The decline is not a refutation (a finite sample set proves nothing about the answer
// elsewhere), so it is not recorded for the final veto, and only a VALUE that is undefined counts
// (cdUndefined.valueUndefined): a derivative-only singularity (sqrt(a - a)*x is the constant 0) or an
// evaluator limitation keeps the old reading, a search that found nothing. Nor does undefinedness that
// belongs to the evaluator or to the binding rather than to the answer (preExactUndefinedConfirmed): a
// float64 underflow that the 256-bit evaluator resolves to an agreeing value, or a correct
// x^(a+b-6)/(a+b-6) whose divisor the fixed values 2.3 + 3.7 hit exactly, or a correct
// 1/(E - exp(1))*log(x - E) + ... whose free symbol E cdEval reads as Euler's number; both agree at a
// perturbed binding of the same signs. Known limits: a divisor that is 0 by an identity but rounds to a nonzero
// residue is huge there, not undefined, so the answer is examined (and usually refuted at 256 bits, or
// left undecided); and a 0/0 or an undefined ADDITIVE CONSTANT agrees wherever the residue is nonzero,
// so whether it declines depends on float64 rounding.
//
// WHAT THE ALLOWLIST IS AND IS NOT. soundPreExactTheorems is a per-METHOD census (99 methods,
// Ferratica-23vv, 2026-10-03): theorem_sound = yes, recommended keep, no confirmed wrong
// answer found. It is not a proof of the route and not a license to skip the refuter: the
// refuter runs on allowlisted routes too, and a refutation overrides the allowlist. A route that is
// not listed is UNPROBED, not wrong; it ships when its own check genuinely verified it, when an exact
// certificate decides it, or -- while the pending-review default is in force -- as legacy theorem text
// (step 6, Ferratica-4wco).

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"sort"
	"strings"
	"sync"

	"ferratica/ast"
	"ferratica/parser"
)

// preExactVerdict is the tri-state outcome of examining a pre-exact candidate.
type preExactVerdict int

const (
	// preExactInconclusive: the check could not decide (skipped, undecided, failed to build, no check
	// was run). Not evidence for the candidate and not evidence against it.
	preExactInconclusive preExactVerdict = iota
	// preExactVerified: a check succeeded (VerdictVerified).
	preExactVerified
	// preExactRefuted: a check produced a decisive witness against the shipped string.
	preExactRefuted
)

func (v preExactVerdict) String() string {
	switch v {
	case preExactVerified:
		return "verified"
	case preExactRefuted:
		return "refuted"
	default:
		return "inconclusive"
	}
}

// The decisive-refutation / inconclusive split of a Valid=false record is its typed verdict
// (VerificationResult.Kind, verification_verdict.go, Ferratica-m3xp8). VerdictRefuted is set,
// at the producer, only by a verifier that evaluated the answer and found it different from the
// integrand: a unanimous real-axis numeric finite difference (verification.go: numericTrigDifferenceVerify
// and numericRescueOrKeep), a component witness (verification_components.go; Schultz §7 Lemma 7.4,
// Corless-Jeffrey §7) or a failed complex-AD sweep (complex_ad_verifier.go,
// verifyHypergeometricAnswerByComplexAD: at least one evaluated point at relative error >= 1e-6).
//
// Everything else with Valid=false is INCONCLUSIVE: "verification failed: difference is non-zero"
// (numericRescueOrKeep documents it as a possible FALSE NEGATIVE: eln7), "verification inconclusive: ...",
// "... fails on component(s) ... no sample point evaluated decisively", "... that no test point realizes;
// whether they occur is undecided", "integral contains unsupported expressions for verification",
// "failed to parse integral/integrand", "cannot verify empty expressions" and "failed exact verification at
// a fixed parameter instantiation" (an instantiated symbolic check that may itself be a false negative).
//
// The two SAMPLED verdicts (VerificationResult.Sampled) are INCONCLUSIVE here too, alike: a sample is
// evidence, not a proof. VerdictInstantiated (a pass at the two fixed parameter tuples,
// Ferratica-ngb1i) and VerdictNumericallyConsistent (a finite-difference sample that agreed,
// Ferratica-x3lna: the real-axis rescue of numericRescueOrKeep, the dependent-trig block, and the
// numeric hang guards of preExactCandidateVerify) take the same road through acceptPreExactCandidate:
// step (3a) tries the exact field certificate of the shipped string first (skipped for a sample on a
// reviewed route with theorem text, whose theorem certifies it at step (4)), a route with theorem text
// takes steps (4) and (4b) as for any inconclusive check, and a route that no certificate, allowlist
// entry or theorem text covers ships the sampled record itself at step (4c), pending review.

// sanitizePreExactText removes the two spellings that older code read as verdicts from text that is to
// be embedded in a VerificationResult.Details: "skipped:" (VerificationResult.IsSkipped used to match
// it as a substring; it now reads the typed verdict only, so this is kept as a harmless belt) and
// "refuted:" (the legacy refutation prefix that Kind reads on a record WITHOUT a verdict, and the
// component-witness spelling radical_components.go still keys on).
func sanitizePreExactText(s string) string {
	s = strings.ReplaceAll(s, "skipped:", "skipped -")
	s = strings.ReplaceAll(s, "refuted:", "refuted -")
	return strings.TrimSpace(s)
}

// classifyPreExactVerification turns the (VerificationResult, declineHard) pair that
// preExactCandidateVerify returns into the tri-state verdict, with a one-line reason.
//
//	declineHard                          -> refuted (the degree-≥3 radical-tower numeric check could not
//	                                        confirm; Ferratica-0965 requires a hard decline)
//	nil                                  -> inconclusive (no verification was produced)
//	VerdictVerified                      -> verified
//	VerdictRefuted                       -> refuted
//	VerdictSkipped, VerdictInconclusive  -> inconclusive
//	VerdictRouteRecomputation            -> inconclusive: the candidate is the text of the route's own
//	                                        recomputation, which checks nothing about the candidate
//	                                        (Ferratica-m3xp8); it must not count as a genuine
//	                                        verification at step (3) of acceptPreExactCandidate
//	VerdictPendingReview                 -> inconclusive
//	VerdictInstantiated,                 -> inconclusive: a sample (two fixed parameter tuples,
//	VerdictNumericallyConsistent            Ferratica-ngb1i; finite-difference points,
//	                                        Ferratica-x3lna) is evidence, not a verification, and
//	                                        the two are classified alike; step (3a) tries the exact field
//	                                        certificate and step (4c) ships the sample
func classifyPreExactVerification(ver *VerificationResult, declineHard bool) (preExactVerdict, string) {
	if declineHard {
		return preExactRefuted, "the branch-safe numeric check did not confirm a candidate over a degree-3 or higher radical tower (hard decline, Ferratica-0965)"
	}
	if ver == nil {
		return preExactInconclusive, "no verification was produced"
	}
	details := strings.TrimSpace(ver.Details)
	switch ver.Kind() {
	case VerdictRefuted:
		return preExactRefuted, sanitizePreExactText(details)
	case VerdictVerified:
		return preExactVerified, ""
	case VerdictSkipped:
		return preExactInconclusive, "verification was skipped (" + sanitizePreExactText(details) + ")"
	case VerdictRouteRecomputation:
		return preExactInconclusive, "verification was only a recomputation of the route's own text (" + sanitizePreExactText(details) + ")"
	case VerdictInstantiated, VerdictNumericallyConsistent:
		// The two samples are classified alike; only the wording names what was sampled.
		return preExactInconclusive, "verification was " + ver.Kind().sampleKind() + ", not a proof (" + sanitizePreExactText(details) + ")"
	}
	return preExactInconclusive, "verification could not decide (" + sanitizePreExactText(details) + ")"
}

// ---------------------------------------------------------------------------------------------------
// Independent refuter
// ---------------------------------------------------------------------------------------------------

const (
	// preExactRefuterMaxNodes bounds the AST of each side. The refuter runs on EVERY pre-exact
	// candidate and must stay cheap; a larger candidate is inconclusive, never refuted.
	// CLAUDE.md §7 hang guard: a work cap (nodes), not a wall-clock budget, so the verdict is the
	// same under any load.
	preExactRefuterMaxNodes = 6000
	// preExactRefuterFloatTol is the float64 screen: a sample whose relative error is at most this
	// agrees (rsMatchTol).
	preExactRefuterFloatTol = rsMatchTol
	// preExactRefuterBigTol is the 256-bit arbiter's threshold: a sample is a refutation only if its
	// 256-bit relative error EXCEEDS this (rsMismatchTol). The 1.1.1.3 census found 56 float64
	// "wrong" verdicts on correct high-degree answers, so float64 alone never refutes.
	preExactRefuterBigTol = rsMismatchTol
)

// preExactIndependentRefutation looks for a counterexample to "formatted is an antiderivative of
// expr" by principal-branch complex automatic differentiation of the exact string that would ship.
// It is REFUTATION-ONLY: refuted=false means "no counterexample found", which is not a
// verification of anything (the candidate may have been unevaluable, over-size, or sampled only
// where it happens to be right).
//
//   - A rendered root-sum answer (Σ_{...}) is checked by verifyRenderedRootSumNumeric, whose
//     Mismatch already requires a 256-bit confirmation (rootsum_rendered_verify.go, bv3j). The compact
//     spelling Σ_{z:P=0} is read since extractNumericRootSums accepts "=0" (Ferratica-7ijn).
//   - A parseable answer is differentiated by cdEval at radicalTransportSamples (a strip at Im = ±0.1
//     over both signs of Re x, plus four far points) under radicalTransportBindings (every
//     parameter bound at a distinct positive, then a distinct negative, real value). A sample whose
//     float64 relative error exceeds 1e-6 is re-evaluated at 256 bits (rsBigEnv, extended with the
//     functions cdEval has and rsEval lacks) and counts as a refutation only if the 256-bit relative
//     error exceeds 1e-2 AND exceeds what perturbing the lifted transcendental values by their
//     possible error can explain (rsBigLiftSensitivity) AND exceeds what the rounding of the 256-bit
//     evaluator can explain (isRoundingNoise). A sample the 256-bit evaluator cannot
//     evaluate is inconclusive. One confirmed sample suffices.
//   - Samples where either side is non-finite, undefined, has |integrand| outside [1e-8, 1e8], or
//     lies within rsCutTol of a principal cut are skipped. Skipping is not examining: when, for some
//     parameter binding, the answer has no value at EVERY sample where the integrand has one,
//     preExactIndependentRefutationReport says so (unexamined), because "no counterexample" there is
//     vacuous (Ferratica-r5fpp). This function returns the refutation only.
//   - An answer or integrand using abs, sgn, sign or signum has real-variable semantics and is not
//     examined off the real axis; neither is the sqrt(f^2*R)/f sign-carrier idiom.
//   - If the raw string is refuted but IntegrateExpr would ship a TRANSPORTED string (square roots
//     moved back to the integrand's own radicals, Ferratica-d0i8), the transported string is
//     what is examined: the pre-exact stage answers for the pipeline's merged radicals, and the
//     merge is branch-blind exactly where the transport repairs it.
//
// The cost is bounded by preExactRefuterMaxNodes; no field is built.
func preExactIndependentRefutation(expr, formatted, variable string, params []string) (refuted bool, detail string) {
	rep := preExactIndependentRefutationReport(expr, formatted, variable, params)
	return rep.refuted, rep.detail
}

// preExactRefuterReport is the whole answer of one independent refutation (Ferratica-r5fpp).
//
// refuted and detail are the refutation, exactly as preExactIndependentRefutation returns them.
//
// unexamined says that for some parameter binding the answer has NO VALUE (cdUndefined.valueUndefined: a
// division by zero, the logarithm of zero, a pole, zero to a negative power, a logarithmic branch point) at
// every sample where the integrand has one, and there is at least one such sample. That binding was not
// examined at all, so "no counterexample" is vacuous there. Before it is reported, preExactUndefinedConfirmed
// rules out the evaluator and the binding as the cause: no agreeing value at 256 bits, nor at a perturbed
// binding of the same signs. It is NOT a refutation: a finite set of samples proves nothing about the answer
// elsewhere. It is false whenever the refuter never reached the samples (a parse failure, a size cap,
// real-variable semantics, a root-sum answer), or the 256-bit budget ran out: those stay what they always
// were, a search that found nothing.
//
// Typical sources: a divisor that is 0 through a non-rational identity, which the exact reader of
// identical_zero_divisor.go does not read (exp(a)*exp(b) - exp(a+b), cosh(a)^2 - sinh(a)^2 - 1,
// log(exp(a)) - a for real a), or one that is 0 for one sign of a parameter only (sqrt(a^2) + a for a < 0).
type preExactRefuterReport struct {
	refuted          bool
	detail           string
	unexamined       bool
	unexaminedDetail string
}

// preExactIndependentRefutationReport is preExactIndependentRefutation with the unexamined verdict: the
// per-candidate limits, and the radical-relation defect first.
func preExactIndependentRefutationReport(expr, formatted, variable string, params []string) preExactRefuterReport {
	// A candidate that degenerates under a radical's relation is declined here, so a later route gets
	// the integrand; the final veto would only withhold it (radical_relation_defect.go).
	if defect, bad := radicalRelationDefect(formatted, variable, params); bad {
		return preExactRefuterReport{refuted: true, detail: defect}
	}
	return preExactIndependentRefutationOutcome(expr, formatted, variable, params, preExactCandidateLimits)
}

// preExactRefuteLimits are the work caps of one refutation (CLAUDE.md section 7: structural caps, never a
// clock, so the verdict is the same under any load).
type preExactRefuteLimits struct {
	// maxNodes bounds the AST of each side; a larger side is inconclusive, never refuted.
	maxNodes int
	// bigSamples bounds how many float64-flagged samples are re-examined at 256 bits (each costs at most
	// five 256-bit evaluations: the value, two rounding passes and two passes of the lift sensitivity); < 0 is
	// unlimited. When the budget is spent without a confirmation the answer is inconclusive. As many samples
	// that show only rounding noise (three evaluations each) are not charged. preExactKernelBudget is a second bound.
	bigSamples int
	// skipTransport skips re-examining the radical-transported string (the final answer has already
	// been transported by IntegrateExpr, and the transport costs a field-sized pass).
	skipTransport bool
}

// preExactCandidateLimits are the limits of every per-candidate refutation: 6000 nodes per side, every
// flagged sample confirmed at 256 bits.
var preExactCandidateLimits = preExactRefuteLimits{maxNodes: preExactRefuterMaxNodes, bigSamples: -1}

// preExactVetoLimits are the limits of the FINAL-ANSWER veto (vetoRefutedFinalOutcome). A final answer
// can be far larger than a candidate (the exact core's 52,333-character answer for
// sqrt(cos(x)^3*sin(x))/(1+sqrt(tan(x))), Ferratica-6iej7, was skipped by the 6000-node cap and
// shipped although it is wrong on the real axis), so the veto examines up to 60000 nodes per side. The
// 256-bit confirmation stays bounded: at most 6 flagged samples are re-examined (30 evaluations), besides 6 with
// nothing but rounding noise (18 evaluations).
var preExactVetoLimits = preExactRefuteLimits{maxNodes: 60000, bigSamples: 6, skipTransport: true}

// undefinedAnswerWitness starts a refutation found by reading the answer, with no sample point: it divides by 0.
const undefinedAnswerWitness = "undefined answer: "

func preExactIndependentRefutationLimits(expr, formatted, variable string, params []string, limits preExactRefuteLimits) (refuted bool, detail string) {
	rep := preExactIndependentRefutationOutcome(expr, formatted, variable, params, limits)
	return rep.refuted, rep.detail
}

// preExactIndependentRefutationOutcome is preExactIndependentRefutationLimits with the unexamined verdict
// (preExactRefuterReport).
func preExactIndependentRefutationOutcome(expr, formatted, variable string, params []string, limits preExactRefuteLimits) (rep preExactRefuterReport) {
	defer func() {
		// A panic in a parser or an evaluator is "could not examine", never a refutation, and says
		// nothing about the samples either.
		if r := recover(); r != nil {
			rep = preExactRefuterReport{}
		}
	}()
	refutedBy := func(detail string) preExactRefuterReport {
		return preExactRefuterReport{refuted: true, detail: detail}
	}
	formatted = strings.TrimSpace(formatted)
	if formatted == "" || variable == "" || isNonElementaryOutputString(formatted) {
		return preExactRefuterReport{}
	}
	// The unicode spelling of pi is the constant, not a parameter: bound to a sample value 2.3 it
	// "refuted" the correct answers pi/2*x for arcsin(x)+arccos(x) and 0 for sin(6*pi) (the 23vv
	// diagnostic shard run, category false refutation). The evaluators know "pi".
	formatted, expr = strings.ReplaceAll(formatted, "π", "pi"), strings.ReplaceAll(expr, "π", "pi")
	if len(formatted) > 4*limits.maxNodes || len(expr) > 4*limits.maxNodes {
		return preExactRefuterReport{}
	}
	if answerHasRootSum(formatted) {
		if why := rootSumDividesByHiddenZero(formatted, params); why != "" {
			return refutedBy(undefinedAnswerWitness + why)
		}
		if body, blocks, err := rsBuildEnvExpr(formatted); err == nil {
			if iAST, errs := parser.Parse(expr); len(errs) == 0 && iAST != nil {
				if why := answerUnprovedAtCofunctionSum(body, blocks, iAST, variable); why != "" {
					return refutedBy(undefinedAnswerWitness + why)
				}
				if why := rootSumUndefinedAtConstants(body, blocks, iAST, variable, params); why != "" {
					return refutedBy(undefinedAnswerWitness + why)
				}
			}
		}
		refuted, detail := preExactRefuteRootSum(expr, formatted, variable)
		if !refuted {
			refuted, detail = rootSumRefutedOnRealLine(expr, formatted, variable)
		}
		if !refuted {
			return rootSumRefutedBySmallDifference(expr, formatted, variable)
		}
		return preExactRefuterReport{refuted: refuted, detail: detail}
	}
	if containsNonParserDisplayNotation(formatted) {
		return preExactRefuterReport{}
	}
	aAST, errs := parser.Parse(formatted)
	if len(errs) > 0 || aAST == nil {
		return preExactRefuterReport{}
	}
	iAST, errs := parser.Parse(expr)
	if len(errs) > 0 || iAST == nil {
		return preExactRefuterReport{}
	}
	if astNodeCount(aAST) > limits.maxNodes || astNodeCount(iAST) > limits.maxNodes {
		return preExactRefuterReport{}
	}
	if exprHasRealVariableSemantics(aAST) || exprHasRealVariableSemantics(iAST) ||
		answerCarriesSquareSignCarrier(formatted, variable) {
		// The proof that a constant divisor is 0 takes no samples, so it also reads answers with abs and sign.
		if why := answerHoldsZeroConstantDivisor(aAST, append([]string{variable}, params...)); why != "" {
			return refutedBy(undefinedAnswerWitness + why)
		}
		// These are answers for real x, so only real x can refute them (Ferratica-uvrv3).
		aAST, iAST = rewriteHyperbolicReciprocals(aAST), rewriteHyperbolicReciprocals(iAST)
		if rep := preExactRealLineReport(aAST, iAST, variable, params); rep.refuted {
			return rep
		}
		return refutedBySmallDifferenceOnRealLine(aAST, iAST, variable, params)
	}
	// ONE notation (Ferratica-2je1n, Ferratica-h65e2): cbrt is the PRINCIPAL cube
	// root, of constants too, which is how cdEval, the 256-bit evaluator and the CLI's evalf read it.
	// This gate used to read cbrt of a negative real constant as the real root, which certified
	// Cardano answers that are wrong as printed (1/(x^3-x+1)^2). The emitters now print the real
	// cube root of a negative r as -cbrt(-r) (cardano_real_cbrt_2je1n.go), so nothing is rewritten.
	// An answer that divides by the exact constant 0 is undefined everywhere: a refutation by
	// inspection (the evaluators would report NaN, i.e. "inconclusive"). W12: the rational route shipped
	// (1)/((1/2 - 2/4))*log(x - 1/2) + ... for 1/((x-1/2)*(x-2/4)).
	if why := answerDividesByConstantZero(aAST); why != "" {
		return refutedBy(undefinedAnswerWitness + why)
	}
	// The same for a divisor that is 0 as a rational function of the variable and the parameters,
	// which no sample can show: every sample is undefined and skipped (identical_zero_divisor.go,
	// Ferratica-occw3; the affine descent's log term at a root shared by the radicand).
	if why := answerDividesByIdenticalZero(aAST); why != "" {
		return refutedBy(undefinedAnswerWitness + why)
	}
	// An answer computed with arctan(u) + arccot(u) as a free constant must be defined at its values, pi/2 and -pi/2
	// (cofunction_sum_divisor.go).
	if why := answerUnprovedAtCofunctionSum(aAST, nil, iAST, variable); why != "" {
		return refutedBy(undefinedAnswerWitness + why)
	}
	// A division by sin(pi), cos(pi) + 1 or another constant that is proved to be 0 (exact_integrand_constants.go), and
	// divisors that are 0 for every x > 0 or every x < 0 (divisor_zero_on_interval.go; Ferratica-55txl).
	if why := answerHoldsZeroConstantDivisor(aAST, append([]string{variable}, params...)); why != "" {
		return refutedBy(undefinedAnswerWitness + why)
	}
	if why := shippedAnswerUndefinedOnHalfLine(formatted, expr, aAST, iAST, variable, params, limits); why != "" {
		return refutedBy(undefinedAnswerWitness + why)
	}
	// The evaluators have no coth, sech or csch; they are exact reciprocals of cosh/sinh, so rewrite
	// them (otherwise a wrong hyperbolic answer is merely "unevaluable", never refuted).
	aAST, iAST = rewriteHyperbolicReciprocals(aAST), rewriteHyperbolicReciprocals(iAST)
	if why := answerDividesByHiddenZero(aAST, params); why != "" {
		return refutedBy(undefinedAnswerWitness + why)
	}
	rep = preExactRefuteParsedReport(aAST, iAST, variable, params, limits)
	if !rep.refuted || limits.skipTransport {
		return rep
	}
	// IntegrateExpr will ship the transported string, if there is one. Examine that instead.
	if transported, _, ok := transportAnswerRadicalsToIntegrandCore(formatted, expr, variable, false); ok {
		tAST, terrs := parser.Parse(transported)
		if len(terrs) == 0 && tAST != nil && astNodeCount(tAST) <= limits.maxNodes {
			return preExactRefuteParsedReport(tAST, iAST, variable, params, limits)
		}
		return preExactRefuterReport{}
	}
	return rep
}

// exprHasRealVariableSemantics reports whether e calls abs, sgn, sign or signum: functions that
// have no principal-branch complex-analytic meaning, so an off-axis evaluation says nothing about
// the real-variable answer they spell.
func exprHasRealVariableSemantics(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if hasSignSemantics(n) {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(e)
	return found
}

func hasSignSemantics(c *ast.CallExpr) bool {
	if c == nil || c.Callee == nil {
		return false
	}
	switch strings.ToLower(c.Callee.Name) {
	case "abs", "sgn", "sign", "signum":
		return true
	}
	return false
}

// preExactRefuteRootSum refutes a rendered root-sum answer when verifyRenderedRootSumNumeric
// reports a confirmed mismatch that no transported string repairs.
func preExactRefuteRootSum(expr, formatted, variable string) (bool, string) {
	if verifyRenderedRootSumNumeric(expr, formatted, variable) != renderedMismatch {
		return false, ""
	}
	if transported, ok := transportRootSumAnswerRadicals(formatted, expr, variable); ok {
		if verifyRenderedRootSumNumeric(expr, transported, variable) != renderedMismatch {
			return false, ""
		}
	}
	return true, "rendered root sum: principal-branch complex AD of the answer differs from the integrand (verifyRenderedRootSumNumeric: a disagreement confirmed at 256 bits)"
}

// preExactRefuteParsed is the float64-screen / 256-bit-arbiter loop over already parsed sides.
func preExactRefuteParsed(aAST, iAST ast.Expr, variable string, hint []string) (bool, string) {
	return preExactRefuteParsedLimits(aAST, iAST, variable, hint, preExactCandidateLimits)
}

func preExactRefuteParsedLimits(aAST, iAST ast.Expr, variable string, hint []string, limits preExactRefuteLimits) (bool, string) {
	rep := preExactRefuteParsedReport(aAST, iAST, variable, hint, limits)
	return rep.refuted, rep.detail
}

// preExactRefuteParsedReport is preExactRefuteParsedLimits with the unexamined verdict
// (preExactRefuterReport): per binding it counts the samples where the integrand has a value in the
// comparison range, and those of them where the answer has none. The refutation itself is unchanged.
func preExactRefuteParsedReport(aAST, iAST ast.Expr, variable string, hint []string, limits preExactRefuteLimits) preExactRefuterReport {
	rep := preExactRefuteOffAxis(aAST, iAST, variable, hint, limits)
	if rep.refuted {
		return rep
	}
	// None of the points above is real, and an answer can be wrong on the real line alone (real_line_refuter.go).
	if real := preExactRealLineReport(aAST, iAST, variable, hint); real.refuted {
		return real
	}
	if small := refutedBySmallDifference(aAST, iAST, variable, hint); small.refuted {
		return small
	}
	return rep
}

func preExactRealLineReport(aAST, iAST ast.Expr, variable string, hint []string) preExactRefuterReport {
	names := preExactRefuterParams(aAST, iAST, variable, hint)
	for _, binding := range radicalTransportBindings(names) {
		if x, residual, wrong := refutedOnRealLine(aAST, iAST, variable, binding, false); wrong {
			return preExactRefuterReport{refuted: true, detail: realLineWitness(variable, x, residual, binding, names)}
		}
	}
	return preExactRefuterReport{}
}

// preExactRefuterParams is the parameters to bind: the free symbols of both sides, then the caller's hint.
func preExactRefuterParams(aAST, iAST ast.Expr, variable string, hint []string) []string {
	names := radicalTransportParams(variable, iAST, aAST)
	have := map[string]bool{}
	for _, n := range names {
		have[n] = true
	}
	for _, h := range hint {
		// pi, e, i and EulerGamma are the constants everywhere in this package (the builder reads the symbol e
		// as Euler's number, and cdEval and the 256-bit evaluator pin it to math.E). A caller's
		// declared parameter list can name e -- RUBI's parameter e -- but binding it to an
		// arbitrary value here would turn exp-spelled answers for e^(2*x) into false refutations.
		// An identity that holds with e = Euler's number is a valid instantiation of one that
		// holds for every e, so the refuter can only miss, never invent, a disagreement.
		if h != "" && !have[h] && !strings.EqualFold(h, variable) && !isEvaluatorConstantName(h) {
			names = append(names, h)
			have[h] = true
		}
	}
	return names
}

func preExactRefuteOffAxis(aAST, iAST ast.Expr, variable string, hint []string, limits preExactRefuteLimits) preExactRefuterReport {
	var rep preExactRefuterReport
	budget := preExactBigBudget{samples: limits.bigSamples, freeNoisy: limits.bigSamples}
	names := preExactRefuterParams(aAST, iAST, variable, hint)
	for _, binding := range radicalTransportBindings(names) {
		// informative counts the samples where the integrand has a value in the comparison range;
		// undefinedAt holds those of them where the answer has no value (firstWhy names the first reason).
		informative, firstWhy := 0, ""
		var undefinedAt []complex128
		for _, x := range radicalTransportSamples {
			rel, status, why := preExactFloatSample(aAST, iAST, variable, binding, x)
			switch status {
			case preExactSampleSkipped:
				continue
			case preExactSampleAnswerUndefined:
				informative++
				undefinedAt = append(undefinedAt, x)
				if firstWhy == "" {
					firstWhy = why
				}
				continue
			}
			informative++
			if rel <= preExactRefuterFloatTol {
				continue
			}
			if preExactSampleNearCut(aAST, iAST, variable, binding, x) {
				continue
			}
			if budget.spent() {
				// The 256-bit budget is spent without a confirmation: inconclusive. This binding's count
				// is incomplete and the later bindings' are not taken, so no unexamined verdict is added.
				return rep
			}
			sample, ok := preExactBigCompare(aAST, iAST, variable, binding, x)
			rb, confirmed := budget.confirms(sample, ok)
			if !confirmed {
				continue
			}
			return preExactRefuterReport{refuted: true, detail: fmt.Sprintf("principal-branch complex AD: |D(answer) - integrand|/|integrand| = %.3g at %s = %s%s (float64 %.3g, confirmed at 256 bits)",
				rb, variable, formatComplexFloat(x, 4), formatPreExactBinding(binding, names), rel)}
		}
		if rep.unexamined || informative == 0 || len(undefinedAt) < informative {
			continue
		}
		confirmed, decided, note := preExactUndefinedConfirmed(aAST, iAST, variable, binding, names, undefinedAt, &budget.samples)
		if !decided {
			return rep // the 256-bit budget is spent: inconclusive, as in the loop above
		}
		if confirmed {
			rep.unexamined = true
			rep.unexaminedDetail = fmt.Sprintf("the answer is undefined (%s) at all %d samples where the integrand is defined%s%s",
				firstWhy, informative, formatPreExactBinding(binding, names), note)
		}
	}
	return rep
}

// preExactUnexaminedBigChecks bounds the 256-bit evaluations of each pass of preExactUndefinedConfirmed.
const preExactUnexaminedBigChecks = 3

// preExactUndefinedConfirmed decides whether a binding at which the answer is undefined at EVERY
// informative sample says something about the answer, or only about the evaluator or the binding
// (Ferratica-r5fpp). Three things make a correct answer look undefined everywhere:
//   - float64 resolution. cdEval's absolute 1e-13 thresholds read exp(-30) as 0, so the correct
//     log(exp(100*x)/(1 + exp(100*x)))/100 for 1/(1 + exp(100*x)) is "log at zero" at every sample with
//     Re x < 0, and its integrand is out of the comparison range at the others. The 256-bit evaluator has
//     no such threshold: if it AGREES at one of these samples, the answer has a value there.
//   - a coincidence of the binding. -1.3 + -2.7 + 4 is exactly 0 in float64, so the correct
//     x^(m+n+4)/(m+n+4) for x^(m+n+3) divides by zero at every sample of the negative binding. At a
//     binding of the same signs whose values hit no such integer (preExactPerturbedBinding), it has a value
//     and agrees.
//   - a pinned spelling. FieldBuilder.buildSymbol reads E, Pi and PI as free symbols, but cdEval looks
//     names up in lower case and gives them Euler's number and pi. 1/(E - exp(1))*log(x - E) +
//     (-1)/(E - exp(1))*log(x - exp(1)) is correct for 1/((x-E)*(x-exp(1))) at every E except Euler's
//     number, the one value the refuter gives it (TestHiddenZeroReadsSymbolsAsTheBuilderDoes). The
//     perturbed pass frees these spellings (independentSymbols) and moves them off the constant too.
//
// So the binding is confirmed only when neither pass finds an agreeing sample: the 256-bit evaluator at
// the binding's own undefined samples, then the perturbed binding (float64 screen, 256-bit arbiter for
// the flagged samples), when there is something to perturb. Agreement is all either pass looks for;
// neither is ever a refutation source. Each pass makes at most preExactUnexaminedBigChecks 256-bit
// evaluations, charged to bigBudget; decided=false when that budget runs out first. note says which
// passes ran, for the decline reason.
//
// Known limit: a divisor that is 0 by an identity but rounds to a NONZERO constant at the perturbed binding
// makes the answer huge there, not undefined. If that divisor sits under an additive constant (whose
// derivative is 0), the answer still agrees, and the binding is not confirmed.
func preExactUndefinedConfirmed(aAST, iAST ast.Expr, variable string, binding map[string]complex128, names []string, undefinedAt []complex128, bigBudget *int) (confirmed, decided bool, note string) {
	spend := func() bool {
		if *bigBudget == 0 {
			return false
		}
		if *bigBudget > 0 {
			*bigBudget--
		}
		return true
	}
	agrees := func(a, i ast.Expr, b map[string]complex128, x complex128) bool {
		rb, ok := preExactBigRel(a, i, variable, b, x)
		return ok && rb <= preExactRefuterBigTol
	}
	for k, x := range undefinedAt {
		if k == preExactUnexaminedBigChecks {
			break
		}
		if !spend() {
			return false, false, ""
		}
		if agrees(aAST, iAST, binding, x) {
			return false, true, ""
		}
	}
	note = ", with no agreeing value at 256 bits"
	aFree, iFree, perturbed := preExactPerturbedSides(aAST, iAST, binding, names)
	if len(perturbed) == 0 {
		return true, true, note // nothing to perturb: no parameter and no free spelling of pi or e
	}
	note += " and none at a perturbed binding of the same signs"
	bigChecks := 0
	for _, x := range radicalTransportSamples {
		rel, status, _ := preExactFloatSample(aFree, iFree, variable, perturbed, x)
		if status != preExactSampleCompared {
			continue
		}
		if rel <= preExactRefuterFloatTol {
			return false, true, ""
		}
		if bigChecks == preExactUnexaminedBigChecks || preExactSampleNearCut(aFree, iFree, variable, perturbed, x) {
			continue
		}
		if !spend() {
			return false, false, ""
		}
		bigChecks++
		if agrees(aFree, iFree, perturbed, x) {
			return false, true, ""
		}
	}
	return true, true, note
}

// preExactPerturbedSides returns both sides with the spellings E, Pi and PI renamed as independentSymbols
// renames them, and the perturbed binding: every parameter of binding (preExactPerturbedBinding), then every
// freed spelling at the constant cdEval had pinned it to, both scaled off their values.
func preExactPerturbedSides(aAST, iAST ast.Expr, binding map[string]complex128, names []string) (ast.Expr, ast.Expr, map[string]complex128) {
	perturbed := preExactPerturbedBinding(binding, names)
	spellings := map[string]bool{}
	collectFreeSymbols(aAST, spellings)
	collectFreeSymbols(iAST, spellings)
	var freed []string
	for name := range spellings {
		if _, ok := builderFreeSymbolName(name); ok {
			freed = append(freed, name)
		}
	}
	if len(freed) == 0 {
		return aAST, iAST, perturbed
	}
	sort.Strings(freed)
	for k, name := range freed {
		renamed, _ := builderFreeSymbolName(name)
		pinned := math.Pi
		if strings.ToLower(name) == "e" {
			pinned = math.E
		}
		perturbed[renamed] = complex(pinned*preExactPerturbFactor(len(names)+k), 0)
	}
	return independentSymbols(aAST), independentSymbols(iAST), perturbed
}

// preExactPerturbedBinding scales the i-th parameter's value by preExactPerturbFactor(i): the same signs,
// and values whose sums, differences and small multiples miss the integers that the fixed binding values hit
// (-1.3 + -2.7 = -4 and 10*2.3 = 23 exactly in float64).
func preExactPerturbedBinding(binding map[string]complex128, names []string) map[string]complex128 {
	out := make(map[string]complex128, len(binding))
	for i, n := range names {
		if v, ok := binding[n]; ok {
			out[n] = v * complex(preExactPerturbFactor(i), 0)
		}
	}
	return out
}

// preExactPerturbFactor is 1 + 0.0379*sqrt(i+2): 1.054, 1.066, 1.076, ..., distinct and irrational.
func preExactPerturbFactor(i int) float64 {
	return 1 + 0.0379*math.Sqrt(float64(i)+2)
}

// preExactEvalEnv returns the cdEval environment for one binding and sample: parameters under their
// lower-cased names (cdEval's convention), the variable at x.
func preExactEvalEnv(variable string, binding map[string]complex128, x complex128) map[string]complex128 {
	env := make(map[string]complex128, len(binding)+1)
	// Sorted, so two parameters that differ only by case (A and a), which cdEval cannot tell apart,
	// resolve the same way on every run. That can only make the float64 screen miss a disagreement
	// (the 256-bit arbiter binds names exactly), never invent one.
	keys := make([]string, 0, len(binding))
	for k := range binding {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		env[strings.ToLower(k)] = binding[k]
	}
	env[strings.ToLower(variable)] = x
	env[cdTinyConstantsKey] = 0
	return env
}

// preExactFloatRel is |D(answer) - integrand| / |integrand| in float64 complex AD at one sample.
// ok=false when either side is undefined or non-finite there, or |integrand| is outside the range in
// which a relative comparison is informative.
func preExactFloatRel(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x complex128) (float64, bool) {
	rel, status, _ := preExactFloatSample(aAST, iAST, variable, binding, x)
	return rel, status == preExactSampleCompared
}

// preExactSampleStatus is what one float64 sample of the refuter says (Ferratica-r5fpp).
type preExactSampleStatus int

const (
	// preExactSampleCompared: both sides are finite and rel is their relative disagreement.
	preExactSampleCompared preExactSampleStatus = iota
	// preExactSampleSkipped: the sample is not informative. The integrand has no value there, a
	// non-finite one, or one outside the comparison range; or the answer could not be evaluated for a
	// reason that says nothing about its value (an evaluator limitation, a singularity of the derivative
	// only, a float64 overflow).
	preExactSampleSkipped
	// preExactSampleAnswerUndefined: the integrand has a value in the comparison range and the answer has
	// none (cdUndefined.valueUndefined); why is cdEval's reason.
	preExactSampleAnswerUndefined
)

// preExactFloatSample classifies one sample and, when both sides compare, returns
// |D(answer) - integrand| / |integrand| in float64 complex AD. The integrand is read first, so a sample
// where neither side has a value is skipped, never charged to the answer.
func preExactFloatSample(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x complex128) (rel float64, status preExactSampleStatus, why string) {
	return preExactFloatSampleIn(aAST, iAST, variable, preExactEvalEnv(variable, binding, x))
}

func preExactFloatSampleIn(aAST, iAST ast.Expr, variable string, env map[string]complex128) (rel float64, status preExactSampleStatus, why string) {
	want, err := cdEval(iAST, variable, env)
	if err != nil || !preExactFiniteComplex(want.v) {
		return 0, preExactSampleSkipped, ""
	}
	den := cmplx.Abs(want.v)
	if den < rsMinLogArg || den > 1/rsMinLogArg {
		return 0, preExactSampleSkipped, ""
	}
	got, err := cdEval(aAST, variable, env)
	if err != nil {
		var undefined cdUndefined
		if errors.As(err, &undefined) && undefined.valueUndefined() {
			return 0, preExactSampleAnswerUndefined, undefined.reason
		}
		return 0, preExactSampleSkipped, ""
	}
	if !preExactFiniteComplex(got.d) {
		return 0, preExactSampleSkipped, ""
	}
	rel = cmplx.Abs(got.d-want.v) / den
	if math.IsNaN(rel) || math.IsInf(rel, 0) {
		return 0, preExactSampleSkipped, ""
	}
	return rel, preExactSampleCompared, ""
}

func preExactFiniteComplex(c complex128) bool {
	return !math.IsNaN(real(c)) && !math.IsNaN(imag(c)) && !math.IsInf(real(c), 0) && !math.IsInf(imag(c), 0)
}

// preExactSampleNearCut reports whether the sample lies within rsCutTol of a principal cut of any
// branch-sensitive function (the bv3j cut guard: there a sheet disagreement is a statement about
// the sign of a zero, not about the antiderivative). When rsEval cannot evaluate the expression
// (a function it lacks) the guard cannot tell and reports false; the 256-bit arbiter then takes the
// same closed-top sheet on both sides.
func preExactSampleNearCut(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x complex128) bool {
	aEnv := newRsEnv(nil, nil, variable)
	iEnv := newRsEnv(nil, nil, variable)
	for k, v := range binding {
		aEnv.syms[k] = rsConst(v)
		iEnv.syms[k] = rsConst(v)
	}
	aEnv.syms[variable] = rsDual{x, 1}
	iEnv.syms[variable] = rsDual{x, 1}
	if _, ok := aEnv.rsEval(aAST); !ok {
		return false
	}
	if _, ok := iEnv.rsEval(iAST); !ok {
		return false
	}
	return aEnv.minCut < rsCutTol || iEnv.minCut < rsCutTol
}

// preExactBigSample is one sample compared at 256 bits with the extended function set.
type preExactBigSample struct {
	answer, integrand ast.Expr
	blocks            []numericRootSumBlock // the root sums that answer refers to, and their roots at the binding
	roots             []rsBlockRoots
	variable          string
	binding           map[string]complex128
	x                 complex128
	diff              rsBigComplex   // D(answer) - integrand
	den               *big.Float     // |integrand|
	memo              *bigKernelMemo // what the passes at this sample share
	realAxis          bool           // x is real and every cut is read from above (rsBigEnv.realAxis)
	axisNoise         float64        // rsBigEnv.axisNoise
	ofValues          bool           // answer itself is compared with integrand, not its derivative
}

// preExactBigCompare evaluates both sides at x. ok=false when either has no value there, or the integrand is 0.
func preExactBigCompare(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x complex128) (preExactBigSample, bool) {
	return preExactBigCompareMode(aAST, iAST, variable, binding, x, false)
}

func preExactBigCompareMode(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x complex128, realAxis bool) (preExactBigSample, bool) {
	sample := preExactBigSample{answer: aAST, integrand: iAST, variable: variable, binding: binding, x: x, memo: newBigKernelMemo(), realAxis: realAxis}
	ok := sample.evaluate()
	return sample, ok
}

// evaluate sets diff and den.
func (s *preExactBigSample) evaluate() (ok bool) {
	s.diff, s.den, ok = s.perturbed(func(*rsBigEnv) {})
	return ok
}

// perturbed evaluates the sample with a perturbation of the evaluator.
func (s preExactBigSample) perturbed(perturb func(env *rsBigEnv)) (diff rsBigComplex, den *big.Float, ok bool) {
	configure := func(env *rsBigEnv) {
		env.extended, env.kernels, env.realAxis, env.axisNoise = true, s.memo, s.realAxis, s.axisNoise
		perturb(env)
	}
	if s.ofValues {
		got, want, ok := rsBigBothSides(s.answer, s.integrand, s.blocks, s.roots, s.binding, s.variable, s.x, configure)
		if !ok {
			return rsBigComplex{}, nil, false
		}
		den = rsBigAbs(want.v)
		return rsBigSub(got.v, want.v), den, den.Sign() != 0
	}
	return rsBigDiffWith(s.answer, s.integrand, s.blocks, s.roots, s.binding, s.variable, s.x, configure)
}

// preExactBigBudget is the 256-bit work left to one refutation: samples (< 0 is unlimited), samples that show only
// rounding noise and are not charged, and the kernel work.
type preExactBigBudget struct {
	samples, freeNoisy int
	kernels            preExactKernelBudget
}

func (b *preExactBigBudget) spent() bool { return b.samples == 0 || b.kernels.spent() }

// confirms reports whether a sample evaluated at 256 bits (ok) is a disagreement that neither the roundings nor the
// lifted values explain, and how large it is. It charges the sample.
func (b *preExactBigBudget) confirms(sample preExactBigSample, ok bool) (rel float64, confirmed bool) {
	if b.samples > 0 {
		b.samples--
	}
	if !ok {
		b.kernels.charge(sample, false)
		return 0, false
	}
	rel, ok = sample.rel()
	if !ok || rel <= preExactRefuterBigTol {
		b.kernels.charge(sample, ok)
		return 0, false // the 256-bit evaluator could not decide, or the float64 gap was conditioning
	}
	if sample.isRoundingNoise() {
		b.kernels.charge(sample, false)
		if b.samples >= 0 && b.freeNoisy > 0 {
			b.freeNoisy--
			b.samples++
		}
		return 0, false // rounding noise of the 256-bit evaluator: the sample says nothing
	}
	if sample.isLiftingError(rel) {
		b.kernels.charge(sample, false)
		return 0, false // explainable by the lifted transcendental values: ambiguous, not a refutation
	}
	return rel, true
}

func (s preExactBigSample) isLiftingError(rel float64) bool {
	sensitivity, ok := s.liftSensitivity()
	return !ok || rel <= sensitivity*rsLiftErrBound/rsLiftJitter
}

// rel is the relative disagreement |D(answer) - integrand| / |integrand|.
func (s preExactBigSample) rel() (float64, bool) {
	rel, _ := rsBFloat().Quo(rsBigAbs(s.diff), s.den).Float64()
	if math.IsNaN(rel) || math.IsInf(rel, 0) {
		return 0, false
	}
	return rel, true
}

// liftSensitivity is rsBigLiftSensitivity with the extended function set: how far the 256-bit relative
// disagreement moves when every lifted transcendental value is perturbed by 1e-13 (the larger response of
// two weight patterns).
func (s preExactBigSample) liftSensitivity() (float64, bool) {
	worst := 0.0
	for pattern := 0; pattern < 2; pattern++ {
		pert, _, ok := s.perturbed(func(env *rsBigEnv) { env.jitter, env.jitterPattern = rsLiftJitter, pattern })
		if !ok {
			return 0, false
		}
		move, _ := rsBFloat().Quo(rsBigAbs(rsBigSub(pert, s.diff)), s.den).Float64()
		if math.IsNaN(move) {
			return 0, false
		}
		worst = math.Max(worst, move)
	}
	return worst, true
}

// isRoundingNoise reports whether the roundings of the 256-bit evaluator can explain the disagreement: a
// rounding pass of the size of the rounding errors moves it by its own size or more, and a wider pass moves
// it further (rsRoundErrBoundExp, rsRoundWideExp). liftSensitivity perturbs the lifted values only, so it is 0
// for exp(3*x)*exp(2*x) - exp(5*x): all its values are exact kernels. That integrand is 0, its 256-bit value
// is the rounding noise of its terms, and |0 - noise|/|noise| is 1 at every precision, which refuted the
// correct answer 0 (Ferratica-n07sz). A disagreement that is not noise is larger than the movement
// unless it is below about 2^-240 of the terms that cancel: the answer 0 for the same integrand plus x/10^30
// is still refuted. When a perturbed evaluation fails, nothing is excused.
func (s preExactBigSample) isRoundingNoise() bool {
	near, ok := s.roundingMovement(rsRoundErrBoundExp)
	if !ok || near.Cmp(rsBigAbs(s.diff)) < 0 {
		return false
	}
	wide, ok := s.roundingMovement(rsRoundWideExp)
	return ok && wide.Cmp(near.SetMantExp(near, rsRoundGrowthExp)) >= 0
}

// roundingMovement is how far D(answer) - integrand moves in a rounding pass of size 2^jitterExp.
func (s preExactBigSample) roundingMovement(jitterExp int) (*big.Float, bool) {
	pert, _, ok := s.perturbed(func(env *rsBigEnv) { env.roundJitterExp = jitterExp })
	if !ok {
		return nil, false
	}
	return rsBigAbs(rsBigSub(pert, s.diff)), true
}

// preExactBigRel is the 256-bit relative disagreement at one sample, with the extended function set.
func preExactBigRel(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x complex128) (float64, bool) {
	s, ok := preExactBigCompare(aAST, iAST, variable, binding, x)
	if !ok {
		return 0, false
	}
	return s.rel()
}

func formatPreExactBinding(binding map[string]complex128, names []string) string {
	if len(binding) == 0 {
		return ""
	}
	parts := make([]string, 0, len(names))
	for _, n := range names {
		if v, ok := binding[n]; ok {
			parts = append(parts, fmt.Sprintf("%s=%g", n, real(v)))
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return ", " + strings.Join(parts, ", ")
}

// ---------------------------------------------------------------------------------------------------
// Allowlist
// ---------------------------------------------------------------------------------------------------

// soundPreExactTheorems is the reviewed allowlist of pre-exact METHODS whose theorem is sound, keyed
// by Certificate.Method. Ferratica-23vv census 2026-10-03: theorem_sound=yes, recommended
// keep, no confirmed wrong answer; unprobed routes are not listed and require verification. The
// value after each entry is the census site id (file line in the base tree).
//
// Listing a method lets an INCONCLUSIVE candidate ship (as a theorem certificate, not as a
// verification). It never overrides a refutation, and it is never consulted when the route's own
// check genuinely verified the candidate.
var soundPreExactTheorems = map[string]bool{
	// ---------------------------------------------------------------------------------------------
	// REVIEWED ADDITIONS (Ferratica-23vv, follow-up). Not part of the census: each entry
	// below was added only after reading the route's builder, theorem claim and guards, and carries
	// its review. A route that could not be justified this way is NOT here (see the bead report).
	// ---------------------------------------------------------------------------------------------

	// REVIEW affine-polynomial-cosecant-squared-rde (tryIntegrateLinearTimesCscSquared,
	// integrate_rubi_v6_theorems.go).
	// THEOREM. For P(x) = p0 + p1*x and u = k*x + b with k != 0: d/dx[-P*cot(u)/k] = P*csc(u)^2 -
	// p1*cot(u)/k and d/dx log(sin u) = k*cot(u), hence
	//     integral P*csc(u)^2 dx = -P*cot(u)/k + (p1/k^2)*log(sin(u)).
	// This is integration by parts with d cot(u) = -csc(u)^2 du (an identity of meromorphic
	// functions, no branch) and the logarithmic derivative D log w = w'/w; it is checked by complex
	// AD in TestLinearTimesCscSquared23vv_ConstantDenominator over ten shapes.
	// HYPOTHESES AND WHERE CHECKED. (1) exactly one factor csc(u)^2 and every other factor is part of
	// P: matchNamedCallPower (a second csc^2, or none, declines) and exprToUniRational, which accepts
	// only numbers, the variable, + - * / and integer powers, so any other function, any symbol and
	// any non-constant denominator decline; (2) deg P <= 1 and the denominator is a CONSTANT:
	// len(p.num) <= 2 and len(p.den) == 1 (the constant denominator used to be dropped -- W2,
	// (x/3+1)*csc(2x)^2 shipped three times too much -- and is now divided out and pinned);
	// (3) u affine with nonzero rational slope: detectAffineTrigArg and Scale.Sign() != 0.
	// BRANCH-SENSITIVE STEPS. cot and csc are meromorphic on C (no cut). The only logarithm is
	// log(sin u): D log(sin u) = k*cot(u) holds for every branch of log (a branch is a locally
	// constant shift) wherever sin(u) != 0, so the answer is exact on C minus the poles.
	"affine-polynomial-cosecant-squared-rde": true,

	// REVIEW parameter-affine-descent (tryIntegrateParameterAffineDescent,
	// integrate_parameter_affine_descent.go; Ferratica-uzrxh).
	// THEOREM. For an algebraic integrand f whose radicals of x are P_i(x)^(k/n) with P_i of degree
	// <= 2 over K = Q(params), and lambda, mu in K with every P_i(lambda*u+mu) = kappa_i*Q_i(u),
	// Q_i over Q: if G' = g where g is f(lambda*u+mu) with P_i^(k/n) replaced by Q_i^(k/n), then
	// F = lambda * prod kappa_i^(k/n) zeta_i^k * G((x-mu)/lambda) satisfies F' = f, with
	// zeta_i = P_i(x)^(1/n)/(kappa_i^(1/n) Q_i((x-mu)/lambda)^(1/n)) an n-th root of unity, locally
	// constant (Corless-Jeffrey Thm 5 p.31). Chain rule for a linear change of variable with
	// constant coefficients (Bronstein, Symbolic Integration I, Lemma 3.2.2); when every kappa_i = 1
	// the image radicals ARE the integrand's radicals pointwise and no unit appears at all.
	// HYPOTHESES AND WHERE CHECKED. (1) every radical of x has a polynomial radicand of degree 1 or
	// 2 over K and no transcendental function of x occurs: collectAffineDescentRadicands declines
	// anything else (nested radicals, rational radicands, x in an exponent, calls of x); (2) the
	// images are EXACT: composePolyOverFieldAffine computes P_i(lambda*u+mu) in K[u] and
	// affineDescentKappa accepts kappa_i only when P_i(lambda*u+mu)/kappa_i has rational
	// coefficients; rationalSquareScale certifies r = c*m^2 by multiplying back; (3) the image
	// antiderivative G is the pipeline's own answer for the image, accepted with Status success or,
	// when the core skipped its secondary check, by the exact field certificate or the complex-AD
	// identity test against the IMAGE integrand (radicalTransportCertifiesExactly /
	// radicalTransportVerifies at bindings of both signs); (4) the exponent of each unit is reduced
	// modulo n (zeta_i^n = 1). The pushed-forward candidate is then examined by the independent
	// refuter at radicalTransportSamples with parameter bindings of both signs before this entry
	// is consulted.
	// COAXIAL CASE (integrate_coaxial_quadratic_descent.go; Ferratica-ogv1n). lambda = 1,
	// mu the common vertex of every quadratic factor, every kappa_i = 1, and the non-rational
	// coefficients of the even images are fresh constants specialised back in the answer (header
	// step 4: the image polynomial equals the original identically after substitution, and
	// D(G) = g for generic constants holds at the specialised values). Checked in
	// coaxialQuadraticDescent: one vertex for all quadratics (exact differences in K), linear
	// factors vanish there, every image's u-coefficient is exactly zero.
	// BRANCH-SENSITIVE STEPS. Only the units zeta_i of step (3) above, which are explicit in the
	// answer and locally constant; with kappa_i = 1 (the RUBI 1.2.1.2 fourth-root family
	// (2+e*x)^(k/2)*(12-3*e^2*x^2)^(+-1/4), lines 929-939) the substitution is a pointwise identity
	// of the radicals and no branch question arises.
	"parameter-affine-descent": true,

	// REVIEW same-index-radical-merge (tryIntegrateSameIndexRadicalMerge,
	// integrate_same_index_radical_merge.go; Ferratica-uzrxh).
	// THEOREM. For polynomials P_i in K[x], integers k_i of one sign s and n >= 3, with
	// M = prod P_i^|k_i|: zeta = prod P_i^(k_i/n) / M^(s/n) is an n-th root of unity at every x and
	// locally constant off the cuts (Corless-Jeffrey Thm 5 p.31), so for G with D(G) = R*M^(s/n),
	// F = zeta*G has D(F) = R*prod P_i^(k_i/n). No identity between the radicals is assumed: zeta is
	// carried as written, as RUBI carries (b^3*e-c^3*e*x^3)^(1/3)/((b*e-c*e*x)^(1/3)*(b^2+b*c*x+c^2*x^2)^(1/3)).
	// HYPOTHESES AND WHERE CHECKED. (1) the integrand is one product (collectMulFactors) whose
	// radicals of x of index n >= 3 have polynomial radicands (BuildPolyOverField) and exponents of
	// one sign; two distinct radicands at least (a single radicand has nothing to merge); (2) M is
	// computed exactly in K[x]; (3) the merged image's antiderivative G is the pipeline's own answer
	// for the merged integrand, Status success or independently verified against it
	// (radicalTransportCertifiesExactly / radicalTransportVerifies at bindings of both signs). The
	// candidate zeta*G is examined by the independent refuter at radicalTransportSamples before this
	// entry is consulted.
	// BRANCH-SENSITIVE STEPS. Only zeta, which is explicit in the answer and locally constant.
	"same-index-radical-merge": true,

	// REVIEW trig-half-angle-radical-rational (tryIntegrateTrigHalfAngleRadicalRational,
	// integrate_trig_half_angle_radical_rational.go; Ferratica-mdz9k).
	// THEOREM. theta = alpha0 + f*x, f free of x and nonzero; T in {sin, cos}, C its complement,
	// sigma = +1 (sin) / -1 (cos); R = alpha + eps*alpha*T(theta), eps = +-1, alpha != 0; w = R^(1/2),
	// v = C/w. From w^2 = R and C^2 = 1 - T^2 alone: v^2 = (1 - eps*T)/alpha, T = eps*(1 - alpha*v^2),
	// R = alpha*(2 - alpha*v^2), D(v) = -sigma*eps*f*w/(2*alpha). So K*g(T)*R^(n+1/2) =
	// (-2*alpha*sigma*eps/f)*K*g(eps*(1-alpha*v^2))*(alpha*(2-alpha*v^2))^n*D(v), and by the chain rule
	// for constant coefficients (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2) H(v) is an
	// antiderivative for every antiderivative H of the image. Derived and checked by the main session;
	// the route's tests check D(v) and v^2 numerically for sin/cos and both eps.
	// HYPOTHESES AND WHERE CHECKED. One argument theta, one base (scanHalfAngleFamily); f x-free and not
	// provably zero (halfAngleSlope, exact radicalStringIsZero); every primary radical of the SAME
	// affine base with beta = +-alpha decided exactly (halfAngleRadicand), N = 2*sum(exponents) odd
	// (halfAngleClassify); every other x-dependent factor rational (or a radical of a rational
	// function) in T.
	// BRANCH-SENSITIVE STEPS. z^(k/2) = (z^(1/2))^k for principal powers and integer k, so all powers
	// of R are powers of one w; a secondary radicand S(T) takes the same value as S(eps*(1-alpha*v^2))
	// so its principal radical is unchanged; the back-substitution uses the integrand's own radicand;
	// the jumps of log/atanh/arctan in H(v) are locally constant. No sign of any parameter is assumed.
	// ACCEPTANCE. The route ships only an inner antiderivative certified by innerOutcomeEvidenceFor or
	// the exact field certificates, or a transported answer that is a both-sign numeric Match.
	"trig-half-angle-radical-rational": true,

	// REVIEW hyperbolic-half-angle-radical-rational (tryIntegrateHyperbolicHalfAngleRadicalRational,
	// integrate_hyperbolic_half_angle_radical_rational.go; Ferratica-60co3).
	// THEOREM. theta = alpha0 + f*x, f free of x and nonzero; T in {sinh, cosh}, C the other one, so
	// D(T) = f*C, D(C) = f*T and C^2 = T^2 + mu (mu = +1 for sinh, -1 for cosh); R = alpha + eps*alpha*T
	// with eps^2 = -mu (eps = +-i for sinh, +-1 for cosh), alpha != 0; w = R^(1/2), v = C/w. From w^2 = R,
	// C^2 = T^2 + mu and eps^2 = -mu alone: v^2 = mu*(1 - eps*T)/alpha, T = (1 - mu*alpha*v^2)/eps,
	// R = alpha*(2 - mu*alpha*v^2), D(v) = f*w/(2*alpha*eps). So K*g(T)*R^(n+1/2) =
	// (2*alpha*eps/f)*K*g((1-mu*alpha*v^2)/eps)*(alpha*(2-mu*alpha*v^2))^n*D(v), and by the chain rule
	// for constant coefficients (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2) H(v) is an
	// antiderivative for every antiderivative H of the image. Derived and checked by the main session
	// (finite differences at random complex points, all four cases); the route's tests check D(v) and
	// v^2 with the repo's differentiator for sinh (eps = +-i) and cosh (eps = +-1). For g = 1, n = -1,
	// T = sinh the image (2i/f)/(2 - alpha X^2) integrates to RUBI's atanh answer verbatim.
	// HYPOTHESES AND WHERE CHECKED. As for trig-half-angle-radical-rational, with the family's names
	// (scanHalfAngleFamily: sinh/csch or cosh/sech of one argument, not both) and halfAngleRadicand
	// deciding beta = +-i*alpha (sinh) or beta = +-alpha (cosh) exactly; 1 +- sinh and 1 +- i*cosh are
	// declined (not squares, elliptic).
	// BRANCH-SENSITIVE STEPS. As for trig-half-angle-radical-rational: principal powers of one w, the
	// integrand's own radicand in the back-substitution, locally constant jumps of H. The division by
	// eps is exact (1/eps = -eps for sinh, eps for cosh); no sign of any parameter is assumed.
	// ACCEPTANCE. As for trig-half-angle-radical-rational.
	"hyperbolic-half-angle-radical-rational": true,

	// REVIEW hyperbolic-csch-perfect-square-radical (tryIntegrateHyperbolicCschPerfectSquare,
	// integrate_hyperbolic_csch_perfect_square.go; RUBI batch 16, 6.6.2).
	// THEOREM. theta = c0 + d*x, d free of x and nonzero; c = csch(theta), C = coth(theta), so D(c) =
	// -d*c*C, D(C) = -d*c^2 and C^2 = 1 + c^2 (cosh^2 - sinh^2 = 1, NIST Handbook 4.35.2); R = a*(1 +
	// eps*i*c) with a != 0 and eps = +-1; y = R^(1/2) (principal), v = C/y. From y^2 = R, C^2 = 1 + c^2 and
	// (eps*i)^2 = -1 alone: v^2 = (1 - eps*i*c)/a, c = eps*i*(a*v^2 - 1), R = a*(2 - a*v^2) and D(v) =
	// (d*eps*i/(2a))*c*y = (d/(2a))*(1 - a*v^2)*y, so y*dx = 2a*dv/(d*(1 - a*v^2)). For odd k = 2n + 1,
	// K*R^(k/2) = K*R^n*y exactly (Corless-Jeffrey, The Unwinding Number, Thm 5(c): K((1/2) ln z) = 0), and
	// K*R^(k/2) dx = (2*a*K/d)*(a*(2 - a*v^2))^n/(1 - a*v^2) dv; by the chain rule for constant coefficients
	// (Bronstein, Symbolic Integration I, Lemma 3.2.2) H(v) is an antiderivative for every antiderivative H
	// of this rational image. NOTE the radicand is a*(t + eps*i)^2/(t^2 - 1) with t = e^theta: a square over
	// the conic y^2(t^2-1) = a*(t+eps*i)^2, NOT a Mobius square (t^2 - 1 != (t - eps*i)(t + eps*i)), so y alone
	// does not rationalize it; the briefed image (-4a/d)*y^(k+1)/(y^4-a^2) was wrong and is refuted by
	// TestHyperbolicCschPerfectSquareMobiusImageIsWrong. Derived by the delegate and confirmed independently
	// by the main session; for a = 3, k = 1 the image 6/(1 - 3X^2) integrates to RUBI's answer verbatim.
	// HYPOTHESES AND WHERE CHECKED. Every x-dependent call is csch of ONE argument (hyperbolicCschScanTheta;
	// sinh, cosh, coth, sech, ... decline); an x-free nonzero slope (halfAngleSlope); every x-dependent
	// factor is a radical with an exponent of denominator 2 of the SAME radicand a + b*csch(theta) with
	// b = +-i*a and a != 0, decided exactly by radicalStringIsZero (halfAngleRadicand with imaginary eps;
	// b generic is an elliptic integral and declines), exponents summing to k/2 with k odd, no cofactor and no
	// secondary radical (halfAngleClassify, then gHasRadical false).
	// BRANCH-SENSITIVE STEPS. None is chosen: y^2 = R, C^2 = 1 + c^2 and (eps*i)^2 = -1 are identities of
	// values, so the image holds pointwise (TestHyperbolicCschPerfectSquareImageIdentity checks F = h(v)*D(v)
	// with complex AD, both signs of eps and of a); the answer carries the integrand's own radicand in
	// v = coth(theta)/sqrt(R).
	// ACCEPTANCE. As for hyperbolic-half-angle-radical-rational (halfAngleIntegrateImage): an exactly
	// certified inner answer, or a both-sign numeric Match of the final answer against the integrand.
	"hyperbolic-csch-perfect-square-radical": true,

	// REVIEW constant-ratio-square-radicand (tryIntegrateConstantRatioSquareRadicand,
	// integrate_constant_ratio_square_radicand.go; Ferratica-mdz9k).
	// THEOREM. If P = kappa*Q^2 with kappa free of x, then y = P^(1/2) satisfies (y/Q)^2 = kappa, so y/Q
	// is algebraic over the constants and therefore a constant (Bronstein, Symbolic Integration I,
	// section 3.3, Lemma 3.3.2); on the domain it is locally constant (+-sqrt(kappa), jumping only where
	// P crosses the cut, which leaves the derivative alone). For odd k, P^(k/2) = y^k exactly for
	// principal powers, so integral of P^(k/2)*R dx = (P^(k/2)/Q^k) * integral of Q^k*R dx. The ratio and
	// product extensions (y1/(y2*Q) or y1*y2/Q constant) are the same lemma for two radicals.
	// HYPOTHESES AND WHERE CHECKED. Product form: every x-dependent factor of P is base^(even integer);
	// Pythagorean form: P = c0 + c2*T(theta)^2 with c0 + c2 = 0 and c0 != 0 decided by the exact
	// radicalStringIsZero; only half-integer radical factors are rewritten.
	// BRANCH-SENSITIVE STEPS. The ratio is printed as the integrand's own radical over Q^k, so the shipped
	// answer carries the correct locally constant sign on every component.
	// ACCEPTANCE. As for trig-half-angle-radical-rational.
	"constant-ratio-square-radicand": true,

	// REVIEW trig-euler-chart-substitution (tryIntegrateTrigEulerChart, integrate_trig_euler_chart.go;
	// Ferratica-klwpd).
	// THEOREM. theta = alpha + beta*x with beta free of x and nonzero, i = sqrt(-1) in the constant
	// field, w = exp(i*theta). sin(theta) = (w - 1/w)/(2i) = -i*(w^2-1)/(2w) and cos(theta) = (w^2+1)/(2w)
	// are identities of VALUES (w != 0), so tan, cot, sec and csc are rational in w over Q(i), the integrand
	// is F = G(w) exactly, and D(w) = i*beta*w gives, by the chain rule (Bronstein Lemma 3.2.2),
	// int F dx = H(exp(i*theta)) for any antiderivative H of h(w) = G(w)/(i*beta*w). This is the chart form
	// of the change of monomial Bronstein states for a hypertangent over a field containing sqrt(-1)
	// (Symbolic Integration I, section 5.10, printed p.166: theta' = (sqrt(-1) - t)/(sqrt(-1) + t) is
	// hyperexponential; for t = tan(theta) it is exp(2*i*theta)).
	// HYPOTHESES AND WHERE CHECKED. The integrand mentions i (astMentionsImaginaryUnit), has a radical or a
	// fractional/symbolic power of an x-dependent base (oddParityHasRadicalOrSymbolicPower), one trig
	// argument with an x-free nonzero slope (oddParityPrepare), and every x-dependence is through sin/cos of
	// that argument, with only sqrt/cbrt, powers and field operations around them (trigEulerImage); anything
	// else declines. A radicand is rewritten to its canonical form over Q(i)(params) only after a complex
	// value check (trigEulerNormalizeRadicands).
	// MERGED RADICALS (integrate_trig_euler_chart_merge.go). For top-level radical factors R_j = B_j^(p_j)
	// with a common denominator q of the p_j, M = prod B_j(w)^(q p_j) is a rational function of w and
	// (prod R_j)^q = M exactly (for principal powers (B^p)^q = B^(pq) when pq is an integer). Writing
	// M = c*P^q*T with c free of w, P rational and T a polynomial with every squarefree multiplicity < q
	// (read off the squarefree decompositions of the numerator and denominator of M over Q(i)(params)),
	// kappa = prod R_j / (P(w)*T(w)^(1/q)) at w = exp(i*theta) satisfies kappa^q = c, an x-free constant, so
	// kappa is algebraic over the constants, hence a constant of the derivation (Bronstein, Symbolic
	// Integration I, section 3.3, Lemma 3.3.2) and locally constant on the domain (Corless-Jeffrey, The
	// Unwinding Number: the branch of each radical is fixed by the principal values, the algebra is not
	// altered). Then F = kappa*rest(w)*P(w)*T(w)^(1/q) and int F dx = kappa*H(exp(i*theta)) for an
	// antiderivative H of rest*P*T^(1/q)/(i*beta*w). kappa is printed with the integrand's own radicals.
	// The squarefree decomposition is read off only for a numerator/denominator that is real or purely
	// imaginary (i is an algebraic constant, not a polynomial variable); a mixed polynomial is left whole.
	// The merged image is tried first and the plain image follows.
	// BRANCH-SENSITIVE STEPS. The plain image uses only value identities and w -> exp(i*theta) puts the same
	// value back. The merged image replaces prod R_j by kappa*P*T^(1/q) where the ratio kappa is a locally
	// constant q-th root of c, printed explicitly so that the branch is right on every component. The inner
	// answer is H as the inner integration chose it.
	// ACCEPTANCE. As for trig-half-angle-radical-rational, with the final check made explicit: a certified
	// inner answer ships unless verifyRenderedAnswerNumeric (or, for AppellF1/2F1, the complex-AD record)
	// REFUTES the final answer against the integrand; an uncertified one ships only on a both-sign complex
	// numeric Match of the final answer (i evaluated as sqrt(-1)). The TestTrigEulerChart*Klwpd and
	// TestTrigEulerMerge*Klwpd tests cover 18 + 25 RUBI 4.3.1.2/4.3.2.1 rows and 9 + 6 variations: the image
	// identity F = kappa*h(w)*i*beta*w at complex points (and kappa^q independent of x), the public API,
	// the route called directly, the power-split decomposition, declines, and tamper controls.
	"trig-euler-chart-substitution": true,

	// REVIEW trig-half-angle-merged-chart (tryIntegrateTrigHalfAngleChart, integrate_trig_half_angle_chart.go;
	// RUBI batch 13).
	// THEOREM. theta = alpha + beta*x with beta free of x and nonzero, t = tan(theta/2). sin(theta) =
	// 2t/(1+t^2) and cos(theta) = (1-t^2)/(1+t^2) are identities of VALUES wherever cos(theta/2) != 0, so the
	// integrand is F = G(t) exactly and D(t) = (beta/2)(1+t^2) gives, by the chain rule (Bronstein Lemma
	// 3.2.2), int F dx = H(tan(theta/2)) for any antiderivative H of 2*G(t)/(beta*(1+t^2)).
	// HYPOTHESES AND WHERE CHECKED. The integrand does NOT mention i (the Euler chart takes those), has a
	// radical or a fractional/symbolic power of an x-dependent base, one trig argument with an x-free nonzero
	// slope (oddParityPrepare), and every x-dependence is through sin/cos of that argument with only
	// sqrt/cbrt, powers and field operations around them (trigChartSubstitute). It runs after the odd-parity,
	// tangent and Euler charts.
	// MERGED RADICALS. The construction of trig-euler-chart-substitution (trigChartMergedImage with the
	// half-angle substitution): M = prod B_j(t)^(q p_j) = c*P^q*T, kappa = prod R_j/(P(t)*T(t)^(1/q)) at
	// t = tan(theta/2) has kappa^q = c free of x, a constant by Bronstein section 3.3, Lemma 3.3.2, locally
	// constant on the domain; F = kappa*rest*P*T^(1/q). A single radical is merged as well (the extraction of
	// c and of the radicand's denominator is the point: sqrt(2a/(1-t^2)) becomes sqrt(1-t^2)).
	// BRANCH-SENSITIVE STEPS. As for the Euler chart: value identities only, and kappa printed with the
	// integrand's own radicals.
	// ACCEPTANCE. trigChartAcceptImage, as for trig-euler-chart-substitution. TestTrigHalfAngleChart* cover
	// RUBI 4.5.1.2 / 4.5.2.1 / 4.5.3.1 rows and variations: the image identity F = kappa*h(t)*(beta/2)(1+t^2)
	// at complex points, the route, and tamper controls.
	"trig-half-angle-merged-chart": true,

	// REVIEW quadratic-radical-imaginary-poles (tryIntegrateQuadraticRadicalImaginaryPoles,
	// integrate_quadratic_radical_imaginary_poles.go; RUBI batch 13, the tangent-chart images of
	// tan^m/(a+b*tan+c*tan^2)^(k/2)).
	// THEOREM. h = A(u)/sqrt(Q(u)), Q of degree 2 in u. Partial fractions over Q[params]: A = A0 +
	// (gamma*u+delta)/(u^2+1) with gamma*i + delta = num(i)/S(i) for A = num/((u^2+1)*S) (num and S reduced
	// modulo the monic u^2+1, exact). For r = +-i and s^2 = Q(r), d/du[-(1/s)*log((2Q(r)+Q'(r)(u-r)+2*s*sqrt(Q))
	// /(u-r))] = 1/((u-r)*sqrt(Q)) is an algebraic identity (substitution v = 1/(u-r)), valid for the
	// integrand's principal sqrt(Q) and any branch of s and of the logarithm, so int h = int A0/sqrt(Q) +
	// sum_r c_r*F(r) with c_r = (gamma*r+delta)/(2r).
	// HYPOTHESES AND WHERE CHECKED. Integer powers of polynomials in u times exactly one half-integer power of
	// a quadratic; the denominator of A contains a factor proportional to 1+u^2 exactly once and S(+-i) != 0
	// (s0^2 + s1^2 a nonzero polynomial). int A0/sqrt(Q) is integrated by the pipeline (success required).
	// BRANCH-SENSITIVE STEPS. None introduced: only the algebraic identity above, with the integrand's own
	// sqrt(Q). The answer carries the complex constants sqrt(Q(+-i)) and i.
	// ACCEPTANCE. The assembled answer must be certified by verifyHypergeometricAnswerByComplexAD against the
	// integrand (a certificate, never an inconclusive check). TestQuadraticRadicalImaginaryPoles covers the
	// RUBI 4.3.4 / 4.4.9 images and declines.
	"quadratic-radical-imaginary-poles": true,

	// REVIEW sqrt-quadratic-ostrogradsky (tryIntegrateSqrtQuadraticOstrogradsky,
	// integrate_sqrt_quadratic_ostrogradsky.go; Ferratica-d7e8o).
	// THEOREM. Hermite/Ostrogradsky reduction in K(u, y), y^2 = Q squarefree of degree 2, Q(0) != 0: the
	// differential N/(u^k Q^m y) du has higher-order poles only over u = 0 and the ramified places and residues
	// only over u = 0 and infinity, so int = V y/(u^a Q^m) + lambda int du/(u y) + mu int du/y, a = max(k-1, 0)
	// (Bronstein section 2.2, Trager Ch. 4). The polynomial identity obtained by differentiation is solved as a
	// linear system over Q(params); the solution is unique (y is not rational).
	// HYPOTHESES AND WHERE CHECKED. Integer powers of polynomials free of u, powers of u in the denominator, one
	// half-integer power of a quadratic Q with symbolic coefficients and nonzero q0, q1, q2; size caps k <= 8,
	// m <= 6, deg N <= 16; an inconsistent system declines.
	// BRANCH-SENSITIVE STEPS. None: the closed forms hold for any branch of sqrt(q0), sqrt(q2) and use the
	// integrand's own sqrt(Q).
	// ACCEPTANCE. The answer must be certified by verifyHypergeometricAnswerByComplexAD against the integrand.
	"sqrt-quadratic-ostrogradsky": true,

	// REVIEW tan-rational-imaginary-linear-partial-fractions (tryIntegrateTanRationalOverImaginaryUnit,
	// integrate_trig_tangent_rational_imaginary.go; Ferratica-gc9ai).
	// THEOREM. As for the tangent chart of trig-odd-parity-chain-substitution: for F of even total trig
	// parity in theta = alpha + beta*x, F = G(u) with u = tan(theta) as an identity of values and
	// D(u) = beta*(1+u^2), so int F dx = H(tan(theta)) for any antiderivative H of G/(beta*(1+u^2))
	// (Bronstein Lemma 3.2.2).
	// HYPOTHESES AND WHERE CHECKED. The integrand mentions i, has a parameter and no radical or symbolic
	// power (oddParityHasRadicalOrSymbolicPower), one trig argument with an x-free nonzero slope
	// (oddParityPrepare), and an even total parity (the chart's final step). The image is rewritten as
	// N(u)/prod (u - r_j)^(m_j) over K = Q(i)(params): candidate roots from the image's linear factors and the
	// Q(i)-roots of its numeric quadratic factors, multiplicities by exact division in K[u] (kArith, modulo
	// i^2+1), complete splitting required, and the rewrite checked at complex points (oddParitySameValues).
	// Merging the poles over K first is what lets the inner partial fractions treat i as a symbol: two
	// factors proportional only modulo i^2+1 would otherwise give coefficients with 1+i^2 denominators.
	// BRANCH-SENSITIVE STEPS. None introduced: the logarithms of the inner answer are mapped back by
	// u -> tan(theta), and the derivative check is local.
	// ACCEPTANCE. oddParityIntegrateCandidate: a certified inner answer ships unless the final both-sign
	// numeric check refutes it; an uncertified one only on a final Match. TestTanRationalImaginaryGc9ai
	// covers RUBI 4.3.2.1 rows and variations, the factor rewrite and declines.
	"tan-rational-imaginary-linear-partial-fractions": true,

	// REVIEW imaginary-linear-radical-rationalization (tryIntegrateLinearRadicalOverImaginaryUnit,
	// integrate_symbolic_radical_rationalization.go; Ferratica-klwpd).
	// THEOREM. u = (alpha+beta*x)^(1/n) (principal) satisfies u^n = alpha+beta*x, x = (u^n-alpha)/beta,
	// dx = (n/beta) u^(n-1) du, and every power (alpha+beta*x)^(k/n) of the integrand is u^k for the
	// principal branch (exp((k/n) Log z) = exp((1/n) Log z)^k), so F dx = R(x(u),u) x'(u) du is an identity
	// of values and the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of the image.
	// HYPOTHESES AND WHERE CHECKED. The integrand mentions i, builds to exactly one algebraic extension
	// y^n - g with g affine in x (minimal polynomial read off the builder), and no other function of x.
	// BRANCH-SENSITIVE STEPS. None: the back-substituted radical is the integrand's own principal root.
	// ACCEPTANCE. The rational image is integrated by the exact core on a field with i as an algebraic
	// constant (lowest terms and squarefree partial fractions modulo i^2+1) and certified by
	// VerifyIntegrationResult in that field before formatting (integrateRationalImageOverConstantField);
	// the acceptance gate's refuter still examines the final string.
	"imaginary-linear-radical-rationalization": true,

	// REVIEW trig-odd-parity-chain-substitution (tryIntegrateTrigOddParityChain,
	// integrate_trig_odd_parity_chain.go; Ferratica-mdz9k).
	// THEOREM. theta = alpha + beta*x, beta free of x and nonzero. If F = K*sin^Ns*cos^Nc*Prod E_i with
	// Ns odd and sin occurring in every E_i only as sin^(2j), then with u = cos(theta),
	// F = -(1/beta)*K*(1-u^2)^((Ns-1)/2)*u^Nc*Prod E_i(u)*D(u), E_i(u) = E_i with sin^(2j) -> (1-u^2)^j,
	// cos -> u; the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of the image.
	// u = sin(theta) is the mirror image (Nc odd, cos only under even powers).
	// HYPOTHESES AND WHERE CHECKED. Single common argument and x-free nonzero slope; the parity and
	// even-power conditions are structural walks of the factor list (oddParityPlan); only integrands
	// with a radical, fractional or symbolic power reach it.
	// BRANCH-SENSITIVE STEPS. None is chosen: no sqrt(1-u^2) is introduced (the odd factor is
	// consumed whole by D(u)), and sin^2 = 1 - cos^2 is an identity of values, so every radicand keeps
	// its complex value and its principal radical. TestOddParityChainImageIdentity checks F =
	// h(u)*D(u) at complex points with parameters of both signs.
	// TANGENT CHARTS (Ferratica-klwpd, integrate_trig_tangent_chart.go). For an integrand of EVEN
	// total trig parity (sin^m cos^n with m+n even, radicals of tan/cot), u = tan(theta): sin = u*cos and
	// cos^2 = 1/(1+u^2) are identities of values, so F = G(tan theta) with G built by the (R,k) recursion
	// (E = R*cos^k as values, radicands replaced by equal-valued expressions, a radical never split), and
	// D(u) = beta*(1+u^2) gives int F dx = H(tan theta) for H' = G/(beta*(1+u^2)); u = cot(theta) is the
	// mirror (D(u) = -beta*(1+u^2)). Hypotheses (single argument, x only inside it, k even where a
	// radical or the whole integrand needs it) are structural walks; TestTangentChartImageIsValueIdentityKlwpd
	// checks F = (+-1)*h(u)*beta*(1+u^2) at complex points with parameters of both signs. A root-sum inner
	// answer is back-substituted as TEXT (u -> tan(theta)) and, when the inner pipeline did not certify it,
	// is accepted only on the both-sign numeric Match of the FINAL answer.
	// ACCEPTANCE. As for trig-half-angle-radical-rational.
	"trig-odd-parity-chain-substitution": true,

	// REVIEW hyperbolic-odd-parity-chain-substitution (tryIntegrateHyperbolicOddParityChain,
	// integrate_hyperbolic_odd_parity_chain.go; RUBI batch 16, 6.1.7 / 6.2.7).
	// THEOREM. theta = alpha + beta*x, beta free of x and nonzero, so D(sinh theta) = beta*cosh theta and
	// D(cosh theta) = beta*sinh theta. If F = K*sinh^Ns*cosh^Nc*Prod E_i with Ns odd and sinh occurring in
	// every E_i only as sinh^(2j), then with u = cosh(theta), sinh^2 = u^2 - 1 as values and
	// F = (1/beta)*K*(u^2-1)^((Ns-1)/2)*u^Nc*Prod E_i(u)*D(u), E_i(u) = E_i with sinh^(2j) -> (u^2-1)^j,
	// cosh -> u; the chain rule (Bronstein Lemma 3.2.2) transports any antiderivative of the image. The
	// Jacobian sign is POSITIVE (the circular chart u = cos has D(cos) = -beta*sin). u = sinh(theta) is
	// the mirror image (Nc odd, cosh only under even powers, cosh^2 = 1 + u^2). For an even exponent of the
	// complement function the kappa charts S'_h / C'_h give int F dx = kappa*H(sinh theta) (resp.
	// kappa'*H(cosh theta)) with kappa = cosh/sqrt(cosh^2) (resp. sinh/sqrt(sinh^2)): kappa^2 = 1 and
	// D(kappa) = 0 off the cut, so kappa is locally constant (Lemma 3.3.2), and (1+u^2)^((Nc-1)/2) =
	// sqrt(cosh^2)^(Nc-1) = kappa*cosh^(Nc-1) as values.
	// HYPOTHESES AND WHERE CHECKED. One hyperbolic argument (commonHyperbolicArgument after the
	// tanh/coth/sech/csch rewrite) with an x-free nonzero slope (oddParityAffineSlope); a radical,
	// fractional or symbolic power present (oddParityHasRadicalOrSymbolicPower); the parity and
	// even-power conditions are structural walks of the factor list (oddParityPlanHyperbolic,
	// oddParitySubstitute); a circular call at the variable, or the variable outside a hyperbolic
	// argument, declines; a kappa image must be even in u. Four odd/kappa charts plus the TANGENT CHARTS
	// below: no quartic, reciprocal, shifted, parity-split or merged candidates.
	// TANGENT CHARTS (u = tanh(theta), u = coth(theta); integrate_trig_tangent_chart.go with the builder flag
	// `hyperbolic`). THEOREM. For F of EVEN total degree in sinh, cosh, wherever cosh(theta) != 0
	// (sinh(theta) != 0 for the coth chart): sinh = u*cosh and cosh^2*(1-u^2) = 1 (resp. cosh = u*sinh and
	// sinh^2*(u^2-1) = 1) are identities of VALUES (cosh^2 - sinh^2 = 1), so every sinh^m cosh^n with m+n even
	// equals u^m*(1-u^2)^(-(m+n)/2) and F = G(u) with G built by the (R,k) recursion (E = R*w^k as values,
	// w = cosh or sinh; radicands replaced by equal-valued expressions, a radical never split, k even where a
	// radical or the whole integrand needs it). D(tanh theta) = beta*sech^2 = beta*(1-u^2) and D(coth theta) =
	// -beta*csch^2 = -beta*(u^2-1) = beta*(1-u^2), so BOTH charts have the Jacobian beta*(1-u^2) with NO sign
	// flip (the circular cot chart has D(u) = -beta*(1+u^2)), and the chain rule (Bronstein Lemma 3.2.2) gives
	// int F dx = H(u(theta)) for any antiderivative H of h(u) = G(u)/(beta*(1-u^2)). A radical with an odd k or
	// a non-polynomial chart radicand is normalized by a locally constant kappa (kappa^q = 1 for B^p, p = r/q,
	// hence a constant, Lemma 3.3.2) exactly as for the circular charts. HYPOTHESES. One hyperbolic argument
	// with an x-free nonzero slope, no circular call at the variable, no imaginary unit (the Q(i) merges
	// were derived for the circular functions only: declined), k even where required; all structural walks
	// of the builder. Offered only when no older chart applies, and tried first only when the image has
	// strictly fewer distinct radicals (oddParityFewerRadicals); never a merged candidate.
	// BRANCH STATEMENT. No branch is chosen: every radicand is replaced by an expression of the same complex
	// value, so its principal radical is unchanged, and the identity F*dx = h(u)*du holds pointwise.
	// TestHyperbolicTangentChartImageIsValueIdentity checks F = (extras)*h(u)*beta*(1-u^2) at complex points
	// with parameters of both signs (negative controls: an 11/10 copy and the circular Jacobian 1+u^2 fail).
	// BRANCH-SENSITIVE STEPS. None is chosen: no sqrt(u^2-1) or sqrt(1+u^2) is introduced (the odd factor is
	// consumed whole by D(u)), and sinh^2 = cosh^2 - 1, cosh^2 = 1 + sinh^2 are identities of values, so every
	// radicand keeps its complex value and its principal radical; the kappa factor is locally constant.
	// TestHyperbolicOddParityChainImageIdentity checks F = (kappa*)h(u)*D(u) at complex points with
	// parameters of both signs.
	// ACCEPTANCE. As for trig-odd-parity-chain-substitution (oddParityIntegrateCandidate).
	"hyperbolic-odd-parity-chain-substitution": true,

	// REVIEW half-angle-square-radicand (tryIntegrateHalfAngleSquareRadicand,
	// integrate_constant_ratio_square_radicand.go; Ferratica-mdz9k). The constant-ratio route
	// with one more square form: c0*(1 +- cos t) = 2*c0*cos(t/2)^2 / 2*c0*sin(t/2)^2 and
	// c0*(1 +- sin t) = c0*(sin(t/2) +- cos(t/2))^2 (up to order), identities of values decided
	// exactly (c1 = +-c0 by radicalStringIsZero, crsrHalfAngleSquare). The ratio y/Q is constant by
	// Lemma 3.3.2 as for constant-ratio-square-radicand; the answer carries the integrand's own radical
	// over Q^k, so its locally constant sign is right on every component. Wired after the half-angle
	// substitution and odd-parity routes. ACCEPTANCE as for constant-ratio-square-radicand.
	"half-angle-square-radicand": true,

	// REVIEW rotated-amplitude-power (tryIntegrateRotatedAmplitudePower,
	// integrate_trig_rotated_amplitude.go; Ferratica-3pgle).
	// THEOREM. With u = b*cos(theta)+c*sin(theta), theta = alpha + e*x, and v = b*cos(theta) - c*sin(theta)
	// in the route's naming, D(u) = e*v, D(v) = -e*u and u^2 + v^2 = b^2 + c^2 (NIST Handbook 4.21.12). When
	// K^2 = b^2 + c^2 (decided exactly over Q(params)), U = sqrt(u+K)*sqrt(K-u)/v has U^2 = 1, so it is
	// algebraic over the constants and locally constant (Bronstein, Symbolic Integration I, Lemma 3.3.2),
	// and int (u+K)^p dx = (U/e) * int (u+k)^(p-1/2) (k-u)^(-1/2) du for an independent constant k.
	// HYPOTHESES AND WHERE CHECKED. e is a nonzero constant (parseDerivativeExpr); p is an integer or a
	// half-integer, so the inner integral is elementary; the inner answer is the pipeline's own.
	// ACCEPTANCE. The assembled answer must be certified by verifyHypergeometricAnswerByComplexAD against
	// the original integrand; otherwise the route declines.
	"rotated-amplitude-power": true,

	// REVIEW hyperbolic-exp-substitution-imaginary-unit (tryIntegrateHyperbolicExpSubstitution,
	// integrate_hyperbolic_exp_substitution.go; Ferratica-egnyy).
	// THEOREM. With u = alpha*x + beta and E = exp(u), sinh(m*u), cosh(m*u) and their quotients are
	// rational in E by the definitions (NIST Handbook 4.28.1-4.28.7), identities of values, and D(E) =
	// alpha*E, so int f dx = H(E) with H an antiderivative of R(E)/(alpha*E) (chain rule).
	// HYPOTHESES AND WHERE CHECKED. The integrand mentions the imaginary unit; every occurrence of x is
	// inside a hyperbolic or exp call whose argument is an integer multiple of one affine u (exact zero
	// tests); R is integrated and certified by exact differentiation over Q(i)(params) by
	// integrateRationalImageOverConstantField. No branch-sensitive step: exp and the hyperbolic functions
	// are entire or meromorphic.
	// ACCEPTANCE. The assembled answer must be certified by complex AD against the original integrand and
	// not refuted by the both-sign complex sweep; otherwise the route declines.
	"hyperbolic-exp-substitution-imaginary-unit": true,

	// REVIEW multiple-angle-trig-quotient (tryIntegrateMultipleAngleTrigQuotient,
	// integrate_trig_multiple_angle.go; Ferratica-3pgle).
	// THEOREM. De Moivre: cos(m*phi) + i*sin(m*phi) = (cos(phi) + i*sin(phi))^m (NIST Handbook
	// 4.14.1-4.14.2), so cos(m*phi) and sin(m*phi) are polynomials in cos(phi), sin(phi); tan, cot, sec,
	// csc are their quotients. The rewrite is an identity of values of a rational function of trig calls.
	// HYPOTHESES AND WHERE CHECKED. Every argument is an integer multiple of one base, decided exactly over
	// Q(params) (trigCommonMultipleBasePhased, which also admits a constant phase r*pi with exact sine and
	// cosine); no radicals; the variable occurs only inside the trig arguments.
	// ACCEPTANCE. The inner answer must Match the ORIGINAL integrand in the both-sign complex sweep or be
	// certified by complex AD; otherwise the route declines.
	"multiple-angle-trig-quotient": true,

	// REVIEW trig-power-sici-fresnel (tryIntegrateTrigSiCiFresnel,
	// integrate_trig_special_sici_fresnel.go; Ferratica-mdz9k).
	// THEOREM. (L1) integral cos(A+B*u)/u du = cos(A)*Ci(B*u) - sin(A)*Si(B*u), integral sin(A+B*u)/u du
	// = sin(A)*Ci(B*u) + cos(A)*Si(B*u) (D Ci = cos z/z, D Si = sin z/z: NIST Handbook 6.2.9/6.2.11);
	// (L2)/(L3) integration by parts for u^(-m), u^k; (L4) with s = sqrt(2/pi)*sqrt(B),
	// integral cos(B*u)/sqrt(u) du = (2/s)*FresnelC(s*sqrt(u)) and the sin/FresnelS mirror (DLMF 7.2.7,
	// pdf/DLMF_Ch07): only s^2 = 2B/pi and the chain factor s/(2*sqrt(u)) enter, so the identity holds on
	// every branch of sqrt(B) and sqrt(u); (L5) quadratic arguments by completing the square; (L6) the
	// exact power-reduction formulas for T^n, n <= 4.
	// HYPOTHESES AND WHERE CHECKED. The substitutions (u = c0 + d*x; u = x^n with (m+1)/n integral;
	// u = x^(1/k) with x^q = u^(k*q) because k*arg(u) stays in (-pi, pi]; u = sqrt(c0 + d*x) with the
	// roots +-sqrt(c0) printed explicitly; w = x + b/(2c)) are each exact identities of values; the
	// recognizers decide coefficients exactly over Q(params).
	// ACCEPTANCE. Every answer must also be certified by verifyHypergeometricAnswerByComplexAD (Ci/Si
	// series NIST 6.6.5/6.6.6 in cdEval); otherwise the route declines.
	"trig-power-sici-fresnel": true,

	// REVIEW imaginary-tangent-reciprocal-linearization (tryIntegrateImaginaryTangentReciprocal,
	// integrate_imaginary_tangent_reciprocal.go; Ferratica-klwpd).
	// THEOREM. For constants A != 0 and B = sigma*i*A (sigma = +-1), A + B*tan(theta) = A*e^(sigma*i*theta)/
	// cos(theta) (Euler's formula), so 1/(A + B*tan(theta)) = cos(theta)*e^(-sigma*i*theta)/A =
	// (1 + e^(-2*sigma*i*theta))/(2*A), an identity of VALUES (the right side is entire; at a pole of tan both
	// sides are 0), and (A + B*tan(theta))^(-n) = (2*A)^(-n) * Sum_{k=0..n} C(n,k)*(cos(2*k*theta) -
	// sigma*i*sin(2*k*theta)) by the binomial theorem and de Moivre's formula for the integer k. This is the
	// change of monomial of Bronstein, Symbolic Integration I, section 5.10 (printed p.166) for a hypertangent
	// over a field containing sqrt(-1), applied to the integrand's own reciprocal. By linearity the integral
	// of R*(A + B*tan(theta))^(-n) is (2*A)^(-n)*Sum_k C(n,k)*(INT R*cos(2*k*theta) - sigma*i*INT
	// R*sin(2*k*theta)).
	// HYPOTHESES AND WHERE CHECKED. The integrand mentions i; its multiplicative skeleton has exactly one
	// trig-bearing factor, a negative integer power -n (n <= 8) of A + B*tan(theta) with A, B free of x and
	// theta affine in x, the cofactor R is trig-free and NOT a polynomial in x (a polynomial cofactor is the
	// exact core's elementary family); B = sigma*i*A is decided exactly by CertifyZeroInField modulo i^2+1
	// over Q(params), never by the textual shape, and A is certified nonzero the same way.
	// BRANCH-SENSITIVE STEPS. None (identities of values, integer powers, entire functions).
	// ACCEPTANCE. The assembled answer must contain Si, Ci or a Fresnel integral and be CERTIFIED against the
	// original integrand by verifyHypergeometricAnswerByComplexAD (Ci/Si series NIST 6.6.5/6.6.6 in cdEval);
	// exactProof is set only when every inner piece also carries certified inner evidence.
	"imaginary-tangent-reciprocal-linearization": true,

	// REVIEW monomial-cofactor-ibp (tryIntegrateMonomialCofactorIBP, integrate_monomial_cofactor_ibp.go;
	// Ferratica-mdz9k). THEOREM. integral x^m*g = Sum_{k=0..m} (-1)^k m!/(m-k)! x^(m-k) G_{k+1},
	// G_1 = integral g, G_{k+1} = integral G_k: repeated integration by parts; the derivative of the
	// right side telescopes to x^m*g whatever antiderivatives are chosen, so no branch is chosen.
	// HYPOTHESES AND WHERE CHECKED. Every additive term carries the same monomial x^m (1 <= m <= 4) and
	// otherwise the variable only inside circular-trig calls (crsrVariableOutsideTrig); a radical or
	// fractional power is present; each G_k is an elementary, readable inner answer.
	// ACCEPTANCE. Each G_k certified by innerOutcomeEvidenceFor, or the assembled answer a both-sign
	// numeric Match of the integrand.
	"monomial-cofactor-ibp": true,

	// REVIEW trig-radical-quotient-split (tryIntegrateTrigRadicalQuotientSplit,
	// integrate_constant_ratio_square_radicand.go; Ferratica-mdz9k). THEOREM. (A/B)^(k/2) =
	// lambda^k * A^(k/2) * B^(-k/2) with lambda = (A/B)^(1/2)*B^(1/2)/A^(1/2), lambda^2 = 1: algebraic over
	// the constants, hence constant (Lemma 3.3.2), locally constant on the domain; the answer carries
	// lambda spelled with the integrand's own radical, so its sign is right on every component.
	// Wired last in the block; trig integrands only. ACCEPTANCE as for constant-ratio-square-radicand.
	"trig-radical-quotient-split": true,

	// REVIEW trig-monomial-radical-normalization (tryIntegrateTrigMonomialRadicalNormalization,
	// integrate_trig_monomial_radical_normalize.go; Ferratica-klwpd). THEOREM. For radical
	// factors R_j = M_j^(p_j), p_j = r_j/q_j non-integer, M_j = c_j*sin^a_j*cos^b_j a trig monomial
	// (tan = sin/cos, sec = 1/cos, ... as values), N_j = c_j^(p_j)*sin^(a_j p_j)*cos^(b_j p_j) has
	// N_j^(q_j) = M_j^(r_j) = R_j^(q_j) (integer powers multiply exactly), so lambda_j = R_j/N_j satisfies
	// lambda_j^(q_j) = 1: algebraic over the constants, hence constant (Lemma 3.3.2), locally constant on
	// the domain. Products of N_j with one base add exponents exactly (z^alpha z^beta = z^(alpha+beta)),
	// so integral F = lambda * integral G with G = rest * c-powers * sin^A * cos^B and lambda printed with
	// the integrand's own radicals; the branch is right on every component.
	// HYPOTHESES AND WHERE CHECKED. One trig argument theta in the whole integrand, every radical
	// radicand a trig monomial of that argument, every radical exponent a rational literal, at least two
	// radicals with different (a, b), the combined image sin^A*cos^B leaving at most one radical (A or B
	// an integer), and the integrand not already in normalized form (all syntactic, on the parse tree);
	// Chebyshev's condition on (A, B) is applied before the inner call as a cost guard only. The inner
	// antiderivative must be elementary and readable.
	// ACCEPTANCE. Inner answer certified by innerOutcomeEvidenceFor, or the assembled answer a
	// both-sign numeric Match; a numeric Mismatch of the finished answer vetoes either way.
	"trig-monomial-radical-normalization": true,

	// REVIEW lcm-radical-basevar (tryIntegrateLCMRadicalBaseVar, string_support_radical.go).
	// THEOREM. Let n be the lcm of the denominators q_i of the exponents p_i/q_i of the radicals
	// x^(p_i/q_i) of the BARE variable in the integrand. The substitution x = u^n, u = x^(1/n), is a
	// differential-field isomorphism Q(params)(x)(x^(1/q_i)) = Q(params)(u) with Du = 1/(n*u^(n-1))
	// (Trager App. A.1 p.287; Bronstein Thm 3.2.3 p.82: a derivation extends uniquely to an algebraic
	// extension). So F(x) = G(u) is an antiderivative whenever G' = n*u^(n-1)*f(u^n, ...).
	// HYPOTHESES AND WHERE CHECKED. (1) every non-rational construct is a power of the bare x with a
	// literal rational exponent, or sqrt(x): collectBaseVarRadicalDenominators declines sqrt of
	// anything else, a fractional power of any non-bare base, a symbolic exponent of x;
	// (2) NESTED powers (x^v)^w and sqrt(x^v) flatten to x^(v*w) only when w is an integer or
	// -1 < v <= 1 (nestedPowerFlatteningIsBranchExact; ADDED, and
	// TestLCMRadicalBaseVarDeclinesBranchInexactNestedPowers23vv fails without it: (x^2)^(1/4) is not
	// x^(1/2)); (3) n > 1 (a lone sqrt is excluded for output-shape stability only); (4) the u-image is
	// integrated by the exact core and accepted only if the in-field differentiation check ran and
	// passed (innerCoreResultEvidence; ADDED, and TestLCMRadicalBaseVarRequiresInnerEvidence23vv fails
	// without it), or, for a squarefree denominator of degree >= 12, by the residue formula
	// R/Q = S + Sum_{Q(z)=0} (R(z)/Q'(z))/(u-z), S and R by division with remainder, whose squarefree
	// hypothesis is checked by deg gcd(Q,Q') = 0 (tryIntegrateSquarefreeRationalSymbolicSumHighDegree;
	// Bronstein Thm 2.7.1 pp.54-55: the residue of R/Q at a simple pole z is R(z)/Q'(z)).
	// BRANCH-SENSITIVE STEPS. u = x^(1/n) (principal) has Log u = (Log x)/n exactly, because
	// -pi < arg x <= pi gives |arg u| <= pi/n <= pi. Hence for every INTEGER m, u^m = exp(m*Log u) =
	// x^(m/n) (Corless-Jeffrey 1996 Thm 1 with K = 0). That is every rewrite the route performs:
	// x -> u^n, x^(p/q) -> u^(p*n/q), and (x^(1/n))^m -> x^(m/n) on the way back (m >= 0 integer).
	// The logarithms of the image's answer are differentiated by D log w = w'/w, branch-free. The
	// "Non-elementary integral" verdict this builder can return is refused by the gate (a no-answer
	// sentinel is not a candidate).
	"lcm-radical-basevar": true,

	// REVIEW radical-rational-subfield-descent (tryIntegrateRadicalRationalPullback,
	// integrate_radical_rational_pullback.go; the method of the self-verifying pre-core list).
	// THEOREM. Let y = g^(1/n) (principal), g a polynomial in x over K = Q(params), h an affine
	// function, t = h/y. Then t^n = H(x) := h^n/g and Dt = v/y with v = h' - h*g'/(n*g). For an
	// integrand y^j*r(x) (r rational) choose s = -(j+1) mod n and put A := r*y^(j+1+s)/(h^s*v), a
	// rational function of x because y^n = g. Then y^j*r dx = (y^(j+1)*r/v) dt = A*t^s dt, since
	// t^s = (h/y)^s. If A lies in K(H(x)) = K(t^n), say A = a(t^n), the integral is G(t) with
	// G' = a(t^n)*t^s, a RATIONAL function of t, and F(x) = G(h(x)/y(x)) satisfies
	//     DF = G'(t)*Dt = A*t^s*v/y = [r*y^(j+1+s)/(h^s*v)] * (h/y)^s * v/y = r*y^j
	// by the chain rule alone, for the same y on both sides (and the TestRadicalRationalPullback*
	// tests differentiate the printed answers independently). Membership A in K(H) is decided EXACTLY:
	// H is nonconstant, [K(x):K(H)] = max(deg H.num, deg H.den) (Stichtenoth Thm 1.4.11 p.19: the pole
	// divisor of H has degree [K(x):K(H)]), and x is a root of H.num(X) - z*H.den(X), a polynomial of
	// that degree, hence its minimal polynomial over K(z); A(x) is a rational function of z = H(x)
	// iff the remainders of A.num and A.den modulo it are proportional over K(z)
	// (radicalPullbackCompose).
	// HYPOTHESES AND WHERE CHECKED. (1) every radical of the integrand is the SAME root y^p of the SAME
	// radicand text and index, p an integer: rewrite() returns false on a mismatch of q, of
	// formatExpr(radicand), or of an explicit cbrt vs a power; (2) the radicand is a polynomial with no
	// extension, g.Den = 1, degree >= 2 (>= 3 when n = 2): gb.BuildNormalized and the gd test;
	// (3) the rest of the integrand is rational: rewrite() fails on any call containing the variable,
	// exprHasNonAlgebraicCall, f is y^j times a y-free rational function (monomial()), and
	// j mod n != 0 (otherwise there is no radical); (4) v != 0, H nonconstant, degree divisibility and
	// exact proportionality: integrate() and radicalPullbackCompose; (5) the affine-coordinate split
	// recomposes exactly (radicalPullbackHornerRecomposes; ADDED, TestRadicalPullbackHornerRecomposition23vv);
	// (6) the image integral is accepted only if the INNER integration is a Success carrying a
	// verification or theorem certificate (innerOutcomeEvidence; ADDED,
	// TestRadicalRationalPullbackRequiresInnerEvidence23vv fails without it). Parametric images whose
	// in-field certificate is skipped by the hang guards (bead y1od) therefore DECLINE under the strict
	// rule; the numeric families remain. PENDING REVIEW: pendingReviewInnerEvidenceRoutes relaxes this
	// rule for the route (Ferratica-4wco, CLAUDE.md section 7 override), so those parametric
	// images are accepted again as legacy behaviour with the outer refuter still applied; the strict
	// rule is the correct version.
	// BRANCH-SENSITIVE STEPS. Every radical of the integrand is y^p, p an integer, y a principal root:
	// g^(p/n) = exp((p/n)*Log g) = (exp(Log g / n))^p exactly. The only identity used about y is
	// y^n = g, and the answer substitutes the same y into t = h/y (rootText), so no branch identity is
	// applied; the derivative of G(h/y) is the chain rule with whichever function y denotes.
	"radical-rational-subfield-descent": true,

	// REVIEW primitive-logarithm-rde (tryIntegratePrimitiveLogQuotient, integrate_rubi_v6_theorems.go;
	// both the service handler and the structured candidate).
	// THEOREM. For L = c + log(x), c free of x (or L = log(x)), D L = 1/x, so by the quotient rule
	//     D[x/L] = (L - x*L')/L^2 = (L - 1)/L^2.
	// Hence for N a constant-field multiple k of L - 1, integral N/L^2 dx = k*x/L. This is the
	// degree-one primitive-monomial RDE of Bronstein Ch. 7 (pp.238, 248) with the monomial theta = log x
	// (Dtheta = 1/x); the identity is the quotient rule and needs no source beyond it.
	// HYPOTHESES AND WHERE CHECKED. (1) the denominator is literally L^2 with L containing log(x): the
	// BinaryDiv / BinaryPow(.., 2) match; (2) L' = 1/x: ADDED -- matchConstantPlusLogVariable (c + log(x),
	// log(x) + c, log(x) - c, c free of x) or the bare log(x); before this the test was only
	// "L contains log(x)", so (2*log(x)+2)/(2*log(x)+3)^2 shipped x/L, whose derivative is (L-2)/L^2
	// (W1; TestPrimitiveLogQuotientRequiresUnitLogDerivative23vv fails without it); (3) the numerator
	// is a constant-field multiple of L - 1, certified in the differential field, not by shape
	// (matchDerivativeWithFieldCoeff), and the multiplier is visibly free of x after back-substitution.
	// BRANCH-SENSITIVE STEPS. None: the answer is rational in x and log(x), and D log x = 1/x holds for
	// every branch of log (a branch is a locally constant shift).
	"primitive-logarithm-rde": true,

	// REVIEW logarithmic-derivative (tryIntegrateExactLogDerivative, integrate_log_derivative_preexact.go).
	// THEOREM. For G != 0 and a constant c (Dc = 0): D(c*log G) = c*DG/G, so N/G dx with N = c*DG
	// integrates to c*log G. This is the definition of the logarithmic derivative (the chain rule for
	// the principal logarithm; Bronstein, Symbolic Integration I, Thm 5.1 / the log monomial of Ch. 3),
	// not a heuristic.
	// HYPOTHESES AND WHERE CHECKED. (1) the integrand is a quotient N/G: the BinaryDiv match;
	// (2) G is not itself a product or quotient (isBranchSensitiveLogProductDenominator; conservative:
	// log of a product is not the sum of logs on every branch); (3) DG is computed by
	// differentiateStandaloneRealAST and normalized; (4) N = c*DG with Dc = 0, established EXACTLY: by
	// textual identity (c = 1), or in the differential field by tryIntegrateProportionalExactLogDerivative
	// -- the builder normalizes N and DG, c = N/DG, c is certified constant by isCertifiedConstantForExactLogDerivative
	// (D c reduced to zero in the field, or manifestly free of the base variable and of every nonconstant
	// generator) and the residual c*DG - N is zero in the field (IsZeroInField). The string simplifier
	// path (SimplifyString == "0") no longer decides alone: it is re-established in the field (ADDED).
	// BRANCH-SENSITIVE STEPS. The logarithm: D Log G = DG/G holds wherever G is not on the cut and
	// (the imaginary part of Log G being locally constant on the cut) along it as well; no identity
	// between logarithms of different arguments is used.
	"logarithmic-derivative": true,

	// REVIEW symbolic-affine-cubic-rationalization (tryIntegrateSymbolicAffineCubicOverAffine,
	// integrate_rubi_v6_theorems.go).
	// THEOREM. Let w be a cube root of a+b*x (w^3 = a+b*x), d != 0, q := (b*c-d*a)/d, s any cube root of
	// q, k a constant. Then x = (w^3-a)/b, c+d*x = d*(w^3+s^3)/b, dx = 3*w^2/b dw, and
	//   k*w/(c+d*x) dx = 3k*w^3/(d*(w^3+s^3)) dw = (3k/d)*(1 - s^3/(w^3+s^3)) dw,
	// with  integral dw/(w^3+s^3) = (1/(3s^2))*[log(w+s) - (1/2)log(w^2-s*w+s^2) + sqrt(3)*arctan((2w-s)/(sqrt(3)*s))]
	// (partial fractions of 1/(w^3+s^3) = 1/((w+s)(w^2-s*w+s^2)), s != 0). The route's four-term answer
	// is exactly (3k/d)*[w - s^3*(that)]; Trager App. A pp.286-292 (the simple radical extension
	// w^3 = a+b*x is genus 0).
	// HYPOTHESES AND WHERE CHECKED. (1) numerator = constant factors times exactly ONE factor
	// (affine)^(1/3): matchNonIntegerAffinePower with exponent 1/3 and a duplicate-radical decline;
	// everything else in the numerator isConstantWrtVar; (2) the denominator is affine with d != 0:
	// matchSymbolicAffine and radicalStringIsZero(d); (3) q != 0: ADDED -- the formula divides by s, and
	// q = 0 (denominator proportional to a+b*x) makes it 0/0 (cbrt(0) in the output;
	// TestSymbolicAffineCubicDeclinesDegenerateQ23vv fails without it); radicalStringIsZero decides
	// zero exactly in Q(params) with radical extensions.
	// BRANCH-SENSITIVE STEPS. None is used: the identity holds for ANY function w(x) with w^3 = a+b*x
	// and ANY s with s^3 = q (it is a chain-rule/partial-fraction identity: D[F(w)] = F'(w)*Dw with
	// Dw = b/(3w^2), and F' is the rational function 3k*w^3/(d*(w^3+s^3))). Which cube root cbrt()/the
	// power denotes (principal or real) is immaterial, because the same w appears in the integrand.
	"symbolic-affine-cubic-rationalization": true,

	// REVIEW affine-polynomial-hyperbolic-rde (tryIntegrateAffineTimesHyperbolicSymbolic,
	// integrate_rubi_v6_theorems.go).
	// THEOREM. For P = p0 + p1*x and u = k*x + b with k != 0 and p0, p1, k, b free of x,
	//     integral P*sinh(u) dx = P*cosh(u)/k - p1*sinh(u)/k^2,
	//     integral P*cosh(u) dx = P*sinh(u)/k - p1*cosh(u)/k^2,
	// since D[P*cosh(u)/k] = p1*cosh(u)/k + P*sinh(u) and D[p1*sinh(u)/k^2] = p1*cosh(u)/k (u' = k),
	// and likewise for sinh <-> cosh. This is integration by parts with D cosh = sinh (Bronstein Ch. 7,
	// the degree-one exponential-monomial RDE); it is an identity of entire functions.
	// HYPOTHESES AND WHERE CHECKED. (1) exactly one sinh or cosh factor among the product factors
	// (collectMulFactorsSimple splits only products, so a quotient is one opaque factor and declines;
	// a second sinh/cosh declines at the loop); (2) the rest is affine in x with coefficients free of
	// x: affineCoeffStringsFromExpr builds it in the differential field and rejects a nonconstant
	// denominator, degree != 1 (len(coeffs) < 2 or deg > 1), and any coefficient that depends on x or
	// on a generator with nonzero derivative (exp(x), tanh(x), sqrt(x), ... in P decline); (3) the
	// argument is affine through the same function, with slope k: radicalStringIsZero(slope) declines
	// k = 0 (so sinh(0*x) declines). Pinned over 14 shapes by TestAffineTimesHyperbolic23vv.
	// BRANCH-SENSITIVE STEPS. None: sinh and cosh are entire, and the answer is P/k times a hyperbolic
	// function minus a constant multiple of another; there is no logarithm, root or power of x. The
	// refuter's sampling of a symbolic k at negative values covers k < 0 (the formula is exact for
	// every nonzero k).
	"affine-polynomial-hyperbolic-rde": true,

	// REVIEW exp-poly-trig (tryIntegrateExpPolyTrig, integrate_exp_poly_trig.go).
	// THEOREM. Let t be a carrier with D t = k*t (exp(k*x), or c^(m*x) with k = m*Log c) and P a
	// polynomial with rational coefficients, b != 0 and k^2 + b^2 != 0 constants. Then
	// integral t*P(x)*sin(b*x) dx = t*(A(x)*sin(b*x) + B(x)*cos(b*x)) where the polynomials A, B solve
	//     A' + k*A - b*B = P,   B' + k*B + b*A = 0
	// (cos: right-hand sides 0 and P). D[t*(A sin + B cos)] = t*[(A' + kA - bB) sin + (B' + kB + bA) cos]
	// is a polynomial identity, and the 2x2 system [[k,-b],[b,k]] has determinant k^2 + b^2, so the
	// coefficients follow degree by degree from the top: a_j = (k*r1 + b*r2)/den, b_j = (k*r2 - b*r1)/den
	// with r the right-hand sides minus (j+1)*(a_{j+1}, b_{j+1}) (Bronstein Thm 5.9.1 / eq. 5.16, the
	// hyperexponential case; here Dt/t = k is a constant, the RDE degree-by-degree case). Degree 0 is
	// the closed form t*(k*sin - b*cos)/(k^2+b^2) (sin) or t*(k*cos + b*sin)/(k^2+b^2) (cos).
	// HYPOTHESES AND WHERE CHECKED. (1) exactly one carrier (matchHyperexpCarrier: exp or a constant
	// base to a constant multiple of x; a second carrier declines) and exactly one sin/cos whose
	// argument is a pure constant multiple of x (extractConstantLinearScaleExpr: an additive phase
	// declines, so exp(x)*sin(x+1) declines); (2) every other factor is either free of x (a constant
	// factor, kept in the answer: ADDED for the degree-0 branch, which dropped it, and
	// TestExpPolyTrigConstantFactors23vv fails without it) or a polynomial with numeric coefficients
	// (astPolyCoeffsInVar and extractNumericConstant); (3) k^2 + b^2 is nonzero as an exact
	// RationalFunc in the placeholders for a symbolic k or b (solveExpPolyTrigSystem); (4) nested
	// powers: the only integrand rewrite is (a^u)^q -> exp(q*u*log a), exact for an INTEGER q and for
	// a fractional q only where K(u*log a) = 0 (Corless-Jeffrey Thm 5); for a fractional q the primitive
	// of the rewritten integrand is multiplied by eps = f/f_rewritten = exp(2*pi*i*q*K), a root of unity
	// of order dividing the denominator of q that is constant on each region, so the answer is an
	// antiderivative of f on every region (hasFractionalNestedConstantPowerCarrier; ADDED,
	// TestExpPolyTrigFractionalNestedPowerIsSignCarried23vv fails without it: the unrepaired rewrite is
	// wrong at |Im(x)*log a| > pi). That holds ONLY when every fractional carrier is reached through
	// multiplicative positions (Mul, Div, a unary minus, an integer power with the carrier in the base:
	// fractionalCarriersAreMultiplicative), where f = (product of roots of unity)*f_rewritten exactly. A top-
	// level sum is integrated term by term (each addend gets its own eps); a carrier inside a sum under a
	// product, or in a function argument, DECLINES (for (2^x)^(1/2)+x the quotient f/f_rewritten is not
	// locally constant, and the reviewed allowlist would otherwise ship the wrong primitive). The route
	// also keeps its own finite-difference gate (verifyDerivativeNumeric), which can only DECLINE.
	// BRANCH-SENSITIVE STEPS. exp and the trig functions are entire. The only logarithm is Log c of a
	// constant base in k = m*Log c, and the carrier c^(m*x) = exp(m*x*Log c) is the same function on both
	// sides (D c^(m*x) = m*Log c*c^(m*x) holds for the principal power), so no branch identity between
	// different expressions is applied.
	"exp-poly-trig": true,

	// REVIEW half-angle-half-integer-trig-power (tryIntegrateHalfAngleSinCosHalfIntegerPower,
	// string_support_trig.go; its service twins in integration_service.go).
	// THEOREM. Let u = a*x + b with a a nonzero rational and b free of x, and let (base, h) be one of
	// (1 + cos u, cos(u/2)), (1 - cos u, sin(u/2)), (1 + sin u, sin(pi/4 + u/2)), (1 - sin u,
	// sin(pi/4 - u/2)). Then base = 2*h^2 identically (1 + cos u = 2 cos^2(u/2), 1 - cos u = 2
	// sin^2(u/2), and 1 +- sin u reduce to those by u -> u -+ pi/2: sin^2(pi/4 +- u/2) = (1 -
	// cos(pi/2 +- u))/2 = (1 +- sin u)/2). Put eps := sqrt(base)/(sqrt(2)*h) with the PRINCIPAL
	// square root. Then eps^2 = 1 identically, so 2*eps*D(eps) = D(eps^2) = 0 and eps (invertible)
	// has D(eps) = 0 off the zeros of h and the cuts of sqrt: it is a locally constant +-1 (the
	// one-line argument CLAUDE.md gives for idempotents). For odd n, base^(n/2) = sqrt(base)^n
	// (principal power with integer n) = 2^(n/2)*eps^n*h^n = 2^(n/2)*eps*h^n. If G is an antiderivative
	// of 2^(n/2)*h^n (built by the finite odd-power recurrence from sqrt(2)*P, P the primitive of
	// 2^((n-1)/2)*h^n), then F = eps*G has D F = eps*G' = base^(n/2) on EVERY region, and eps =
	// 1/eps = sqrt(2)*h/sqrt(base) gives the string 2*h*P/sqrt(base), written with the integrand's own
	// radical (Corless-Jeffrey 1996 p.28; sqrt(z^2) test p.32). Negative odd n = -m: base^(-m/2) =
	// 2^(-m/2)*eps*h^(-m), F = 2^(-(m-1)/2)*h*Q/sqrt(base) with D Q = h^(-m) (Q from IntegrateString;
	// D Q = h^(-m) holds off Q's own cuts for any branch of its logarithms). Numerically confirmed:
	// 536 points on both sides of zeros of h for the four bases, five slopes and n = 1,3,5,7, the new
	// form within 7e-7 of base^(n/2) everywhere and the eps = +1 form off by exactly 2 at half of them
	// (TestHalfAngleBranch23vv; verifyByComplexADAt at radicalTransportSamples).
	// HYPOTHESES AND WHERE CHECKED. (1) the exponent is a rational literal with denominator exactly 2
	// and odd nonzero numerator (extractSimpleRationalLiteral, n%2 != 0; sqrt(.) is n = 1; c/sqrt(.) and
	// c/(.)^(m/2) with a rational literal c re-dispatch as c*(.)^(-q)); (2) the radicand is literally 1
	// +- sin(u) or 1 +- cos(u) (matchOnePlusMinusSinCos: a scale such as 2 + 2*cos x does not match and
	// declines); (3) u has constant nonzero rational du/dx (affineTrigRationalScale); (4) the shipped
	// string passes the route's real-axis numeric derivative guard (a failure DECLINES) and, as for
	// every allowlisted route, the independent refuter at radicalTransportSamples.
	// BRANCH-SENSITIVE STEPS. The single step is sqrt(base) = sqrt(2)*eps*h, handled by carrying eps
	// through the integrand's own radical rather than assuming eps = +1 (the pre-23vv shipped form
	// sqrt(2)*P was off by the factor eps = -1, relative error 2, wherever h < 0: sqrt(1 + cos x)
	// shipped 2*sqrt(2)*sin(x/2)). F is differentiable with D F = base^(n/2) on each connected region
	// between zeros of h and the cuts; it is NOT continuous across a zero of h (eps flips there), which
	// is permitted: a primitive on C minus the cuts may differ by locally constant terms.
	"half-angle-half-integer-trig-power":                        true,
	"absolute-affine":                                           true, // ISC-L1498
	"absolute-polynomial-times-abs-x":                           true, // ISC-L1490
	"affine-arctan-ibp":                                         true, // ISC-L1949
	"affine-constant-power":                                     true, // ISC-L1941
	"affine-hyperbolic-half-angle-rde":                          true, // ISC-L654
	"affine-plus-tan-denominator":                               true, // ISC-L1728
	"affine-product-pole-hermite-reduction":                     true, // SVC-L883
	"affine-trig-symbolic-parameter":                            true, // ISC-L1644
	"arc-unit-denominator-chain":                                true, // ISC-L1138
	"arcsin-of-sqrt":                                            true, // ISC-L1965
	"arcsin-x-over-sqrt-one-minus-x-squared":                    true, // ISC-L880
	"arctan-sqrt-const-minus-x2":                                true, // ISC-L1981
	"arctan-sqrt-sec-minus-one-sin":                             true, // ISC-L1226
	"cyclotomic-cos-quartic-radical":                            true, // ISC-L670
	"degree6-real-binomial-rational":                            true, // ISC-L1114
	"erf-erfc-linear":                                           true, // ISC-L2093
	"even-quadratic-differential-descent":                       true, // SVC-L895
	"exp-log-laurent-ei-recurrence":                             true, // ISC-L1418
	"exp-of-arcsin-chain":                                       true, // ISC-L1194
	"exp-of-arcsin-polynomial-over-sqrt-chain":                  true, // ISC-L1202
	"exp-of-arctan-linear-sqrt-chain":                           true, // ISC-L1210
	"exp-one-plus-cancellation":                                 true, // ISC-L1234
	"exp-times-hyperbolic":                                      true, // ISC-L1178
	"exponential-carrier-quadratic-denominator":                 true, // ISC-L594
	"factored-chebyshev-binomial":                               true, // ISC-L1858
	"fresnel-linear-over-sqrt-linear-primitive":                 true, // ISC-L1842
	"fresnel-primitive":                                         true, // ISC-L1850
	"global-reciprocal-cosine-branch-corrected":                 true, // ISC-L1768
	"hyperexp-rational-linear-pole-ei":                          true, // ISC-L1410
	"hyperexponential-polynomial-ei-rde":                        true, // ISC-L1032
	"inv-sqrt-quadratic-complete-square":                        true, // ISC-L694
	"inverse-cot-exponential-reciprocal":                        true, // ISC-L1242
	"inverse-trig-cofunction-product":                           true, // ISC-L872
	"linear-times-trig-ibp":                                     true, // ISC-L1258
	"linear-trig-power-cosecant-recurrence":                     true, // ISC-L1810
	"log-laurent-ei-substitution":                               true, // ISC-L1426
	"log-times-derivative":                                      true, // ISC-L1482
	"monomial-log-integration-by-parts":                         true, // SVC-L761
	"multi-linear-power-partial-fractions":                      true, // SVC-L907
	"nested-const-plus-sqrtx-linear-radical-split":              true, // ISC-L1362
	"nested-one-plus-sqrtx-linear-radical-split":                true, // ISC-L1378
	"nested-radical-inverse-pullback":                           true, // ISC-L1890
	"nested-radical-k52b":                                       true, // ISC-L2053
	"nested-radical-minus-quotient-rationalized":                true, // ISC-L1394
	"nested-radical-monomial-k52b":                              true, // ISC-L2029
	"nested-radical-one-plus-sqrt-monomial":                     true, // ISC-L2021
	"nested-radical-polynomial-k52b":                            true, // ISC-L2037
	"nested-radical-quadratic-denominator-no-sqrt-rationalized": true, // ISC-L1354
	"nested-radical-quartic-k52b":                               true, // ISC-L2061
	"nested-radical-quotient-rationalized":                      true, // ISC-L1306
	"nested-radical-reciprocal-quartic-rationalized":            true, // ISC-L1314
	"nested-radical-times-sqrt-k52b":                            true, // ISC-L2045
	"nested-sqrt2-sqrtx-linear-radical-split":                   true, // ISC-L1370
	"odd-power-quadratic-exp-elementary":                        true, // ISC-L2109
	"parametric-log-derivative":                                 true, // ISC-L1686
	"parametric-quadratic-radical":                              true, // ISC-L1146
	"power-sine-incomplete-gamma":                               true, // ISC-L1053
	"rational-over-even-quadratic-power":                        true, // SVC-L913
	"rational-root-sum-xn-minus-1":                              true, // ISC-L1069
	"rational-root-sum-xn-plus-1":                               true, // ISC-L1062
	"rational-simple-root-symbolic-leading":                     true, // ISC-L1083
	"reciprocal-asinh-nested-radical-rationalized":              true, // ISC-L1322
	"reciprocal-pure-sin-cos":                                   true, // ISC-L1776
	"reciprocal-sin-cos-sqrt2":                                  true, // ISC-L1298
	"same-slope-tangent-product":                                true, // ISC-L662
	"sec-nested-radical-fourth-root-rationalized":               true, // d523 (re-derived and fixed on this branch base)
	"shifted-carrier-quadratic-radical":                         true, // ISC-L618
	"shifted-nested-radical-affine":                             true, // ISC-L2077
	"shifted-nested-radical-pole-reduction":                     true, // ISC-L1330
	"shifted-nested-radical-sqrt":                               true, // ISC-L2085
	"shifted-sin-ratio-direct":                                  true, // ISC-L1718
	"sici-phase5-direct":                                        true, // ISC-L1744
	"sici-primitive":                                            true, // ISC-L1654
	"sign-affine":                                               true, // ISC-L1514
	"sign-rational-piecewise":                                   true, // ISC-L1522
	"simple-trig":                                               true, // ISC-L1552
	"sin-cos-log-euler-substitution":                            true, // SVC-L740
	"sin-over-sqrt-one-minus-sin-six":                           true, // ISC-L1290
	"sine-integral-logarithmic-carrier":                         true, // ISC-L1045
	"slater-1f1-quadratic-exp":                                  true, // ISC-L2101
	"sqrt-arctan-ibp":                                           true, // ISC-L1989
	"sqrt-arg-plus-sqrt-log-derivative":                         true, // ISC-L2013
	"sqrt-log-derivative":                                       true, // ISC-L1458
	"sqrt-one-minus-x2-arcsin-ibp":                              true, // ISC-L1973
	"sqrt-power-derivative":                                     true, // ISC-L1442
	"sqrt-shifted-log-substitution":                             true, // ISC-L610
	"symbolic-inverse-x-sqrt-quadratic":                         true, // ISC-L686
	"symbolic-quadratic-branch-hermite-reduction":               true, // SVC-L877
	"symbolic-quadratic-laurent-hermite-reduction":              true, // SVC-L889
	"symbolic-square-difference-half-integer":                   true, // ISC-L1909
	"tan-over-affine-plus-tan":                                  true, // ISC-L1736
	"trig-even-power-reduction":                                 true, // ISC-L1662
	"trig-odd-power-product":                                    true, // ISC-L1710
	"trig-quotient-power-reduction":                             true, // ISC-L1282
	"trig-square-over-affine-square":                            true, // ISC-L1266
	"trig-square-times-affine-trig-product":                     true, // ISC-L1702
	"trig-sum-of-cubes-reciprocal":                              true, // ISC-L1760
	"triple-trig-product-to-sum":                                true, // ISC-L1834
	"whittakerm-phase18-monomial-exp-power":                     true, // ISC-L2117
}

// pendingReviewBead is the tracking bead of the pending-review list.
const pendingReviewBead = "Ferratica-4wco"

// PENDING REVIEW IS THE DEFAULT (CLAUDE.md section 7 OVERRIDE, Ferratica-4wco).
//
// Every pre-exact route that is NOT on soundPreExactTheorems is pending review: on an INCONCLUSIVE
// verdict it keeps the legacy acceptance it had before 23vv and ships its own theorem text, recorded as
// "legacy theorem text accepted pending review (Ferratica-4wco): ...". The census run showed
// that most routes decline CORRECT answers otherwise (a gate that declines everything it has not
// reviewed loses coverage faster than it removes wrong answers), and the user chose to land the
// refutation veto without losing that coverage.
//   - What is incomplete: every route outside the reviewed allowlist is UNREVIEWED. Nothing says its
//     theorem text is sound; an inconclusive candidate shipped this way carries only the route's own
//     legacy statement, not a verification. Some are known to ship wrong answers on part of the plane
//     (the refuter finds counterexamples for chebyshev-differential-binomial,
//     shifted-linear-power-radical and primitive-log-algebraic-pullback; the sqrt-quadratic routes accept on a numeric fallback).
//   - Why: the user chose to land the veto without losing these routes' coverage.
//   - What the correct version does: review each route (theorem with derivation or source,
//     hypotheses and where checked, branch-sensitive steps and why exact), then move it to
//     soundPreExactTheorems or let it decline. The default is deleted when the allowlist is complete.
//
// SEMANTICS. The default applies ONLY to an inconclusive verdict and only AFTER every refutation: the
// route's own classification, the independent refuter, any refutation recorded for the same
// (integrand, answer) pair on this request. The final-answer veto (refutation_veto.go) still withholds a
// refuted string at the end, after the sign-carrier repair has had its chance. A route that states no
// theorem text still needs a genuine non-skipped verification, as before. Never consulted when the
// route's own check verified the candidate or an exact certificate decided it.
//
// pendingReviewPreExactRoutes below is DOCUMENTATION ONLY: the routes already known to need specific
// work (the first eleven were the explicit list of an earlier round; the last two carry the evidence found when they were diagnosed). Membership changes nothing; the
// value is the tracking bead.
var pendingReviewPreExactRoutes = map[string]string{
	"two-affine-power-mobius-rationalization":          pendingReviewBead,
	"rational-sqrt-quadratic-euler":                    pendingReviewBead,
	"bounded-rational-sqrt-quadratic-decomposition":    pendingReviewBead,
	"exp-quadratic-radical-substitution":               pendingReviewBead,
	"chebyshev-differential-binomial":                  pendingReviewBead,
	"reciprocal-shifted-nested-radical-pole-reduction": pendingReviewBead,
	"pure-trig-weierstrass-direct":                     pendingReviewBead,
	"power-pullback-substitution":                      pendingReviewBead,
	"affine-monomial-power-pullback":                   pendingReviewBead,
	"linear-radical-rationalization":                   pendingReviewBead,
	"shifted-linear-power-radical":                     pendingReviewBead,

	// primitive-log-algebraic-pullback (tryIntegrateLogAlgebraicPullback). The change of derivation
	// f dx = (f/D h) dh with h = log(r(x)) is the chain rule and exact, BUT the image g(u) = f/D h is
	// formed by BuildNormalized, whose radical normalization is not branch-exact: sqrt(x^2) is
	// folded to x, so 1/(sqrt(x^2)*sqrt(a+log(x)^2)) ships atanh(log(x)/sqrt(log(x)^2+a)), off by a
	// relative 2 for Re x < 0 (the refuter finds it at x = -6.3+0.1i; TestPullbackAndIBPPendingReview23vv).
	// The 17+ correct families (1/(x*sqrt(a+-log(x)^2)), log(x)^k/(x*sqrt(...)), root sums) pass the
	// refuter at both parameter signs. Declined before 23vv-follow-up: TestLogInverseTrigPullbackFamilies.
	"primitive-log-algebraic-pullback": pendingReviewBead,

	// inverse-trig-times-rational-by-parts (tryIntegrateInverseTrigTimesRationalIBP). The product rule
	// and the Mobius substitution z = t/sqrt(1-t^2), t = sqrt(U/V), are exact on principal branches
	// (sqrt(w)^3 = w*sqrt(w), so d/dx arctan(z) = t'/sqrt(1-t^2) with no sheet choice), BUT the
	// recognizer also admits arccosh/arcsinh/arcsec/arccsc/arcsech heads whose w' comes from
	// DifferentiateString as the real-branch formula (arccosh' = 1/sqrt(x^2-1), not
	// 1/(sqrt(x-1)*sqrt(x+1)) for Re x < 0) and cdEval cannot evaluate arccosh/arcsinh, so the
	// refuter is blind there ("unsupported function arccosh"); the Mobius branch also runs no check of
	// its own. Needs a per-head restriction (arcsin/arccos/arctan/arccot/log only) before listing.
	"inverse-trig-times-rational-by-parts": pendingReviewBead,
}

// pendingReviewInnerEvidenceRoutes lists recursive routes whose STRICT inner-evidence rule
// (route_inner_evidence.go) is relaxed back to the pre-23vv behaviour: an inner integration that
// printed a formula is accepted even when its own record is skipped or its status is not Success.
//
// CLAUDE.md section 7 OVERRIDE (Ferratica-4wco). Incomplete: radical-rational-subfield-descent
// is on the reviewed allowlist, but its parametric inner images (rational in t over Q(params), root-sum
// answers whose in-field certificate is skipped by the hang guards, bead y1od) cannot be certified, so
// the strict rule declined three tests' worth of coverage. Why: the user chose to land without losing
// it. Correct version: certify those inner root-sum answers exactly (or review the inner solver) and
// delete this entry; the outer refuter, the allowlist gate and the final-answer veto still apply.
var pendingReviewInnerEvidenceRoutes = map[string]string{
	"radical-rational-subfield-descent": pendingReviewBead,
}

// ---------------------------------------------------------------------------------------------------
// Decision
// ---------------------------------------------------------------------------------------------------

// preExactAcceptance is one candidate presented to acceptPreExactCandidate.
type preExactAcceptance struct {
	// Method is the route's Certificate.Method; it keys the allowlist.
	Method string
	// TheoremDetails is the route's own statement of the theorem behind the candidate. An
	// inconclusive candidate can ship only with a non-empty one.
	TheoremDetails string
	// Expr is the integrand exactly as the caller wrote it; Formatted is the string that would ship.
	Expr, Formatted, Variable string
	// Params are known symbolic parameters of the integrand (optional; the refuter also reads them
	// off both sides).
	Params []string
	// Work is the request's route-work context, where a confirmed refutation is recorded for the
	// final-answer veto (refutation_veto.go). Nil records nothing.
	Work *integrationRouteWork
	// Ver and DeclineHard are the route's own check (preExactCandidateVerify's result), or nil/false
	// when the route runs none. Routes that never called preExactCandidateVerify pass nil: the
	// symbolic verification is what they avoid because it can hang, so it is not added here.
	Ver         *VerificationResult
	DeclineHard bool
}

// preExactDecision is the gate's answer.
type preExactDecision struct {
	// Accepted: the candidate may ship. Verification is then the record to attach.
	Accepted     bool
	Verification *VerificationResult
	// Verdict is the classification of the route's own check.
	Verdict preExactVerdict
	// Refuted: the independent refuter found a counterexample (RefuterDetail).
	Refuted       bool
	RefuterDetail string
	// Unexamined: the independent refuter examined nothing for some parameter binding, because the answer
	// is undefined at every sample where the integrand is defined (preExactRefuterReport,
	// Ferratica-r5fpp). Not a refutation; the candidate declines.
	Unexamined bool
	// Reason is one line for the trace: why the candidate was accepted or declined.
	Reason string
}

var (
	preExactObserverMu sync.Mutex
	// preExactDecisionObserver, when non-nil, sees every decision (tests only).
	preExactDecisionObserver func(method, formatted string, d preExactDecision)
)

// setPreExactDecisionObserver installs an observer and returns the function that removes it.
func setPreExactDecisionObserver(f func(method, formatted string, d preExactDecision)) (restore func()) {
	preExactObserverMu.Lock()
	prev := preExactDecisionObserver
	preExactDecisionObserver = f
	preExactObserverMu.Unlock()
	return func() {
		preExactObserverMu.Lock()
		preExactDecisionObserver = prev
		preExactObserverMu.Unlock()
	}
}

func notifyPreExactDecision(a preExactAcceptance, d preExactDecision) {
	preExactObserverMu.Lock()
	obs := preExactDecisionObserver
	preExactObserverMu.Unlock()
	if obs != nil {
		obs(a.Method, a.Formatted, d)
	}
	// BL_PREEXACT_DECISIONS=1 prints every DECLINE on stderr, so a gate log shows which routes the
	// acceptance gate turned away and why (the triage list for allowlist additions).
	// BL_PREEXACT_DECISIONS_FILE=<path> appends the same lines to a file (as well as stderr when both are
	// set): go test keeps a passing test's stderr to itself, so a shard gate's declines are only visible there.
	if d.Accepted {
		return
	}
	file, toStderr := os.Getenv("BL_PREEXACT_DECISIONS_FILE"), os.Getenv("BL_PREEXACT_DECISIONS") != ""
	if file == "" && !toStderr {
		return
	}
	line := fmt.Sprintf("preexact-decline method=%s verdict=%s refuter=%t unexamined=%t reason=%q integrand=%q answer=%q\n",
		a.Method, d.Verdict, d.Refuted, d.Unexamined, d.Reason, a.Expr, a.Formatted)
	if toStderr {
		fmt.Fprint(os.Stderr, line)
	}
	if file != "" {
		appendPreExactDecisionLine(file, line)
	}
}

// appendPreExactDecisionLine appends one line to path (O_APPEND, one write, so concurrent shard processes
// do not interleave lines). A diagnostic only: a failure to write is reported on stderr and otherwise ignored.
func appendPreExactDecisionLine(path, line string) {
	f, err := os.OpenFile(path, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if err != nil {
		fmt.Fprintf(os.Stderr, "BL_PREEXACT_DECISIONS_FILE: %v\n", err)
		return
	}
	defer f.Close()
	if _, err := f.WriteString(line); err != nil {
		fmt.Fprintf(os.Stderr, "BL_PREEXACT_DECISIONS_FILE: %v\n", err)
	}
}

// acceptPreExactCandidate implements the decision table described at the top of this file.
func acceptPreExactCandidate(a preExactAcceptance) preExactDecision {
	d := preExactDecision{}
	d.Verdict, d.Reason = classifyPreExactVerification(a.Ver, a.DeclineHard)
	finish := func() preExactDecision {
		notifyPreExactDecision(a, d)
		return d
	}
	// A no-answer sentinel is not a candidate formula. A builder that returns "Non-elementary
	// integral" through an elementary-success acceptor would ship Status Success with a verdict
	// text it never proved; non-elementary verdicts have their own acceptor (tryNonElementary).
	if strings.TrimSpace(a.Formatted) == "" || isNonElementaryOutputString(a.Formatted) {
		d.Reason = "declined: a no-answer sentinel is not a candidate formula"
		return finish()
	}
	// (1) The route's own check refuted the candidate.
	if d.Verdict == preExactRefuted {
		a.Work.recordRefutation(a.Expr, a.Formatted, d.Reason)
		d.Reason = "declined: " + d.Reason
		return finish()
	}
	// (2) The independent refuter examines the exact string that would ship, whatever (1) said.
	rep := preExactIndependentRefutationReport(a.Expr, a.Formatted, a.Variable, a.Params)
	if rep.refuted {
		a.Work.recordRefutation(a.Expr, a.Formatted, rep.detail)
		d.Refuted, d.RefuterDetail = true, rep.detail
		d.Reason = "declined: independent refuter: " + rep.detail
		return finish()
	}
	// (2b) A refutation recorded earlier on this request for the same (integrand, answer) pair stands
	// (the final-answer veto records the string it withheld, and so does every earlier decline).
	if witness, recorded := a.Work.refutationFor(a.Expr, a.Formatted); recorded {
		d.Refuted, d.RefuterDetail = true, witness
		d.Reason = "declined: a refutation is already recorded for this answer: " + witness
		return finish()
	}
	// (2c) NOTHING WAS EXAMINED (Ferratica-r5fpp). For some parameter binding the shipped string has
	// no value at any sample where the integrand has one, so the refuter's "no counterexample" is vacuous
	// there. Every acceptance below ends in that claim or in a check of something other than this string
	// (an exact field certificate normalizes the answer before it differentiates, and cancelled
	// log(exp(a)) - a; a symbolic route check can cancel E/E), so the candidate declines here, ahead of all
	// of them. Not a refutation and not recorded as one: the walk continues and a later route or the exact
	// core answers.
	if rep.unexamined {
		d.Unexamined = true
		d.Reason = "declined: the independent refuter examined no sample: " + rep.unexaminedDetail
		return finish()
	}
	// (3a) An EXACT field certificate of the shipped string is a genuine verification, whatever
	// the route's own check said (it did not decide). See preExactExactFieldCertificate.
	//
	// It is skipped for a SAMPLE (VerificationResult.Sampled: the two-tuple instantiation pass or the
	// numeric finite-difference pass, alike) on a REVIEWED route with theorem text: step (4) certifies
	// that candidate by the reviewed theorem whatever (3a) finds, and before Ferratica-x3lna the
	// same numeric sample was spelled verified and never reached (3a), so building both field
	// certificates there only doubled the cost of every such answer (the
	// trig-square-times-affine-trig-product family went from 1.3 s to 2.6 s and timed out under shard
	// load). The instantiation pass (Ferratica-ngb1i) is the same kind of record and takes the
	// same road, so no route pays for a certificate that step (4) makes redundant.
	sampleOnReviewedTheorem := a.Ver.Sampled() &&
		soundPreExactTheorems[a.Method] && sanitizePreExactText(a.TheoremDetails) != ""
	if d.Verdict != preExactVerified && !sampleOnReviewedTheorem {
		if cert, how, ok := exactFieldCertificateForShippedString(a.Expr, a.Formatted, a.Variable); ok {
			d.Accepted = true
			d.Verification = cert
			d.Reason = "accepted: exact field certificate D(answer) = integrand (" + how + "); the route's own check was " + d.Verdict.String()
			return finish()
		}
	}
	// (3) A genuine verification is kept exactly as it is.
	if d.Verdict == preExactVerified {
		d.Accepted = true
		d.Verification = a.Ver
		d.Reason = "accepted: the route's verification succeeded and the independent refuter found no counterexample"
		return finish()
	}
	// (4) Inconclusive: only a reviewed route with a theorem statement may ship.
	theorem := sanitizePreExactText(a.TheoremDetails)
	if soundPreExactTheorems[a.Method] && theorem != "" {
		d.Accepted = true
		d.Verification = newVerified(theoremCertificatePrefix + a.Method + "): " + theorem +
			"; independent verification inconclusive: " + sanitizePreExactText(d.Reason) +
			"; the independent refuter found no counterexample")
		d.Reason = "accepted as a theorem certificate (allowlisted route): independent verification inconclusive (" +
			sanitizePreExactText(d.Reason) + "); the independent refuter found no counterexample"
		return finish()
	}
	// (4b) PENDING REVIEW BY DEFAULT (CLAUDE.md section 7 override, Ferratica-4wco): an
	// UNREVIEWED route (any route not on soundPreExactTheorems) keeps shipping its legacy theorem text,
	// as before 23vv, but only here: the verdict is inconclusive and every refutation above
	// (classification, refuter, recorded witness) has already declined. The record is Valid, never Skipped, never starts with "refuted:".
	if theorem != "" {
		bead := pendingReviewBead
		d.Accepted = true
		// pendingReviewRecord (Ferratica-6mvdk): Valid keeps every caller that accepts a Valid
		// record shipping this answer, but nothing was checked, so the record does not Certify():
		// Certificate.Verified is false and the outcome's Semantics is
		// IntegrationSemanticElementaryPendingReview. Step (4a) above is reviewed and is not pending.
		d.Verification = pendingReviewRecord("legacy theorem text accepted pending review (" + bead + "): " + theorem +
			"; independent verification inconclusive: " + sanitizePreExactText(d.Reason))
		d.Reason = "accepted as legacy theorem text pending review (" + bead + "): independent verification inconclusive (" +
			sanitizePreExactText(d.Reason) + "); the independent refuter found no counterexample"
		return finish()
	}
	// (4c) A SAMPLE (VerificationResult.Sampled: VerdictInstantiated, Ferratica-ngb1i, or
	// VerdictNumericallyConsistent, Ferratica-x3lna) on a route that states no theorem: nothing
	// above covered it, but a candidate whose check passed at those points shipped before either verdict
	// existed (the sample used to be spelled verified), so it ships as it is. The record is kept, Valid
	// and not a certificate, so its provenance stays in the typed verdict: Certificate.Verified is false
	// and the outcome is labelled pending review (successSemantics). A route with a theorem text took (4)
	// or (4b) above and is no weaker than an inconclusive one; the two samples are treated alike, and only
	// the wording of the reason names what was sampled.
	if a.Ver.Sampled() {
		d.Accepted = true
		d.Verification = a.Ver
		d.Reason = "accepted pending review: the route's check was " + a.Ver.Kind().sampleKind() +
			" (not a proof), no exact field certificate applied, and the independent refuter found no counterexample"
		return finish()
	}
	why := "route is not on the reviewed allowlist"
	if soundPreExactTheorems[a.Method] {
		why = "the route states no theorem"
	}
	d.Reason = "declined: independent verification inconclusive (" + sanitizePreExactText(d.Reason) + ") and " + why
	return finish()
}

// acceptVerifyOptionalPreExact gates the service-level routes whose Verification is computed only
// when opts.Verify is set (verifyByDifferentiationGuarded) and whose Status Success used to be
// hard-coded either way. With opts.Verify on, the full decision table applies. With it off the
// caller asked for no verification and none is claimed (Verified stays false, exactly as before),
// but a refutation by the independent refuter still declines: a wrong closed form is not made
// acceptable by not having been checked. theorem is the route's own statement.
func acceptVerifyOptionalPreExact(opts *IntegrateOptions, method, theorem, expr, formatted, variable string, ver *VerificationResult) (*VerificationResult, bool) {
	a := preExactAcceptance{
		Method:         method,
		TheoremDetails: theorem,
		Expr:           expr,
		Formatted:      formatted,
		Variable:       variable,
		Ver:            ver,
	}
	if opts != nil {
		a.Work = opts.routeWorkContext()
	}
	if opts != nil && !opts.Verify {
		d := preExactDecision{Verdict: preExactInconclusive}
		rep := preExactIndependentRefutationReport(expr, formatted, variable, nil)
		if rep.refuted {
			a.Work.recordRefutation(expr, formatted, rep.detail)
			d.Refuted, d.RefuterDetail = true, rep.detail
			d.Reason = "declined: independent refuter: " + rep.detail
			notifyPreExactDecision(a, d)
			return nil, false
		}
		// An answer undefined at every sample of a binding is declined here too (step (2c) of
		// acceptPreExactCandidate, Ferratica-r5fpp): the acceptance below claims a search that
		// examined nothing.
		if rep.unexamined {
			d.Unexamined = true
			d.Reason = "declined: the independent refuter examined no sample: " + rep.unexaminedDetail
			notifyPreExactDecision(a, d)
			return nil, false
		}
		d.Accepted = true
		d.Reason = "accepted without a verification claim: verification was not requested and the independent refuter found no counterexample"
		notifyPreExactDecision(a, d)
		return ver, true
	}
	dec := acceptPreExactCandidate(a)
	return dec.Verification, dec.Accepted
}

// acceptLastResortPreExact gates an exact-core last-resort fallback: a route that runs only after the
// core returned no formula, builds its own candidate and used to write a synthetic Verification (or
// none) and Verified=true into the outcome. It has no symbolic check of its own that this gate may
// trust, so the independent refuter examines the string and only an allowlisted method ships.
// theorem is the route's own statement of why the candidate is an antiderivative.
func acceptLastResortPreExact(opts *IntegrateOptions, method, theorem, expr, formatted, variable string) (*VerificationResult, bool) {
	var work *integrationRouteWork
	if opts != nil {
		work = opts.routeWorkContext()
	}
	dec := acceptPreExactCandidate(preExactAcceptance{
		Work:           work,
		Method:         method,
		TheoremDetails: theorem,
		Expr:           expr,
		Formatted:      formatted,
		Variable:       variable,
	})
	return dec.Verification, dec.Accepted
}

// exactFieldCertificateForShippedString tries the exact certificates of the string that would ship,
// in the order acceptPreExactCandidate step (3a) always used: the radical tower certificate
// (preExactExactFieldCertificate), then the radical-free transcendental one
// (preExactTranscendentalFieldCertificate), and last the kernel-substitution certificate
// (kernelSubstitutionCertificate). how names the tower for the acceptance reason. It is
// also the upgrade path of a sampled instantiation pass in the post-exact-core heuristic branch of
// integrateExprPipeline (Ferratica-ngb1i).
func exactFieldCertificateForShippedString(expr, formatted, variable string) (cert *VerificationResult, how string, ok bool) {
	if cert, ok := preExactExactFieldCertificate(expr, formatted, variable); ok {
		return cert, exactFieldCertificateTower(expr, formatted), true
	}
	if cert, ok := preExactTranscendentalFieldCertificate(expr, formatted, variable); ok {
		return cert, "radical-free transcendental tower", true
	}
	// A radical of a transcendental function, which neither tower above admits
	// (kernel_substitution_certificate.go, Ferratica-l006o).
	if cert, ok := kernelSubstitutionCertificate(expr, formatted, variable); ok {
		return cert, "function calls as opaque symbols, radicals reduced modulo Y^N = B", true
	}
	return nil, "", false
}

// preExactExactFieldCertificate tries to CERTIFY, exactly, that formatted differentiates to expr. It
// is radicalTransportCertifiesExactly (radical_branch_transport.go) -- both sides built from their RAW
// parse trees in one differential field, the answer differentiated, both reduced modulo the algebraic
// tower, and the difference certified zero -- restricted to a shape where that certificate is cheap
// and decisive:
//
//   - the integrand's calls are limited to sqrt and exp, the answer's to sqrt, exp, log/ln,
//     arcsin/arccos/arctan/arctanh (and their asin/acos/atan/atanh spellings) of its radicals. An
//     exp carrier next to a radical was the 14-second, super-polynomial case measured in the 23vv
//     probe, so it is admitted only when every exp argument is a rational-affine function of the
//     variable, at most preExactExpCertMaxNodes nodes per side and at most one parameter; the Kummer
//     analysis then runs over Q(params)(x, exp generators) (radicalTransportCertifiesExactlyWith);
//   - sqrt(c) of a perfect-square rational constant is rewritten to its rational root first
//     (simplifyPerfectSquareConstantRadicals), and radicals proportional by a positive rational
//     square are substituted away (eliminatePositivelyProportionalSquareRoots), so arcsin(u/sqrt(4))
//     next to sqrt(4-u^2) is decided, while a NEGATIVE or non-square proportionality is left to the
//     independence check and declines;
//   - at most two symbolic parameters, and at most preExactCertMaxNodes AST nodes per side (a work
//     cap, not a clock: CLAUDE.md §7; the parametric-radical hang of Ferratica-34h2 is why).
//
// WHY THIS IS EXACT AND BRANCH-INDEPENDENT. radicalTransportCertifiesExactly accepts only when
// builderSquareRootsKummerIndependent holds for the tower it actually built (Lang, Algebra, Ch. VI
// §8, Thm 8.1/8.2: sqrt(M) lies in F(sqrt P_1,...,sqrt P_k) iff M = c^2*prod P_i^e_i, so independent
// radicals generate a FIELD of degree 2^k). In that field every choice of the signs of the roots is
// an automorphism commuting with D, so an identity that holds in the field holds for the principal
// branch values on every region of C and every parameter value (Corless-Jeffrey Thm 5 for the
// merged/split radical case). Zero in the field is therefore a proof about the string, not a sample.
// The certificate's builder is BRANCH-SAFE (Ferratica-x6img): a radical merge valid only up to a
// root of unity is refused unless Corless-Jeffrey Thm 5 proves it (pdf pp.30-31), because the answer must
// hold for every real x: arcsin(x) is NOT an antiderivative of 1/(sqrt(x-1)*sqrt(-1-x)) (x = 0 gives -1
// against 1), and the sign-blind builder used to certify it.
// At most ONE odd-index radical (a cube root, ...) is modelled, under the conditions of
// odd_radical_field_x6img.go (Lang VI Thm 9.1); any other non-square radical makes the Kummer check
// return false (a decline, not a verdict).
func preExactExactFieldCertificate(expr, formatted, variable string) (cert *VerificationResult, ok bool) {
	return preExactExactFieldCertificateWith(expr, formatted, variable, false)
}

// preExactExactFieldCertificateWith is preExactExactFieldCertificate, and with integrandLogs it also
// admits log, ln and arcsinh/asinh/arsinh calls in the INTEGRAND. Only
// certifySkippedAnswerExactly asks for that: the answer of log(x+sqrt(x^2+1)) comes out of the exact
// algebraic core, its string re-verification is skipped, and without this the outcome stayed
// "unsupported".
//
// WHY A LOG IN THE INTEGRAND IS SOUND. The certificate's builder adjoins every primitive FREE
// (Field.AdjoinDependentPrimitivesForZeroTest): log(u) is one transcendental generator t with
// D(t) = D(u)/u, and two log calls share a generator only when their arguments are the same element of
// the field below, which the branch-safe radical build decides exactly. No identity between logs
// (log(u^2) = 2*log(u), log(u*v) = log(u) + log(v), log(1/u) = -log(u)) is used, and those are the ones
// that fail on the principal branch by a multiple of 2*pi*i (Corless-Jeffrey 1996, Theorems 1-3,
// pp.30-31). D(answer) - integrand = 0 in the free field is an identity of rational functions in the
// generators, so it holds after each generator is replaced by the principal log it stands for, wherever
// both sides are defined. That is the argument that already admits logs in the answer; in the integrand
// it matters more, because there a wrong identification by a constant c would certify an answer off by
// c*x, and the free adjunction excludes it: log(x^2) against 2*x*log(x) - 2*x is declined.
// asinh(u) is built as log(u + sqrt(u^2+1)), an equality of principal values (DLMF 4.37.16), not an
// identity up to a constant, so it is exact in the integrand as well.
//
// CLAUDE.md section 7 work cap: a pair with such an integrand call is tried only without an exp call,
// with at most one parameter and at most preExactLogIntegrandCertMaxNodes nodes per side. The field
// build of a log tower over radicals has no cost bound, and this certificate runs on every skipped
// answer. A larger pair is declined, which leaves the skip in place; it is never a verdict. The
// complete version would bound the build by its work, not by the size of the text.
func preExactExactFieldCertificateWith(expr, formatted, variable string, integrandLogs bool) (cert *VerificationResult, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			cert, ok = nil, false
		}
	}()
	formatted = strings.TrimSpace(formatted)
	if formatted == "" || answerHasRootSum(formatted) || containsNonParserDisplayNotation(formatted) {
		return nil, false
	}
	iAST, errs := parser.Parse(expr)
	if len(errs) > 0 || iAST == nil {
		return nil, false
	}
	aAST, errs := parser.Parse(formatted)
	if len(errs) > 0 || aAST == nil {
		return nil, false
	}
	// sqrt(4) = 2 and (9/4)^(1/2) = 3/2 are exact rewrites (the principal root of a nonnegative
	// perfect-square rational), and they keep the tower free of algebraic CONSTANTS, which
	// builderSquareRootsKummerIndependent refuses: arcsin(u/sqrt(4)) is the arcsin(u/2) it denotes.
	exprText, answerText := expr, formatted
	if rewritten, changed := simplifyPerfectSquareConstantRadicals(iAST); changed {
		iAST, exprText = rewritten, formatExpr(rewritten)
	}
	if rewritten, changed := simplifyPerfectSquareConstantRadicals(aAST); changed {
		aAST, answerText = rewritten, formatExpr(rewritten)
	}
	if astNodeCount(iAST) > preExactCertMaxNodes || astNodeCount(aAST) > preExactCertMaxNodes {
		return nil, false
	}
	hasExp := astHasCall(iAST, "exp") || astHasCall(aAST, "exp")
	// No hyperbolic call (sinh, cosh, tanh, coth, sech, csch) is admitted on either side
	// (Ferratica-cllv): the field build reads one as an opaque constant, so the exact verdict
	// would certify x*f(x) as the antiderivative of f(x). The exclusion is lifted once the builder
	// adjoins hyperbolics as genuine exp extensions. arctanh/atanh are genuine extensions.
	integrandHasLog := false
	if !astCallsWithin(iAST, "sqrt", "exp") {
		if !integrandLogs || !astCallsWithin(iAST, "sqrt", "exp", "log", "ln", "arcsinh", "asinh", "arsinh") {
			return nil, false
		}
		integrandHasLog = true
	}
	if !astCallsWithin(aAST, "sqrt", "exp", "log", "ln", "arcsin", "asin", "arccos", "acos", "arctan", "atan", "arctanh", "atanh", "arcsinh", "asinh", "arsinh") {
		return nil, false
	}
	if integrandHasLog && (hasExp || astNodeCount(iAST) > preExactLogIntegrandCertMaxNodes || astNodeCount(aAST) > preExactLogIntegrandCertMaxNodes) {
		return nil, false
	}
	// arcsinh/asinh/arsinh are admitted in the ANSWER only (Ferratica-x6img): the builder models
	// asinh(u) as log(u + sqrt(u^2+1)), DLMF 4.37.16 (principal values; 4.37.17 on the cuts gives the
	// counter-clockwise values this repo uses), a genuine log extension. arccosh/acosh are NOT admitted:
	// the builder models acosh(u) as log(u + sqrt(u^2-1)), but DLMF 4.37.19 needs +-(z^2-1)^(1/2) with
	// the sign by Re z, so that model is wrong for u < -1. The reciprocal forms (arccsch, ...) are not admitted.
	if hasExp {
		// An exp carrier next to a radical is the expensive shape (14 s measured in the 23vv probe), so
		// it is admitted only when small, with at most one parameter, and with every exp argument an
		// affine function of the variable with rational coefficients (the carrier u = exp(a*x+b) of the
		// exp-quadratic substitution).
		if astNodeCount(iAST) > preExactExpCertMaxNodes || astNodeCount(aAST) > preExactExpCertMaxNodes ||
			!astExpArgumentsAreRationalAffine(iAST, variable) || !astExpArgumentsAreRationalAffine(aAST, variable) {
			return nil, false
		}
	}
	if exprHasRealVariableSemantics(aAST) || exprHasRealVariableSemantics(iAST) {
		return nil, false
	}
	maxParams := 2
	if hasExp || integrandHasLog {
		maxParams = 1
	}
	if len(radicalTransportParams(variable, iAST, aAST)) > maxParams {
		return nil, false
	}
	if !radicalTransportCertifiesExactlyWith(answerText, exprText, variable, true) {
		return nil, false
	}
	return newVerified(preExactExactCertDetails), true
}

// exactFieldCertificateTower names the tower of an exact field certificate in its Acceptance line.
// "Kummer-independent square-root tower" is vacuous for an integrand and answer with no radical at
// all (1/x), so it is said only when one is present (steps-mode spec F9, Ferratica-ducgu).
// An unparsable side keeps the general wording.
func exactFieldCertificateTower(expr, formatted string) string {
	square := false
	for _, text := range []string{expr, formatted} {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 || parsed == nil {
			return "a radical extension tower"
		}
		switch signCarrierRadicalOrder(parsed) {
		case 1:
		case 2:
			square = true
		default:
			return "a radical extension tower"
		}
	}
	if square {
		return "Kummer-independent square-root tower"
	}
	return "a radical-free tower"
}

// preExactExpCertMaxNodes is the per-side node cap when an exp carrier appears next to a radical.
const preExactExpCertMaxNodes = 90

// preExactLogIntegrandCertMaxNodes is the per-side node cap when the integrand has a log or asinh call
// (preExactExactFieldCertificateWith; a work cap, not a clock).
const preExactLogIntegrandCertMaxNodes = 90

// astHasCall reports whether e contains a call to the named function (case-insensitive).
func astHasCall(e ast.Expr, name string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, name) {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(e)
	return found
}

// astExpArgumentsAreRationalAffine reports whether every exp call of e has an argument a*x+b with a, b
// rational constants (a != 0).
func astExpArgumentsAreRationalAffine(e ast.Expr, variable string) bool {
	ok := true
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || !ok {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") {
				a, b, isAffine := matchExpLinear(n, variable)
				if !isAffine || a == nil || b == nil || a.Sign() == 0 {
					ok = false
					return
				}
			}
			for _, arg := range n.Args {
				walk(arg)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(e)
	return ok
}

// simplifyPerfectSquareConstantRadicals replaces sqrt(c) and c^(1/2), for a numeric rational constant
// c >= 0 whose numerator and denominator are perfect squares, by the rational principal root. The input
// tree is not mutated; changed reports whether anything was replaced.
func simplifyPerfectSquareConstantRadicals(e ast.Expr) (ast.Expr, bool) {
	changed := false
	exactRoot := func(arg ast.Expr) (*big.Rat, bool) {
		c, ok := evalNumericRationalConstant(arg)
		if !ok || c == nil || c.Sign() < 0 {
			return nil, false
		}
		num, den := new(big.Int).Set(c.Num()), new(big.Int).Set(c.Denom())
		rn, rd := new(big.Int).Sqrt(num), new(big.Int).Sqrt(den)
		if new(big.Int).Mul(rn, rn).Cmp(num) != 0 || new(big.Int).Mul(rd, rd).Cmp(den) != 0 {
			return nil, false
		}
		return new(big.Rat).SetFrac(rn, rd), true
	}
	var walk func(ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
				if r, ok := exactRoot(n.Args[0]); ok {
					changed = true
					return ast.NewNumberLiteral(r)
				}
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && isRatLiteral(n.Right, big.NewRat(1, 2)) {
				if r, ok := exactRoot(n.Left); ok {
					changed = true
					return ast.NewNumberLiteral(r)
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		}
		return e
	}
	out := walk(e)
	return out, changed
}

// preExactExactCertDetails must not start with "refuted:" (the legacy refutation prefix).
const preExactExactCertDetails = "✓ verified exactly: D(answer) = integrand in the differential field built from the raw parse trees of both, whose square roots are Kummer-independent (Lang, Algebra, Ch. VI §8), so the identity holds on every region of C and for every parameter value (exact field certificate, Ferratica-23vv)"

// preExactCertMaxNodes is the per-side AST node cap of the exact field certificate (a work cap, not
// a clock). The probe's passing cases are under 150 nodes; the cap leaves headroom without letting a
// pathological candidate reach the field builder.
const preExactCertMaxNodes = 400

// astCallsWithin reports whether every call in e is one of the named functions (case-insensitive).
func astCallsWithin(e ast.Expr, allowed ...string) bool {
	ok := true
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || !ok {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			name := ""
			if n.Callee != nil {
				name = strings.ToLower(n.Callee.Name)
			}
			found := false
			for _, a := range allowed {
				if name == a {
					found = true
					break
				}
			}
			if !found {
				ok = false
				return
			}
			for _, arg := range n.Args {
				walk(arg)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(e)
	return ok
}

// preExactTranscendentalFieldCertificate is the radical-free counterpart of
// preExactExactFieldCertificate: it runs the repo's exact differentiation verifier
// (VerifyByDifferentiation: both sides built in one differential field, the answer differentiated,
// the difference certified zero by CertifyZeroInField) on a candidate whose calls are circular or
// hyperbolic trigonometric functions, exp, log and arctan of rational-function arguments, and accepts
// ONLY the verdicts that were decided by that exact field comparison.
//
// HYPERBOLIC CALLS ARE EXCLUDED (Ferratica-cllv; see allowed below).
//
// WHY THIS IS A PROOF ABOUT THE SHIPPED STRING. The tower contains no radical, so there is no sign
// choice and no Kummer question: zero of D(answer) - integrand in the differential field is an
// identity of meromorphic functions on C, and the derivative of a principal log or arctan is the
// same rational expression on every region (a branch of either is a locally constant shift, which D
// does not see). The verifier's other exits are NOT accepted here: a theorem-pattern verdict, a
// real-axis finite difference (VerdictNumericallyConsistent, "numerically consistent by real-axis
// finite difference", also the rescue path; Ferratica-x3lna), a skip, or an unknown all stay
// inconclusive. Exactly three Details spellings are the exact
// comparison (see isExactFieldVerification).
//
// RESTRICTIONS (a work cap, not a clock: CLAUDE.md section 7). At most preExactTransCertMaxNodes
// nodes per side and at most two symbolic parameters, literal rational exponents only (a symbolic
// power is a different extension), no abs/sign/floor, and no asin/acos (their derivatives adjoin
// sqrt(1-u^2), a radical of an x-dependent expression: the Kummer question this certificate does not
// decide; atanh/arctan have rational derivatives and are admitted). The symbolic
// carrier d^x is the 14-second case of the 23vv probe and is excluded by the literal-exponent rule. A
// radical is admitted only when it is a constant over the parameter field (astRadicalsAreVariableFree),
// e.g. the sqrt(a^2-b^2) of a Weierstrass primitive: it has no branch in x, and the identity in the
// field extension by y^2 = a^2-b^2 holds under the evaluation y -> any root, in particular the
// principal one, at every parameter value where no denominator vanishes.
func preExactTranscendentalFieldCertificate(expr, formatted, variable string) (cert *VerificationResult, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			cert, ok = nil, false
		}
	}()
	formatted = strings.TrimSpace(formatted)
	if formatted == "" || answerHasRootSum(formatted) || containsNonParserDisplayNotation(formatted) {
		return nil, false
	}
	iAST, errs := parser.Parse(expr)
	if len(errs) > 0 || iAST == nil {
		return nil, false
	}
	aAST, errs := parser.Parse(formatted)
	if len(errs) > 0 || aAST == nil {
		return nil, false
	}
	if astNodeCount(iAST) > preExactTransCertMaxNodes || astNodeCount(aAST) > preExactTransCertMaxNodes {
		return nil, false
	}
	// sinh, cosh, tanh, coth, sech, csch are DELIBERATELY absent (Ferratica-cllv): the field
	// build behind VerifyByDifferentiation's exact verdict reads a hyperbolic call as an opaque
	// CONSTANT, so it "verified exactly" x*f(x) as an antiderivative of f(x), and x*f(x)^2 of f(x)^2,
	// for every one of the six, and (x/2+3)*coth(1-x)^2 <- ((1/4)*x^2+3*x)*coth(1-x)^2. The exclusion
	// is lifted once the builder adjoins hyperbolics as genuine exp extensions. The circular functions,
	// exp, log, arctan and arctanh are genuine extensions and are refused correctly on the same pairs
	// (TestTranscendentalCertificateRefusesHyperbolics23vv). The exact-core fallback in a hyperbolic
	// case is the allowlisted, reviewed route (affine-polynomial-hyperbolic-rde) and the refuter.
	allowed := []string{"sin", "cos", "tan", "cot", "sec", "csc",
		"exp", "log", "ln", "arctan", "atan", "arctanh", "atanh", "sqrt"}
	if !astCallsWithin(iAST, allowed...) || !astCallsWithin(aAST, allowed...) {
		return nil, false
	}
	if !astRadicalsAreVariableFree(iAST, variable) || !astRadicalsAreVariableFree(aAST, variable) {
		return nil, false
	}
	if exprHasRealVariableSemantics(aAST) || exprHasRealVariableSemantics(iAST) {
		return nil, false
	}
	if len(radicalTransportParams(variable, iAST, aAST)) > 2 {
		return nil, false
	}
	ver := VerifyByDifferentiation(expr, formatted, variable)
	if !ver.Certifies() || !isExactFieldVerification(ver) {
		return nil, false
	}
	return newVerified(preExactTransCertDetails), true
}

// preExactTransCertDetails must not start with "refuted:" (the legacy refutation prefix).
const preExactTransCertDetails = "✓ verified exactly: D(answer) = integrand in the radical-free differential field built from the raw parse trees of both (CertifyZeroInField), an identity of meromorphic functions on C with every log and arctan branch a locally constant shift (exact field certificate, Ferratica-23vv)"

// preExactTransCertMaxNodes is the per-side AST node cap of the transcendental certificate.
const preExactTransCertMaxNodes = 240

// isExactFieldVerification reports whether ver was decided by the exact differential-field
// comparison of VerifyByDifferentiation: "verified: D(integral) = integrand" (CertifyZeroInField) or
// the standalone-differentiation-plus-field-comparison spellings. It is false for a theorem-pattern
// verdict, a numeric finite difference or a complex-AD verdict.
func isExactFieldVerification(ver *VerificationResult) bool {
	if !ver.Certifies() {
		return false
	}
	d := strings.TrimSpace(ver.Details)
	for _, prefix := range []string{
		"✓ verified: D(integral) = integrand",
		"✓ verified by standalone differentiation and exact field comparison",
		"✓ verified by standalone AST differentiation and exact field comparison",
		"✓ verified by termwise standalone differentiation and exact field comparison",
	} {
		if strings.HasPrefix(d, prefix) {
			return true
		}
	}
	return false
}

// astRadicalsAreVariableFree reports whether every sqrt call and every non-integer power in e has an
// argument or base free of the variable, and every power has a literal rational exponent: the only
// radicals admitted are CONSTANTS over the parameter field (sqrt(a^2-b^2), 3^(1/2)), which have no
// branch in x. A radical of an x-dependent expression is the Kummer question
// preExactExactFieldCertificate decides; a symbolic exponent is a different extension.
func astRadicalsAreVariableFree(e ast.Expr, variable string) bool {
	ok := true
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || !ok {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				r, isNum := evalNumericRationalConstant(n.Right)
				if !isNum || r == nil {
					ok = false
					return
				}
				if !r.IsInt() && !isConstantWrtVar(n.Left, variable) {
					ok = false
					return
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") {
				for _, a := range n.Args {
					if !isConstantWrtVar(a, variable) {
						ok = false
						return
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return ok
}

// answerDividesByConstantZero reports a division by a numeric constant that is exactly 0 (or a negative
// power of one) anywhere in e, with a description; "" if there is none.
func answerDividesByConstantZero(e ast.Expr) string {
	why := ""
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || why != "" {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryDiv:
				if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && r.Sign() == 0 {
					why = "it divides by the constant 0 (" + formatExpr(n.Right) + ")"
					return
				}
			case ast.BinaryPow:
				base, okb := evalNumericRationalConstant(n.Left)
				exp, oke := evalNumericRationalConstant(n.Right)
				if okb && oke && base != nil && exp != nil && base.Sign() == 0 && exp.Sign() < 0 {
					why = "it raises 0 to a negative power (" + formatExpr(n) + ")"
					return
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return why
}

// rewriteHyperbolicReciprocals rewrites coth(u) = cosh(u)/sinh(u), sech(u) = 1/cosh(u) and
// csch(u) = 1/sinh(u) (exact identities of meromorphic functions) so that evaluators that know only
// sinh/cosh/tanh can examine the string. The input tree is not mutated.
func rewriteHyperbolicReciprocals(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: rewriteHyperbolicReciprocals(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: rewriteHyperbolicReciprocals(n.Left), Right: rewriteHyperbolicReciprocals(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = rewriteHyperbolicReciprocals(a)
		}
		if n.Callee != nil && len(args) == 1 {
			one := ast.NewNumberLiteral(big.NewRat(1, 1))
			switch strings.ToLower(n.Callee.Name) {
			case "coth":
				return ast.NewDiv(ast.NewCall("cosh", args[0]), ast.NewCall("sinh", cloneExprAST(args[0])))
			case "sech":
				return ast.NewDiv(one, ast.NewCall("cosh", args[0]))
			case "csch":
				return ast.NewDiv(one, ast.NewCall("sinh", args[0]))
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}
