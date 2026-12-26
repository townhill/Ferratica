package polynomial

// Typed verification verdict (Ferratica-m3xp8).
//
// THE DEFECT. VerificationResult used to be a pair of booleans, Valid and Skipped, plus free text.
// Valid=true was ALSO the backward-compatible spelling of a skip, so a caller that tested only
// `ver.Valid` (34 of the 56 VerifyByDifferentiation call sites) accepted a skip as if it were a
// check; two callers tested `!= nil`, which never fails, and ignored the verdict entirely; callers
// that wanted to tell a decisive refutation from an inability to decide matched Details prefixes
// (preExactRefutationPrefixes); and fourteen verifier hooks (six named by the bead, four more of the
// same shape, and the four hypergeometric "derivative theorem" verifiers: Chebyshev 2F1, Slater
// 1F1, Tricomi U, Whittaker) re-ran their own route and compared formatted text, so they certified
// any bug in that route (the Slater monomial 1F1 route shipped a factor-4 error for exp(x)/sqrt(x)
// labelled verified).
//
// THE VERDICT. Every record now carries one of
//
//   - VerdictVerified: a genuine check passed (exact differentiation in the field tower, the exact
//     component identity, a derivative read off a DEFINITION and zero-tested in the field (the
//     Fresnel check), a definitional rewrite whose rewritten form was itself verified (Whittaker), or a
//     branch-aware numeric identity that is documented as decisive where it is produced). Valid, not
//     Skipped. Comparing the candidate with the text of this package's own route is NOT a check.
//   - VerdictRefuted: a DECISIVE witness against the candidate (a unanimous real-axis finite
//     difference, a component witness, a failed complex-AD sweep). Valid=false. A symbolic
//     "difference is non-zero" is NOT a refutation: the symbolic reduction has documented false
//     negatives (Ferratica-eln7, -fvtm), so it is Inconclusive.
//   - VerdictInconclusive: the verifier could not decide (unsupported expression, undecided zero
//     test, structural cap, empty or unparsable input). Valid=false, as before: every caller that
//     declined such a record keeps declining it.
//   - VerdictSkipped: verification was intentionally not attempted. Valid=true (the legacy
//     spelling, so callers that accepted a skip keep accepting it) AND Skipped=true.
//   - VerdictRouteRecomputation: the candidate equals the text the package's OWN route produces for
//     the integrand, and real differentiation was inconclusive. Nothing about the candidate was
//     checked: a bug in the route would be reproduced and "confirmed". Valid=true (coverage is
//     unchanged), never Certifies(), and the outcome is labelled pending review.
//   - VerdictPendingReview: acceptPreExactCandidate step (4b) (Ferratica-6mvdk), the
//     VerificationResult.PendingReview flag.
//   - VerdictInstantiated: the candidate passed the exact check at the two FIXED parameter tuples of
//     instantiateParametersAndVerify (Ferratica-ngb1i). That is a sample, not a proof: an error
//     term D(G) - F that vanishes at both tuples (any affine form in two or more parameters that is
//     zero on the line through them, or (a-3)(a-101) in one) passes it. The record is Valid (the answer
//     keeps shipping, as it always did), never Certifies(), and the outcome is labelled pending review.
//     The exact field certificate of the shipped string (preExactExactFieldCertificate,
//     preExactTranscendentalFieldCertificate) is the only upgrade.
//   - VerdictNumericallyConsistent: a FINITE-DIFFERENCE SAMPLE agreed with the integrand
//     (Ferratica-x3lna): the real-axis rescue of numericRescueOrKeep, the dependent-trig block
//     of VerifyByDifferentiation, or the branch-safe numeric hang guards of preExactCandidateVerify.
//     The real-axis oracle draws x from (-2, 2) at a relative tolerance of 1e-4, so an error that is
//     small, or lives outside that window, passes it (1 against x+exp(100*(x-3)), or against
//     x+x/10^12); the hang guards use eight fixed complex points. It is a sample, never a proof, and
//     verifyAntiderivativeNumeric's own doc comment says a pass "is supporting evidence only". The
//     record is Valid (the answer keeps shipping, as it always did), never Certifies(), and the
//     outcome is labelled pending review. A DECISIVE disagreement is still VerdictRefuted. The Details
//     text never begins with "verified". The complex-AD certificates are a separate policy.
//
// VerdictInstantiated and VerdictNumericallyConsistent are the two SAMPLED verdicts
// (VerificationResult.Sampled, VerificationVerdict.isSample). They are kept SEPARATE because their
// provenance differs: the first is an EXACT check at two fixed points of the parameter space, the
// second a numeric check at points of the variable. A pair of instantiations of which at least one
// passed only by finite difference is NumericallyConsistent (the weaker evidence names the record).
// Every consumer treats them ALIKE, through Sampled(): both are Valid, AcceptsUnskipped, Unreviewed,
// never Certifies(), classified inconclusive by the pre-exact gate (which tries an exact field
// certificate first and ships the sample pending review last), not counted as inner evidence, and
// accepted by the RUBI comparison harness only through its one explicit policy (rubiCertifiedOrSampled).
// A deliberate difference between them is documented where it is made.
//
// Valid and Skipped stay for compatibility. They are set from the verdict by the constructors below
// (newVerified, newRefuted, newInconclusive, newSkipped, newRouteRecomputation, newInstantiated,
// newNumericallyConsistent, pendingReviewRecord),
// so a record built by a producer is consistent by construction; TestVerificationVerdictConstructors
// pins the table. A record built as a bare literal (Verdict unset) is classified from its flags by
// Kind, with the old decisive-refutation prefixes kept as the legacy spelling of Refuted.
//
// CALLERS. Nobody tests Valid, Skipped or IsSkipped directly any more. A caller names what it
// accepts by the method it calls:
//
//	Certifies()           Verified only. Use wherever the outcome is labelled verified.
//	Instantiated()        Instantiated only: the sampled two-tuple pass, for a harness that accepts it by policy.
//	NumericallyConsistent()  NumericallyConsistent only: the finite-difference sample pass, for a harness that
//	                      accepts it by an explicit policy.
//	Sampled()             Instantiated or NumericallyConsistent: the two sampled verdicts together. Use it
//	                      wherever a rule says "a sample, not a proof"; name one of the two only where their
//	                      provenance matters.
//	AcceptsUnskipped()    Verified, RouteRecomputation, PendingReview, Instantiated, NumericallyConsistent. The old
//	                      `Valid && !IsSkipped()`:
//	                      the answer ships, but if !Certifies() it must be labelled unverified
//	                      (successSemantics / Unreviewed).
//	AcceptsUncertified()  AcceptsUnskipped plus Skipped. The old bare `Valid`: an advisory gate that
//	                      ships on a skip. A caller using it must say so in a comment and must not
//	                      label its outcome verified.
//	Refuted()             Refuted only. For a gate that rejects only on a decisive refutation.

import (
	"strings"
	"unicode/utf8"

	"ferratica/ast"
	"ferratica/parser"
)

// VerificationVerdict is the typed outcome of a verification. The zero value, VerdictUnset, means the
// record was built without one; Kind then derives the verdict from the legacy flags.
type VerificationVerdict int

const (
	VerdictUnset VerificationVerdict = iota
	VerdictVerified
	VerdictRefuted
	VerdictInconclusive
	VerdictSkipped
	VerdictRouteRecomputation
	VerdictPendingReview
	VerdictInstantiated
	VerdictNumericallyConsistent
)

func (d VerificationVerdict) String() string {
	switch d {
	case VerdictVerified:
		return "verified"
	case VerdictRefuted:
		return "refuted"
	case VerdictInconclusive:
		return "inconclusive"
	case VerdictSkipped:
		return "skipped"
	case VerdictRouteRecomputation:
		return "route-recomputation"
	case VerdictPendingReview:
		return "pending-review"
	case VerdictInstantiated:
		return "instantiated"
	case VerdictNumericallyConsistent:
		return "numerically-consistent"
	default:
		return "unset"
	}
}

// legacyRefutationPrefixes are the Details prefixes that, on a record built without a verdict, spell a
// decisive refutation. Every producer in this package now sets VerdictRefuted itself; the prefixes
// remain only so that a literal record (a test, or an older helper) is classified as before.
//
//   - "rejected by real-axis numeric finite difference": a decisive smooth disagreement on R.
//   - "refuted:": a witness point on a component of the function algebra that occurs on C
//     (Schultz §7 Lemma 7.4, Corless-Jeffrey §7).
//   - "failed complex-AD verification": at least one evaluated point at relative error >= 1e-6 on a
//     principal-branch hypergeometric evaluation.
var legacyRefutationPrefixes = []string{
	"rejected by real-axis numeric finite difference",
	"refuted:",
	"failed complex-AD verification",
}

// Kind returns the typed verdict of v. A nil record is VerdictInconclusive: no record, nothing
// established. When Verdict is set it is authoritative; otherwise the verdict is derived from the
// legacy flags (PendingReview, Skipped, Valid, the legacy refutation prefixes).
func (v *VerificationResult) Kind() VerificationVerdict {
	if v == nil {
		return VerdictInconclusive
	}
	if v.Verdict != VerdictUnset {
		return v.Verdict
	}
	switch {
	case v.PendingReview:
		return VerdictPendingReview
	case v.Skipped:
		return VerdictSkipped
	case v.Valid:
		return VerdictVerified
	}
	details := strings.TrimSpace(v.Details)
	for _, prefix := range legacyRefutationPrefixes {
		if strings.HasPrefix(details, prefix) {
			return VerdictRefuted
		}
	}
	return VerdictInconclusive
}

// IsSkipped reports whether verification was intentionally not attempted. It reads the verdict only:
// the Details substring "skipped:" no longer makes a record a skip (that fallback existed for one
// producer that forgot to set Skipped, fixed in VerifyByDifferentiation's dependent-trig branch).
func (v *VerificationResult) IsSkipped() bool {
	return v != nil && v.Kind() == VerdictSkipped
}

// Certifies reports whether the record stands for a check, or a reviewed theorem certificate, that
// was actually passed. It is the one definition behind Certificate.Verified. A nil record certifies
// nothing, and neither does a skip, a pending-review acceptance, a route recomputation or a sample (an
// instantiation pass or a finite-difference pass, Sampled): Valid alone is not enough, because Valid is
// also the backward-compatible spelling of all of them.
func (v *VerificationResult) Certifies() bool {
	return v != nil && v.Kind() == VerdictVerified
}

// Refuted reports whether the record is a decisive witness against the candidate. Declining is not a
// proof: an Inconclusive or Skipped record is not Refuted, and a route may keep its candidate on it.
func (v *VerificationResult) Refuted() bool {
	return v != nil && v.Kind() == VerdictRefuted
}

// Unreviewed reports whether the record lets its answer ship although the candidate itself was not
// proved: a pending-review acceptance (Ferratica-6mvdk), a route recomputation, or a SAMPLE
// that is evidence but not a proof (Sampled: the two-tuple instantiation pass of Ferratica-ngb1i
// and the finite-difference pass of Ferratica-x3lna). The outcome is labelled
// IntegrationSemanticElementaryPendingReview and Certificate.Verified is false.
func (v *VerificationResult) Unreviewed() bool {
	if v == nil {
		return false
	}
	k := v.Kind()
	return k == VerdictPendingReview || k == VerdictRouteRecomputation || k.isSample()
}

// isSample reports whether the verdict is a SAMPLE: a pass at a finite set of points, evidence for the
// candidate and never a proof of it. These are VerdictInstantiated (two fixed parameter tuples,
// Ferratica-ngb1i) and VerdictNumericallyConsistent (finite-difference points,
// Ferratica-x3lna). Every rule that must treat a sample as a sample is written against this
// predicate, so a future third sampled verdict joins them all at once.
func (d VerificationVerdict) isSample() bool {
	return d == VerdictInstantiated || d == VerdictNumericallyConsistent
}

// sampleKind names, in a few words, what a sampled verdict sampled. It is the one place the reasons
// reported by the consumers of a sample (classifyPreExactVerification, acceptPreExactCandidate step
// (4c), innerOutcomeEvidence) take their wording from, so that the two samples read alike and differ
// only in provenance. The empty string is returned for a verdict that is not a sample.
func (d VerificationVerdict) sampleKind() string {
	switch d {
	case VerdictInstantiated:
		return "a sampled pass at two fixed parameter tuples"
	case VerdictNumericallyConsistent:
		return "a numeric finite-difference sample"
	}
	return ""
}

// Sampled reports whether the record is a sample (isSample): Instantiated or NumericallyConsistent. It
// is Valid and AcceptsUnskipped, so the answer ships, and it never Certifies(): the outcome is labelled
// pending review unless an exact field certificate of the shipped string upgrades it. Provenance stays
// in the typed verdict and in Details: Instantiated() and NumericallyConsistent() name one of the two.
func (v *VerificationResult) Sampled() bool {
	return v != nil && v.Kind().isSample()
}

// Instantiated reports whether the record is the sampled pass of instantiateParametersAndVerify: the
// candidate differentiated exactly to the integrand at the two fixed parameter tuples, and nowhere
// else was checked (Ferratica-ngb1i). It is evidence, not a certificate (Certifies() is
// false): an error term vanishing at both tuples passes it. A caller that treats a sample as a sample
// uses Sampled(); this names the provenance only.
func (v *VerificationResult) Instantiated() bool {
	return v != nil && v.Kind() == VerdictInstantiated
}

// NumericallyConsistent reports whether the record is a finite-difference sample that agreed with the
// integrand and nothing more (Ferratica-x3lna). It is evidence, not a certificate (Certifies()
// is false): the real-axis sampler draws x from (-2, 2) at a relative tolerance of 1e-4, so an error
// that is small or far from that window passes. A caller that treats a sample as a sample uses
// Sampled(); this names the provenance only. The RUBI comparison harness accepts both samples by the
// one documented policy of rubiCertifiedOrSampled; nothing that labels an outcome verified may.
func (v *VerificationResult) NumericallyConsistent() bool {
	return v != nil && v.Kind() == VerdictNumericallyConsistent
}

// AcceptsUnskipped reports whether the record is neither a skip nor a failure: Verified,
// RouteRecomputation, PendingReview, or a sample (Instantiated, NumericallyConsistent). This is the old
// `Valid && !IsSkipped()`. A caller that ships on it keeps shipping exactly what it shipped before the
// typed verdict; if the record does not Certify() the outcome must not be labelled verified (see
// Unreviewed, successSemantics).
func (v *VerificationResult) AcceptsUnskipped() bool {
	if v == nil {
		return false
	}
	k := v.Kind()
	switch k {
	case VerdictVerified, VerdictRouteRecomputation, VerdictPendingReview:
		return true
	}
	return k.isSample()
}

// AcceptsUncertified reports whether the record does not decline the candidate: AcceptsUnskipped, or
// a Skipped record. This is the old bare `Valid`. Only a Refuted or Inconclusive record declines.
// A caller that ships on it accepts an ADVISORY skip, must say so where it calls this, and must not
// label its outcome verified: use Certifies() for that.
func (v *VerificationResult) AcceptsUncertified() bool {
	return v.AcceptsUnskipped() || (v != nil && v.Kind() == VerdictSkipped)
}

// Record constructors. Each sets the legacy Valid and Skipped flags from the verdict, so the three
// can never disagree.

// newVerified is a record of a check that passed.
func newVerified(details string) *VerificationResult {
	return &VerificationResult{Valid: true, Verdict: VerdictVerified, Details: details}
}

// newRefuted is a record of a decisive refutation. Use it only for a witness, never for a symbolic
// non-zero (newInconclusive).
func newRefuted(err error, details string) *VerificationResult {
	return &VerificationResult{Valid: false, Verdict: VerdictRefuted, Error: err, Details: details}
}

// newInconclusive is a record of an inability to decide. Valid=false: it declines the candidate, as
// every such record always has.
func newInconclusive(err error, details string) *VerificationResult {
	return &VerificationResult{Valid: false, Verdict: VerdictInconclusive, Error: err, Details: details}
}

// newSkipped is a record of a verification that was intentionally not attempted. Valid=true is the
// backward-compatible spelling; Skipped=true and the verdict are authoritative.
func newSkipped(details string) *VerificationResult {
	return &VerificationResult{Valid: true, Skipped: true, Verdict: VerdictSkipped, Details: details}
}

// newRouteRecomputation is a record that the candidate equals the text of the package's own route and
// real differentiation could not check it. Valid=true keeps the answer shipping; it never Certifies().
func newRouteRecomputation(details string) *VerificationResult {
	return &VerificationResult{Valid: true, Verdict: VerdictRouteRecomputation, Details: details}
}

// newInstantiated is the record of a candidate that passed the exact check at the two fixed parameter
// tuples of instantiateParametersAndVerify and was checked nowhere else (Ferratica-ngb1i).
// Valid=true keeps the answer shipping; it never Certifies().
func newInstantiated(details string) *VerificationResult {
	return &VerificationResult{Valid: true, Verdict: VerdictInstantiated, Details: details}
}

// newNumericallyConsistent is the record of a candidate whose derivative agreed with the integrand at
// the real-axis finite-difference samples of verifyAntiderivativeNumericVerdict (or the fixed samples of
// numericTrigDifferenceVerify, or the complex samples of chebyshevResultNumericOutcome) and was checked
// nowhere else (Ferratica-x3lna). Valid=true keeps the answer shipping; it never Certifies().
// details must not begin with "verified": it says what was sampled and that it is not a certificate.
func newNumericallyConsistent(details string) *VerificationResult {
	return &VerificationResult{Valid: true, Verdict: VerdictNumericallyConsistent, Details: details}
}

// ---------------------------------------------------------------------------------------------------
// Advisory gates that reject only a refutation
// ---------------------------------------------------------------------------------------------------

// verifyAdvisoryCandidate is VerifyByDifferentiation as the advisory erf gates call it. It is a
// variable, assigned in init (VerifyByDifferentiation reaches those gates through the routes, so a
// package-level initializer would be an initialization cycle), so that a test can substitute a
// refuted, inconclusive or skipped verdict and watch the callers react.
var verifyAdvisoryCandidate func(integrand, candidate, variable string) *VerificationResult

func init() { verifyAdvisoryCandidate = VerifyByDifferentiation }

// verifyStructuredCandidate is VerifyByDifferentiation as the structured pre-exact candidate gates
// call it (preExactCandidateVerify, behind trySpecial, and tryStructuredStringFallbackOutcome). It is
// a variable, assigned in init for the same initialization-cycle reason as verifyAdvisoryCandidate,
// so that a test can hand those gates a route-recomputation, pending-review, skipped or refuted
// record and watch Certificate.Verified and the Semantics label follow it.
var verifyStructuredCandidate func(expr, candidate, variable string) *VerificationResult

func init() { verifyStructuredCandidate = VerifyByDifferentiation }

// advisoryCandidateRefuted reports whether VerifyByDifferentiation REFUTES the candidate. It is the
// gate of tryErfPhase4FallbackFromHyperexpResidual and trySSCErfDecisionFallback, whose candidates are
// built by an exact in-field construction and whose string verification is only advisory (it can fail
// to build a tower for an erf argument with an algebraic constant). They keep a candidate on an
// inconclusive or skipped record and reject only a decisive refutation. Both used to test
// `VerifyByDifferentiation(...) == nil`, which never fails, so a refuted candidate shipped
// (Ferratica-m3xp8).
func advisoryCandidateRefuted(integrand, candidate, variable string) bool {
	return verifyAdvisoryCandidate(integrand, candidate, variable).Refuted()
}

// ---------------------------------------------------------------------------------------------------
// Unsupported-syntax detection on the parsed AST
// ---------------------------------------------------------------------------------------------------

// verificationUnsupportedCalls are the callee names the symbolic verifier has no differential-field
// meaning for (real-variable sign function and the delta/omega families). They are matched EXACTLY on
// the callee of a parsed CallExpr. The previous substring markers "sgn(" and "sign(" also matched
// csgn(x) (the complex sign, a different function), mysign(x) and any name ending in those letters.
var verificationUnsupportedCalls = map[string]bool{
	"sgn":   true,
	"sign":  true,
	"delta": true,
	"dirac": true,
	"omega": true,
	"ω":     true,
}

// astHasUnsupportedVerificationCall reports whether e calls one of verificationUnsupportedCalls.
func astHasUnsupportedVerificationCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		if n.Callee != nil && verificationUnsupportedCalls[n.Callee.Name] {
			return true
		}
		for _, a := range n.Args {
			if astHasUnsupportedVerificationCall(a) {
				return true
			}
		}
	case *ast.UnaryExpr:
		if n != nil {
			return astHasUnsupportedVerificationCall(n.Expr)
		}
	case *ast.BinaryExpr:
		if n != nil {
			return astHasUnsupportedVerificationCall(n.Left) || astHasUnsupportedVerificationCall(n.Right)
		}
	}
	return false
}

// verificationDisplayNotationMarkers are the spellings of display notation that the parser cannot
// read: absolute-value bars, the rendered root sum Σ_{z: ...} and sum_{...}. They are consulted ONLY
// for a side that FAILED to parse. A side that parsed cannot contain them (the parser has no `|`
// operator and no `{`), so a marker can never misfire on an expression that has an AST.
var verificationDisplayNotationMarkers = []string{"|", "Σ_", "sum_{"}

func hasVerificationDisplayNotation(src string) bool {
	for _, marker := range verificationDisplayNotationMarkers {
		if strings.Contains(src, marker) {
			return true
		}
	}
	return false
}

// verificationSideUnsupported reports whether one side of a verification (its source text, its AST
// when it parsed, and whether the parse failed) is syntax the verifier does not support: a
// verificationUnsupportedCalls call in the AST, or display notation the parser cannot read.
func verificationSideUnsupported(src string, parsed ast.Expr, parseFailed bool) bool {
	if parseFailed || parsed == nil {
		return hasVerificationDisplayNotation(src)
	}
	return astHasUnsupportedVerificationCall(parsed)
}

// containsUnsupportedVerificationSyntax reports whether the expression text is syntax the verifier
// does not support. It parses src and decides on the AST (see verificationSideUnsupported).
func containsUnsupportedVerificationSyntax(src string) bool {
	parsed, errs := parser.Parse(src)
	return verificationSideUnsupported(src, parsed, len(errs) > 0)
}

// ---------------------------------------------------------------------------------------------------
// Complexity guard
// ---------------------------------------------------------------------------------------------------

// verificationVariablePowerCount counts the powers `variable ^ ...` in the expression text: occurrences
// of the integration variable as a whole identifier (not the tail of a longer name such as max or
// exp_x) immediately followed, up to spaces, by '^'. The complexity guard used to count the literal
// "x^", which is the wrong variable for every integration in t, u, z, ... and also matched the tail
// of any identifier ending in x.
func verificationVariablePowerCount(expr, variable string) int {
	if variable == "" {
		return 0
	}
	count := 0
	for start := 0; ; {
		i := strings.Index(expr[start:], variable)
		if i < 0 {
			return count
		}
		i += start
		end := i + len(variable)
		start = end
		if i > 0 && verificationIdentRuneBefore(expr, i) {
			continue
		}
		if end < len(expr) && verificationIdentRuneAt(expr, end) {
			continue
		}
		j := end
		for j < len(expr) && expr[j] == ' ' {
			j++
		}
		if j < len(expr) && expr[j] == '^' {
			count++
		}
	}
}

// verificationIdentRuneBefore reports whether the rune ending at byte offset i is part of an
// identifier (letter, digit, underscore, or any non-ASCII letter such as a Greek name).
func verificationIdentRuneBefore(s string, i int) bool {
	r, size := utf8.DecodeLastRuneInString(s[:i])
	return size > 0 && verificationIsIdentRune(r)
}

func verificationIdentRuneAt(s string, i int) bool {
	r, size := utf8.DecodeRuneInString(s[i:])
	return size > 0 && verificationIsIdentRune(r)
}

func verificationIsIdentRune(r rune) bool {
	return r == '_' || (r >= '0' && r <= '9') || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || r > 127
}

// CoreCertificateDetail opens the record of an answer the algebraic core verified itself, by exact
// differentiation in its function field (IntegrationResult.CertifiedInFunctionField).
const CoreCertificateDetail = "verified exactly by the algebraic core"
