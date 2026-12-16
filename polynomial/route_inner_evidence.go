package polynomial

// Evidence from INNER integrations (Ferratica-23vv).
//
// A recursive pre-exact route reduces its integrand to an image (a substitution, a pullback, a
// rationalization), integrates the image with an inner integration, and maps the answer back. The
// outer route is exactly as sound as the inner answer: a transport of an unverified formula is an
// unverified formula. These helpers are the single place that says what counts as evidence from an
// inner call, so that no route accepts an inconclusive one:
//
//   - an inner IntegrationOutcome counts only when its Status is Success AND its certificate
//     carries a record that AcceptsUnskipped (a genuine verification, or a theorem certificate
//     issued by the acceptance gate -- never a bare Verified=true, never a skip; a record that
//     ships unchecked, Unreviewed, is accepted as before and the label propagates, see
//     outcomeIsPendingReview) -- EXCEPT a SAMPLE (VerificationResult.Sampled: the two-tuple
//     instantiation pass, VerdictInstantiated, Ferratica-ngb1i, or the numeric
//     finite-difference pass, VerdictNumericallyConsistent, Ferratica-x3lna, treated alike):
//     several outer routes turn inner evidence into an "exact transformation ... certified inner
//     verification" record, and a pass at a few parameter tuples or abscissae is not a certificate of
//     anything, so it is evidence only when the exact field certificate of the (image, inner answer)
//     pair below holds;
//   - an inner exact-core result (polynomial.Integrate) counts only when the in-field differentiation
//     check VerifyIntegrationResult ran and passed, in the working field the integrator reports.
//
// Anything else is INCONCLUSIVE and the outer route declines: a decline is "not handled", never a
// verdict about the integral.

import (
	"fmt"
	"os"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
)

// reportInnerEvidenceDecline prints, under BL_PREEXACT_DECISIONS=1, why a recursive route declined an
// inner result (the triage list for routes whose inner integrations cannot be certified).
func reportInnerEvidenceDecline(route, why, image string) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "inner-evidence-decline route=%s why=%q image=%q\n", route, why, image)
	}
}

// innerOutcomeEvidence reports whether an inner IntegrationOutcome is acceptable evidence for an
// outer route, with a one-line description of the evidence (or of why there is none).
func innerOutcomeEvidence(o *IntegrationOutcome) (ok bool, evidence string) {
	if o == nil {
		return false, "no inner outcome"
	}
	if o.Status != IntegrationStatusSuccess {
		return false, fmt.Sprintf("inner integration status is %s, not success", o.Status)
	}
	if strings.TrimSpace(o.Formatted) == "" || isNonElementaryOutputString(o.Formatted) {
		return false, "inner integration produced no formula"
	}
	if o.Certificate == nil || o.Certificate.Verification == nil {
		return false, "inner integration carries no verification record"
	}
	v := o.Certificate.Verification
	if v.Sampled() {
		// A sample is not inner evidence: innerOutcomeEvidenceFor goes on to try the exact field
		// certificate of the (image, inner answer) pair, which is (Ferratica-ngb1i,
		// Ferratica-x3lna).
		return false, "inner verification is " + v.Kind().sampleKind() + ", not a certificate"
	}
	if !v.AcceptsUnskipped() {
		return false, "inner verification is " + describeVerificationState(v)
	}
	return true, fmt.Sprintf("inner %s/%s: %s", o.Certificate.Engine, o.Certificate.Method, sanitizePreExactText(v.Details))
}

// innerOutcomeEvidenceFor is innerOutcomeEvidence with one more admissible record: when the inner
// outcome is a Success whose own verification was skipped or absent (the hang guards skip a parametric
// image's in-field check, bead y1od), the pair (image, inner answer) may still be CERTIFIED exactly by
// this gate's field certificates (preExactExactFieldCertificate for a radical image,
// preExactTranscendentalFieldCertificate for a radical-free one), which build both sides from their
// raw parse trees and decide D(answer) = image by CertifyZeroInField. That is a verification of the
// shipped inner string, not a sample; a refuted or merely unevaluated one is not.
func innerOutcomeEvidenceFor(image, variable string, o *IntegrationOutcome) (ok bool, evidence string) {
	if ok, evidence = innerOutcomeEvidence(o); ok {
		return true, evidence
	}
	if o == nil || o.Status != IntegrationStatusSuccess {
		return false, evidence
	}
	formatted := strings.TrimSpace(o.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) {
		return false, evidence
	}
	if cert, certOK := preExactExactFieldCertificate(image, formatted, variable); certOK {
		return true, "inner answer certified exactly: " + sanitizePreExactText(cert.Details)
	}
	if cert, certOK := preExactTranscendentalFieldCertificate(image, formatted, variable); certOK {
		return true, "inner answer certified exactly: " + sanitizePreExactText(cert.Details)
	}
	return false, evidence
}

// innerOutcomeEvidenceOrPending is innerOutcomeEvidenceFor plus the PENDING-REVIEW relaxation of the
// strict rule for the routes named in pendingReviewInnerEvidenceRoutes (CLAUDE.md section 7 override,
// Ferratica-4wco, documented at that map): an inner outcome that printed a formula is accepted
// as before 23vv even when its record is skipped or its status is not Success. It is NEVER accepted
// when the inner outcome is the no-answer sentinel, a refutation veto, or carries a refuted record;
// the outer refuter (acceptPreExactCandidate) and the final-answer veto still apply to the string the
// route ships.
func innerOutcomeEvidenceOrPending(route, image, variable string, o *IntegrationOutcome) (ok bool, evidence string) {
	if ok, evidence = innerOutcomeEvidenceFor(image, variable, o); ok {
		return true, evidence
	}
	bead, pending := pendingReviewInnerEvidenceRoutes[route]
	if !pending || o == nil {
		return false, evidence
	}
	formatted := strings.TrimSpace(o.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || strings.Contains(strings.ToLower(formatted), "non-elementary") {
		return false, evidence
	}
	if o.Certificate != nil {
		if o.Certificate.Engine == "refutation-veto" {
			return false, evidence
		}
		// Any decisive refutation (the typed verdict), not only a component witness spelled "refuted:".
		if o.Certificate.Verification.Refuted() {
			return false, evidence
		}
	}
	return true, "legacy inner formula accepted pending review (" + bead + "): " + evidence
}

func describeVerificationState(v *VerificationResult) string {
	switch {
	case v == nil:
		return "absent"
	case v.IsSkipped():
		return "skipped"
	case !v.AcceptsUncertified():
		return "not valid"
	}
	return "valid"
}

// innerIntegrateExprFn is the inner integration entry point of the recursive routes; a variable so
// that a test can substitute an unverified or failing inner result and watch the outer route
// decline.
var innerIntegrateExprFn func(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error)

// Assigned in init, not in the declaration: IntegrateExpr reaches the recursive routes, which reach
// this variable (a package initialization cycle otherwise).
func init() {
	innerIntegrateExprFn = IntegrateExpr
	innerOutcomeFuncName = runtime.FuncForPC(reflect.ValueOf(integrateInnerOutcomeWith).Pointer()).Name()
}

// integrateInnerOutcome runs an inner integration of an image integrand and returns the OUTCOME,
// not a string. params are the declared parameters; the options are those of a top-level
// IntegrateString request, so that the inner call is itself gated, vetoed and verified exactly like
// a user's request.
func integrateInnerOutcome(expr, variable string, params []string) (*IntegrationOutcome, error) {
	return integrateInnerOutcomeWith(expr, variable, params, nil)
}

// innerOutcomeRescueLevels is how many levels of images run the post-failure chain
// (Ferratica-sb2wq). The image of an image is a nested request (nestedWork): the last-resort
// rescues do not run again inside every image of every image, which made RUBI 5.5
// (d+e*x^2)^(3/2)*(a+b*asec(c*x))/x^3 run for 36 minutes (1.5 h in the serial batch) and 4.7.6
// sin(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2) for over 30 minutes, where the answer comes from the
// first level (20 s). A nested request still runs the exact core and the pre-exact routes; a decline
// there is "not handled", never a verdict.
//
// An additive split of the SAME integrand (integrateInnerSplitOutcome: the imaginary-unit conjugate
// split, the exp-carrier split) is not a new image: its pieces stay at the caller's level.
// sqrt(a+i*a*sinh(e+f*x))/x^2 is answered by the hyperbolic collapse, the conjugate split of its
// image, and the exp-carrier split of each part.
const innerOutcomeRescueLevels = 1

// integrateInnerOutcomeWith is integrateInnerOutcome with a route's adjustment of the inner options
// (nil for none). The inner request is one level below the caller's.
func integrateInnerOutcomeWith(expr, variable string, params []string, adjust func(*IntegrateOptions)) (*IntegrationOutcome, error) {
	// The caller's level is the number of image frames below this one.
	level := routeFramesOnStack(innerOutcomeFuncName) - 1
	return integrateInnerAtLevel(expr, variable, params, adjust, level+1)
}

// inheritRequestLimits is the adjustment (integrateInnerOutcomeWith) that makes the inner request
// a STAGE of parent's request rather than a fresh one (Ferratica-5aztz, Codex P2). A fresh
// IntegrateOptions has no deadline and its own routeWork, so an outer IntegrateOptions.TimeLimit
// did not bound the inner pipeline and the outer structural work budget did not see it. The inner
// request keeps the parent's ABSOLUTE deadline (IntegrateOptions.deadlineNano: the window is not
// restarted, as `TimeLimit: opts.TimeLimit` would) and runs on the parent's routeWork, so its
// sub-integrations, node counts and memos are charged to the one request.
//
// A nil parent (a caller that holds no request) leaves the inner request as before: unbounded and
// on a work budget of its own. The deadline is cooperative like every IntegrateOptions.TimeLimit:
// the inner stages check it at their boundaries, a single exact operation is not interrupted.
func inheritRequestLimits(parent *IntegrateOptions) func(*IntegrateOptions) {
	if parent == nil {
		return nil
	}
	return func(inner *IntegrateOptions) {
		inner.deadlineNano = parent.deadlineNano
		inner.routeWork = parent.routeWorkContext()
	}
}

// postFailureSharesCoreMemo switches shareAlgebraicCoreMemo (Ferratica-i6r87); the tests
// compare a request with the memo shared and with fully fresh inner requests. Both answer alike.
var postFailureSharesCoreMemo = true

// shareAlgebraicCoreMemo makes an inner request share the parent's algebraic-core memo and nothing
// else (Ferratica-i6r87): its route work is fresh (its own structural budget, refutation
// record and string memos) and it inherits no deadline. It is for the post-failure routes, which run
// after the parent request has failed: the parent's budget is spent by then, and inheriting it
// (inheritRequestLimits) would starve the rescue, while the memo only saves repeating an exact-core
// run whose outcome is a function of its key (algebraic_core_memo.go). So the inner request answers
// exactly what a fresh request would; it only skips identical integrator runs the parent or an
// earlier piece already made. A nil parent gives nil: a fresh request.
func shareAlgebraicCoreMemo(parent *IntegrateOptions) func(*IntegrateOptions) {
	if parent == nil || !postFailureSharesCoreMemo {
		return nil
	}
	memo := parent.routeWorkContext().coreMemo()
	return func(inner *IntegrateOptions) {
		inner.routeWork = &integrationRouteWork{core: memo}
	}
}

// shareCoreMemoWithinDeadline is shareAlgebraicCoreMemo for a last-resort route that must not outlive a request with
// a TimeLimit: the inner request keeps the parent's ABSOLUTE deadline as well. A request without a TimeLimit has no
// deadline, and the two adjustments are then the same.
func shareCoreMemoWithinDeadline(parent *IntegrateOptions) func(*IntegrateOptions) {
	share := shareAlgebraicCoreMemo(parent)
	return func(inner *IntegrateOptions) {
		if share != nil {
			share(inner)
		}
		if parent != nil {
			inner.deadlineNano = parent.deadlineNano
		}
	}
}

// requestRoute is a pre-exact substitution route that sends inner integrals and is told which
// request it is a stage of. parent nil means "no request": the inner integrals run as fresh
// requests, as integrateInnerOutcome does.
type requestRoute func(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool)

// withParentRequest binds a requestRoute to the parent request, giving the signature of the
// pre-exact substitution-route table (tryStructuredPreExactOutcome). Its inner integrals then run as
// stages of that request (inheritRequestLimits) and share its algebraic-core memo, so an image that
// one route already sent to the exact core is not integrated again by the next (Ferratica-
// yb5nk: on RUBI 4.3.1.2 rows 229-231 a request made 32 integrator runs for 21 distinct inputs).
func withParentRequest(route requestRoute, parent *IntegrateOptions) func(ast.Expr, string, *bool) (string, bool) {
	return func(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
		return route(expr, variable, exactProof, parent)
	}
}

// requestOfWork is the parent request of a caller that holds only a structural work budget (the
// trig-carrier routes pass a *integrationRouteWork and no deadline): the inner request shares that
// work and stays unbounded in time. nil work gives nil: no request.
func requestOfWork(work *integrationRouteWork) *IntegrateOptions {
	if work == nil {
		return nil
	}
	return &IntegrateOptions{routeWork: work}
}

// integrateInnerSplitOutcome integrates one piece of an additive split of the caller's own
// integrand: the piece stays at the caller's level (innerOutcomeRescueLevels).
func integrateInnerSplitOutcome(expr, variable string, params []string) (*IntegrationOutcome, error) {
	return integrateInnerSplitOutcomeWith(expr, variable, params, nil)
}

// integrateInnerSplitOutcomeWith is integrateInnerSplitOutcome with an adjustment of the piece's
// options; inheritRequestLimits(parent) makes the piece a stage of the parent request.
func integrateInnerSplitOutcomeWith(expr, variable string, params []string, adjust func(*IntegrateOptions)) (*IntegrationOutcome, error) {
	return integrateInnerAtLevel(expr, variable, params, adjust, routeFramesOnStack(innerOutcomeFuncName))
}

func integrateInnerAtLevel(expr, variable string, params []string, adjust func(*IntegrateOptions), level int) (*IntegrationOutcome, error) {
	opts := &IntegrateOptions{
		Params:          append([]string(nil), params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
		nestedWork:      level > innerOutcomeRescueLevels,
	}
	if adjust != nil {
		adjust(opts)
	}
	return innerIntegrateExprFn(expr, variable, opts)
}

// innerOutcomeFuncName is the runtime name of integrateInnerOutcomeWith, resolved in init from the
// function itself so a rename cannot silently disable the nesting count.
var innerOutcomeFuncName string

// innerCoreResultEvidence reports whether a result of the exact core (Integrate) on (fNum/fDen) in
// field is verified: the in-field differentiation check must run and pass. It is checked against the
// integrand the integrator actually worked on when a preprocessing phase rewrote dependent generators
// (IntegrationResult.WorkingNum), and a check the verification guard would SKIP is not evidence.
func innerCoreResultEvidence(result *IntegrationResult, fNum, fDen *PolyOverField, field *DifferentialField) (bool, string) {
	if result == nil || !result.IsElementary || field == nil {
		return false, "no elementary inner result"
	}
	if skip, reason := shouldSkipStringResultVerification(result, field); skip {
		return false, "in-field verification skipped (" + sanitizePreExactText(reason) + ")"
	}
	vNum, vDen, vField := fNum, fDen, field
	if result.WorkingNum != nil && result.WorkingDen != nil && result.WorkingField != nil {
		vNum, vDen, vField = result.WorkingNum, result.WorkingDen, result.WorkingField
	}
	ver := verifyInnerCoreResult(result, vNum, vDen, vField)
	if !ver.AcceptsUnskipped() {
		return false, "in-field verification " + describeVerificationState(ver)
	}
	return true, "in-field differentiation check passed: " + sanitizePreExactText(ver.Details)
}

// verifyInnerCoreResult is the in-field check; a variable so tests can force an unverifiable result.
var verifyInnerCoreResult = func(result *IntegrationResult, fNum, fDen *PolyOverField, field *DifferentialField) *VerificationResult {
	return VerifyIntegrationResult(result, fNum, fDen, field, verificationOptionsForStringResult(result))
}
