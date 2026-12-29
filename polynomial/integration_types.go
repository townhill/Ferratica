package polynomial

import (
	"errors"
	"time"
)

// errIntegrationTimeLimit reports a cooperative abort of a bounded integration request
// (IntegrateOptions.TimeLimit): no verdict was reached before the deadline. It is an
// abort signal, never a mathematical claim — callers must not treat it as
// "non-elementary".
var errIntegrationTimeLimit = errors.New("integration time limit exceeded")

// integrationDeadlinePassed reports whether an explicit absolute deadline has passed;
// the zero time means unbounded.
func integrationDeadlinePassed(deadline time.Time) bool {
	return !deadline.IsZero() && time.Now().After(deadline)
}

type IntegrationStatus string

const (
	IntegrationStatusSuccess       IntegrationStatus = "success"
	IntegrationStatusNonElementary IntegrationStatus = "non_elementary"
	IntegrationStatusPartial       IntegrationStatus = "partial"
	IntegrationStatusUnsupported   IntegrationStatus = "unsupported"
	IntegrationStatusTimeout       IntegrationStatus = "timeout"
)

type IntegrationSemanticStatus string

const (
	IntegrationSemanticProvedElementary IntegrationSemanticStatus = "proved_elementary"
	// IntegrationSemanticElementaryPendingReview labels a Success outcome whose answer shipped on
	// an unreviewed route's own theorem text while every check was inconclusive (step (4b) of
	// acceptPreExactCandidate, Ferratica-4wco / -6mvdk): the formula is printed exactly as
	// before, but nothing verified it, so it is not proved_elementary. Certificate.Verified is false.
	IntegrationSemanticElementaryPendingReview IntegrationSemanticStatus = "elementary_pending_review"
	// IntegrationSemanticSpecialFunctionPendingReview is the same for an answer written with a special
	// function (Ferratica-ksb37): it claims nothing about elementarity, and the branch-aware
	// complex-AD check that would make it certified_special_function was inconclusive.
	IntegrationSemanticSpecialFunctionPendingReview IntegrationSemanticStatus = "special_function_pending_review"
	IntegrationSemanticCertifiedSpecialFunction     IntegrationSemanticStatus = "certified_special_function"
	IntegrationSemanticCertifiedAbelianIntegral     IntegrationSemanticStatus = "certified_abelian_integral"
	IntegrationSemanticProvedNonElementary          IntegrationSemanticStatus = "proved_non_elementary"
	IntegrationSemanticPartialResidual              IntegrationSemanticStatus = "partial_residual"
	IntegrationSemanticUnsupportedSpecialFunction   IntegrationSemanticStatus = "unsupported_special_function"
	IntegrationSemanticUnsupported                  IntegrationSemanticStatus = "unsupported"
)

type IntegrateOptions struct {
	Params              []string
	AllowSplit          bool
	AllowHeuristics     bool
	CollectTrace        bool
	Verify              bool
	VerificationOptions *VerificationOptions
	DisplayMode         AlgebraicLogDisplayMode
	// TimeLimit, when positive, bounds the whole integration request COOPERATIVELY:
	// IntegrateExpr resolves it to an absolute deadline at entry and the route cascade
	// checks it at stage boundaries (pre-exact candidate walk, exact core, heuristic
	// string cascade and its recursive re-entries), returning
	// errIntegrationTimeLimit once expired. Zero (the default, and every existing
	// caller) means no user-requested elapsed-time limit. Internal route selection never
	// consults this clock: it is governed by deterministic structural work instead. A
	// single exact operation is not interrupted mid-run, so callers needing a hard outer
	// deadline must still isolate the process (Ferratica-92v2, v154).
	TimeLimit time.Duration

	// deadlineNano is the resolved absolute deadline (UnixNano) for TimeLimit; set once
	// by resolveIntegrationDeadline at IntegrateExpr entry so nested stages measure the
	// SAME window rather than restarting the clock.
	deadlineNano int64

	// routeWork is shared by recursive heuristic sub-integrations. It is deliberately
	// request-local: package-global depth or work state makes concurrent integrations
	// influence one another.
	routeWork  *integrationRouteWork
	nestedWork bool
	// ellipticExhaust remembers the trig-elliptic decompositions that exhausted the work limit in this
	// request, so that the same decomposition is not run to exhaustion again
	// (integrate_trig_elliptic_exhaust_memo.go). Request-local, like routeWork.
	ellipticExhaust *ellipticExhaustMemo
	// eulerAlias is the alias (ee) under which a declared parameter e is integrated
	// (reserved_symbol_names.go), "" otherwise. The caller receives the answer with e restored,
	// which the numeric evaluators read as Euler's number, and an answer that the certificate no
	// longer confirms there is withheld (recertifyRenamedSpecialFunction); a route with several
	// readings checks its candidate against that text too (trigLinearChartFallbackOutcome).
	eulerAlias string
	// steps is the step recorder of a steps-mode derivation run (Ferratica-6ebwt). Only
	// the derivation run sets it; the exact core then hands it to the integration field and
	// attaches the finished Derivation to the outcome.
	steps *stepRecorder
	// Faithful makes the exact core follow the book's algorithms, skipping its own shortcuts (a
	// hyperbolic formula table, trig pattern matches, a hard-coded ∫x/(x^4+1), the CRT pre-split
	// of the rational case). Steps mode sets it for its derivation run only (spec §4.1,
	// Ferratica-l49qj); the shipped run never does.
	Faithful bool
	// affineDescentImage marks the request as the image of a parameter affine descent
	// (integrate_parameter_affine_descent.go), which then does not run on it again: the image is
	// an isomorphic problem, and descending it re-descends without end (Ferratica-cetwy).
	affineDescentImage bool
	// skipConjugateSplit marks the image of an integer-power hyperbolic collapse
	// (integrate_hyperbolic_radical_collapse.go): a + i*a*sinh(u) rewritten as a*(cosh(u/2)+i*sinh(u/2))^2
	// with no radical. The imaginary-unit conjugate split does not run on it: the top-level chain splits
	// the original integrand, which is rational in i, and the half-angle form is far larger
	// (1/((c+d*x)*(a+i*a*sinh(e+f*x))^2) spent 29 minutes there, Ferratica-sb2wq).
	skipConjugateSplit bool
	// known is what an outer request's core found out about this very integrand in another spelling
	// (core_finding.go), nil for none.
	known *knownFinding
}

func (o *IntegrateOptions) routeWorkContext() *integrationRouteWork {
	if o.routeWork == nil {
		o.routeWork = newIntegrationRouteWork()
	}
	return o.routeWork
}

// resolveIntegrationDeadline converts a positive TimeLimit into an absolute deadline once
// per request. Idempotent: nested IntegrateExpr entries with the same options keep the
// original window. The recursive integrations of the request's routes get it through its route work.
func (o *IntegrateOptions) resolveIntegrationDeadline() {
	if o == nil {
		return
	}
	if o.TimeLimit > 0 && o.deadlineNano == 0 {
		o.deadlineNano = time.Now().Add(o.TimeLimit).UnixNano()
	}
	if o.deadlineNano != 0 {
		o.routeWorkContext().keepDeadline(o.deadlineNano)
	}
}

// integrationDeadline returns the resolved absolute deadline, or the zero time when the
// request is unbounded.
func (o *IntegrateOptions) integrationDeadline() time.Time {
	if o == nil || o.deadlineNano == 0 {
		return time.Time{}
	}
	return time.Unix(0, o.deadlineNano)
}

// isNestedIntegrationRequest reports whether this request is a recursive structural
// sub-integration or an explicitly TimeLimit-bounded worker rather than a top-level request.
// Last-resort rescue fallbacks
// run only at the top level: letting every recursive sub-integral retry the whole rescue
// chain multiplied route runtimes (observed: the quartic-root-sine-field carrier corpus
// case doubled from 24s to 48s) without adding coverage — the top-level chain sees the
// original integrand anyway.
func (o *IntegrateOptions) isNestedIntegrationRequest() bool {
	return o != nil && (o.deadlineNano != 0 || o.nestedWork)
}

// integrationDeadlineExpired reports whether the request's cooperative deadline has passed.
// Always false for unbounded requests.
func (o *IntegrateOptions) integrationDeadlineExpired() bool {
	return o != nil && o.deadlineNano != 0 && time.Now().UnixNano() > o.deadlineNano
}

type IntegrationAssumption struct {
	Kind string
	Text string
}

type FieldExtensionInfo struct {
	Type    string
	Var     string
	Operand string
	Deriv   string
}

type IntegrationResidual struct {
	Expr     string
	Variable string
	Reason   string
}

type IntegrationCertificate struct {
	Engine       string
	Method       string
	Verified     bool
	Verification *VerificationResult
	Reason       string
	TraceEntries int
}

type IntegrationTraceEventType string

const (
	IntegrationTraceSectionStart IntegrationTraceEventType = "section_start"
	IntegrationTraceSectionEnd   IntegrationTraceEventType = "section_end"
	IntegrationTraceStep         IntegrationTraceEventType = "step"
	IntegrationTraceProgress     IntegrationTraceEventType = "progress"
)

type IntegrationTraceEntry struct {
	Type        IntegrationTraceEventType
	Title       string
	Description string
	Formula     string
	Message     string
	Depth       int
	Path        []string
}

type IntegrationOutcome struct {
	Expr      string
	Variable  string
	Status    IntegrationStatus
	Semantics IntegrationSemanticStatus
	Formatted string

	ExactResult    *IntegrationResult
	Certificate    *IntegrationCertificate
	Trace          []IntegrationTraceEntry
	Assumptions    []IntegrationAssumption
	Extensions     []FieldExtensionInfo
	Residuals      []IntegrationResidual
	UsedHeuristics bool
	// Derivation is the steps-mode record of a derivation run (derivation.go); nil otherwise.
	Derivation *Derivation
	// finding is what the exact core found out about Expr (core_finding.go).
	finding coreFinding
}

func DefaultIntegrateOptions() *IntegrateOptions {
	return &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		CollectTrace:    true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	}
}
