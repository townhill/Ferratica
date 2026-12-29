package polynomial

import (
	"fmt"
	"strings"
)

// Tracer is an interface for capturing integration steps for educational purposes.
// Implementations can log, store, or display the steps as the algorithm proceeds.
type Tracer interface {
	// AddStep records a single computation step.
	AddStep(title, description, formula string)

	// PushSection starts a new hierarchical section.
	PushSection(title string)

	// PopSection ends the current section.
	PopSection()

	// SetIntegrationVar updates the current integration variable being used.
	SetIntegrationVar(v string)

	// GetIntegrationVar returns the current integration variable.
	GetIntegrationVar() string

	// Progress emits a progress update during long-running operations.
	// This is useful for providing feedback to the user during expensive computations.
	Progress(message string)
}

// NoOpTracer is a tracer that does nothing (for production use).
type NoOpTracer struct{}

func (NoOpTracer) AddStep(title, description, formula string) {}
func (NoOpTracer) PushSection(title string)                   {}
func (NoOpTracer) PopSection()                                {}
func (NoOpTracer) SetIntegrationVar(v string)                 {}
func (NoOpTracer) GetIntegrationVar() string                  { return "x" }
func (NoOpTracer) Progress(message string)                    {}

// fanoutTracer preserves the public tracer contract while an internal tracer
// records structured proof metadata.  It is intentionally small and synchronous:
// all integration tracing already occurs on the caller's goroutine.
type fanoutTracer struct {
	tracers []Tracer
}

func newFanoutTracer(tracers ...Tracer) *fanoutTracer {
	filtered := make([]Tracer, 0, len(tracers))
	for _, tracer := range tracers {
		if tracer != nil {
			filtered = append(filtered, tracer)
		}
	}
	return &fanoutTracer{tracers: filtered}
}

func (t *fanoutTracer) AddStep(title, description, formula string) {
	for _, tracer := range t.tracers {
		tracer.AddStep(title, description, formula)
	}
}

func (t *fanoutTracer) PushSection(title string) {
	for _, tracer := range t.tracers {
		tracer.PushSection(title)
	}
}

func (t *fanoutTracer) PopSection() {
	for _, tracer := range t.tracers {
		tracer.PopSection()
	}
}

func (t *fanoutTracer) SetIntegrationVar(variable string) {
	for _, tracer := range t.tracers {
		tracer.SetIntegrationVar(variable)
	}
}

func (t *fanoutTracer) GetIntegrationVar() string {
	for _, tracer := range t.tracers {
		if variable := tracer.GetIntegrationVar(); variable != "" {
			return variable
		}
	}
	return "x"
}

func (t *fanoutTracer) Progress(message string) {
	for _, tracer := range t.tracers {
		tracer.Progress(message)
	}
}

func (t *fanoutTracer) RecordExactHeuristicCertificate(method, reason string) {
	for _, tracer := range t.tracers {
		if recorder, ok := tracer.(interface {
			RecordExactHeuristicCertificate(method, reason string)
		}); ok {
			recorder.RecordExactHeuristicCertificate(method, reason)
		}
	}
}

func (t *fanoutTracer) richConsoleTracer() *RichConsoleTracer {
	for _, tracer := range t.tracers {
		if rich, ok := tracer.(*RichConsoleTracer); ok {
			return rich
		}
	}
	return nil
}

// TracerContext stores the current integration context for nested calls.
type TracerContext struct {
	IntegrationVar string // Current variable of integration (x, t, y)
	Field          string // Current field description
	Reason         string // Why we entered this context
}

// RichConsoleTracer prints detailed, educational trace output to stdout.
// It produces textbook-style explanations with numbered sections.
type RichConsoleTracer struct {
	sectionNum     int
	sectionStack   []string
	stepID         int             // Monotonically increasing step ID
	integrationVar string          // Current integration variable
	contextStack   []TracerContext // For nested integration contexts

	// resultDeferDepth > 0 while IntegrateExpr is deciding the final outcome. PrintResult then
	// only records that a result section was requested, and endResultDeferral prints it once with
	// the FINAL answer, so a candidate that a later verification rejects is never labelled
	// "Elementary antiderivative found" (Ferratica-0y53q.1).
	resultDeferDepth   int
	deferredResultExpr string
	deferredResultVar  string
	deferredResultSeen bool

	// requestExpr and requestVar are the integrand and variable of the public request whose
	// outermost deferral is open (requestOpen). The header is printed for the request when the
	// deferral opens, and the result section is printed for the request when it closes, so an
	// inner call on a transformed integrand (a substitution image) can neither title the trace
	// nor label the final answer with the image: exp(sqrt(x)) used to end with
	// "∫ exp(x)*2*x dx = 2*(sqrt(x) - 1)*exp(sqrt(x))" (steps-mode spec F7,
	// Ferratica-ducgu).
	requestExpr string
	requestVar  string
	requestOpen bool
	// requestSections is sectionNum when the request opened, and requestSummary the route summary
	// of the request's own outcome (noteRequestOutcome). The summary is printed only when nothing
	// was traced for the request: many routes return without touching the tracer, which left a
	// trace with no word on what produced the answer (steps-mode spec F8).
	requestSections int
	requestSummary  []traceSummaryStep

	// debug selects trace=debug: progress lines and pipeline stages that changed nothing are
	// printed only at this level (spec F9).
	debug bool
}

// richConsoleTracerFrom returns the RichConsoleTracer behind tracers[0], if any.
func richConsoleTracerFrom(tracers ...Tracer) *RichConsoleTracer {
	if len(tracers) == 0 || tracers[0] == nil {
		return nil
	}
	if rich, ok := tracers[0].(*RichConsoleTracer); ok {
		return rich
	}
	if provider, ok := tracers[0].(interface {
		richConsoleTracer() *RichConsoleTracer
	}); ok {
		return provider.richConsoleTracer()
	}
	return nil
}

// beginResultDeferral starts (or nests) a region in which PrintResult is deferred. The outermost
// region is the public request for expr: its header is printed now, once.
func (t *RichConsoleTracer) beginResultDeferral(expr, variable string) {
	if t == nil {
		return
	}
	if t.resultDeferDepth == 0 {
		t.deferredResultSeen = false
		t.deferredResultExpr = ""
		t.deferredResultVar = ""
		t.requestExpr = strings.TrimSpace(expr)
		t.requestVar = variable
		t.requestOpen = true
		t.requestSummary = nil
		t.printHeaderNow(expr, variable)
		t.requestSections = t.sectionNum
	}
	t.resultDeferDepth++
}

// endResultDeferral closes a deferral region. At the outermost level it prints the result
// section once, for the request and its finalResult. semantics is the final outcome's label (empty
// when unknown); the interpretation is read from it, never from the answer's text alone.
func (t *RichConsoleTracer) endResultDeferral(finalResult string, semantics IntegrationSemanticStatus) {
	if t == nil || t.resultDeferDepth == 0 {
		return
	}
	t.resultDeferDepth--
	if t.resultDeferDepth > 0 {
		return
	}
	expr, variable := t.requestExpr, t.requestVar
	summary := t.requestSummary
	t.deferredResultSeen = false
	t.requestOpen = false
	t.requestExpr, t.requestVar, t.requestSummary = "", "", nil
	if t.sectionNum == t.requestSections && len(summary) > 0 {
		t.PushSection("Route Summary")
		for _, st := range summary {
			t.AddStep(st.title, st.description, "")
		}
		t.PopSection()
	}
	t.printResultNow(expr, variable, finalResult, semantics)
}

// traceSummaryStep is one step of a request's route summary.
type traceSummaryStep struct{ title, description string }

// noteRequestOutcome records the route summary of the outcome IntegrateExpr returns for expr. Only
// the request's own integrand counts: an inner call on a component or image is not the answer.
func (t *RichConsoleTracer) noteRequestOutcome(expr string, summary []traceSummaryStep) {
	if t == nil || !t.requestOpen || strings.TrimSpace(expr) != t.requestExpr {
		return
	}
	t.requestSummary = summary
}

// NewConsoleTracer creates a new RichConsoleTracer for educational trace output.
func NewConsoleTracer() *RichConsoleTracer {
	return &RichConsoleTracer{
		sectionNum:     0,
		sectionStack:   []string{},
		stepID:         0,
		integrationVar: "x",
		contextStack:   []TracerContext{},
	}
}

// NewDebugConsoleTracer is NewConsoleTracer at trace=debug: it also prints the progress lines of
// long computations and the pipeline stages that changed nothing.
func NewDebugConsoleTracer() *RichConsoleTracer {
	t := NewConsoleTracer()
	t.debug = true
	return t
}

// traceDebugLevel reports whether tracer prints at trace=debug. Only a console tracer has levels;
// every other tracer (structured, capturing) records everything, so it reports true.
func traceDebugLevel(tracer Tracer) bool {
	if rich := richConsoleTracerFrom(tracer); rich != nil {
		return rich.debug
	}
	return true
}

func (t *RichConsoleTracer) printDivider() {
	fmt.Println(strings.Repeat("─", 70))
}

func (t *RichConsoleTracer) indent() string {
	return strings.Repeat("  ", len(t.sectionStack))
}

// PushSection starts a new major section with a numbered header.
func (t *RichConsoleTracer) PushSection(title string) {
	if len(t.sectionStack) == 0 {
		// Top-level section - print numbered header
		fmt.Println()
		t.printDivider()
		fmt.Printf("[%d] %s\n", t.sectionNum, title)
		t.sectionNum++
	} else {
		// Nested section - bullet point
		fmt.Printf("%s• %s\n", t.indent(), title)
	}
	t.sectionStack = append(t.sectionStack, title)
}

// PopSection ends the current section.
func (t *RichConsoleTracer) PopSection() {
	if len(t.sectionStack) > 0 {
		t.sectionStack = t.sectionStack[:len(t.sectionStack)-1]
	}
}

// SetIntegrationVar updates the current integration variable.
func (t *RichConsoleTracer) SetIntegrationVar(v string) {
	t.integrationVar = v
}

// GetIntegrationVar returns the current integration variable.
func (t *RichConsoleTracer) GetIntegrationVar() string {
	return t.integrationVar
}

// AddStep records a computation step with detailed explanation.
func (t *RichConsoleTracer) AddStep(title, description, formula string) {
	indent := t.indent()

	if title != "" {
		fmt.Printf("%s  %s:\n", indent, title)
	}
	if description != "" {
		fmt.Printf("%s    %s\n", indent, description)
	}
	if formula != "" {
		fmt.Printf("%s    → %s\n", indent, formula)
	}
}

// Progress emits a progress update during long-running operations. It is a debug-level line: it
// reports how a computation is going, not a step of the derivation.
func (t *RichConsoleTracer) Progress(message string) {
	if !t.debug {
		return
	}
	fmt.Printf("%s  ⏳ %s\n", t.indent(), message)
}

// PrintHeader prints the initial header for a trace session. Inside a request (see
// beginResultDeferral) the header was already printed for the request's integrand, so a call for
// the same integrand prints nothing, and a call for another one (a route integrating a transformed
// integrand) is shown as a sub-integration, not as the problem being solved.
func (t *RichConsoleTracer) PrintHeader(expr, variable string) {
	if t.requestOpen {
		if strings.TrimSpace(expr) == t.requestExpr {
			return
		}
		t.PushSection("Sub-integration")
		t.AddStep("Integrand", fmt.Sprintf("A route called the integrator on this form of the integrand (with respect to %s); its result is mapped back to the request ∫ %s d%s.", variable, t.requestExpr, t.requestVar), expr)
		t.PopSection()
		return
	}
	t.printHeaderNow(expr, variable)
}

func (t *RichConsoleTracer) printHeaderNow(expr, variable string) {
	fmt.Println()
	fmt.Println("╔══════════════════════════════════════════════════════════════════════╗")
	fmt.Println("║               Risch Algorithm Trace (Symbolic Integration)           ║")
	fmt.Println("╚══════════════════════════════════════════════════════════════════════╝")
	fmt.Println()
	fmt.Println("How to read this trace:")
	fmt.Println("  • Numbered sections [0], [1], ... are major algorithm phases.")
	fmt.Println("  • '→' lines show the key transformed formula/state after each step.")
	fmt.Println("  • The final section explains whether the result is elementary.")
	fmt.Println()
	fmt.Println("Input:")
	fmt.Printf("  f(%s) := %s\n", variable, expr)
	fmt.Println()
	fmt.Println("Goal:")
	fmt.Println("  Find g in an elementary differential field extension of K₀ = ℚ(x)")
	fmt.Println("  such that D(g) = f, or prove no elementary antiderivative exists.")
}

// PrintDifferentiationHeader prints the initial header for a differentiation trace session.
func (t *RichConsoleTracer) PrintDifferentiationHeader(expr, variable string) {
	fmt.Println()
	fmt.Println("╔══════════════════════════════════════════════════════════════════════╗")
	fmt.Println("║            Symbolic Differentiation Trace (Exact Derivative)         ║")
	fmt.Println("╚══════════════════════════════════════════════════════════════════════╝")
	fmt.Println()
	fmt.Println("How to read this trace:")
	fmt.Println("  • Numbered sections [0], [1], ... are major differentiation phases.")
	fmt.Println("  • '→' lines show the internal form carried into the next phase.")
	fmt.Println("  • The final section shows the exact derivative returned to the REPL.")
	fmt.Println()
	fmt.Println("Input:")
	fmt.Printf("  f(%s) := %s\n", variable, expr)
	fmt.Println()
	fmt.Println("Goal:")
	fmt.Println("  Compute D(f) exactly in the constructed differential field, then")
	fmt.Println("  translate the result back into user-facing CAS syntax.")
}

// PrintLimitHeader prints the initial header for a symbolic limit trace session.
func (t *RichConsoleTracer) PrintLimitHeader(expr, variable, pointExpr, dir string) {
	fmt.Println()
	fmt.Println("╔══════════════════════════════════════════════════════════════════════╗")
	fmt.Println("║                Symbolic Limit Trace (Exact Asymptotics)             ║")
	fmt.Println("╚══════════════════════════════════════════════════════════════════════╝")
	fmt.Println()
	fmt.Println("How to read this trace:")
	fmt.Println("  • Numbered sections [0], [1], ... are major limit-analysis phases.")
	fmt.Println("  • '→' lines show the transformed expression or decisive local model.")
	fmt.Println("  • The final section states the returned limit classification.")
	fmt.Println()
	fmt.Println("Input:")
	if dir == "" {
		fmt.Printf("  lim_{%s→%s} %s\n", variable, pointExpr, expr)
	} else {
		fmt.Printf("  lim_{%s→%s%s} %s\n", variable, pointExpr, dir, expr)
	}
	fmt.Println()
	fmt.Println("Goal:")
	fmt.Println("  Determine the exact symbolic limit using simplification, rational")
	fmt.Println("  valuation, growth comparison, L'Hôpital, squeeze/oscillation checks,")
	fmt.Println("  and series expansion where needed.")
}

// PrintDefiniteIntegralHeader prints the initial header for a symbolic definite-integral trace session.
func (t *RichConsoleTracer) PrintDefiniteIntegralHeader(expr, variable, lower, upper string) {
	fmt.Println()
	fmt.Println("╔══════════════════════════════════════════════════════════════════════╗")
	fmt.Println("║            Symbolic Definite Integral Trace (Exact Bounds)          ║")
	fmt.Println("╚══════════════════════════════════════════════════════════════════════╝")
	fmt.Println()
	fmt.Println("How to read this trace:")
	fmt.Println("  • Numbered sections [0], [1], ... are major definite-integration phases.")
	fmt.Println("  • '→' lines show the exact antiderivative, endpoint values, or closed forms.")
	fmt.Println("  • The final section states the returned exact definite value.")
	fmt.Println()
	fmt.Println("Input:")
	fmt.Printf("  ∫_{%s}^{%s} %s d%s\n", lower, upper, expr, variable)
	fmt.Println()
	fmt.Println("Goal:")
	fmt.Println("  Evaluate the definite integral exactly, either by a direct source-backed")
	fmt.Println("  definite-integral formula or by the Fundamental Theorem of Calculus")
	fmt.Println("  using a verified symbolic antiderivative.")
}

// PrintResult prints the final result. Inside IntegrateExpr it is deferred until the final
// outcome is known (beginResultDeferral).
func (t *RichConsoleTracer) PrintResult(expr, variable, result string) {
	if t.resultDeferDepth > 0 {
		if !t.deferredResultSeen {
			t.deferredResultExpr = expr
			t.deferredResultVar = variable
		}
		t.deferredResultSeen = true
		return
	}
	t.printResultNow(expr, variable, result, "")
}

// printResultNow prints the interpretation and result sections. The classification is read from
// semantics, the final outcome's label (classifyIntegrationOutcomeSemantics), and never from the
// answer's text alone: a special-function name in the answer is not a proof of non-elementarity
// (∫ x*Ei(x) dx is elementary over the integrand's own field), and an answer can ship pending
// review, with no check of it passed (steps-mode spec F3, Ferratica-ducgu). An empty
// semantics (a direct PrintResult outside a request) claims nothing beyond the answer's shape.
func (t *RichConsoleTracer) printResultNow(expr, variable, result string, semantics IntegrationSemanticStatus) {
	fmt.Println()
	t.printDivider()
	fmt.Println("[Interpretation]")
	if undecided := strings.TrimSpace(result); undecided == "" || undecided == UndecidedIntegralText {
		fmt.Println("  Classification:")
		fmt.Println("    No verified antiderivative was returned. Any candidate shown above")
		fmt.Println("    failed the final verification and was discarded; this is not a proof")
		fmt.Println("    that no elementary antiderivative exists.")
		fmt.Println()
		t.printDivider()
		fmt.Println("[Result]")
		fmt.Printf("  ∫ %s d%s = %s\n", expr, variable, UndecidedIntegralText)
		fmt.Println()
		return
	}
	nonElementary := strings.Contains(result, "Non-elementary integral")
	fmt.Println("  Classification:")
	switch {
	case nonElementary && (semantics == IntegrationSemanticProvedNonElementary || semantics == IntegrationSemanticCertifiedAbelianIntegral):
		fmt.Println("    Proved non-elementary: a structured non-elementarity certificate was")
		fmt.Println("    recorded for this integrand.")
		fmt.Println("  Note:")
		fmt.Println("    A special-function antiderivative may still exist (e.g. Ei/Si/Ci/erf).")
	case nonElementary:
		fmt.Println("    No verified elementary antiderivative was returned by the current integration path.")
		fmt.Println("  Note:")
		fmt.Println("    Treat this as a proof of non-elementarity only when a structured")
		fmt.Println("    non-elementarity certificate is present; otherwise it is an unsupported residual.")
		fmt.Println("    A special-function antiderivative may still exist (e.g. Ei/Si/Ci/erf).")
	case semantics == IntegrationSemanticElementaryPendingReview:
		fmt.Println("    Closed form returned PENDING REVIEW: no check of this candidate passed.")
		fmt.Println("  Note:")
		fmt.Println("    It ships on a route's unreviewed theorem text; it is not verified.")
	case semantics == IntegrationSemanticSpecialFunctionPendingReview:
		fmt.Println("    Special-function antiderivative returned PENDING REVIEW: no check of it passed.")
		fmt.Println("  Note:")
		fmt.Println("    It is not verified, and it says nothing about whether an elementary antiderivative exists.")
	case semantics == IntegrationSemanticUnsupported || semantics == IntegrationSemanticUnsupportedSpecialFunction:
		fmt.Println("    A closed form was returned, but no verification record accepts it;")
		fmt.Println("    treat it as unverified.")
	case containsNamedSpecialFunction(result):
		fmt.Println("    Antiderivative expressed with special functions.")
		fmt.Println("  Note:")
		fmt.Println("    A special-function answer does not by itself prove that no elementary")
		fmt.Println("    antiderivative exists.")
		if semantics == IntegrationSemanticCertifiedSpecialFunction {
			fmt.Println("    Its verification record certifies it.")
		}
	default:
		fmt.Println("    Elementary antiderivative found.")
		fmt.Println("  Note:")
		fmt.Println("    Any two antiderivatives differ by an additive constant C.")
	}
	fmt.Println()
	t.printDivider()
	fmt.Println("[Result]")
	if nonElementary {
		fmt.Printf("  ∫ %s d%s = %s\n", expr, variable, result)
	} else {
		fmt.Printf("  ∫ %s d%s = %s + C\n", expr, variable, result)
	}
	fmt.Println()
}

// PrintLimitResult prints the final result for a limit trace session.
func (t *RichConsoleTracer) PrintLimitResult(expr, variable, pointExpr, dir, result string) {
	fmt.Println()
	t.printDivider()
	fmt.Println("[Interpretation]")
	fmt.Println("  Classification:")
	switch result {
	case limitPositiveInfinity:
		fmt.Println("    Diverges to +Infinity.")
	case limitNegativeInfinity:
		fmt.Println("    Diverges to -Infinity.")
	case limitDoesNotExist:
		fmt.Println("    Two-sided limit does not exist.")
	default:
		fmt.Println("    Finite symbolic limit found.")
	}
	fmt.Println()
	t.printDivider()
	fmt.Println("[Result]")
	if dir == "" {
		fmt.Printf("  lim_{%s→%s} %s = %s\n", variable, pointExpr, expr, result)
	} else {
		fmt.Printf("  lim_{%s→%s%s} %s = %s\n", variable, pointExpr, dir, expr, result)
	}
	fmt.Println()
}

// PrintDefiniteIntegralResult prints the final result for a definite-integral trace session.
func (t *RichConsoleTracer) PrintDefiniteIntegralResult(expr, variable, lower, upper, result string) {
	fmt.Println()
	t.printDivider()
	fmt.Println("[Interpretation]")
	fmt.Println("  Classification:")
	switch result {
	case "oo", "-oo", "undefined":
		fmt.Println("    The integral diverges.")
	default:
		fmt.Println("    Exact definite value found.")
		fmt.Println("  Note:")
		fmt.Println("    The result is returned after exact rule matching or endpoint evaluation.")
	}
	fmt.Println()
	t.printDivider()
	fmt.Println("[Result]")
	fmt.Printf("  ∫_{%s}^{%s} %s d%s = %s\n", lower, upper, expr, variable, result)
	fmt.Println()
}

// PrintDifferentiationResult prints the final derivative for a trace session.
func (t *RichConsoleTracer) PrintDifferentiationResult(expr, variable, result string) {
	fmt.Println()
	t.printDivider()
	fmt.Println("[Result]")
	fmt.Printf("  d/d%s (%s) = %s\n", variable, expr, result)
	fmt.Println()
}

func containsNamedSpecialFunction(result string) bool {
	for _, token := range namedSpecialFunctionTokens {
		if strings.Contains(result, token) {
			return true
		}
	}
	return false
}

// namedSpecialFunctionTokens are the call spellings of the named special functions an answer may carry.
var namedSpecialFunctionTokens = []string{
	"Ei(",
	"Si(",
	"Ci(",
	"Shi(",
	"Chi(",
	"erf(",
	"erfc(",
	"erfi(",
	"Li_2(",
	"Ti_2(",
	"Cl_2(",
	"polylog(",
	"PolyLog(",
	"elliptic_f(",
	"elliptic_e(",
	"elliptic_pi(",
	"EllipticF(",
	"EllipticE(",
	"FresnelS(",
	"FresnelC(",
	"GammaInc(",
	"IncompleteBeta(",
	"Hypergeometric2F1(",
	"AppellF1(",
	"Hypergeometric1F1(",
	"HypergeometricU(",
	"WhittakerM(",
	"WhittakerW(",
	"BesselI(",
	"BesselJ(",
	"BesselK(",
	"besselj(", "bessely(", "besseli(", "besselk(", // bessel_integrate.go
	"LaguerreL(",
	"li(",
	"lnGAMMA(",
	"GAMMA(",
	"Factorial(", // Gamma(1+z), NIST 5.4.1 (integrate_gamma_power_chain_rule.go)
	"Psi(",
	"Zeta(",
}
