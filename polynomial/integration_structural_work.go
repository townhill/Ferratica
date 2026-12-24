package polynomial

import (
	"fmt"
	"strings"
	"sync"

	"ferratica/ast"
	"ferratica/parser"
)

// integrationRouteWork is the request-local structural budget for recursive
// last-resort integration. Bronstein's reductions terminate by decreasing a
// polynomial degree or primitive degree; elapsed wall or CPU time is not part of
// the algorithm. This context bounds the amount of exact route enumeration while
// keeping identical requests deterministic under machine load.
//
// Sources: Bronstein, Chapter 5, pages 188--194 (finite Hermite/residue and
// primitive-polynomial reductions), and Trager, Appendix A, pages 286--291
// (termwise reduction in simple radical extensions).
type integrationRouteWork struct {
	mu sync.Mutex

	// outermostCoreDecline records that the outermost request's exact core ended in errCoreTermDeclined and was
	// read as undecided (outermostCoreDeclineResult), so the cascade's repeat of that core reads it the same way.
	outermostCoreDecline bool

	primitiveIBPDepth int
	// primitiveIBPSteps are the by-parts steps in progress (primitive_ibp_circular_step.go).
	primitiveIBPSteps []primitiveIBPStep
	maxPrimitiveDepth int
	// deadlineNano is the deadline of the request that owns this work, or 0. The recursive integrations of
	// its routes stop there too (Ferratica-d15f4).
	deadlineNano      int64
	carrierDepth      int
	maxCarrierDepth   int
	carrierDepthStops int
	subintegrations   int
	totalNodes        int
	totalRadicals     int
	carrierTrials     int
	carrierTrialWork  int

	// logPowerSubstitution memoizes tryIntegrateLogPowerRationalSubstitution within one
	// request. The pre-exact candidate walk and the heuristic string cascade both try that
	// route on the same integrand; it is a pure function of (expression, variable) -- it
	// integrates the substituted integrand as a fresh, unbounded request -- so the second
	// attempt could only repeat the first. For a non-elementary integrand that repeat is a
	// full second failed integration (Ferratica-g797).
	logPowerSubstitution map[string]routeStringOutcome

	// core memoizes the registered algebraic integrator within one request, keyed on every input
	// it receives (algebraic_core_memo.go, Ferratica-vas6). The exact core and the
	// heuristic string cascade both reach it on the same integrand when the core's verdict is not
	// shipped; the second call can only repeat the first. It is a pointer, created on first use,
	// so that the inner requests of a post-failure route can share it while keeping their own
	// limits and budgets (shareAlgebraicCoreMemo, Ferratica-i6r87).
	core *algebraicCoreMemo

	// nestedTowers memoizes the re-presentation of a nested radical tower as one curve, or its decline,
	// per field (nested_tower_hook.go, Ferratica-6nbz4). It is not shared with inner requests:
	// a representation holds the curve's field, which carries this request's context.
	nestedTowers map[string]nestedTowerPlan

	// squareFactor memoizes the reduced integrals of the square-factor route posed while by-parts steps
	// are in progress (square_factor_reduced_memo.go, Ferratica-8rv3v).
	squareFactor *squareFactorMemo

	// refutations is the request-local REFUTATION RECORD (refutation_veto.go,
	// Ferratica-23vv): the canonical form of every (integrand, answer) pair for which some
	// route's acceptance gate confirmed a counterexample, with its witness. It lives here, on the
	// request's route-work context, and not in package state, so concurrent requests cannot see
	// one another's refutations. IntegrateExpr consults it before it returns: a final answer that
	// matches a recorded pair is withheld however it was reached.
	refutations map[string]string

	// refutedPairs lists the same refuted (integrand, answer) pairs in the order they were recorded,
	// with their witnesses, as the INPUT of the sign-carrier repair (sign_carrier_repair.go,
	// Ferratica-23vv): a refuted candidate G whose derivative has the integrand's square is
	// repaired to (f/D(G))*G before the exact core runs.
	refutedPairs []refutedPair

	// residueCriterionProofs are the exact core's results, per integrand of the request, whose failed
	// residue criterion proves the verdict; IntegrateExpr ships one only when the request ends with no
	// antiderivative (residue_criterion_verdict.go, Ferratica-i4zj5).
	residueCriterionProofs map[string]residueCriterionProofRecord

	// expRescaleProofs memoizes, per integrand of the request, what the constant-rescaling route found
	// (exp_radical_constant_rescale_verdict.go, Ferratica-k4jxt). The skip of the parallel-Risch
	// searches and the closing verdict hook ask on the same integrand; the second one must not send the
	// image to the exact core again.
	expRescaleProofs map[string]expRescaleProof
}

// expRescaleProofFor returns the memoized proof for key and runs compute when there is none yet. Its
// callers in one request run one after the other, so compute runs once per key; two concurrent callers
// would both compute, and both would store the same proof. A nil receiver runs it directly.
func (w *integrationRouteWork) expRescaleProofFor(key string, compute func() expRescaleProof) expRescaleProof {
	if w == nil {
		return compute()
	}
	w.mu.Lock()
	if proof, found := w.expRescaleProofs[key]; found {
		w.mu.Unlock()
		return proof
	}
	w.mu.Unlock()

	proof := compute()

	w.mu.Lock()
	if w.expRescaleProofs == nil {
		w.expRescaleProofs = make(map[string]expRescaleProof)
	}
	w.expRescaleProofs[key] = proof
	w.mu.Unlock()
	return proof
}

// refutedPair is one refuted candidate of a request.
type refutedPair struct {
	integrand, answer, witness string
}

// routeStringOutcome is a memoized (result, ok) pair of a string-level route.
type routeStringOutcome struct {
	result string
	ok     bool
}

// logPowerRationalSubstitution runs tryIntegrateLogPowerRationalSubstitution at most once
// per (expression, variable) in this request. A nil receiver runs it directly.
func (w *integrationRouteWork) logPowerRationalSubstitution(expr ast.Expr, variable string) (string, bool) {
	if w == nil || expr == nil {
		return tryIntegrateLogPowerRationalSubstitution(expr, variable)
	}
	key := variable + "|" + formatExpr(expr)
	w.mu.Lock()
	if out, found := w.logPowerSubstitution[key]; found {
		w.mu.Unlock()
		return out.result, out.ok
	}
	w.mu.Unlock()

	result, ok := tryIntegrateLogPowerRationalSubstitution(expr, variable)

	w.mu.Lock()
	if w.logPowerSubstitution == nil {
		w.logPowerSubstitution = make(map[string]routeStringOutcome)
	}
	w.logPowerSubstitution[key] = routeStringOutcome{result: result, ok: ok}
	w.mu.Unlock()
	return result, ok
}

const (
	integrationWorkMaxPrimitiveIBPDepth = 3
	integrationWorkMaxCarrierDepth      = 2
	integrationWorkMaxSubintegrations   = 48
	integrationWorkMaxNodes             = 24_000
	integrationWorkMaxRadicals          = 192
	integrationWorkMaxCarrierTrials     = 48
	integrationWorkMaxCarrierTrialCost  = 24_000
	integrationWorkMaxSingleNodes       = 768
	integrationWorkMaxSingleRadicals    = 12
)

func newIntegrationRouteWork() *integrationRouteWork { return &integrationRouteWork{} }

// keepDeadline records the request's deadline. A work shared by nested requests keeps the first.
func (w *integrationRouteWork) keepDeadline(deadlineNano int64) {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.deadlineNano == 0 {
		w.deadlineNano = deadlineNano
	}
}

func (w *integrationRouteWork) requestDeadline() int64 {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.deadlineNano
}

func (w *integrationRouteWork) enterPrimitiveIBP() bool {
	if w == nil {
		return false
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.primitiveIBPDepth >= integrationWorkMaxPrimitiveIBPDepth {
		return false
	}
	w.primitiveIBPDepth++
	if w.primitiveIBPDepth > w.maxPrimitiveDepth {
		w.maxPrimitiveDepth = w.primitiveIBPDepth
	}
	return true
}

func (w *integrationRouteWork) leavePrimitiveIBP() {
	w.mu.Lock()
	w.primitiveIBPDepth--
	w.mu.Unlock()
}

func (w *integrationRouteWork) enterCarrier() bool {
	if w == nil {
		return false
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.carrierDepth >= integrationWorkMaxCarrierDepth {
		w.carrierDepthStops++
		return false
	}
	w.carrierDepth++
	if w.carrierDepth > w.maxCarrierDepth {
		w.maxCarrierDepth = w.carrierDepth
	}
	return true
}

func (w *integrationRouteWork) leaveCarrier() {
	w.mu.Lock()
	w.carrierDepth--
	w.mu.Unlock()
}

func structuralIntegrationShape(expr ast.Expr) (nodes, radicals int) {
	if expr == nil {
		return 0, 0
	}
	nodes = astNodeCount(expr)
	radicalKeys := make(map[string]struct{})
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if q, ok := evalNumericRationalConstant(n.Right); ok && q != nil && !q.IsInt() {
					// In lowest terms, g^(p/d) lies in the single extension generated by
					// g^(1/d). Count that generator, not the displayed exponent.
					radicalKeys["rad:"+formatExpr(n.Left)+":"+q.Denom().String()] = struct{}{}
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt":
					if len(n.Args) == 1 {
						radicalKeys["rad:"+formatExpr(n.Args[0])+":2"] = struct{}{}
					}
				case "cbrt":
					if len(n.Args) == 1 {
						radicalKeys["rad:"+formatExpr(n.Args[0])+":3"] = struct{}{}
					}
				}
			}
			for _, arg := range n.Args {
				walk(arg)
			}
		}
	}
	walk(expr)
	return nodes, len(radicalKeys)
}

func (w *integrationRouteWork) chargeSubintegration(expr ast.Expr) bool {
	nodes, radicals := structuralIntegrationShape(expr)
	if nodes == 0 || nodes > integrationWorkMaxSingleNodes || radicals > integrationWorkMaxSingleRadicals {
		return false
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.subintegrations+1 > integrationWorkMaxSubintegrations ||
		w.totalNodes+nodes > integrationWorkMaxNodes ||
		w.totalRadicals+radicals > integrationWorkMaxRadicals {
		return false
	}
	w.subintegrations++
	w.totalNodes += nodes
	w.totalRadicals += radicals
	return true
}

func (w *integrationRouteWork) chargeCarrierTrial(expr ast.Expr, allowGeneral bool) bool {
	nodes, radicals := structuralIntegrationShape(expr)
	if nodes == 0 || nodes > integrationWorkMaxSingleNodes || radicals > integrationWorkMaxSingleRadicals {
		return false
	}
	// General recursion is costlier than a direct genus-zero reduction because it
	// re-enters field construction and the complete route cascade.
	cost := nodes + 32*radicals
	if allowGeneral {
		cost *= 2
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.carrierTrials+1 > integrationWorkMaxCarrierTrials ||
		w.carrierTrialWork+cost > integrationWorkMaxCarrierTrialCost {
		return false
	}
	w.carrierTrials++
	w.carrierTrialWork += cost
	return true
}

// integrateStringWithStructuralWork performs a synchronous recursive integration
// after charging the request-local structural budget. A panic is an unsupported
// trial, never a mathematical non-elementarity certificate.
func integrateStringWithStructuralWork(expr, variable string, work *integrationRouteWork) (result string, ok bool) {
	return integrateStringWithStructuralWorkMode(expr, variable, work, true, true)
}

// integrateStringWithStructuralWorkExact is for constructive substitutions whose
// transformed primitive is certified by the caller's exact field identity and final
// chain-rule check. It deliberately excludes the generic heuristic cascade: re-entering
// unrelated carrier/IBP/parallel-Risch fallbacks from an Euler or carrier image does not
// strengthen that certificate and can multiply coefficient work without a decreasing
// algebraic invariant.
func integrateStringWithStructuralWorkExact(expr, variable string, work *integrationRouteWork) (result string, ok bool) {
	return integrateStringWithStructuralWorkMode(expr, variable, work, false, false)
}

func integrateStringWithStructuralWorkMode(expr, variable string, work *integrationRouteWork, allowHeuristics, verify bool) (result string, ok bool) {
	if work == nil {
		work = newIntegrationRouteWork()
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !work.chargeSubintegration(parsed) {
		return "", false
	}
	defer func() {
		if recover() != nil {
			result, ok = "", false
		}
	}()
	outcome, err := IntegrateExpr(expr, variable, &IntegrateOptions{
		deadlineNano:    work.requestDeadline(),
		AllowSplit:      true,
		AllowHeuristics: allowHeuristics,
		Verify:          verify,
		DisplayMode:     AlgebraicLogDisplayExplicit,
		routeWork:       work,
		nestedWork:      true,
	})
	if err != nil || outcome == nil {
		return "", false
	}
	result = normalizeRedundantSymbolParens(normalizeKeptPatternResult(outcome.Formatted))
	if strings.TrimSpace(result) == "" || strings.Contains(result, "Non-elementary") {
		return "", false
	}
	return result, true
}

func (w *integrationRouteWork) String() string {
	if w == nil {
		return "<nil>"
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	return fmt.Sprintf("subintegrations=%d nodes=%d radicals=%d primitive_depth_max=%d carrier_depth_max=%d carrier_depth_stops=%d carrier_trials=%d carrier_work=%d",
		w.subintegrations, w.totalNodes, w.totalRadicals, w.maxPrimitiveDepth, w.maxCarrierDepth, w.carrierDepthStops, w.carrierTrials, w.carrierTrialWork)
}

func (w *integrationRouteWork) noteOutermostCoreDecline() {
	if w == nil {
		return
	}
	w.mu.Lock()
	w.outermostCoreDecline = true
	w.mu.Unlock()
}

func (w *integrationRouteWork) outermostCoreDeclined() bool {
	if w == nil {
		return false
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.outermostCoreDecline
}
