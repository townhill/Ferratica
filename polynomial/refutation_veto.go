package polynomial

// Final-answer refutation veto (Ferratica-23vv).
//
// THE GAP. The pre-exact acceptance gate (preexact_acceptance.go) declines a candidate that a
// confirmed counterexample refutes -- but a decline is "not handled", so the integrand then fell
// through to the exact core and the heuristic string cascade, which ship their own branch-blind
// "verified" answers: sqrt(1+cos(x)) was refuted at the pre-exact stage and then shipped as
// sqrt(2)*2*sin(x/2) by service-heuristic/hypertangent-risch; x^x*(log(x^2)/2+1) as x^x by
// hyperexponential-risch; sin(x)/sqrt(cos(x)^3) as 2/sqrt(cos(x)) by the algebraic route. In each
// case the later check was a symbolic or real-axis one that merges log(x^2)/2 into log(x) or
// reads sqrt(c^3) as c*sqrt(c) -- exactly the branch-blind step the witness exposes.
//
// THE VETO. A confirmed counterexample (a sample at which the float64 relative error exceeds 1e-6
// AND the 256-bit relative error exceeds 1e-2 AND the lifted transcendental values cannot explain
// it; preExactIndependentRefutation) is a statement about the exact string, evaluated on its
// principal branches (Corless-Jeffrey 1996, p.28). A symbolic equality in a differential field is
// a statement about the field element the string was READ as; when the two disagree, the string
// that is returned is the thing being evaluated by a user, so the witness wins. No acceptance path
// may override it, so the veto sits at the one place every path leaves through: IntegrateExpr,
// after the radical transport (the string that is returned is the string examined). IntegrateString
// and the other string entry points call IntegrateExpr and so inherit it.
//
//   - Every acceptance gate that confirms a counterexample records the (integrand, answer) pair on
//     the request's integrationRouteWork (request-local, not package state). A final answer that
//     matches a recorded pair is withheld even when the final refuter cannot re-find the witness
//     (a route's own real-axis rejection, say, for a function cdEval lacks).
//   - Independently, the refuter runs on the FINAL answer of every request: exact core, heuristic
//     cascade, fallbacks, component and binomial outcomes.
//
// WHAT IS RETURNED. Never Status Success with the refuted formula. The outcome is Unsupported with
// the "Non-elementary integral" sentinel as its Formatted text: the repo's internal no-answer
// string, which publicIntegrationText prints as UndecidedIntegralText for an Unsupported outcome,
// i.e. "no elementary antiderivative found", NOT a non-elementarity claim. The certificate carries
// the witness, the engine and method of the route whose answer was withheld, and a Verification
// whose Details start with "refuted:". The refuted formula itself is deliberately not shipped.
// Declining is not a proof: this never says the integral is non-elementary.
//
// KEY. A string is refuted FOR AN INTEGRAND; the same formula can be an antiderivative of a
// different integrand elsewhere in a request (a recursive sub-integration shares the work context).
// The record is therefore keyed on the canonical form of the pair, and the final refuter, which
// recomputes against the integrand actually asked for, is the check that covers everything else.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/parser"
)

// canonicalDisplayForm is the canonical display form of an expression string: parsed and printed
// by formatExpr when it parses, otherwise with all whitespace removed (rendered root sums are not
// parseable).
func canonicalDisplayForm(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return ""
	}
	if !answerHasRootSum(s) {
		if e, errs := parser.Parse(s); len(errs) == 0 && e != nil {
			return strings.Join(strings.Fields(formatExpr(e)), "")
		}
	}
	return strings.Join(strings.Fields(s), "")
}

func refutationKey(integrand, answer string) string {
	return canonicalDisplayForm(integrand) + "\x00" + canonicalDisplayForm(answer)
}

// recordRefutation stores a confirmed counterexample for (integrand, answer). A nil receiver or an
// empty witness records nothing.
func (w *integrationRouteWork) recordRefutation(integrand, answer, witness string) {
	if w == nil || strings.TrimSpace(witness) == "" || strings.TrimSpace(answer) == "" {
		return
	}
	key := refutationKey(integrand, answer)
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.refutations == nil {
		w.refutations = make(map[string]string)
	}
	if _, have := w.refutations[key]; !have {
		w.refutations[key] = witness
		w.refutedPairs = append(w.refutedPairs, refutedPair{integrand: integrand, answer: answer, witness: witness})
	}
}

// refutedCandidates returns a copy of the refuted (integrand, answer) pairs recorded so far.
func (w *integrationRouteWork) refutedCandidates() []refutedPair {
	if w == nil {
		return nil
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	return append([]refutedPair(nil), w.refutedPairs...)
}

// refutationFor returns the recorded witness for (integrand, answer), if any.
func (w *integrationRouteWork) refutationFor(integrand, answer string) (string, bool) {
	if w == nil {
		return "", false
	}
	key := refutationKey(integrand, answer)
	w.mu.Lock()
	defer w.mu.Unlock()
	witness, ok := w.refutations[key]
	return witness, ok
}

// finalVetoObserver, when non-nil, sees every withheld final answer (tests). Guarded by
// preExactObserverMu.
var finalVetoObserver func(expr, formatted, witness string, outcome *IntegrationOutcome)

// setFinalVetoObserver installs an observer and returns the function that removes it.
func setFinalVetoObserver(f func(expr, formatted, witness string, outcome *IntegrationOutcome)) (restore func()) {
	preExactObserverMu.Lock()
	prev := finalVetoObserver
	finalVetoObserver = f
	preExactObserverMu.Unlock()
	return func() {
		preExactObserverMu.Lock()
		finalVetoObserver = prev
		preExactObserverMu.Unlock()
	}
}

// vetoRefutedFinalOutcome withholds a final answer that a confirmed counterexample refutes. It is
// idempotent and returns the outcome unchanged when there is nothing to withhold.
func vetoRefutedFinalOutcome(expr, variable string, opts *IntegrateOptions, outcome *IntegrationOutcome) *IntegrationOutcome {
	if outcome == nil {
		return outcome
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) {
		return outcome
	}
	var params []string
	var work *integrationRouteWork
	if opts != nil {
		params = opts.Params
		work = opts.routeWork
	}
	witness, ok := work.refutationFor(expr, formatted)
	source := "an earlier acceptance gate recorded a confirmed counterexample to this exact answer"
	check := "refuted by principal-branch complex AD"
	// An answer computed with a dependent-log constant c treated as generic is withheld when it is
	// undefined where c takes an admissible value (dependent_log_specialization.go,
	// Ferratica-0y53q.1). This is exact, needs no sample points, and no repair applies.
	specializationDefect := false
	if !ok && integrandHasDependentLogConstants(expr, variable, params) {
		if defect, bad := dependentLogSpecializationDefect(formatted, variable, params); bad {
			witness, source, ok, specializationDefect = defect, "the answer does not specialize to every value of its locally constant log terms", true, true
			check = "found undefined on an open region by exact specialization of its locally constant log terms"
		}
	}
	// An answer undefined or rootless modulo the defining relation of a radical it mentions: a formula
	// proved with that radical free (radical_relation_defect.go). Also exact, and no repair applies.
	if !ok {
		if defect, bad := radicalRelationDefect(formatted, variable, params); bad {
			witness, source, ok, specializationDefect = defect, "the answer degenerates under the defining relation of a radical in it", true, true
			check = "found meaningless by exact reduction modulo that relation"
		}
	}
	// The outcome's own record can already be a confirmed refutation (Ferratica-7697x).
	if !ok && outcome.Certificate != nil && outcome.Certificate.Verification.Refuted() {
		witness, source, ok = nonEmptyOr(strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(outcome.Certificate.Verification.Details), "refuted:")), "recorded by its verification"), "the verification of this answer found a counterexample", true
	}
	if !ok {
		refuted, detail := preExactIndependentRefutationLimits(expr, formatted, variable, params, preExactVetoLimits)
		if !refuted {
			return outcome
		}
		witness, source = detail, "the independent refuter found a counterexample to the final answer"
	}
	grounds := ", and a symbolic or real-axis check cannot override a confirmed witness"
	if strings.HasPrefix(witness, undefinedAnswerWitness) {
		// Found by reading the answer: there is no sample point, and no repair applies.
		source, specializationDefect = "the final answer divides by 0 or sums over a degenerate root polynomial", true
		check, grounds = "found undefined", ""
	}
	engine, method := "", ""
	if outcome.Certificate != nil {
		engine, method = outcome.Certificate.Engine, outcome.Certificate.Method
	}
	// Sign-carrier repair (sign_carrier_repair.go, Ferratica-23vv): before withholding a refuted
	// final answer G, try (f/D(G))*G, which is an antiderivative whenever f^2 = D(G)^2 holds exactly.
	if repaired, record, repairOK := signCarrierRepair(expr, formatted, variable, params); !specializationDefect && repairOK {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "sign-carrier-repair veto engine=%s method=%s refuted=%q repaired=%q\n", engine, method, formatted, repaired)
		}
		fixed := signCarrierRepairOutcome(expr, variable, repaired, record, nonEmptyOr(engine, "?")+"/"+nonEmptyOr(method, "?"))
		fixed.Trace = outcome.Trace
		fixed.Assumptions = outcome.Assumptions
		fixed.Extensions = outcome.Extensions
		fixed.UsedHeuristics = outcome.UsedHeuristics
		return fixed
	}
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "final-veto engine=%s method=%s status=%s witness=%q integrand=%q answer=%q\n",
			engine, method, outcome.Status, witness, expr, formatted)
	}
	reason := fmt.Sprintf("withheld: %s (%s). The answer produced by %s/%s was %s%s. No verdict about the integral is made.",
		source, sanitizePreExactText(witness), nonEmptyOr(engine, "?"), nonEmptyOr(method, "?"), check, grounds)
	vetoed := &IntegrationOutcome{
		Expr:      outcome.Expr,
		Variable:  outcome.Variable,
		Status:    IntegrationStatusUnsupported,
		Semantics: IntegrationSemanticUnsupported,
		Formatted: "Non-elementary integral",
		Certificate: &IntegrationCertificate{
			Engine:       "refutation-veto",
			Method:       "final-answer-refuted",
			Verified:     false,
			Verification: newRefuted(nil, "refuted: "+sanitizePreExactText(witness)),
			Reason:       reason,
		},
		Trace:          outcome.Trace,
		Assumptions:    outcome.Assumptions,
		Extensions:     outcome.Extensions,
		UsedHeuristics: outcome.UsedHeuristics,
		Residuals: []IntegrationResidual{{
			Expr:     expr,
			Variable: variable,
			Reason:   "no answer shipped: the only candidate was refuted (" + sanitizePreExactText(witness) + ")",
		}},
	}
	if vetoed.Expr == "" {
		vetoed.Expr = expr
	}
	if vetoed.Variable == "" {
		vetoed.Variable = variable
	}
	preExactObserverMu.Lock()
	obs := finalVetoObserver
	preExactObserverMu.Unlock()
	if obs != nil {
		obs(expr, formatted, witness, outcome)
	}
	return vetoed
}

func nonEmptyOr(s, fallback string) string {
	if strings.TrimSpace(s) == "" {
		return fallback
	}
	return s
}
