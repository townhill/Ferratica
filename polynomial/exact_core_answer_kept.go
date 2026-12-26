package polynomial

import (
	"strings"
	"time"
)

// exact_core_answer_kept.go (Ferratica-11w7i).
//
// IntegrateExpr integrates a request twice. The exact core returns a result object written in the
// tower's generators. The string pipeline (integrateStringAfterCore) then integrates the request
// again, with the heuristic routes around its own Integrate call, and returns the text that ships.
// The second pass normally reproduces the first: the algebraic-core memo hands it the core's result.
// Its text replaced the core's unconditionally, so a second pass that ended without an
// antiderivative discarded one the core had verified. The outcome then read "undecided" beside a
// certificate that said "verified".
//
// The one cause found was the parallel-Risch heuristic leaving an algebraic constant on the
// request's field (field_constants_snapshot.go), which made the second pass integrate over another
// constant field. With that fixed, the second pass lost no certified answer on 4,600 corpus rows
// (2026-12-24). The rule below is for the causes not found: the second pass may improve on the
// core's answer, and it may not remove it.

// secondPassAfterCore is the string pipeline the service runs after the exact core,
// integrateStringAfterCore. It is a variable so that a test can make the second pass end without an
// antiderivative, and it is set in init because the pipeline itself leads back to the service.
var secondPassAfterCore func(expr, variable string, params []string, allowSplit bool, displayMode AlgebraicLogDisplayMode,
	deadline time.Time, work *integrationRouteWork, elementaryObstructed bool, tracers ...Tracer) (string, error)

func init() { secondPassAfterCore = integrateStringAfterCore }

// certifiedCoreAnswerFor returns the exact core's antiderivative as public text when the string
// pipeline's own text, formatted, holds no antiderivative. It needs
//   - a core result that is elementary and whose verification certifies it, and
//   - a rendering by the service's own formatter (formatExactCoreForService, the one the service
//     uses where it skips the second pass) that names no generator of the tower.
//
// ok=false leaves formatted as it is. The text returned is not a new certificate. The core's own
// certificate stands for it: the string-level check that follows in the service does not replace a
// record that already certifies, and it skips answers of the algebraic core. What can still take
// the kept text back is the refuter every final answer goes through (refutation_veto.go).
//
// The rule reads the second pass's text only, so it cannot tell "found nothing" from "found an
// answer that its own differentiation check rejected" (integrate_string.go, Final Verification), or
// from the sentinel a decided proof returns. In each case the core's result is another object,
// certified exactly in the function field, and a certified antiderivative and a correct proof
// cannot both exist.
func certifiedCoreAnswerFor(core *integrationExactCore, variable string, opts *IntegrateOptions, formatted string) (string, bool) {
	if s := strings.TrimSpace(formatted); s != "" && !isNonElementaryOutputString(s) {
		return "", false
	}
	if core == nil || core.Result == nil || !core.Result.IsElementary || !core.Verification.Certifies() || opts == nil {
		return "", false
	}
	text := formatExactCoreForService(core, variable, opts)
	if text == "" || isNonElementaryOutputString(text) ||
		containsInternalServiceVar(text, core.Extensions, variable) || containsExposedInternalVar(text, variable) {
		return "", false
	}
	return text, true
}
