package polynomial

import (
	"strings"
	"time"
)

// curve_presentation_hook.go (Ferratica-kxyhr): where integrateAlgebraicWrapper tries the
// second presentation of curve_presentation_plan.go.
//
// It runs AFTER the registered algebraic integrator, and only when that call left the integrand
// undecided, so it replaces no answer and no proof the engine already had. Only a decided result
// returns from it: an antiderivative the inner call certified exactly in the function field, or a
// proved non-elementary verdict that holds over the caller's tower. Everything else is traced and
// the wrapper continues with what it had. The inner call is the whole integrator on the new field,
// or the mixed case alone when the plan is a bare power (curve_presentation_mixed.go).

const curvePresentationTraceTitle = "Curve presentation"

// algebraicCallUndecided reports whether the registered algebraic integrator neither integrated the
// integrand nor proved anything about it: an error, no result, or a result that is not elementary
// and carries no reason, certificate or recorded proof.
func algebraicCallUndecided(res *IntegrationResult, err error) bool {
	if err != nil || res == nil {
		return true
	}
	return !res.IsElementary && res.NonElementaryReason == "" && res.NonElementaryCertificate == nil &&
		res.residueCriterionProof == ""
}

// decideOnSecondPresentation integrates fNum/fDen in the second presentation of its curve and
// returns the result in the caller's generators. ok=false is "not handled".
func decideOnSecondPresentation(fNum, fDen *PolyOverField, ext *Extension, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	if field == nil || field.secondPresentation {
		return nil, false
	}
	cp, why := planCurvePresentation(fNum, fDen, ext, field)
	if cp == nil {
		if why != "" {
			tracer.AddStep(curvePresentationTraceTitle, "A second presentation of the curve was not used: "+why+".", "")
		}
		return nil, false
	}
	if work := field.routeWork; work != nil {
		if deadline := work.requestDeadline(); deadline != 0 && time.Now().UnixNano() > deadline {
			return nil, false
		}
	}
	num, den, err := cp.integrandOnCurve()
	if err != nil {
		tracer.AddStep(curvePresentationTraceTitle, "A second presentation of the curve was not used: "+err.Error()+".", "")
		return nil, false
	}
	tracer.AddStep(curvePresentationTraceTitle,
		"The algebraic integrator left the integrand undecided in the tower as it was built. Here "+cp.changes()+
			". The integrand is integrated in "+cp.describe()+"."+cp.integratorNote(), "")
	// Steps mode: the steps of the inner run are nested below this one, which defines the generators
	// they use. A run that decides nothing leaves no step behind.
	rec := field.recorder()
	step := cp.beginStep(rec, num, den)
	inner, err := cp.integrateInPresentation(num, den, tracer)
	if err != nil || inner == nil {
		rec.Discard(step)
		tracer.AddStep(curvePresentationTraceTitle, "The second presentation was left undecided as well; the result of the first stands.", "")
		return nil, false
	}
	switch {
	case inner.IsElementary && inner.CertifiedInFunctionField:
	case !inner.IsElementary && strings.TrimSpace(inner.NonElementaryReason) != "":
		// A proof over the subfield is a proof over the tower when the tower is an elementary
		// extension of it (file comment of curve_presentation_plan.go), and, as for every mixed-case
		// proof, when the integrand's constants are those the proof was made with (52pib).
		if !cp.droppedAreElementary() {
			rec.Discard(step)
			tracer.AddStep(curvePresentationTraceTitle, "The second presentation proves that no elementary integral exists over the subfield, but the tower is not known to be an elementary extension of it; the proof is not used.", "")
			return nil, false
		}
		if blocked := mixedProofBlockedByConstants(field, fNum, fDen); blocked != "" {
			rec.Discard(step)
			tracer.AddStep(curvePresentationTraceTitle, "Withholding the non-elementarity proof of the second presentation because "+blocked+".", "")
			return nil, false
		}
	default:
		rec.Discard(step)
		tracer.AddStep(curvePresentationTraceTitle, "The second presentation was left undecided as well; the result of the first stands.", "")
		return nil, false
	}
	out, err := cp.transportResult(inner)
	if err != nil {
		rec.Discard(step)
		tracer.AddStep(curvePresentationTraceTitle, "The result of the second presentation was not written in the tower's generators ("+err.Error()+"); the result of the first stands.", "")
		return nil, false
	}
	if !out.IsElementary {
		out.NonElementaryReason += "; proved in " + cp.describe() + ", of which the tower is an elementary extension"
		if step != nil {
			step.AddOutput("verdict", FieldValue{Tower: "no elementary integral over the subfield, and the tower is an elementary extension of it"})
		}
		rec.End(step)
		tracer.AddStep(curvePresentationTraceTitle, "The second presentation proves that the integral is not elementary, and the tower is an elementary extension of the subfield, so the proof holds in the tower.", "")
		return out, true
	}
	if step != nil {
		step.AddOutput("antiderivative, in the tower's generators", FieldValue{Tower: FormatIntegrationResult(out, field.BaseVar)})
	}
	rec.End(step)
	tracer.AddStep(curvePresentationTraceTitle, "The antiderivative found in the second presentation is written in the tower's own generators; its exact certificate carries over, because the subfield's generators are elements of the tower with the same derivation.", "")
	return out, true
}
