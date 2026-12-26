package polynomial

// curve_presentation_mixed.go (Ferratica-kxyhr.1): which integrator the hook runs on the
// second presentation.
//
// The plans of curve_presentation_plan.go differ in what the first run of the algebraic integrator
// has already done on the curve.
//
//   - Other generators (fewer exponentials, the other orientation), or a denominator cleared at a
//     normal place: the whole integrator runs again (integrateAlgebraicWrapper).
//   - A bare power (file comment of the plan, THE BARE POWER): Y = theta^c * y over the tower's own
//     generators. Trager's pipeline has run on this curve, because it rescales a generator that is
//     not integral by itself. The mixed case has not: it requires y integral over k[theta]
//     (Bronstein 1990, p.130) and declined, or it was never reached because the integrator took
//     the base-derivation rewrite (an integrand and a curve free of the generators below theta).
//     Only the mixed case runs, through the entry the nested-tower stage uses
//     (MixedTowerIntegrator, algebraic/mixed_tower_bridge.go): the integral basis of the curve of
//     Y, the mixed case, and an exact check of every antiderivative.
//
// A mixed-case call is run once per input in a request (the exact core and the string pipeline both
// arrive here), in the memo table of the nested-tower curve call under a namespace of its own. The
// outcome is a function of the key: the entry takes no deadline, and the rule that withholds a
// proof at the builder's constants is applied by the hook, on the caller's field, after the call.

// curvePresentationMixedNamespace prefixes the memo keys of the mixed-case call.
const curvePresentationMixedNamespace = "curvepresmixed1"

// integratorNote says, for the trace, that only the mixed case runs.
func (cp *curvePresentation) integratorNote() string {
	if !cp.barePower {
		return ""
	}
	return " Only the mixed case runs there: the generators are the tower's own, and Trager's pipeline, which rescales such a generator by itself, has already run on this curve."
}

// integrateInPresentation integrates num/den on the curve of the second presentation with the
// integrator the plan calls for. A nil result with a nil error is "not decided".
func (cp *curvePresentation) integrateInPresentation(num, den *PolyOverField, tracer Tracer) (*IntegrationResult, error) {
	top := cp.field.GetTopExtension()
	if !cp.barePower {
		return integrateAlgebraicWrapper(num, den, top, cp.field, tracer)
	}
	res := cp.mixedCaseOnCurve(num, den, top, tracer)
	if res == nil {
		return nil, nil
	}
	// The real-form step every elementary result with logarithms gets in the wrapper. The wrapper
	// returns its failure as an error; here it ends the attempt, which decides nothing.
	if res.IsElementary && len(res.LogParts) > 0 {
		if err := applyRiobooSimplificationFn(res, top.Var); err != nil {
			if tracer != nil {
				tracer.AddStep("Curve presentation",
					"The mixed case returned an antiderivative on the second presentation, and its logarithms could not be put in real form. The attempt is dropped; this is not a statement about the integral.", err.Error())
			}
			return nil, nil
		}
	}
	return res, nil
}

// mixedCaseOnCurve is the memoized mixed-case call. nil is "not decided": no integrator is
// registered, or the mixed case declined.
func (cp *curvePresentation) mixedCaseOnCurve(num, den *PolyOverField, top *Extension, tracer Tracer) *IntegrationResult {
	integrate := getMixedTowerIntegrator()
	if integrate == nil {
		return nil
	}
	baseVar := algebraicWrapperBaseVar(top, cp.field)
	run := func(t Tracer) *IntegrationResult {
		res, handled := integrate(num, den, top.MinimalPoly, baseVar, top.Var, cp.field.DerivOp, cp.field, t)
		if !handled {
			return nil
		}
		return res
	}
	work := cp.field.routeWork
	if work == nil {
		return run(tracer)
	}
	key, keyed := algebraicIntegratorCallKey(curvePresentationMixedNamespace, num, den, top.MinimalPoly, baseVar, top.Var, cp.field.DerivOp, cp.field)
	if !keyed {
		return run(tracer)
	}
	loud := tracerIsLoud(tracer)
	res, trace, hit, _ := work.nestedTowerOnce(key, func() (*IntegrationResult, []recordedTraceEvent, error) {
		if !loud {
			return run(tracer), nil, nil
		}
		rec := newRecordingTracer(tracer)
		return run(rec), rec.recorded(), nil
	})
	if hit && loud {
		replayAlgebraicCoreTrace(tracer, trace)
	}
	return res
}
