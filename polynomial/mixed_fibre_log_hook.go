package polynomial

import (
	"sync"
	"time"
)

// mixed_fibre_log_hook.go (Ferratica-dg5h2): the logarithm constructions of the exponential
// mixed case, ahead of the compositum hang guard of integrateAlgebraicWrapper.
//
// The guard (compositumRadicalModelTooLarge) counts every radical of the field, those in the exponent
// of θ included, because the generic integrator computes norms over the whole compositum. So the
// curve y^3 = x^3 + exp(s), s = sqrt(x^2+1), was declined at degree 2*3 = 6 with nothing tried. The
// constructions treat s as a coefficient. They run on the one curve y^n = g over θ and form no norm
// over it: a sheet of the fibre over θ = 0 gives the logarithms in closed form, and one exact
// differentiation accepts or rejects them. The norms that check denominators run over the generators
// below θ only.
//
// When they fail on the integrand itself, the algebraic part is removed first (Ferratica-l50jz,
// algebraic/mixed_exponential_algebraic_base.go): Hermite reduction on the same curve over θ, and
// Risch equations over the field below θ, which end in differential systems over Q(x) whose size that
// file bounds. No residue norm is formed there either.

// MixedFibreLogIntegrator integrates fNum/fDen on the radical curve minimalPoly in curveVar over
// theta = exp(eta) by those steps alone. handled=true is an antiderivative verified exactly on
// the curve. handled=false says nothing about the integral.
type MixedFibreLogIntegrator func(fNum, fDen, minimalPoly *PolyOverField, theta, curveVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (result *IntegrationResult, handled bool)

var (
	mixedFibreLogIntegrator   MixedFibreLogIntegrator
	mixedFibreLogIntegratorMu sync.RWMutex
)

// RegisterMixedFibreLogIntegrator registers the constructions. The algebraic package calls it from an
// init function, as it does RegisterAlgebraicIntegrator.
func RegisterMixedFibreLogIntegrator(fn MixedFibreLogIntegrator) {
	mixedFibreLogIntegratorMu.Lock()
	defer mixedFibreLogIntegratorMu.Unlock()
	mixedFibreLogIntegrator = fn
}

func getMixedFibreLogIntegrator() MixedFibreLogIntegrator {
	mixedFibreLogIntegratorMu.RLock()
	defer mixedFibreLogIntegratorMu.RUnlock()
	return mixedFibreLogIntegrator
}

// decideFibreLogsAheadOfHangGuard runs the constructions for a field the hang guard is about to
// decline. ok=false is "not handled": the guard declines exactly as it did before.
func decideFibreLogsAheadOfHangGuard(fNum, fDen *PolyOverField, ext *Extension, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	integrate := getMixedFibreLogIntegrator()
	if integrate == nil || ext == nil || ext.MinimalPoly == nil || field == nil {
		return nil, false
	}
	if work := field.routeWork; work != nil {
		if deadline := work.requestDeadline(); deadline != 0 && time.Now().UnixNano() > deadline {
			return nil, false
		}
	}
	theta := algebraicWrapperBaseVar(ext, field)
	if base := field.GetExtension(theta); base == nil || base.Type != ExtensionExp {
		return nil, false
	}
	res, ok := integrate(fNum, fDen, ext.MinimalPoly, theta, ext.Var, field.DerivOp, field, tracer)
	if !ok || res == nil || !res.IsElementary || !res.CertifiedInFunctionField {
		return nil, false
	}
	if len(res.LogParts) > 0 {
		if err := applyRiobooSimplificationFn(res, ext.Var); err != nil {
			return nil, false
		}
	}
	return res, true
}
