package polynomial

import "fmt"

// minimalPolyForRadicalExtension builds the defining polynomial t^n - f = 0 for a simple
// radical extension k(t) with t^n = f ∈ k.
//
// This is used to route simple-radical integration problems through the registered
// algebraic integrator (Trager-style) when desired.
func minimalPolyForRadicalExtension(ext *RadicalExtension) (*PolyOverField, error) {
	if ext == nil {
		return nil, fmt.Errorf("nil extension")
	}
	if ext.Var == "" {
		return nil, fmt.Errorf("missing extension variable")
	}
	if ext.Degree <= 1 {
		return nil, fmt.Errorf("invalid radical degree %d", ext.Degree)
	}
	if ext.Radicand == nil || ext.Radicand.IsZero() {
		return nil, fmt.Errorf("invalid radicand")
	}
	// Treat f as a constant coefficient in the extension variable.
	return constructMinimalPolyNthRoot(ext.Var, NewPolyOverFieldConst(ext.Radicand), ext.Degree), nil
}

// integrateRadicalViaRegisteredAlgebraicIntegrator attempts to integrate a ∈ k(t) by
// delegating to the registered algebraic integrator (from the algebraic package).
//
// Returns (result, true, nil) when the algebraic integrator is available and was invoked.
// Returns (nil, false, nil) when no algebraic integrator is registered.
func integrateRadicalViaRegisteredAlgebraicIntegrator(
	a *RationalFunc,
	D *DiffOperator,
	ext *RadicalExtension,
	baseVar string,
	field *DifferentialField,
) (*RadicalIntegrationResult, bool, error) {
	algIntegrator := getAlgebraicIntegrator()
	if algIntegrator == nil {
		return nil, false, nil
	}
	if a == nil {
		return nil, true, fmt.Errorf("nil integrand")
	}
	if ext == nil {
		return nil, true, fmt.Errorf("nil extension")
	}

	minPoly, err := minimalPolyForRadicalExtension(ext)
	if err != nil {
		return nil, true, err
	}

	num := RationalFuncToPolyOverField(NewRationalFunc(a.Num, polyOne), ext.Var)
	den := RationalFuncToPolyOverField(NewRationalFunc(a.Den, polyOne), ext.Var)
	if den == nil || den.IsZero() {
		den = NewPolyOverFieldConst(NewRationalOne())
	}

	// Same request, same input: run Trager's algorithm once (Ferratica-e5gy2). The exact
	// core and the string cascade both reach this call through the simple-radical fast path.
	work := ext.routeWork
	if work == nil && field != nil {
		work = field.routeWork
	}
	res, err := memoizedRadicalAdapterCall(work, algIntegrator, num, den, minPoly, baseVar, ext.Var, D, field)
	if err != nil {
		return nil, true, err
	}
	if res == nil {
		return nil, true, fmt.Errorf("algebraic integrator returned nil result")
	}

	intRF, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
	if err != nil {
		return nil, true, err
	}

	return &RadicalIntegrationResult{
		Integral:   intRF,
		LogParts:   res.LogParts,
		Elementary: res.IsElementary,
	}, true, nil
}
