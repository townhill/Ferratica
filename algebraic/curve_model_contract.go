package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"strings"
)

// CurveModelDeclineReason is a typed reason for refusing to treat a presented
// K(x)[y]/<F> algebra as a single validated algebraic function field.
type CurveModelDeclineReason string

const (
	CurveModelInvalid                          CurveModelDeclineReason = "invalid_curve_model"
	CurveModelUnsupportedCoefficientDomain     CurveModelDeclineReason = "unsupported_coefficient_domain"
	CurveModelReducibleFunctionAlgebraRequired CurveModelDeclineReason = "reducible_function_algebra_required"
	CurveModelSingularRequiresNormalization    CurveModelDeclineReason = "singular_model_requires_normalization"
	CurveModelChangeBudgetExceeded             CurveModelDeclineReason = "model_change_budget_exceeded"
)

// CurveModelError reports a validated typed decline rather than allowing lower
// algorithms to fail later in modular inversions, squarefree routines, or place
// construction.
type CurveModelError struct {
	Reason  CurveModelDeclineReason
	Message string
}

func (e *CurveModelError) Error() string {
	if e == nil {
		return "algebraic curve model error"
	}
	if e.Message == "" {
		return fmt.Sprintf("algebraic curve model declined: %s", e.Reason)
	}
	return fmt.Sprintf("algebraic curve model declined: %s: %s", e.Reason, e.Message)
}

func newCurveModelError(reason CurveModelDeclineReason, format string, args ...interface{}) *CurveModelError {
	msg := ""
	if format != "" {
		msg = fmt.Sprintf(format, args...)
	}
	return &CurveModelError{Reason: reason, Message: msg}
}

// IsCurveModelDecline reports whether err contains a CurveModelError with the
// requested reason.
func IsCurveModelDecline(err error, reason CurveModelDeclineReason) bool {
	var modelErr *CurveModelError
	if !errors.As(err, &modelErr) {
		return false
	}
	return modelErr.Reason == reason
}

// CurveModelContract records the invariants verified for an algebraic curve
// presentation F(x,y)=0. Trager's algebraic integration pipeline works in a
// single function field K(x)[y]/<F>; Schultz §7 handles reducible function
// algebras separately. This contract keeps that boundary explicit.
type CurveModelContract struct {
	Extension *AlgebraicExtension
	BaseVar   string
	ExtVar    string
	Degree    int

	LeadingCoeff *polynomial.RationalFunc
	IsMonic      bool

	RepeatedFactorInExtVar bool
	IsReducible            bool
	ComponentCount         int
}

// ValidateCurveModel checks the cheap structural invariants common to every
// algebraic-function-field route. It does not require irreducibility; callers
// that need a genuine field should use ValidateFunctionFieldModel.
func ValidateCurveModel(ext *AlgebraicExtension) (*CurveModelContract, error) {
	return validateCurveModel(ext, false)
}

// ValidateFunctionFieldModel checks that the presentation is safe to consume as
// one function field. Reducible function algebras must route through
// DetectFunctionAlgebra / IntegrateOnFunctionAlgebra instead.
func ValidateFunctionFieldModel(ext *AlgebraicExtension) (*CurveModelContract, error) {
	return validateCurveModel(ext, true)
}

func validateCurveModel(ext *AlgebraicExtension, requireSingleField bool) (*CurveModelContract, error) {
	if ext == nil {
		return nil, newCurveModelError(CurveModelInvalid, "missing algebraic extension")
	}
	if ext.BaseVar == "" {
		return nil, newCurveModelError(CurveModelInvalid, "base variable must not be empty")
	}
	if ext.ExtVar == "" {
		return nil, newCurveModelError(CurveModelInvalid, "extension variable must not be empty")
	}
	if ext.BaseVar == ext.ExtVar {
		return nil, newCurveModelError(CurveModelInvalid, "base and extension variables must be distinct")
	}

	M := ext.MinimalPoly
	if M == nil || M.IsZero() {
		return nil, newCurveModelError(CurveModelInvalid, "minimal polynomial must not be nil or zero")
	}
	if M.Var != ext.ExtVar {
		return nil, newCurveModelError(CurveModelInvalid, "minimal polynomial variable %q does not match extension variable %q", M.Var, ext.ExtVar)
	}

	deg := M.Degree()
	if deg <= 0 {
		return nil, newCurveModelError(CurveModelInvalid, "minimal polynomial must have positive degree in %s", ext.ExtVar)
	}

	lc := M.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, newCurveModelError(CurveModelInvalid, "minimal polynomial has zero leading coefficient")
	}
	lc = lc.Simplify()
	if lc == nil || lc.IsZero() {
		return nil, newCurveModelError(CurveModelInvalid, "minimal polynomial leading coefficient simplified to zero")
	}
	if err := validateCurveModelCoefficientDomain(M, ext.ExtVar); err != nil {
		return nil, err
	}

	contract := &CurveModelContract{
		Extension:    ext,
		BaseVar:      ext.BaseVar,
		ExtVar:       ext.ExtVar,
		Degree:       deg,
		LeadingCoeff: lc,
		IsMonic:      lc.IsOne(),
	}
	if !contract.IsMonic {
		return contract, newCurveModelError(CurveModelInvalid, "minimal polynomial must be monic in %s", ext.ExtVar)
	}

	if !requireSingleField {
		return contract, nil
	}

	dM, err := M.Differentiate()
	if err != nil {
		return contract, newCurveModelError(CurveModelUnsupportedCoefficientDomain, "failed to differentiate minimal polynomial: %v", err)
	}
	if dM == nil || dM.IsZero() {
		contract.RepeatedFactorInExtVar = true
		return contract, newCurveModelError(CurveModelSingularRequiresNormalization, "minimal polynomial is inseparable in %s", ext.ExtVar)
	}
	g, err := polynomial.PolyGCD(M, dM)
	if err != nil {
		return contract, newCurveModelError(CurveModelUnsupportedCoefficientDomain, "failed to test squarefreeness in %s: %v", ext.ExtVar, err)
	}
	if g != nil && !g.IsZero() && g.Degree() > 0 {
		contract.RepeatedFactorInExtVar = true
		return contract, newCurveModelError(CurveModelSingularRequiresNormalization, "minimal polynomial has repeated factor %v in %s", g, ext.ExtVar)
	}

	if algebra, ok := DetectFunctionAlgebra(ext); ok && algebra != nil && len(algebra.Components) > 1 {
		contract.IsReducible = true
		contract.ComponentCount = len(algebra.Components)
		return contract, newCurveModelError(CurveModelReducibleFunctionAlgebraRequired, "defining polynomial splits into %d function-field components", len(algebra.Components))
	}

	// NOTE: affine singular detection (DetectAffineSingularities) is intentionally NOT run here.
	// A y-separable model is a valid function-field model regardless of plane singularities, which
	// integral closure (ComputeIntegralBasis) normalizes; running a discriminant resultant on
	// every validation would duplicate the integral basis's own discriminant work on a hot path.
	// Detection is computed on demand only when classifying a resolution failure, and is exported
	// for explicit corpus/trace use.
	return contract, nil
}

// DetectAffineSingularities returns the affine singular support of the plane curve F(x,y)=0:
// the squarefree factors of the discriminant Disc_y(M) of multiplicity >= 2, whose roots are
// the finite x-coordinates of singular points. Requires a monic model separable in y (its
// discriminant is then a nonzero polynomial in the base variable). Returns an empty slice for a
// smooth affine model. This is exact detection only; resolution is integral closure's job.
func DetectAffineSingularities(ext *AlgebraicExtension) ([]*polynomial.PolyOverField, error) {
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
		return nil, fmt.Errorf("DetectAffineSingularities: nil/zero minimal polynomial")
	}
	if ext.MinimalPoly.Degree() <= 1 {
		return nil, nil // linear in y: rational, no curve singularity
	}
	discRat, err := polynomial.ComputeDiscriminant(ext.MinimalPoly)
	if err != nil {
		return nil, fmt.Errorf("DetectAffineSingularities: discriminant failed: %w", err)
	}
	if discRat == nil || discRat.IsZero() {
		// Zero discriminant ⇒ not separable in y; the separability gate handles that case.
		return nil, fmt.Errorf("DetectAffineSingularities: discriminant is zero (inseparable model)")
	}
	discPoly, err := rationalDiscToPoly(discRat, ext.BaseVar)
	if err != nil || discPoly == nil {
		return nil, fmt.Errorf("DetectAffineSingularities: discriminant is not polynomial in %s: %w", ext.BaseVar, err)
	}
	sqFactors, err := polynomial.Squarefree(discPoly)
	if err != nil {
		return nil, fmt.Errorf("DetectAffineSingularities: squarefree factorization failed: %w", err)
	}
	// sqFactors[i] is the product of irreducible factors of multiplicity exactly i (index 0 is
	// the content). Multiplicity >= 2 ⇒ a repeated discriminant root ⇒ an affine singular place.
	var support []*polynomial.PolyOverField
	for i := 2; i < len(sqFactors); i++ {
		if sqFactors[i] != nil && sqFactors[i].Degree() > 0 {
			support = append(support, sqFactors[i])
		}
	}
	return support, nil
}

// classifyAlgebraicResolutionError maps a raw integral-basis / Hermite failure on a singular
// model to a typed CurveModelError, so unresolved singular curves decline cleanly (Phase 1
// acceptance: "not Hermite reduction with invalid inversions") instead of surfacing internal
// resolution errors. The affine singular support is computed on demand (only on this error
// path, not per validation). Non-resolution errors and errors on smooth models are unchanged.
func classifyAlgebraicResolutionError(err error, ext *AlgebraicExtension) error {
	if err == nil {
		return nil
	}
	if _, ok := err.(*CurveModelError); ok {
		return err // already typed
	}
	msg := err.Error()
	if strings.Contains(msg, "too large") || strings.Contains(msg, "budget exceeded") {
		return newCurveModelError(CurveModelChangeBudgetExceeded, "%v", err)
	}
	resolutionFailure := strings.Contains(msg, "not coprime") ||
		strings.Contains(msg, "did not decrease discriminant") ||
		strings.Contains(msg, "cycled without discriminant descent") ||
		strings.Contains(msg, "without convergence")
	if resolutionFailure {
		if support, derr := DetectAffineSingularities(ext); derr == nil && len(support) > 0 {
			return newCurveModelError(CurveModelSingularRequiresNormalization,
				"integral closure could not resolve the affine singular support: %v", err)
		}
	}
	return err
}

func validateCurveModelCoefficientDomain(p *polynomial.PolyOverField, extVar string) error {
	checkCoeff := func(where string, rf *polynomial.RationalFunc) error {
		if rf == nil {
			return newCurveModelError(CurveModelUnsupportedCoefficientDomain, "%s coefficient is nil", where)
		}
		if rf.Num == nil || rf.Den == nil {
			return newCurveModelError(CurveModelUnsupportedCoefficientDomain, "%s coefficient has nil numerator or denominator", where)
		}
		if rf.Den.IsZero() {
			return newCurveModelError(CurveModelUnsupportedCoefficientDomain, "%s coefficient has zero denominator", where)
		}
		if polyMVContainsVar(rf.Num, extVar) || polyMVContainsVar(rf.Den, extVar) {
			return newCurveModelError(CurveModelUnsupportedCoefficientDomain, "%s coefficient depends on extension variable %s", where, extVar)
		}
		return nil
	}

	if p.Const != nil {
		if err := checkCoeff("constant", p.Const); err != nil {
			return err
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if err := checkCoeff(fmt.Sprintf("degree-%d", t.Exp), t.Coeff); err != nil {
			return err
		}
	}
	return nil
}

func validateAlgebraicFunctionForIntegration(f *AlgebraicFunction) (*CurveModelContract, error) {
	if f == nil {
		return nil, newCurveModelError(CurveModelInvalid, "integrand must not be nil")
	}
	if f.Rep == nil {
		return nil, newCurveModelError(CurveModelInvalid, "integrand representation must not be nil")
	}
	return ValidateCurveModel(f.Extension)
}

func validateIntegralBasisForField(basis *IntegralBasis, ext *AlgebraicExtension) (*CurveModelContract, error) {
	if basis == nil {
		return nil, newCurveModelError(CurveModelInvalid, "integral basis is required")
	}
	if basis.Extension == nil {
		return nil, newCurveModelError(CurveModelInvalid, "integral basis has no extension")
	}
	if ext != nil && !sameAlgebraicExtensionModel(basis.Extension, ext) {
		return nil, newCurveModelError(CurveModelInvalid, "integral basis extension does not match integrand extension")
	}
	contract, err := ValidateFunctionFieldModel(basis.Extension)
	if err != nil {
		return contract, err
	}
	if basis.Degree != 0 && basis.Degree != contract.Degree {
		return contract, newCurveModelError(CurveModelInvalid, "integral basis degree %d does not match model degree %d", basis.Degree, contract.Degree)
	}
	if len(basis.Elements) != 0 && len(basis.Elements) != contract.Degree {
		return contract, newCurveModelError(CurveModelInvalid, "integral basis has %d elements for model degree %d", len(basis.Elements), contract.Degree)
	}
	for i, elem := range basis.Elements {
		if elem == nil || elem.Rep == nil || elem.Extension == nil {
			return contract, newCurveModelError(CurveModelInvalid, "integral basis element %d is incomplete", i)
		}
		if !sameAlgebraicExtensionModel(elem.Extension, basis.Extension) {
			return contract, newCurveModelError(CurveModelInvalid, "integral basis element %d belongs to a different extension", i)
		}
	}
	return contract, nil
}

func sameAlgebraicExtensionModel(a, b *AlgebraicExtension) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.MinimalPoly == nil || b.MinimalPoly == nil {
		return false
	}
	return a.BaseVar == b.BaseVar &&
		a.ExtVar == b.ExtVar &&
		a.MinimalPoly.String() == b.MinimalPoly.String()
}
