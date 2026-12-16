package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// IntegrateHyperbolic handles integration of pure hyperbolic function integrands
// by using known antiderivative formulas.
// This is a specialized path that bypasses the general exponential extension integration.
//
// Known antiderivatives:
//
//	∫ sinh(u) du = cosh(u)
//	∫ cosh(u) du = sinh(u)
//	∫ tanh(u) du = log(cosh(u))
//	∫ coth(u) du = log|sinh(u)|
//	∫ sech(u) du = 2*arctan(exp(u))
//	∫ csch(u) du = log|tanh(u/2)|
//
// For scaled arguments u = a*x, we apply the chain rule: ∫ f(a*x) dx = (1/a) * F(a*x)
//
// IMPORTANT: Only matches SIMPLE hyperbolic functions (degree 1, coefficient 1).
// Expressions like sinh(x)^2, sinh(x)*cosh(x), or 2*sinh(x) fall through to
// the exponential extension path.
func IntegrateHyperbolic(fNum, fDen *PolyOverField, field *DifferentialField) (*IntegrationResult, bool) {
	// Check if this is a single hyperbolic function (fNum = hyp(arg), fDen = 1)
	if fDen == nil || !fDen.IsOne() {
		return nil, false
	}

	// Check if fNum is a constant PolyOverField wrapping a hyperbolic variable
	// Structure: fNum.Var = "", fNum.Const = RationalFunc where Num is just "sinh(x)"
	if fNum.Var == "" && fNum.Head == nil && fNum.Const != nil {
		if fNum.Const.Den != nil && fNum.Const.Den.IsOne() {
			// CRITICAL: Verify the numerator is a simple variable polynomial (degree 1, coeff 1)
			if isSimpleVariablePolyMV(fNum.Const.Num) {
				hypVar := fNum.Const.Num.Var
				if hf, arg, ok := parseHyperbolicVarString(hypVar); ok {
					return integrateSimpleHyperbolic(hf, arg, field)
				}
			}
		}
	}

	// Check if fNum's main variable is a hyperbolic function
	if hf, arg, ok := parseHyperbolicVarString(fNum.Var); ok {
		// Check if it's just the variable (degree 1, coeff 1, no constant term)
		if fNum.Const == nil || fNum.Const.IsZero() {
			if fNum.Head != nil && fNum.Head.Next == nil && fNum.Head.Exp == 1 {
				if fNum.Head.Coeff != nil && fNum.Head.Coeff.IsOne() {
					return integrateSimpleHyperbolic(hf, arg, field)
				}
			}
		}
	}

	return nil, false
}

// isSimpleVariablePolyMV returns true if p is just "v" (the variable with power 1, coeff 1).
// For example, returns true for "sinh(x)" but false for "sinh(x)^2" or "2*sinh(x)".
func isSimpleVariablePolyMV(p *PolyMV) bool {
	if p == nil || p.Var == "" {
		return false
	}
	// Must have no constant term
	if p.Const != nil && p.Const.Sign() != 0 {
		return false
	}
	// Must have exactly one term
	if p.Head == nil || p.Head.Next != nil {
		return false
	}
	// Term must be v^1
	if p.Head.Exp != 1 {
		return false
	}
	// Coefficient must be 1 (the constant polynomial "1")
	coeff := p.Head.Coeff
	if coeff == nil {
		return false
	}
	// A *PolyMV coefficient represents 1 if: Var="", Head=nil, Const=1
	if coeff.Var != "" || coeff.Head != nil {
		return false
	}
	if coeff.Const == nil || coeff.Const.Cmp(big.NewRat(1, 1)) != 0 {
		return false
	}
	return true
}

// integrateSimpleHyperbolic computes the integral of a single hyperbolic function.
func integrateSimpleHyperbolic(hf HyperbolicFunction, arg string, field *DifferentialField) (*IntegrationResult, bool) {
	// Parse the argument to extract the scale factor
	a, _, ok := parseAffineArg(arg, field.BaseVar)
	if !ok {
		return nil, false
	}

	// Compute antiderivative
	var antiderivStr string
	switch hf {
	case HypSinh:
		// ∫ sinh(u) du = cosh(u)
		antiderivStr = fmt.Sprintf("cosh(%s)", arg)
	case HypCosh:
		// ∫ cosh(u) du = sinh(u)
		antiderivStr = fmt.Sprintf("sinh(%s)", arg)
	case HypTanh:
		// ∫ tanh(u) du = log(cosh(u))
		antiderivStr = fmt.Sprintf("log(cosh(%s))", arg)
	case HypCoth:
		// ∫ coth(u) du = log(sinh(u))
		antiderivStr = fmt.Sprintf("log(sinh(%s))", arg)
	case HypSech:
		// ∫ sech(u) du = 2*arctan(exp(u))
		antiderivStr = fmt.Sprintf("2*atan(exp(%s))", arg)
	case HypCsch:
		// ∫ csch(u) du = log(tanh(u/2))
		// Simplified: log(tanh(arg/2))
		if arg == field.BaseVar {
			antiderivStr = fmt.Sprintf("log(tanh(%s/2))", arg)
		} else {
			antiderivStr = fmt.Sprintf("log(tanh((%s)/2))", arg)
		}
	default:
		return nil, false
	}

	// Apply chain rule factor: (1/a) * antiderivative
	if a.Cmp(big.NewRat(1, 1)) != 0 {
		// Create (1/a) factor
		aInv := new(big.Rat).Inv(a)
		antiderivStr = fmt.Sprintf("(%s)*%s", formatRat(aInv), antiderivStr)
	}

	// Create result with hyperbolic-specific string output
	result := &IntegrationResult{
		RationalPartNum: NewPolyOverFieldConst(rationalZero),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		LogParts:        nil,
		IsElementary:    true,
		TrigArg:         "hyperbolic:" + antiderivStr, // Store antiderivative string in TrigArg
	}

	return result, true
}

// formatRat formats a *big.Rat as a string.
func formatRat(r *big.Rat) string {
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

// ExtractHyperbolicResult extracts the hyperbolic antiderivative string if present.
func ExtractHyperbolicResult(result *IntegrationResult) (string, bool) {
	if result == nil {
		return "", false
	}
	if strings.HasPrefix(result.TrigArg, "hyperbolic:") {
		return strings.TrimPrefix(result.TrigArg, "hyperbolic:"), true
	}
	return "", false
}
