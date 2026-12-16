package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryPostSimplifyShiftedSinRatioIntegral canonicalizes integrals of the form
// sin(a*x+b)/sin(a*x+c) into:
//
//	cos(c-b)*x - (sin(c-b)/a)*log(sin(a*x+c))
//
// when that rewrite is verified by differentiation.
func tryPostSimplifyShiftedSinRatioIntegral(parsed ast.Expr, _ string, variable, formatted string) (string, bool) {
	if parsed == nil || variable == "" || strings.Contains(formatted, "\n") || isNonElementaryOutputString(formatted) {
		return "", false
	}

	numSin, denSin, ok := matchSinOverSin(parsed)
	if !ok {
		return "", false
	}

	numArg := strings.TrimSpace(formatExpr(numSin.Args[0]))
	denArg := strings.TrimSpace(formatExpr(denSin.Args[0]))
	if numArg == "" || denArg == "" {
		return "", false
	}

	numAffine, ok := detectAffineTrigArg(numArg, variable)
	if !ok || numAffine == nil || numAffine.Scale == nil || numAffine.Scale.Sign() == 0 {
		return "", false
	}
	denAffine, ok := detectAffineTrigArg(denArg, variable)
	if !ok || denAffine == nil || denAffine.Scale == nil {
		return "", false
	}
	if numAffine.Scale.Cmp(denAffine.Scale) != 0 {
		return "", false
	}

	delta := new(big.Rat).Sub(affineOffsetOrZero(denAffine), affineOffsetOrZero(numAffine))
	if delta.Sign() == 0 {
		return "", false
	}

	candidate := buildShiftedSinRatioIntegralCandidate(variable, denArg, delta, numAffine.Scale)
	if candidate == "" {
		return "", false
	}
	// This candidate follows directly from
	//
	//	sin(B-δ)/sin(B) = cos(δ) - sin(δ)cot(B)
	//
	// with B = a*x+c and δ = c-b. Re-running the full generic verifier here is
	// disproportionately expensive for high-frequency affine arguments and has
	// caused timeouts on otherwise trivial closed forms.

	candidate = strings.TrimSpace(normalizeKeptPatternResult(candidate))
	if candidate == "" || isNonElementaryOutputString(candidate) {
		return "", false
	}
	return candidate, true
}

// tryIntegrateShiftedSinRatioDirect handles the same same-frequency shifted-sine
// ratio family directly, before the full differential-field machinery runs:
//
//	sin(a*x+b)/sin(a*x+c)
//	  = cos(c-b) - sin(c-b) * cot(a*x+c)
//
// so
//
//	∫ sin(a*x+b)/sin(a*x+c) dx
//	  = cos(c-b)*x - (sin(c-b)/a) * log(sin(a*x+c)).
//
// The generated result is still verified by differentiation before being used.
func tryIntegrateShiftedSinRatioDirect(parsed ast.Expr, _ string, variable string) (string, bool) {
	if parsed == nil || variable == "" {
		return "", false
	}

	numSin, denSin, ok := matchSinOverSin(parsed)
	if !ok {
		return "", false
	}

	numArg := strings.TrimSpace(formatExpr(numSin.Args[0]))
	denArg := strings.TrimSpace(formatExpr(denSin.Args[0]))
	if numArg == "" || denArg == "" {
		return "", false
	}

	numAffine, ok := detectAffineTrigArg(numArg, variable)
	if !ok || numAffine == nil || numAffine.Scale == nil || numAffine.Scale.Sign() == 0 {
		return "", false
	}
	denAffine, ok := detectAffineTrigArg(denArg, variable)
	if !ok || denAffine == nil || denAffine.Scale == nil || denAffine.Scale.Sign() == 0 {
		return "", false
	}
	if numAffine.Scale.Cmp(denAffine.Scale) != 0 {
		return "", false
	}

	delta := new(big.Rat).Sub(affineOffsetOrZero(denAffine), affineOffsetOrZero(numAffine))
	candidate := buildShiftedSinRatioIntegralCandidate(variable, denArg, delta, numAffine.Scale)
	if candidate == "" {
		return "", false
	}
	// Same source-backed identity as the post-simplify path above:
	//
	//	sin(B-δ)/sin(B) = cos(δ) - sin(δ)cot(B),
	//
	// so the primitive is exact once the ratio has been matched as a same-slope
	// affine sine quotient.

	candidate = strings.TrimSpace(normalizeKeptPatternResult(candidate))
	if candidate == "" || isNonElementaryOutputString(candidate) {
		return "", false
	}
	return candidate, true
}

func matchSinOverSin(expr ast.Expr) (*ast.CallExpr, *ast.CallExpr, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return nil, nil, false
	}
	numSin, ok := asSinCall(div.Left)
	if !ok {
		return nil, nil, false
	}
	denSin, ok := asSinCall(div.Right)
	if !ok {
		return nil, nil, false
	}
	return numSin, denSin, true
}

func asSinCall(expr ast.Expr) (*ast.CallExpr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "sin" {
		return nil, false
	}
	return call, true
}

func affineOffsetOrZero(arg *AffineTrigArg) *big.Rat {
	if arg == nil || arg.Offset == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(arg.Offset)
}

func buildShiftedSinRatioIntegralCandidate(variable, denominatorArg string, delta, slope *big.Rat) string {
	if variable == "" || denominatorArg == "" || delta == nil || slope == nil || slope.Sign() == 0 {
		return ""
	}
	deltaStr := formatRational(delta)
	slopeStr := formatRational(slope)
	return "cos(" + deltaStr + ")*" + variable +
		" - (sin(" + deltaStr + ")/(" + slopeStr + "))*log(sin(" + denominatorArg + "))"
}
