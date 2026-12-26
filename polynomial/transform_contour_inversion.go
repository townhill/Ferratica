package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

func inverseLaplaceResidueExprString(expr ast.Expr, transformVar, timeVar string) (string, error) {
	if expr == nil || expr.IsZero() {
		return "0", nil
	}
	if out, ok, err := inverseLaplaceResidueAdditive(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok := inverseLaplaceAbstractTransform(expr, transformVar, timeVar); ok {
		return out, nil
	}
	if out, ok, err := inverseLaplaceResidueTimeShift(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceResidueConstantFactor(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceBranchPower(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceGammaPower(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok := inverseLaplaceLinearPower(expr, transformVar, timeVar); ok {
		return out, nil
	}
	if out, ok, err := inverseLaplaceQuadratic(expr, transformVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseLaplaceRational(expr, transformVar, timeVar); ok {
		return out, err
	}
	return "", fmt.Errorf("inverse_laplace residue routing currently supports supported rational poles, branch powers, abstract transforms, and exp(-a*s) shifts")
}

func inverseFourierResidueExprString(expr ast.Expr, freqVar, timeVar string) (string, error) {
	if expr == nil || expr.IsZero() {
		return "0", nil
	}
	if out, ok, err := inverseFourierResidueAdditive(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok := inverseFourierAbstractTransform(expr, freqVar, timeVar); ok {
		return out, nil
	}
	if out, ok, err := inverseFourierResidueTimeShift(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseFourierResidueConstantFactor(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseFourierProductRule(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseFourierTable(expr, freqVar, timeVar); ok {
		return out, err
	}
	return "", fmt.Errorf("inverse_fourier residue routing currently supports supported rational decays, abstract transforms, exp(-i*a*w) shifts, and simple product-to-convolution forms")
}

func inverseLaplaceResidueAdditive(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false, nil
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return "", false, nil
	}
	left, err := inverseLaplaceResidueExprString(bin.Left, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	right, err := inverseLaplaceResidueExprString(bin.Right, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	if bin.Op == ast.BinaryAdd {
		out, err := addStandaloneStrings(left, right, timeVar)
		return out, true, err
	}
	out, err := subtractStandaloneStrings(left, right, timeVar)
	return out, true, err
}

func inverseFourierResidueAdditive(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false, nil
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return "", false, nil
	}
	left, err := inverseFourierResidueExprString(bin.Left, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	right, err := inverseFourierResidueExprString(bin.Right, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	if bin.Op == ast.BinaryAdd {
		out, err := addStandaloneStrings(left, right, timeVar)
		return out, true, err
	}
	out, err := subtractStandaloneStrings(left, right, timeVar)
	return out, true, err
}

func inverseLaplaceResidueTimeShift(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	shift, remaining, ok := peelNegativeExponentialFactorExtended(expr, transformVar)
	if !ok {
		return "", false, nil
	}
	base, err := inverseLaplaceResidueExprString(remaining, transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	shifted, err := substituteVarRawString(base, timeVar, ast.NewSub(ast.NewVariable(timeVar), cloneExprAST(shift)), timeVar)
	if err != nil {
		return "", true, err
	}
	shiftText := simplifyStandaloneFormattedExpr(shift, transformVar)
	return "heaviside(" + timeVar + " - " + shiftText + ")*(" + shifted + ")", true, nil
}

func inverseFourierResidueTimeShift(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	shift, remaining, ok := peelInverseFourierShiftFactor(expr, freqVar)
	if !ok {
		return "", false, nil
	}
	base, err := inverseFourierResidueExprString(remaining, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	shifted, err := substituteVarRawString(base, timeVar, ast.NewSub(ast.NewVariable(timeVar), cloneExprAST(shift)), timeVar)
	if err != nil {
		return "", true, err
	}
	return shifted, true, nil
}

func inverseLaplaceResidueConstantFactor(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) <= 1 {
		return "", false, nil
	}
	constFactors := make([]ast.Expr, 0, len(factors))
	depFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if containsVariable(factor, transformVar) {
			depFactors = append(depFactors, factor)
		} else {
			constFactors = append(constFactors, factor)
		}
	}
	if len(constFactors) == 0 || len(depFactors) == 0 {
		return "", false, nil
	}
	base, err := inverseLaplaceResidueExprString(rebuildMul(depFactors), transformVar, timeVar)
	if err != nil {
		return "", true, err
	}
	constText := simplifyStandaloneFormattedExpr(rebuildMul(constFactors), transformVar)
	out, err := multiplyStandaloneStrings(constText, base, timeVar)
	return out, true, err
}

func inverseFourierResidueConstantFactor(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) <= 1 {
		return "", false, nil
	}
	constFactors := make([]ast.Expr, 0, len(factors))
	depFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if containsVariable(factor, freqVar) {
			depFactors = append(depFactors, factor)
		} else {
			constFactors = append(constFactors, factor)
		}
	}
	if len(constFactors) == 0 || len(depFactors) == 0 {
		return "", false, nil
	}
	base, err := inverseFourierResidueExprString(rebuildMul(depFactors), freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	constText := simplifyStandaloneFormattedExpr(rebuildMul(constFactors), freqVar)
	out, err := multiplyStandaloneStrings(constText, base, timeVar)
	return out, true, err
}

func inverseLaplaceBranchPower(expr ast.Expr, transformVar, timeVar string) (string, bool, error) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return "", false, nil
	}
	numRat, ok := evalNumericRat(num)
	if !ok || numRat == nil || numRat.Cmp(big.NewRat(1, 1)) != 0 {
		return "", false, nil
	}

	base := den
	exp := big.NewRat(1, 1)
	if powBase, powExp, ok := matchPowerBase(den); ok {
		expRat, ok := evalNumericRat(powExp)
		if !ok || expRat == nil || expRat.Sign() <= 0 {
			return "", false, nil
		}
		base = powBase
		exp = expRat
	} else if call, ok := den.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 && strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "sqrt" {
		base = call.Args[0]
		exp = big.NewRat(1, 2)
	}

	coeff, constant, ok := symbolicAffine(base, transformVar)
	if !ok {
		return "", false, nil
	}
	coeffRat, okCoeff := evalNumericRat(coeff)
	constRat, okConst := evalNumericRat(constant)
	if !okCoeff || !okConst || coeffRat == nil || constRat == nil || coeffRat.Cmp(big.NewRat(1, 1)) != 0 {
		return "", false, nil
	}

	power := new(big.Rat).Sub(new(big.Rat).Set(exp), big.NewRat(1, 1))
	coeffText := reciprocalGammaText(exp)
	core := "1"
	switch {
	case power.Sign() == 0:
		core = "1"
	case power.Cmp(big.NewRat(1, 2)) == 0:
		core = "sqrt(" + timeVar + ")"
	default:
		core = rationalPowerText(timeVar, power)
	}
	if coeffText != "1" {
		core = multiplyStandaloneFactors(coeffText, core)
	}
	if constRat.Sign() != 0 {
		expCoeff := new(big.Rat).Neg(constRat)
		core = multiplyStandaloneFactors("exp(("+expCoeff.RatString()+")*"+timeVar+")", core)
	}
	return core, true, nil
}

func reciprocalGammaText(exp *big.Rat) string {
	if exp == nil {
		return "1"
	}
	if exp.Cmp(big.NewRat(1, 1)) == 0 {
		return "1"
	}
	if exp.Cmp(big.NewRat(1, 2)) == 0 {
		return "1/sqrt(pi)"
	}
	if exp.IsInt() && exp.Sign() > 0 {
		n := int(exp.Num().Int64())
		if n <= 2 {
			return "1"
		}
		return "1/(" + factorialBig(n-1).String() + ")"
	}
	return "1/(Gamma(" + exp.RatString() + "))"
}

func multiplyStandaloneFactors(left, right string) string {
	left = strings.TrimSpace(left)
	right = strings.TrimSpace(right)
	switch {
	case left == "" || left == "1":
		return right
	case right == "" || right == "1":
		return left
	default:
		return left + "*(" + right + ")"
	}
}
