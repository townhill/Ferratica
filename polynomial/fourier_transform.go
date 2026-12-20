package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// FourierString computes a supported symbolic Fourier transform using
// F(w) = integral_{-inf}^{inf} f(t) exp(-i*w*t) dt.
func FourierString(expr, timeVar, freqVar string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	freqVar = normalizeStandaloneVariable(freqVar, "w")

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, timeVar)
	return fourierExprString(parsed, timeVar, freqVar)
}

// InverseFourierString computes a supported symbolic inverse Fourier transform using
// f(t) = (1/(2*pi)) integral_{-inf}^{inf} F(w) exp(i*w*t) dw.
func InverseFourierString(expr, freqVar, timeVar string) (string, error) {
	return InverseFourierMethodString(expr, freqVar, timeVar, "auto")
}

// InverseFourierMethodString computes a supported symbolic inverse Fourier transform
// and allows explicit routing hints such as "auto" or "residue".
func InverseFourierMethodString(expr, freqVar, timeVar, method string) (string, error) {
	freqVar = normalizeStandaloneVariable(freqVar, "w")
	timeVar = normalizeStandaloneVariable(timeVar, "t")

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, freqVar)
	switch strings.ToLower(strings.TrimSpace(method)) {
	case "", "auto":
		return inverseFourierExprString(parsed, freqVar, timeVar)
	case "residue":
		return inverseFourierResidueExprString(parsed, freqVar, timeVar)
	default:
		return "", fmt.Errorf("unsupported inverse_fourier method %q", method)
	}
}

func fourierExprString(expr ast.Expr, timeVar, freqVar string) (string, error) {
	if expr == nil || expr.IsZero() {
		return "0", nil
	}
	if out, ok, err := fourierAdditive(expr, timeVar, freqVar); ok {
		return out, err
	}
	if out, ok, err := fourierConstantFactor(expr, timeVar, freqVar); ok {
		return out, err
	}
	if out, ok, err := fourierModulationRule(expr, timeVar, freqVar); ok {
		return out, err
	}
	if out, ok, err := fourierDerivativeRule(expr, timeVar, freqVar); ok {
		return out, err
	}
	if out, ok, err := fourierTimeMultiplication(expr, timeVar, freqVar); ok {
		return out, err
	}
	if out, ok, err := fourierConvolutionRule(expr, timeVar, freqVar); ok {
		return out, err
	}
	if out, ok := fourierTable(expr, timeVar, freqVar); ok {
		return out, nil
	}
	if out, ok := fourierImpulseTransform(expr, timeVar, freqVar); ok {
		return out, nil
	}
	if out, ok := fourierAbstractFunction(expr, timeVar, freqVar); ok {
		return out, nil
	}
	return "", fmt.Errorf("fourier currently supports linear combinations, supported Gaussian/decay tables, modulation, differentiation, t-multiplication, convolution, and simple abstract affine inputs")
}

func inverseFourierExprString(expr ast.Expr, freqVar, timeVar string) (string, error) {
	if expr == nil || expr.IsZero() {
		return "0", nil
	}
	if out, ok, err := inverseFourierAdditive(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok := inverseFourierAbstractTransform(expr, freqVar, timeVar); ok {
		return out, nil
	}
	if out, ok, err := inverseFourierTimeShift(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseFourierConstantFactor(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseFourierProductRule(expr, freqVar, timeVar); ok {
		return out, err
	}
	if out, ok, err := inverseFourierTable(expr, freqVar, timeVar); ok {
		return out, err
	}
	return "", fmt.Errorf("inverse_fourier currently supports supported Gaussian/decay tables, abstract transform symbols, time shifts, and simple product-to-convolution forms")
}

func fourierAdditive(expr ast.Expr, timeVar, freqVar string) (string, bool, error) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false, nil
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return "", false, nil
	}
	left, err := fourierExprString(bin.Left, timeVar, freqVar)
	if err != nil {
		return "", true, err
	}
	right, err := fourierExprString(bin.Right, timeVar, freqVar)
	if err != nil {
		return "", true, err
	}
	if bin.Op == ast.BinaryAdd {
		out, err := addStandaloneStrings(left, right, freqVar)
		return out, true, err
	}
	out, err := subtractStandaloneStrings(left, right, freqVar)
	return out, true, err
}

func inverseFourierAdditive(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false, nil
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return "", false, nil
	}
	left, err := inverseFourierExprString(bin.Left, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	right, err := inverseFourierExprString(bin.Right, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	if bin.Op == ast.BinaryAdd {
		out, err := addTimeDomainOutputStrings(left, right, timeVar)
		return out, true, err
	}
	out, err := subtractTimeDomainOutputStrings(left, right, timeVar)
	return out, true, err
}

func fourierConstantFactor(expr ast.Expr, timeVar, freqVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) <= 1 {
		return "", false, nil
	}
	constFactors := make([]ast.Expr, 0, len(factors))
	depFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if containsVariable(factor, timeVar) {
			depFactors = append(depFactors, factor)
		} else {
			constFactors = append(constFactors, factor)
		}
	}
	if len(constFactors) == 0 || len(depFactors) == 0 {
		return "", false, nil
	}
	base, err := fourierExprString(rebuildMul(depFactors), timeVar, freqVar)
	if err != nil {
		return "", true, err
	}
	constText := simplifyStandaloneFormattedExpr(rebuildMul(constFactors), timeVar)
	out, err := multiplyStandaloneStrings(constText, base, freqVar)
	return out, true, err
}

func inverseFourierConstantFactor(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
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
	base, err := inverseFourierExprString(rebuildMul(depFactors), freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	constText := simplifyStandaloneFormattedExpr(rebuildMul(constFactors), freqVar)
	out, err := multiplyTimeDomainOutputStrings(constText, base, timeVar)
	return out, true, err
}

func addTimeDomainOutputStrings(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	return formatTimeDomainOutputAST(ast.NewAdd(leftExpr, rightExpr), variable), nil
}

func subtractTimeDomainOutputStrings(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	return formatTimeDomainOutputAST(ast.NewSub(leftExpr, rightExpr), variable), nil
}

func multiplyTimeDomainOutputStrings(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	return formatTimeDomainOutputAST(ast.NewMul(leftExpr, rightExpr), variable), nil
}

func formatTimeDomainOutputAST(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	cleaned := rewriteNeutralElements(cloneExprAST(expr))
	for i := 0; i < 2; i++ {
		cleaned = simplifyKnownConstantCallsAST(cleaned)
		cleaned = simplifyOutputAST(cleaned, variable)
		cleaned = rewriteNeutralElements(cleaned)
	}
	return ast.Format(cleaned)
}

func fourierModulationRule(expr ast.Expr, timeVar, freqVar string) (string, bool, error) {
	shift, remaining, ok := peelFourierModulationFactor(expr, timeVar)
	if !ok || remaining == nil {
		return "", false, nil
	}
	base, err := fourierExprString(remaining, timeVar, freqVar)
	if err != nil {
		return "", true, err
	}
	subst := ast.NewSub(ast.NewVariable(freqVar), cloneExprAST(shift))
	out, err := substituteVarRawString(base, freqVar, subst, freqVar)
	return out, true, err
}

func inverseFourierTimeShift(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	shift, remaining, ok := peelInverseFourierShiftFactor(expr, freqVar)
	if !ok || remaining == nil {
		return "", false, nil
	}
	base, err := inverseFourierExprString(remaining, freqVar, timeVar)
	if err != nil {
		return "", true, err
	}
	shiftText := formatRawStandaloneExpr(shift, timeVar)
	shifted, err := substituteVarRawString(base, timeVar, ast.NewSub(ast.NewVariable(timeVar), cloneExprAST(shift)), timeVar)
	if err != nil {
		return "", true, err
	}
	if strings.TrimSpace(shiftText) == "0" {
		return shifted, true, nil
	}
	return shifted, true, nil
}

func fourierDerivativeRule(expr ast.Expr, timeVar, freqVar string) (string, bool, error) {
	base, order, ok := matchDiffCall(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	baseTransform, err := fourierExprString(base, timeVar, freqVar)
	if err != nil {
		return "", true, err
	}
	factor := powerOfIW(freqVar, order)
	out, err := multiplyStandaloneStrings(factor, baseTransform, freqVar)
	return out, true, err
}

func fourierTimeMultiplication(expr ast.Expr, timeVar, freqVar string) (string, bool, error) {
	power, remaining, ok := peelTimePowerFactor(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	base, err := fourierExprString(remaining, timeVar, freqVar)
	if err != nil {
		return "", true, err
	}
	out, err := differentiateTransformString(base, freqVar, power)
	if err != nil {
		return "", true, err
	}
	return scaleByIPower(out, power, freqVar), true, nil
}

func fourierConvolutionRule(expr ast.Expr, timeVar, freqVar string) (string, bool, error) {
	left, right, localVar, ok := matchConvolutionCall(expr, timeVar)
	if !ok {
		return "", false, nil
	}
	leftFourier, err := fourierExprString(left, localVar, freqVar)
	if err != nil {
		return "", true, err
	}
	rightFourier, err := fourierExprString(right, timeVar, freqVar)
	if err != nil {
		return "", true, err
	}
	out, err := multiplyStandaloneStrings(leftFourier, rightFourier, freqVar)
	return out, true, err
}

func inverseFourierProductRule(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	factors := flattenMul(expr)
	if len(factors) != 2 {
		return "", false, nil
	}
	left, okLeft := inverseFourierAbstractTransform(factors[0], freqVar, timeVar)
	right, okRight := inverseFourierAbstractTransform(factors[1], freqVar, timeVar)
	if !okLeft || !okRight {
		return "", false, nil
	}
	leftTau, err := substituteVarRawString(left, timeVar, ast.NewVariable("tau"), timeVar)
	if err != nil {
		return "", true, err
	}
	return "(1/(2*pi))*conv(" + leftTau + ", " + right + ", tau, " + timeVar + ")", true, nil
}

func fourierTable(expr ast.Expr, timeVar, freqVar string) (string, bool) {
	if a, ok := matchGaussianKernel(expr, timeVar); ok {
		aText := a.RatString()
		return "sqrt(pi/(" + aText + "))*exp(-(" + powerExpr(freqVar, 2) + ")/(4*(" + aText + ")))", true
	}
	if a, ok := matchAbsDecayKernel(expr, timeVar); ok {
		aText := a.RatString()
		return "(2*(" + aText + "))/(((" + aText + "))^2 + " + powerExpr(freqVar, 2) + ")", true
	}
	if a, ok := matchCausalExponentialKernel(expr, timeVar); ok {
		aText := a.RatString()
		return "1/((" + aText + ") + i*" + freqVar + ")", true
	}
	return "", false
}

func inverseFourierTable(expr ast.Expr, freqVar, timeVar string) (string, bool, error) {
	if a, ok := matchGaussianKernel(expr, freqVar); ok {
		aText := a.RatString()
		return "(1/(2*sqrt(pi*(" + aText + "))))*exp(-(" + powerExpr(timeVar, 2) + ")/(4*(" + aText + ")))", true, nil
	}
	if out, ok := inverseFourierLorentzian(expr, freqVar, timeVar); ok {
		return out, true, nil
	}
	if out, ok := inverseFourierCausalPole(expr, freqVar, timeVar); ok {
		return out, true, nil
	}
	return "", false, nil
}

func fourierAbstractFunction(expr ast.Expr, timeVar, freqVar string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch name {
	case "u", "step", "heaviside", "sin", "cos", "sinh", "cosh", "exp", "sqrt", "log", "ln", "abs", "diff", "conv", "convolution":
		return "", false
	}
	// Ferratica-xxn1u: F_f(w) names the transform of an unknown f only.
	if transformKnowsFunction(call.Callee.Name) {
		return "", false
	}
	coeff, constant, ok := symbolicAffine(call.Args[0], timeVar)
	if !ok {
		return "", false
	}
	coeffText := formatRawStandaloneExpr(coeff, timeVar)
	constText := formatRawStandaloneExpr(constant, timeVar)
	base := "F_" + call.Callee.Name + "(" + freqVar + ")"
	switch {
	case coeffText == "1" && constText == "0":
		return base, true
	case constText == "0":
		return "(1/abs(" + coeffText + "))*F_" + call.Callee.Name + "((" + freqVar + ")/(" + coeffText + "))", true
	default:
		phase := "exp(i*((" + constText + ")/(" + coeffText + "))*" + freqVar + ")"
		return phase + "*(1/abs(" + coeffText + "))*F_" + call.Callee.Name + "((" + freqVar + ")/(" + coeffText + "))", true
	}
}

func inverseFourierAbstractTransform(expr ast.Expr, freqVar, timeVar string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	arg, ok := call.Args[0].(*ast.Symbol)
	if !ok || arg == nil || arg.Name != freqVar {
		return "", false
	}
	name := call.Callee.Name
	if !strings.HasPrefix(name, "F_") || len(name) <= 2 {
		return "", false
	}
	return name[2:] + "(" + timeVar + ")", true
}

func peelFourierModulationFactor(expr ast.Expr, timeVar string) (ast.Expr, ast.Expr, bool) {
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return nil, nil, false
	}
	for i, factor := range factors {
		shift, ok := matchImaginaryModulation(factor, timeVar)
		if !ok {
			continue
		}
		rest := make([]ast.Expr, 0, len(factors)-1)
		rest = append(rest, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		return shift, rebuildMul(rest), true
	}
	return nil, nil, false
}

func peelInverseFourierShiftFactor(expr ast.Expr, freqVar string) (ast.Expr, ast.Expr, bool) {
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return nil, nil, false
	}
	for i, factor := range factors {
		shift, ok := matchInverseFourierShift(factor, freqVar)
		if !ok {
			continue
		}
		rest := make([]ast.Expr, 0, len(factors)-1)
		rest = append(rest, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		return shift, rebuildMul(rest), true
	}
	return nil, nil, false
}

func matchImaginaryModulation(expr ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" {
		return nil, false
	}
	coeff, ok := matchPureLinearCoefficient(call.Args[0], variable)
	if !ok {
		return nil, false
	}
	shift, ok := peelImaginaryUnit(coeff)
	if !ok {
		return nil, false
	}
	return shift, true
}

func matchInverseFourierShift(expr ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" {
		return nil, false
	}
	coeff, ok := matchPureLinearCoefficient(call.Args[0], variable)
	if !ok {
		return nil, false
	}
	shift, ok := peelImaginaryUnit(coeff)
	if !ok {
		return nil, false
	}
	return ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), shift), true
}

func matchPureLinearCoefficient(expr ast.Expr, variable string) (ast.Expr, bool) {
	coeff, constant, ok := symbolicAffine(expr, variable)
	if !ok || !constant.IsZero() {
		return nil, false
	}
	return coeff, true
}

func peelImaginaryUnit(expr ast.Expr) (ast.Expr, bool) {
	factors := flattenMul(expr)
	for i, factor := range factors {
		if !isImaginaryUnitFactor(factor) {
			continue
		}
		rest := make([]ast.Expr, 0, len(factors)-1)
		rest = append(rest, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		if len(rest) == 0 {
			return oneExprAST(), true
		}
		return rebuildMul(rest), true
	}
	return nil, false
}

func matchGaussianKernel(expr ast.Expr, variable string) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" {
		return nil, false
	}
	coeffs, ok := quadraticCoeffs(call.Args[0], variable)
	if !ok {
		return nil, false
	}
	if coeffs[0].Sign() != 0 || coeffs[1].Sign() != 0 || coeffs[2].Sign() >= 0 {
		return nil, false
	}
	return new(big.Rat).Neg(coeffs[2]), true
}

func matchAbsDecayKernel(expr ast.Expr, variable string) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" {
		return nil, false
	}
	factors := flattenMul(call.Args[0])
	if len(factors) < 2 {
		return nil, false
	}
	var coeff *big.Rat = big.NewRat(1, 1)
	foundAbs := false
	for _, factor := range factors {
		if isAbsOfVariable(factor, variable) {
			foundAbs = true
			continue
		}
		r, ok := evalNumericRat(factor)
		if !ok {
			return nil, false
		}
		coeff.Mul(coeff, r)
	}
	if !foundAbs || coeff.Sign() >= 0 {
		return nil, false
	}
	return new(big.Rat).Neg(coeff), true
}

func matchCausalExponentialKernel(expr ast.Expr, variable string) (*big.Rat, bool) {
	factors := flattenMul(expr)
	if len(factors) < 2 {
		return nil, false
	}
	var foundStep bool
	var decay *big.Rat
	for _, factor := range factors {
		if shift, ok := matchUnitStep(factor, variable); ok {
			if shift.IsZero() {
				foundStep = true
				continue
			}
		}
		if a, b, ok := matchExpLinear(factor, variable); ok && b.Sign() == 0 && a.Sign() < 0 {
			decay = new(big.Rat).Neg(a)
			continue
		}
		if !containsVariable(factor, variable) {
			continue
		}
		return nil, false
	}
	if !foundStep || decay == nil || decay.Sign() <= 0 {
		return nil, false
	}
	return decay, true
}

func inverseFourierLorentzian(expr ast.Expr, freqVar, timeVar string) (string, bool) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return "", false
	}
	numRat, ok := evalNumericRat(num)
	if !ok || numRat == nil || numRat.Sign() == 0 {
		return "", false
	}
	coeffs, ok := quadraticCoeffs(den, freqVar)
	if !ok || coeffs[2].Cmp(big.NewRat(1, 1)) != 0 || coeffs[1].Sign() != 0 || coeffs[0].Sign() <= 0 {
		return "", false
	}
	a, ok := exactSqrtRat(coeffs[0])
	if !ok || a.Sign() <= 0 {
		return "", false
	}
	scale := new(big.Rat).Quo(new(big.Rat).Set(numRat), new(big.Rat).Mul(big.NewRat(2, 1), a))
	base := "exp(-(" + a.RatString() + ")*abs(" + timeVar + "))"
	return scaleStandaloneFactor(base, scale), true
}

func inverseFourierCausalPole(expr ast.Expr, freqVar, timeVar string) (string, bool) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return "", false
	}
	numRat, ok := evalNumericRat(num)
	if !ok || numRat == nil || numRat.Cmp(big.NewRat(1, 1)) != 0 {
		return "", false
	}
	coeff, constant, ok := symbolicAffine(den, freqVar)
	if !ok {
		return "", false
	}
	if !isImaginaryUnitTimesOne(coeff) {
		return "", false
	}
	a, ok := evalNumericRat(constant)
	if !ok || a == nil || a.Sign() <= 0 {
		return "", false
	}
	return "u(" + timeVar + ")*exp(-(" + a.RatString() + ")*" + timeVar + ")", true
}

func isImaginaryUnitTimesOne(expr ast.Expr) bool {
	factors := flattenMul(expr)
	if len(factors) == 1 {
		if isImaginaryUnitFactor(factors[0]) {
			return true
		}
	}
	if len(factors) == 2 {
		var hasI bool
		var hasOne bool
		for _, factor := range factors {
			if isImaginaryUnitFactor(factor) {
				hasI = true
				continue
			}
			if rat, ok := evalNumericRat(factor); ok && rat.Cmp(big.NewRat(1, 1)) == 0 {
				hasOne = true
				continue
			}
		}
		return hasI && hasOne
	}
	return false
}

func isImaginaryUnitFactor(expr ast.Expr) bool {
	text := strings.ReplaceAll(formatRawStandaloneExpr(expr, "x"), " ", "")
	switch text {
	case "i", "(0+1i)", "0+1i":
		return true
	default:
		return false
	}
}

func powerOfIW(freqVar string, order int) string {
	if order <= 0 {
		return "1"
	}
	if order == 1 {
		return "(i*" + freqVar + ")"
	}
	return addPowerStandalone("(i*"+freqVar+")", order)
}

func scaleByIPower(expr string, order int, variable string) string {
	switch ((order % 4) + 4) % 4 {
	case 0:
		return expr
	case 1:
		return "(i)*(" + expr + ")"
	case 2:
		out, err := scaleStandaloneString(expr, big.NewRat(-1, 1), variable)
		if err == nil {
			return out
		}
		return "-(" + expr + ")"
	default:
		return "(-i)*(" + expr + ")"
	}
}

func symbolicAffine(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	switch n := expr.(type) {
	case *ast.Symbol:
		if n != nil && n.Name == variable {
			return oneExprAST(), zeroExprAST(), true
		}
		return zeroExprAST(), cloneExprAST(expr), true
	case *ast.NumberLiteral:
		return zeroExprAST(), cloneExprAST(expr), true
	case *ast.CallExpr:
		if !containsVariable(expr, variable) {
			return zeroExprAST(), cloneExprAST(expr), true
		}
		return nil, nil, false
	case *ast.UnaryExpr:
		if n == nil || n.Op != ast.UnaryMinus {
			return nil, nil, false
		}
		coeff, constant, ok := symbolicAffine(n.Expr, variable)
		if !ok {
			return nil, nil, false
		}
		minusOne := ast.NewNumberLiteral(big.NewRat(-1, 1))
		return rewriteNeutralElements(ast.NewMul(minusOne, coeff)), rewriteNeutralElements(ast.NewMul(minusOne, constant)), true
	case *ast.BinaryExpr:
		if n == nil {
			return nil, nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			leftCoeff, leftConst, okLeft := symbolicAffine(n.Left, variable)
			if !okLeft {
				return nil, nil, false
			}
			rightCoeff, rightConst, okRight := symbolicAffine(n.Right, variable)
			if !okRight {
				return nil, nil, false
			}
			if n.Op == ast.BinaryAdd {
				return rewriteNeutralElements(ast.NewAdd(leftCoeff, rightCoeff)), rewriteNeutralElements(ast.NewAdd(leftConst, rightConst)), true
			}
			return rewriteNeutralElements(ast.NewSub(leftCoeff, rightCoeff)), rewriteNeutralElements(ast.NewSub(leftConst, rightConst)), true
		case ast.BinaryMul:
			factors := flattenMul(expr)
			var dep ast.Expr
			constFactors := make([]ast.Expr, 0, len(factors))
			for _, factor := range factors {
				if containsVariable(factor, variable) {
					if dep != nil {
						return nil, nil, false
					}
					dep = factor
					continue
				}
				constFactors = append(constFactors, factor)
			}
			if dep == nil {
				return zeroExprAST(), cloneExprAST(expr), true
			}
			depCoeff, depConst, ok := symbolicAffine(dep, variable)
			if !ok || !depConst.IsZero() {
				return nil, nil, false
			}
			constExpr := rebuildMul(constFactors)
			return rewriteNeutralElements(ast.NewMul(constExpr, depCoeff)), zeroExprAST(), true
		case ast.BinaryDiv:
			if containsVariable(n.Right, variable) {
				return nil, nil, false
			}
			numCoeff, numConst, ok := symbolicAffine(n.Left, variable)
			if !ok {
				return nil, nil, false
			}
			den := cloneExprAST(n.Right)
			return rewriteNeutralElements(ast.NewDiv(numCoeff, den)), rewriteNeutralElements(ast.NewDiv(numConst, den)), true
		default:
			if !containsVariable(expr, variable) {
				return zeroExprAST(), cloneExprAST(expr), true
			}
		}
	}
	return nil, nil, false
}

func formatRawStandaloneExpr(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	return ast.Format(normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(expr)), variable))
}

func isAbsOfVariable(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "abs" {
		return false
	}
	sym, ok := call.Args[0].(*ast.Symbol)
	return ok && sym != nil && sym.Name == variable
}
