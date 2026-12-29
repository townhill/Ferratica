package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"regexp"
	"strings"
)

// FourierString computes a supported symbolic Fourier transform using
// F(w) = integral_{-inf}^{inf} f(t) exp(-i*w*t) dt.
//
// expr is a function of timeVar ("" means t). freqVar is the variable of the answer: "" means
// w, or the first of w1, w2, ... when expr contains w as a parameter, and a name that is given
// must not occur in expr (transformOutputVariable).
//
// An answer that the rules of fourier_rules.go find is returned when it needs no condition.
func FourierString(expr, timeVar, freqVar string) (string, error) {
	res, err := FourierWithConditions(expr, timeVar, freqVar)
	return unconditional(res, err)
}

func unconditional(res TransformResult, err error) (string, error) {
	if err == nil && len(res.Conditions) > 0 {
		return "", declineCommand("the transform is known for %s only", strings.Join(res.Conditions, " and "))
	}
	return res.Result, err
}

// fourierTables is the transform by the tables and rules of this file.
func fourierTables(expr, timeVar, freqVar string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	freqVar, err := transformOutputVariable("fourier", "frequency variable", freqVar, "w", timeVar, expr)
	if err != nil {
		return "", err
	}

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
//
// expr is a function of freqVar ("" means w). timeVar is the variable of the answer: "" means
// t, or the first of t1, t2, ... when expr contains t as a parameter, and a name that is given
// must not occur in expr (transformOutputVariable).
func InverseFourierMethodString(expr, freqVar, timeVar, method string) (string, error) {
	res, err := InverseFourierWithConditions(expr, freqVar, timeVar, method)
	return unconditional(res, err)
}

// inverseFourierTables is the inverse by the tables and rules of this file, or by residues.
func inverseFourierTables(expr, freqVar, timeVar, method string) (string, error) {
	freqVar = normalizeStandaloneVariable(freqVar, "w")
	timeVar, err := transformOutputVariable("inverse_fourier", "time variable", timeVar, "t", freqVar, expr)
	if err != nil {
		return "", err
	}

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, freqVar)
	var out string
	switch strings.ToLower(strings.TrimSpace(method)) {
	case "", "auto":
		out, err = inverseFourierExprString(parsed, freqVar, timeVar)
	case "residue":
		out, err = inverseFourierResidueExprString(parsed, freqVar, timeVar)
	default:
		return "", fmt.Errorf("unsupported inverse_fourier method %q", method)
	}
	if err != nil {
		return "", err
	}
	return renameShadowingConvVariables(out, identifiersIn(expr)), nil
}

// renameShadowingConvVariables renames the integration variable of each convolution
// conv(y(tau), z(t), tau, t) in answer that inputUsed, the names of the whole input, also holds.
// inverseFourierProductRule sees only the product F_y(w)*F_z(w) it inverts, so a constant factor
// beside it could share the name: tau*F_y(w)*F_z(w) came out as tau*conv(y(tau), z(t), tau, t),
// with one tau free and the other bound. The new name is the first of tau, sigma, tau1, ...
// that neither the input nor the answer uses, the same one in every convolution that had the
// old name. An answer without such a convolution is returned as it is.
func renameShadowingConvVariables(answer string, inputUsed map[string]bool) string {
	const open = "conv("
	var out strings.Builder
	rest := answer
	var used map[string]bool
	renamed := map[string]string{}
	for {
		start := strings.Index(rest, open)
		if start < 0 {
			break
		}
		if start > 0 && isIdentifierByte(rest[start-1]) { // another function, such as fourier_conv(
			out.WriteString(rest[:start+len(open)])
			rest = rest[start+len(open):]
			continue
		}
		args, end, ok := splitCallArguments(rest[start+len(open):])
		if !ok {
			break
		}
		out.WriteString(rest[:start])
		call := rest[start : start+len(open)+end]
		rest = rest[start+len(open)+end:]
		if len(args) == 4 && isStandaloneIdentifier(args[2]) && inputUsed[args[2]] {
			if used == nil {
				used = identifiersIn(answer)
				for name := range inputUsed {
					used[name] = true
				}
			}
			fresh, done := renamed[args[2]]
			if !done {
				fresh = firstUnusedSymbol(used, "tau", "sigma")
				renamed[args[2]] = fresh
			}
			bound := regexp.MustCompile(`\b` + regexp.QuoteMeta(args[2]) + `\b`)
			call = open + bound.ReplaceAllString(args[0], fresh) + ", " + args[1] + ", " + fresh + ", " + args[3] + ")"
		}
		out.WriteString(call)
	}
	out.WriteString(rest)
	return out.String()
}

// splitCallArguments reads the arguments of a call from text, which starts just after the
// opening parenthesis: the trimmed arguments, split at the commas outside nested parentheses and
// brackets, and the length of the text up to and including the closing parenthesis.
func splitCallArguments(text string) (args []string, end int, ok bool) {
	depth, from := 0, 0
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '(', '[':
			depth++
		case ']':
			depth--
		case ')':
			if depth == 0 {
				return append(args, strings.TrimSpace(text[from:i])), i + 1, true
			}
			depth--
		case ',':
			if depth == 0 {
				args = append(args, strings.TrimSpace(text[from:i]))
				from = i + 1
			}
		}
	}
	return nil, 0, false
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

// inverseFourierProductRule inverts a product of two abstract transforms F_y(w)*F_z(w) to the
// convolution conv(y(tau), z(t), tau, t) = integral_{-inf}^{inf} y(tau)*z(t-tau) dtau.
//
// No constant stands in front. Debnath-Bhatta, Integral Transforms and Their Applications, 3rd
// ed., Theorem 2.5.5, eq. (2.5.13), p.41, reads
// integral f(x-xi)*g(xi) dxi = integral exp(i*k*x)*F(k)*G(k) dk for transforms with the factor
// 1/sqrt(2*pi). The transforms here have no such factor and are sqrt(2*pi) times those, so the
// right side is (1/(2*pi))*integral exp(i*w*t)*F(w)*G(w) dw, which is the inverse transform of
// InverseFourierString. It is also what fourierConvolutionRule needs to be the inverse of: the
// transform of conv(y, z) is F_y*F_z. The factor 1/(2*pi) belongs to the other theorem, for the
// transform of a product y*z.
//
// The integration variable is tau, sigma, tau1, ...: the first the expression does not use.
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
	used := identifiersIn(left, right)
	used[freqVar], used[timeVar] = true, true
	tauVar := firstUnusedSymbol(used, "tau", "sigma")
	leftTau, err := substituteVarRawString(left, timeVar, ast.NewVariable(tauVar), timeVar)
	if err != nil {
		return "", true, err
	}
	return "conv(" + leftTau + ", " + right + ", " + tauVar + ", " + timeVar + ")", true, nil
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
	return "heaviside(" + timeVar + ")*exp(-(" + a.RatString() + ")*" + timeVar + ")", true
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
