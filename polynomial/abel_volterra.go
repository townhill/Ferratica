package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"regexp"
	"strings"
)

// AbelIntegralString computes the Abel/fractional Volterra operator
// A_alpha[u](t) = integral_0^t u(tau)/(t-tau)^alpha dtau with alpha defaulting to 1/2.
//
// tau is the integration variable of the answer: see integrationVariable for its name.
func AbelIntegralString(expr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	alpha, tauGiven, err := parseFractionalOperatorArgs(extras...)
	if err != nil {
		return "", err
	}
	if alpha.Sign() <= 0 || alpha.Cmp(big.NewRat(1, 1)) >= 0 {
		return "", fmt.Errorf("abel_integral requires 0 < alpha < 1")
	}
	tauVar, err := integrationVariable("abel_integral", tauGiven, timeVar, expr)
	if err != nil {
		return "", err
	}
	return fractionalAbelIntegralExpr(expr, timeVar, tauVar, alpha)
}

// InverseAbelString solves g(t) = integral_0^t u(tau)/(t-tau)^alpha dtau for u, with alpha
// defaulting to 1/2:
//
//	u(t) = 1/(Gamma(alpha)*Gamma(1-alpha)) * d/dt integral_0^t g(tau)*(t-tau)^(alpha-1) dtau
//
// (Debnath-Bhatta, Integral Transforms and Their Applications, 3rd ed., Example 6.4.2,
// eqs. (6.4.15)-(6.4.16), p.320), where 1/(Gamma(alpha)*Gamma(1-alpha)) = sin(pi*alpha)/pi. The
// integrand holds g at the integration variable tau, not at t.
func InverseAbelString(expr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	alpha, tauGiven, err := parseFractionalOperatorArgs(extras...)
	if err != nil {
		return "", err
	}
	if alpha.Sign() <= 0 || alpha.Cmp(big.NewRat(1, 1)) >= 0 {
		return "", fmt.Errorf("inverse_abel requires 0 < alpha < 1")
	}
	tauVar, err := integrationVariable("inverse_abel", tauGiven, timeVar, expr)
	if err != nil {
		return "", err
	}
	return fractionalAbelInverseExpr(expr, timeVar, tauVar, alpha)
}

// VolterraConvolutionString computes the Volterra convolution
// integral_0^t k(t-tau) u(tau) dtau. The kernel k is supplied as an expression in the lag
// variable tau, and u as an expression in t.
//
// Here tau is part of how the input is read, so it is not renamed: see lagKernelInputError for
// the input that is declined.
func VolterraConvolutionString(kernelExpr, expr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	tauVar := "tau"
	if len(extras) > 1 {
		return "", fmt.Errorf("usage: volterra_convolution(kernel, expr, t[, tau])")
	}
	if len(extras) == 1 {
		tauVar = normalizeStandaloneVariable(extras[0], "tau")
	}
	if err := lagKernelInputError("volterra_convolution", kernelExpr, expr, timeVar, tauVar); err != nil {
		return "", err
	}
	return volterraConvolutionExpr(kernelExpr, expr, timeVar, tauVar)
}

// integrationVariable names the variable that an answer integrates over. With no name given it
// is tau, or the first of tau1, tau2, ... when the input writes tau: in u(t) = tau*t the symbol
// tau is a parameter, and int(...*(tau*tau), tau, 0, t) would read it as the variable. A name
// that is given must differ from the time variable and from every symbol of the input.
func integrationVariable(command, given, timeVar string, texts ...string) (string, error) {
	if strings.TrimSpace(given) == timeVar {
		return "", fmt.Errorf("%s requires distinct time and lag variables", command)
	}
	used := identifiersIn(texts...)
	used[timeVar] = true
	return madeUpSymbol(command, "integration variable", given, used, "tau")
}

// lagKernelInputError reports why a kernel in the lag variable and a function of the time
// variable cannot be read as a convolution integral_0^t k(t-tau) u(tau) dtau:
//
//   - the two variables are the same;
//   - the function contains the lag variable. It may be a parameter that happens to be called
//     tau, or u written at the integration variable; the two give different integrals;
//   - the kernel contains the time variable. Then it is no function of the lag alone, and the
//     transform of a convolution, which the solvers use, does not apply.
func lagKernelInputError(command, kernelExpr, funcExpr, timeVar, tauVar string) error {
	if tauVar == timeVar {
		return fmt.Errorf("%s requires distinct time and lag variables", command)
	}
	if identifiersIn(funcExpr)[tauVar] {
		return fmt.Errorf("%s: %s is the lag variable of the kernel, and the function of %s contains it too: name another lag variable as an argument and write the kernel in it", command, tauVar, timeVar)
	}
	if identifiersIn(kernelExpr)[timeVar] {
		return fmt.Errorf("%s: the kernel is a function of the lag variable %s and must not contain %s", command, tauVar, timeVar)
	}
	return nil
}

// parseFractionalOperatorArgs reads [alpha[, tau]]. The name of tau is "" when none is given.
func parseFractionalOperatorArgs(extras ...string) (*big.Rat, string, error) {
	alpha := big.NewRat(1, 2)
	tauGiven := ""
	if len(extras) > 2 {
		return nil, "", fmt.Errorf("usage: operator(expr, t[, alpha[, tau]])")
	}
	if len(extras) >= 1 {
		parsed, err := parseStandaloneExpr(extras[0])
		if err != nil {
			return nil, "", fmt.Errorf("invalid alpha: %w", err)
		}
		alphaRat, ok := evalNumericRat(parsed)
		if !ok || alphaRat == nil {
			return nil, "", fmt.Errorf("alpha must be an exact rational in (0,1)")
		}
		alpha = alphaRat
	}
	if len(extras) == 2 {
		tauGiven = strings.TrimSpace(extras[1])
	}
	return alpha, tauGiven, nil
}

func fractionalAbelIntegralExpr(expr, timeVar, tauVar string, alpha *big.Rat) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, timeVar)
	if parsed.IsZero() {
		return "0", nil
	}
	if coeff, power, ok := matchOperatorPowerLaw(parsed, timeVar); ok && power.Cmp(big.NewRat(-1, 1)) > 0 {
		return timesConstant(coeff, fractionalPowerConvolutionText(new(big.Rat).Neg(alpha), power, timeVar)), nil
	}
	return volterraConvolutionWithKernel(parsed, fractionalKernelPower(alpha, tauVar), timeVar, tauVar)
}

func fractionalAbelInverseExpr(expr, timeVar, tauVar string, alpha *big.Rat) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, timeVar)
	if parsed.IsZero() {
		return "0", nil
	}
	if coeff, power, ok := matchOperatorPowerLaw(parsed, timeVar); ok && power.Cmp(big.NewRat(-1, 1)) > 0 {
		sourcePower := new(big.Rat).Add(new(big.Rat).Set(power), alpha)
		sourcePower.Sub(sourcePower, big.NewRat(1, 1))
		if sourcePower.Cmp(big.NewRat(-1, 1)) <= 0 {
			return "", fmt.Errorf("inverse_abel power law would create a non-integrable source exponent")
		}
		gammas := gammaRatioText(
			[]*big.Rat{new(big.Rat).Add(sourcePower, big.NewRat(1, 1)), new(big.Rat).Sub(big.NewRat(1, 1), alpha)},
			[]*big.Rat{new(big.Rat).Add(power, big.NewRat(1, 1))},
		)
		result := powerTextForRational(timeVar, sourcePower)
		if gammas != "1" {
			result = multiplyStandaloneFactors("1/("+gammas+")", result)
		}
		return timesConstant(coeff, result), nil
	}
	// (6.4.16): the given function stands under the integral at the integration variable.
	atTau, changed := substituteSymbolInExpr(parsed, timeVar, ast.NewVariable(tauVar))
	if !changed {
		atTau = parsed
	}
	integrand := "int((" + ast.Format(atTau) + ")/(" + powerTextForRational("("+timeVar+" - "+tauVar+")", new(big.Rat).Sub(big.NewRat(1, 1), alpha)) + "), " + tauVar + ", 0, " + timeVar + ")"
	prefactor := inverseFractionalPrefactor(alpha)
	return prefactor + "*diff(" + integrand + ", " + timeVar + ")", nil
}

func volterraConvolutionExpr(kernelExpr, expr, timeVar, tauVar string) (string, error) {
	kernelParsed, err := parseStandaloneExpr(kernelExpr)
	if err != nil {
		return "", err
	}
	kernelParsed = normalizeStandaloneExpr(kernelParsed, tauVar)
	funcParsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	funcParsed = normalizeStandaloneExpr(funcParsed, timeVar)
	return volterraConvolutionWithKernel(funcParsed, kernelParsed, timeVar, tauVar)
}

func volterraConvolutionWithKernel(funcParsed, kernelParsed ast.Expr, timeVar, tauVar string) (string, error) {
	if funcParsed.IsZero() || kernelParsed.IsZero() {
		return "0", nil
	}
	if kernelCoeff, kernelPower, okK := matchOperatorPowerLaw(kernelParsed, tauVar); okK && kernelPower.Cmp(big.NewRat(-1, 1)) > 0 {
		if funcCoeff, funcPower, okF := matchOperatorPowerLaw(funcParsed, timeVar); okF && funcPower.Cmp(big.NewRat(-1, 1)) > 0 {
			return timesConstant(kernelCoeff, timesConstant(funcCoeff, fractionalPowerConvolutionText(kernelPower, funcPower, timeVar))), nil
		}
	}
	lagKernel, changed := substituteSymbolInExpr(kernelParsed, tauVar, ast.NewSub(ast.NewVariable(timeVar), ast.NewVariable(tauVar)))
	if !changed {
		lagKernel = kernelParsed
	}
	funcTau, changed := substituteSymbolInExpr(funcParsed, timeVar, ast.NewVariable(tauVar))
	if !changed {
		funcTau = funcParsed
	}
	return "int((" + formatRawStandaloneExpr(lagKernel, timeVar) + ")*(" + formatRawStandaloneExpr(funcTau, tauVar) + "), " + tauVar + ", 0, " + timeVar + ")", nil
}

func fractionalPowerConvolutionText(kernelPower, funcPower *big.Rat, timeVar string) string {
	total := new(big.Rat).Add(new(big.Rat).Set(kernelPower), funcPower)
	total.Add(total, big.NewRat(1, 1))
	coeff := gammaRatioText(
		[]*big.Rat{new(big.Rat).Add(funcPower, big.NewRat(1, 1)), new(big.Rat).Add(kernelPower, big.NewRat(1, 1))},
		[]*big.Rat{new(big.Rat).Add(total, big.NewRat(1, 1))},
	)
	result := powerTextForRational(timeVar, total)
	if coeff != "1" {
		result = multiplyStandaloneFactors(coeff, result)
	}
	return result
}

func gammaRatioText(nums, dens []*big.Rat) string {
	numParts := make([]string, 0, len(nums))
	for _, r := range nums {
		text := gammaText(r)
		if text == "1" {
			continue
		}
		numParts = append(numParts, text)
	}
	denParts := make([]string, 0, len(dens))
	for _, r := range dens {
		text := gammaText(r)
		if text == "1" {
			continue
		}
		denParts = append(denParts, text)
	}
	numText := "1"
	if len(numParts) > 0 {
		numText = strings.Join(numParts, "*")
	}
	if len(denParts) == 0 {
		return numText
	}
	denText := strings.Join(denParts, "*")
	if numText == "1" {
		return "1/(" + denText + ")"
	}
	return "(" + numText + ")/(" + denText + ")"
}

func gammaText(r *big.Rat) string {
	if r == nil {
		return "1"
	}
	if r.Cmp(big.NewRat(1, 1)) == 0 {
		return "1"
	}
	if r.IsInt() && r.Sign() > 0 {
		n := int(r.Num().Int64())
		if n <= 1 {
			return "1"
		}
		return factorialBig(n - 1).String()
	}
	return "Gamma(" + r.RatString() + ")"
}

func powerTextForRational(base string, exp *big.Rat) string {
	if exp == nil {
		return base
	}
	if exp.Sign() == 0 {
		return "1"
	}
	if exp.Cmp(big.NewRat(1, 2)) == 0 {
		return "sqrt(" + base + ")"
	}
	return rationalPowerText(base, exp)
}

func fractionalKernelPower(alpha *big.Rat, tauVar string) ast.Expr {
	power := new(big.Rat).Neg(alpha)
	if power.Cmp(big.NewRat(-1, 2)) == 0 {
		return ast.NewDiv(oneExprAST(), ast.NewCall("sqrt", ast.NewVariable(tauVar)))
	}
	return ast.NewPower(ast.NewVariable(tauVar), ast.NewNumberLiteral(power))
}

func inverseFractionalPrefactor(alpha *big.Rat) string {
	if alpha.Cmp(big.NewRat(1, 2)) == 0 {
		return "1/pi"
	}
	return "(sin(pi*(" + alpha.RatString() + ")))/pi"
}

// matchOperatorPowerLaw reads expr as c*variable^p, the shape that the closed forms of the power
// law apply to: a bare power variable^p or sqrt(variable), where c is 1, or an expression free
// of the variable, which is the constant c with p = 0. coeff is nil when c is 1. The constant
// belongs to the answer: the operators are linear, so A[c] = c*A[1], and an answer without c
// is A[1].
func matchOperatorPowerLaw(expr ast.Expr, variable string) (coeff ast.Expr, power *big.Rat, ok bool) {
	if !containsVariable(expr, variable) {
		if isStandaloneOneLiteral(expr) {
			return nil, big.NewRat(0, 1), true
		}
		return expr, big.NewRat(0, 1), true
	}
	if power, ok := matchPowerOfVariable(expr, variable); ok {
		return nil, power, true
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, nil, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "sqrt" {
		return nil, nil, false
	}
	sym, ok := call.Args[0].(*ast.Symbol)
	if !ok || sym == nil || sym.Name != variable {
		return nil, nil, false
	}
	return nil, big.NewRat(1, 2), true
}

var plainFactorText = regexp.MustCompile(`^([A-Za-z_][A-Za-z0-9_]*|[0-9]+)$`)

// timesConstant writes coeff*(text); a nil coeff stands for 1 and leaves text as it is.
func timesConstant(coeff ast.Expr, text string) string {
	if coeff == nil {
		return text
	}
	factor := ast.Format(coeff)
	if !plainFactorText.MatchString(factor) {
		factor = "(" + factor + ")"
	}
	if strings.TrimSpace(text) == "1" {
		return factor
	}
	return factor + "*(" + text + ")"
}
