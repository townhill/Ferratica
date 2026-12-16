package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// AbelIntegralString computes the Abel/fractional Volterra operator
// A_alpha[u](t) = integral_0^t u(tau)/(t-tau)^alpha dtau with alpha defaulting to 1/2.
func AbelIntegralString(expr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	alpha, tauVar, err := parseFractionalOperatorArgs(extras...)
	if err != nil {
		return "", err
	}
	if alpha.Sign() <= 0 || alpha.Cmp(big.NewRat(1, 1)) >= 0 {
		return "", fmt.Errorf("abel_integral requires 0 < alpha < 1")
	}
	return fractionalAbelIntegralExpr(expr, timeVar, tauVar, alpha)
}

// InverseAbelString computes the inverse Abel/fractional Volterra operator for
// the kernel (t-tau)^(-alpha), with alpha defaulting to 1/2.
func InverseAbelString(expr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	alpha, tauVar, err := parseFractionalOperatorArgs(extras...)
	if err != nil {
		return "", err
	}
	if alpha.Sign() <= 0 || alpha.Cmp(big.NewRat(1, 1)) >= 0 {
		return "", fmt.Errorf("inverse_abel requires 0 < alpha < 1")
	}
	return fractionalAbelInverseExpr(expr, timeVar, tauVar, alpha)
}

// VolterraConvolutionString computes the Volterra convolution
// integral_0^t k(t-tau) u(tau) dtau. The kernel is supplied as an expression in tau.
func VolterraConvolutionString(kernelExpr, expr, timeVar string, extras ...string) (string, error) {
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	tauVar := normalizeStandaloneVariable("", "tau")
	if len(extras) > 1 {
		return "", fmt.Errorf("usage: volterra_convolution(kernel, expr, t[, tau])")
	}
	if len(extras) == 1 {
		tauVar = normalizeStandaloneVariable(extras[0], "tau")
	}
	return volterraConvolutionExpr(kernelExpr, expr, timeVar, tauVar)
}

func parseFractionalOperatorArgs(extras ...string) (*big.Rat, string, error) {
	alpha := big.NewRat(1, 2)
	tauVar := normalizeStandaloneVariable("", "tau")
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
		tauVar = normalizeStandaloneVariable(extras[1], "tau")
	}
	return alpha, tauVar, nil
}

func fractionalAbelIntegralExpr(expr, timeVar, tauVar string, alpha *big.Rat) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, timeVar)
	if power, ok := matchOperatorPower(parsed, timeVar); ok && power.Cmp(big.NewRat(-1, 1)) > 0 {
		return fractionalPowerConvolutionText(new(big.Rat).Neg(alpha), power, timeVar), nil
	}
	return volterraConvolutionWithKernel(parsed, fractionalKernelPower(alpha, tauVar), timeVar, tauVar)
}

func fractionalAbelInverseExpr(expr, timeVar, tauVar string, alpha *big.Rat) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, timeVar)
	if power, ok := matchOperatorPower(parsed, timeVar); ok && power.Cmp(big.NewRat(-1, 1)) > 0 {
		sourcePower := new(big.Rat).Add(new(big.Rat).Set(power), alpha)
		sourcePower.Sub(sourcePower, big.NewRat(1, 1))
		if sourcePower.Cmp(big.NewRat(-1, 1)) <= 0 {
			return "", fmt.Errorf("inverse_abel power law would create a non-integrable source exponent")
		}
		coeff := gammaRatioText(
			[]*big.Rat{new(big.Rat).Add(sourcePower, big.NewRat(1, 1)), new(big.Rat).Sub(big.NewRat(1, 1), alpha)},
			[]*big.Rat{new(big.Rat).Add(power, big.NewRat(1, 1))},
		)
		result := powerTextForRational(timeVar, sourcePower)
		if coeff != "1" {
			result = multiplyStandaloneFactors("1/("+coeff+")", result)
		}
		return result, nil
	}
	integrand := "int((" + ast.Format(parsed) + ")/(" + powerTextForRational("("+timeVar+" - "+tauVar+")", new(big.Rat).Sub(big.NewRat(1, 1), alpha)) + "), " + tauVar + ", 0, " + timeVar + ")"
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
	if kernelPower, okK := matchOperatorPower(kernelParsed, tauVar); okK && kernelPower.Cmp(big.NewRat(-1, 1)) > 0 {
		if funcPower, okF := matchOperatorPower(funcParsed, timeVar); okF && funcPower.Cmp(big.NewRat(-1, 1)) > 0 {
			return fractionalPowerConvolutionText(kernelPower, funcPower, timeVar), nil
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

func matchOperatorPower(expr ast.Expr, variable string) (*big.Rat, bool) {
	if !containsVariable(expr, variable) {
		return big.NewRat(0, 1), true
	}
	if power, ok := matchPowerOfVariable(expr, variable); ok {
		return power, true
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "sqrt" {
		return nil, false
	}
	sym, ok := call.Args[0].(*ast.Symbol)
	if !ok || sym == nil || sym.Name != variable {
		return nil, false
	}
	return big.NewRat(1, 2), true
}
