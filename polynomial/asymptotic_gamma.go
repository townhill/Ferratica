package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// StirlingString returns a Stirling expansion for n! = Gamma(n+1).
func StirlingString(expr, orderExpr string) (string, error) {
	order, err := parsePositiveIntExpr(orderExpr, "Stirling order")
	if err != nil {
		return "", err
	}
	argAST, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	argAST = normalizeStandaloneExpr(argAST, "x")
	arg := simplifyStandaloneFormattedExpr(argAST, "x")
	main, corr, rem := stirlingMainAndRemainder(arg, order)
	if corr != "" {
		main += "*exp(" + corr + ")"
	}
	return main + "\nlog-relative remainder = " + rem, nil
}

// AsymptoticString returns asymptotic expansions at infinity for the supported
// gamma, Airy, and Fresnel families.
func AsymptoticString(expr, variable, point, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	order, err := parsePositiveIntExpr(orderExpr, "asymptotic order")
	if err != nil {
		return "", err
	}
	rawPoint := strings.ToLower(strings.TrimSpace(point))
	if rawPoint != "inf" && rawPoint != "+inf" && rawPoint != "infinity" && rawPoint != "+infinity" && rawPoint != "oo" {
		return "", fmt.Errorf("asymptotic currently supports only expansion at infinity")
	}

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)

	if gammaArg, ok := matchLogGammaCall(parsed); ok {
		arg := simplifyStandaloneFormattedExpr(gammaArg, variable)
		main, rem := logGammaExpansion(arg, order)
		return main + "\nremainder = " + rem, nil
	}
	if gammaArg, ok := matchGammaCall(parsed); ok {
		arg := simplifyStandaloneFormattedExpr(gammaArg, variable)
		main, corr, rem := gammaExpansion(arg, order)
		if corr != "" {
			main += "*exp(" + corr + ")"
		}
		return main + "\nlog-relative remainder = " + rem, nil
	}
	if numArg, denArg, ok := matchGammaRatio(parsed); ok {
		num := simplifyStandaloneFormattedExpr(numArg, variable)
		den := simplifyStandaloneFormattedExpr(denArg, variable)
		logNum, remNum := logGammaExpansion(num, order)
		logDen, remDen := logGammaExpansion(den, order)
		main := "exp((" + logNum + ") - (" + logDen + "))"
		return main + "\nlog-relative remainder = (" + remNum + ") - (" + remDen + ")", nil
	}
	if airyArg, kind, ok := matchAiryCall(parsed); ok {
		arg := simplifyStandaloneFormattedExpr(airyArg, variable)
		main, rem := airyAsymptoticExpression(kind, arg, order)
		return main + "\nremainder = " + rem, nil
	}
	if fresnelArg, kind, ok := matchFresnelAsymptoticCall(parsed); ok {
		arg := simplifyStandaloneFormattedExpr(fresnelArg, variable)
		main, rem := fresnelAsymptoticExpression(kind, arg, order)
		return main + "\nremainder = " + rem, nil
	}
	return "", fmt.Errorf("asymptotic currently supports log(Gamma(u)), Gamma(u), Gamma(u)/Gamma(v), AiryAi/ AiryBi, and FresnelC/FresnelS")
}

func stirlingMainAndRemainder(arg string, order int) (main, correction, remainder string) {
	base := simplifyStandalonePowerExpr(arg, "("+arg+")+(1/2)")
	main = "sqrt(2*pi)*" + base + "*exp(-(" + arg + "))"
	correction = stirlingCorrectionSeries(arg, order)
	remainder = asymptoticBigO(arg, 2*order+1)
	return main, correction, remainder
}

func gammaExpansion(arg string, order int) (main, correction, remainder string) {
	base := simplifyStandalonePowerExpr(arg, "("+arg+")-(1/2)")
	main = "sqrt(2*pi)*" + base + "*exp(-(" + arg + "))"
	correction = stirlingCorrectionSeries(arg, order)
	remainder = asymptoticBigO(arg, 2*order+1)
	return main, correction, remainder
}

func logGammaExpansion(arg string, order int) (main, remainder string) {
	terms := []string{
		"((" + arg + ")-(1/2))*log(" + arg + ")",
		"-(" + arg + ")",
		"(1/2)*log(2*pi)",
	}
	correction := stirlingCorrectionSeries(arg, order)
	if correction != "" {
		terms = append(terms, correction)
	}
	main = normalizeSeriesSigns(strings.Join(terms, " + "))
	remainder = asymptoticBigO(arg, 2*order+1)
	return main, remainder
}

func stirlingCorrectionSeries(arg string, order int) string {
	terms := make([]string, 0, order)
	for m := 1; m <= order; m++ {
		bn, err := BernoulliNumber(2 * m)
		if err != nil || bn.Sign() == 0 {
			continue
		}
		den := new(big.Int).Mul(big.NewInt(int64(2*m)), big.NewInt(int64(2*m-1)))
		coeff := new(big.Rat).Quo(new(big.Rat).Set(bn), new(big.Rat).SetInt(den))
		power := 2*m - 1
		term := asymptoticInversePowerTerm(arg, coeff, power)
		if term != "" {
			terms = append(terms, term)
		}
	}
	return normalizeSeriesSigns(strings.Join(terms, " + "))
}

func asymptoticInversePowerTerm(arg string, coeff *big.Rat, power int) string {
	if coeff == nil || coeff.Sign() == 0 {
		return ""
	}
	absCoeff := new(big.Rat).Abs(coeff)
	powText := arg
	if power > 1 {
		powText = "(" + arg + ")^" + fmt.Sprintf("%d", power)
	} else {
		powText = "(" + arg + ")"
	}
	core := ""
	switch absCoeff.RatString() {
	case "1":
		core = "1/" + powText
	default:
		core = "(" + absCoeff.RatString() + ")/" + powText
	}
	if coeff.Sign() < 0 {
		return "-" + core
	}
	return core
}

func asymptoticBigO(arg string, power int) string {
	if power <= 1 {
		return "O(1/(" + arg + "))"
	}
	return "O(1/((" + arg + ")^" + fmt.Sprintf("%d", power) + "))"
}

func simplifyStandalonePowerExpr(base, exponent string) string {
	raw := "(" + base + ")^(" + exponent + ")"
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return raw
	}
	return simplifyStandaloneFormattedExpr(parsed, "x")
}

func matchLogGammaCall(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "log" {
		return nil, false
	}
	return matchGammaCall(call.Args[0])
}

func matchGammaCall(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "gamma" {
		return nil, false
	}
	return call.Args[0], true
}

func matchGammaRatio(expr ast.Expr) (ast.Expr, ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return nil, nil, false
	}
	left, okLeft := matchGammaCall(bin.Left)
	right, okRight := matchGammaCall(bin.Right)
	if !okLeft || !okRight {
		return nil, nil, false
	}
	return left, right, true
}
