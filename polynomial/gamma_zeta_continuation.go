package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

func gammaZetaFormatExpr(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	return simplifyStandaloneFormattedExpr(
		normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(expr)), variable),
		variable,
	)
}

func parseGammaZetaExpr(expr, variable string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	return normalizeStandaloneExpr(parsed, variable), nil
}

func parseStandaloneSignedInt(raw string) (int, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return 0, err
	}
	rat, ok := evalNumericRationalConstant(parsed)
	if !ok || rat == nil || !rat.IsInt() || !rat.Num().IsInt64() {
		return 0, fmt.Errorf("expected an integer, got %s", strings.TrimSpace(raw))
	}
	n64 := rat.Num().Int64()
	if int64(int(n64)) != n64 {
		return 0, fmt.Errorf("integer is out of range: %s", strings.TrimSpace(raw))
	}
	return int(n64), nil
}

func shiftedExpr(base ast.Expr, offset int) ast.Expr {
	switch {
	case offset == 0:
		return cloneExprAST(base)
	case offset > 0:
		return ast.NewAdd(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(int64(offset), 1)))
	default:
		return ast.NewSub(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(int64(-offset), 1)))
	}
}

func formatPiPowerWithCoeff(coeff *big.Rat, power int) string {
	if coeff == nil {
		return "0"
	}
	coeff = new(big.Rat).Set(coeff)
	if coeff.Sign() == 0 {
		return "0"
	}
	piPow := "pi"
	if power != 1 {
		piPow = fmt.Sprintf("pi^%d", power)
	}
	num := new(big.Int).Set(coeff.Num())
	den := new(big.Int).Set(coeff.Denom())
	sign := ""
	if num.Sign() < 0 {
		sign = "-"
		num.Abs(num)
	}
	switch {
	case den.Cmp(big.NewInt(1)) == 0 && num.Cmp(big.NewInt(1)) == 0:
		return sign + piPow
	case den.Cmp(big.NewInt(1)) == 0:
		return sign + num.String() + "*" + piPow
	case num.Cmp(big.NewInt(1)) == 0:
		return sign + piPow + "/" + den.String()
	default:
		return sign + "(" + num.String() + "/" + den.String() + ")*" + piPow
	}
}

func GammaPolesString() (string, error) {
	return "poles = [0, -1, -2, ...]\norder = simple\nresidue_formula = (-1)^n/n! at z = -n", nil
}

func GammaResidueString(indexExpr string) (string, error) {
	n, err := parseStandaloneNonNegativeInt(indexExpr)
	if err != nil {
		return "", err
	}
	residue := new(big.Rat).SetFrac(big.NewInt(1), factorialBigInt(n))
	if n%2 == 1 {
		residue.Neg(residue)
	}
	return residue.RatString(), nil
}

func GammaReflectionString(argExpr string) (string, error) {
	arg, err := parseGammaZetaExpr(argExpr, "z")
	if err != nil {
		return "", err
	}
	varName := guessStandaloneVariable(arg)
	argText := gammaZetaFormatExpr(arg, varName)
	oneMinusArg := gammaZetaFormatExpr(ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(arg)), varName)
	rhsArg := argText
	if strings.ContainsAny(argText, " +-*/^") {
		rhsArg = "(" + argText + ")"
	}
	rhs := "pi/sin(pi*" + rhsArg + ")"
	return "Gamma(" + argText + ")*Gamma(" + oneMinusArg + ") = " + rhs, nil
}

func GammaRecurrenceString(argExpr, shiftExpr string) (string, error) {
	arg, err := parseGammaZetaExpr(argExpr, "z")
	if err != nil {
		return "", err
	}
	shift, err := parseStandaloneSignedInt(shiftExpr)
	if err != nil {
		return "", err
	}
	varName := guessStandaloneVariable(arg)
	argText := gammaZetaFormatExpr(arg, varName)
	gammaBase := "Gamma(" + argText + ")"
	switch {
	case shift == 0:
		return gammaBase, nil
	case shift > 0:
		factors := make([]string, 0, shift+1)
		for k := 0; k < shift; k++ {
			factors = append(factors, gammaZetaFormatExpr(shiftedExpr(arg, k), varName))
		}
		factors = append(factors, gammaBase)
		return strings.Join(factors, "*"), nil
	default:
		factors := make([]string, 0, -shift)
		for k := 1; k <= -shift; k++ {
			factors = append(factors, gammaZetaFormatExpr(shiftedExpr(arg, -k), varName))
		}
		return gammaBase + "/(" + strings.Join(factors, "*") + ")", nil
	}
}

func ZetaFunctionalEquationString(argExpr string) (string, error) {
	arg, err := parseGammaZetaExpr(argExpr, "z")
	if err != nil {
		return "", err
	}
	varName := guessStandaloneVariable(arg)
	argText := gammaZetaFormatExpr(arg, varName)
	oneMinus := gammaZetaFormatExpr(ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(arg)), varName)
	return "zeta(" + argText + ") = 2^(" + argText + ")*pi^((" + argText + ")-1)*sin((pi*(" + argText + "))/2)*Gamma(" + oneMinus + ")*zeta(" + oneMinus + ")", nil
}

func ZetaTrivialZerosString() (string, error) {
	return "trivial_zeros = [-2, -4, -6, ...]", nil
}

func ZetaEvenValueString(orderExpr string) (string, error) {
	order, err := parseStandalonePositiveInt(orderExpr)
	if err != nil {
		return "", err
	}
	if order%2 != 0 {
		return "", fmt.Errorf("zeta_even_value requires a positive even integer")
	}
	n := order / 2
	bn, err := BernoulliNumber(order)
	if err != nil {
		return "", err
	}
	coeff := new(big.Rat).Set(bn)
	if n%2 == 0 {
		coeff.Neg(coeff)
	}
	pow2 := new(big.Int).Lsh(big.NewInt(1), uint(order-1))
	coeff.Mul(coeff, new(big.Rat).SetInt(pow2))
	coeff.Quo(coeff, new(big.Rat).SetInt(factorialBigInt(order)))
	return formatPiPowerWithCoeff(coeff, order), nil
}

var zetaRelatedRegistryNames = []string{
	"Zeta",
	"HurwitzZeta",
	"PolyLog",
	"PeriodicZeta",
	"LerchPhi",
	"DirichletL",
}

// ZetaRelatedDataString exposes the NIST Chapter 25 zeta-related registry
// entries without implying numerical analytic-continuation evaluation.
func ZetaRelatedDataString(topicRaw ...string) (string, error) {
	if len(topicRaw) > 1 {
		return "", fmt.Errorf("usage: zeta_related_data([name|list])")
	}
	if len(topicRaw) == 0 || normalizeSpecialFunctionRegistryKey(topicRaw[0]) == "" || normalizeSpecialFunctionRegistryKey(topicRaw[0]) == "list" || normalizeSpecialFunctionRegistryKey(topicRaw[0]) == "all" {
		return "zeta_related_entries = " + strings.Join(zetaRelatedRegistryNames, ", ") + "\nsource = NIST DLMF Chapter 25", nil
	}
	entry, ok := specialFunctionRegistryLookup(topicRaw[0])
	if !ok {
		return "", fmt.Errorf("unknown zeta-related function %q", topicRaw[0])
	}
	entryKey := normalizeSpecialFunctionRegistryKey(entry.Canonical)
	for _, name := range zetaRelatedRegistryNames {
		if normalizeSpecialFunctionRegistryKey(name) == entryKey {
			return formatSpecialFunctionRegistryEntry(entry, "all"), nil
		}
	}
	return "", fmt.Errorf("%s is not a zeta-related registry entry", entry.Canonical)
}
