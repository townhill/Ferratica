package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// BernoulliPolynomialString returns the exact Bernoulli polynomial B_n(variable).
func BernoulliPolynomialString(indexExpr string, variableArgs ...string) (string, error) {
	n, err := parseBernoulliIndexExpr(indexExpr)
	if err != nil {
		return "", err
	}
	variable := "x"
	if len(variableArgs) > 0 {
		variable = normalizeStandaloneVariable(variableArgs[0], "x")
	}
	coeffs, err := bernoulliPolynomialCoefficients(n)
	if err != nil {
		return "", err
	}
	return formatExactPolynomialRat(coeffs, variable), nil
}

// EulerMaclaurinString formats the Euler-Maclaurin expansion for sum_{k=a}^n f(k).
//
// Supported modes:
//   - formal   : return the truncated expansion with a symbolic remainder R_N
//   - integral : append the periodic-Bernoulli integral remainder formula
//   - bound    : append a remainder bound using either a supplied derivative bound M
//     or an exact constant 2N-th derivative when it is available
func EulerMaclaurinString(expr, variable, lower, upper, orderExpr string, optArgs ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	parsedExpr, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsedExpr = normalizeStandaloneExpr(parsedExpr, variable)

	lowerAST, err := parseStandaloneExpr(lower)
	if err != nil {
		return "", err
	}
	lowerAST = normalizeStandaloneExpr(lowerAST, variable)
	if containsVariable(lowerAST, variable) {
		return "", fmt.Errorf("lower endpoint must be constant with respect to %s", variable)
	}

	upperAST, err := parseStandaloneExpr(upper)
	if err != nil {
		return "", err
	}
	upperAST = normalizeStandaloneExpr(upperAST, variable)
	if containsVariable(upperAST, variable) {
		return "", fmt.Errorf("upper endpoint must be constant with respect to %s", variable)
	}

	order, err := parsePositiveIntExpr(orderExpr, "Euler-Maclaurin order")
	if err != nil {
		return "", err
	}

	mode := "formal"
	boundExpr := ""
	switch len(optArgs) {
	case 0:
	case 1:
		mode = strings.ToLower(strings.TrimSpace(optArgs[0]))
	case 2:
		mode = strings.ToLower(strings.TrimSpace(optArgs[0]))
		boundExpr = strings.TrimSpace(optArgs[1])
	default:
		return "", fmt.Errorf("usage: euler_maclaurin(expr, var, a, n, N[, mode[, M]])")
	}
	switch mode {
	case "formal", "integral", "bound", "bounded":
	default:
		return "", fmt.Errorf("unknown Euler-Maclaurin mode %q (expected formal, integral, or bound)", mode)
	}
	if mode == "bounded" {
		mode = "bound"
	}

	formattedExpr := ast.Format(parsedExpr)
	integralTerm, err := eulerMaclaurinIntegralTerm(formattedExpr, variable, lower, upper)
	if err != nil {
		return "", err
	}

	lowerValue, err := substituteSingleVarIntoString(formattedExpr, variable, lowerAST)
	if err != nil {
		return "", err
	}
	upperValue, err := substituteSingleVarIntoString(formattedExpr, variable, upperAST)
	if err != nil {
		return "", err
	}
	endpointAverage, err := averageStandaloneStrings(lowerValue, upperValue, variable)
	if err != nil {
		return "", err
	}

	terms := []string{integralTerm}
	if !isStandaloneZero(endpointAverage) {
		terms = append(terms, endpointAverage)
	}

	current := formattedExpr
	var evenDerivative string
	for derivOrder := 1; derivOrder <= 2*order; derivOrder++ {
		next, derr := DifferentiateString(current, variable)
		if derr != nil {
			return "", fmt.Errorf("Euler-Maclaurin derivative %d failed: %w", derivOrder, derr)
		}
		current = next
		if derivOrder%2 == 0 {
			evenDerivative = current
			continue
		}
		m := (derivOrder + 1) / 2
		bn, berr := BernoulliNumber(2 * m)
		if berr != nil {
			return "", berr
		}
		coeff := new(big.Rat).Set(bn)
		coeff.Quo(coeff, new(big.Rat).SetInt(factorialBig(2*m)))
		if coeff.Sign() == 0 {
			continue
		}
		upperDeriv, derr := substituteSingleVarIntoString(current, variable, upperAST)
		if derr != nil {
			return "", derr
		}
		lowerDeriv, derr := substituteSingleVarIntoString(current, variable, lowerAST)
		if derr != nil {
			return "", derr
		}
		diff, derr := subtractStandaloneStrings(upperDeriv, lowerDeriv, variable)
		if derr != nil {
			return "", derr
		}
		if isStandaloneZero(diff) {
			continue
		}
		scaled, derr := scaleStandaloneString(diff, coeff, variable)
		if derr != nil {
			return "", derr
		}
		if !isStandaloneZero(scaled) {
			terms = append(terms, scaled)
		}
	}

	body := normalizeSeriesSigns(strings.Join(terms, " + "))
	remainderLabel := fmt.Sprintf("R_%d", order)
	switch mode {
	case "formal":
		return normalizeSeriesSigns(body + " + " + remainderLabel), nil
	case "integral":
		return body + "\n" + eulerMaclaurinIntegralRemainderText(remainderLabel, variable, lower, upper, order, evenDerivative), nil
	case "bound":
		boundLine, err := eulerMaclaurinBoundText(remainderLabel, variable, lower, upper, order, evenDerivative, boundExpr)
		if err != nil {
			return "", err
		}
		return body + "\n" + boundLine, nil
	default:
		return "", fmt.Errorf("unsupported Euler-Maclaurin mode %q", mode)
	}
}

func bernoulliPolynomialCoefficients(n int) (map[int]*big.Rat, error) {
	coeffs := make(map[int]*big.Rat)
	for k := 0; k <= n; k++ {
		bn, err := BernoulliNumber(k)
		if err != nil {
			return nil, err
		}
		if bn.Sign() == 0 {
			continue
		}
		coeff := new(big.Rat).SetInt(binomialBig(n, k))
		coeff.Mul(coeff, bn)
		degree := n - k
		coeffs[degree] = coeff
	}
	return coeffs, nil
}

func formatExactPolynomialRat(coeffs map[int]*big.Rat, variable string) string {
	if len(coeffs) == 0 {
		return "0"
	}
	degrees := make([]int, 0, len(coeffs))
	for degree, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		degrees = append(degrees, degree)
	}
	if len(degrees) == 0 {
		return "0"
	}
	sort.Sort(sort.Reverse(sort.IntSlice(degrees)))

	var parts []string
	for i, degree := range degrees {
		coeff := coeffs[degree]
		sign := coeff.Sign()
		absCoeff := new(big.Rat).Abs(coeff)
		term := formatPolynomialTerm(absCoeff, degree, variable)
		if i == 0 {
			if sign < 0 {
				parts = append(parts, "-"+term)
			} else {
				parts = append(parts, term)
			}
			continue
		}
		if sign < 0 {
			parts = append(parts, "- "+term)
		} else {
			parts = append(parts, "+ "+term)
		}
	}
	return strings.Join(parts, " ")
}

func formatPolynomialTerm(coeff *big.Rat, degree int, variable string) string {
	if degree == 0 {
		return coeff.RatString()
	}
	base := variable
	if degree > 1 {
		base += "^" + fmt.Sprintf("%d", degree)
	}
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return base
	}
	return "(" + coeff.RatString() + ")*" + base
}

func factorialBig(n int) *big.Int {
	out := big.NewInt(1)
	for i := 2; i <= n; i++ {
		out.Mul(out, big.NewInt(int64(i)))
	}
	return out
}

func binomialBig(n, k int) *big.Int {
	return new(big.Int).Binomial(int64(n), int64(k))
}

func scaleStandaloneString(expr string, coeff *big.Rat, variable string) (string, error) {
	if coeff == nil || coeff.Sign() == 0 {
		return "0", nil
	}
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return expr, nil
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	scaled := ast.NewMul(ast.NewNumberLiteral(coeff), parsed)
	return simplifyStandaloneFormattedExpr(scaled, variable), nil
}

func averageStandaloneStrings(left, right, variable string) (string, error) {
	leftExpr, err := parseStandaloneExpr(left)
	if err != nil {
		return "", err
	}
	rightExpr, err := parseStandaloneExpr(right)
	if err != nil {
		return "", err
	}
	avg := ast.NewDiv(ast.NewAdd(leftExpr, rightExpr), ast.NewNumberLiteral(big.NewRat(2, 1)))
	return simplifyStandaloneFormattedExpr(avg, variable), nil
}

func isStandaloneZero(expr string) bool {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return false
	}
	rat, ok := evalNumericRat(parsed)
	return ok && rat != nil && rat.Sign() == 0
}

func eulerMaclaurinIntegralTerm(expr, variable, lower, upper string) (string, error) {
	primitive, err := integrateStringSentinel(expr, variable)
	if err == nil && strings.TrimSpace(primitive) != "" {
		lowerAST, perr := parseStandaloneExpr(lower)
		if perr != nil {
			return "", perr
		}
		upperAST, perr := parseStandaloneExpr(upper)
		if perr != nil {
			return "", perr
		}
		upperValue, perr := substituteSingleVarIntoString(primitive, variable, upperAST)
		if perr != nil {
			return "", perr
		}
		lowerValue, perr := substituteSingleVarIntoString(primitive, variable, lowerAST)
		if perr != nil {
			return "", perr
		}
		return subtractStandaloneStrings(upperValue, lowerValue, variable)
	}
	exact, err := DefiniteIntegrateAliasString(expr, variable, lower, upper)
	if err == nil && strings.TrimSpace(exact) != "" {
		return exact, nil
	}
	return fmt.Sprintf("defint(%s, %s, %s, %s)", expr, variable, lower, upper), nil
}

func eulerMaclaurinIntegralRemainderText(label, variable, lower, upper string, order int, evenDerivative string) string {
	coeff := new(big.Rat).SetFrac(big.NewInt(1), factorialBig(2*order))
	return fmt.Sprintf("%s = (%s)*defint(B_%d({%s})*(%s), %s, %s, %s)", label, coeff.RatString(), 2*order, variable, evenDerivative, variable, lower, upper)
}

func eulerMaclaurinBoundText(label, variable, lower, upper string, order int, evenDerivative, boundExpr string) (string, error) {
	if strings.TrimSpace(boundExpr) == "" {
		auto, ok, err := exactConstantAbsBound(evenDerivative, variable)
		if err != nil {
			return "", err
		}
		if !ok {
			return "", fmt.Errorf("bound mode requires M unless the %d-th derivative is an exact constant", 2*order)
		}
		boundExpr = auto
	} else {
		boundAST, err := parseStandaloneExpr(boundExpr)
		if err != nil {
			return "", err
		}
		boundAST = normalizeStandaloneExpr(boundAST, variable)
		if containsVariable(boundAST, variable) {
			return "", fmt.Errorf("bound M must be constant with respect to %s", variable)
		}
		boundExpr = simplifyStandaloneFormattedExpr(boundAST, variable)
	}

	intervalWidth, err := subtractStandaloneStrings(upper, lower, variable)
	if err != nil {
		return "", err
	}
	intervalAbs := "abs(" + intervalWidth + ")"
	bn, err := BernoulliNumber(2 * order)
	if err != nil {
		return "", err
	}
	coeff := new(big.Rat).Abs(new(big.Rat).Quo(new(big.Rat).Set(bn), new(big.Rat).SetInt(factorialBig(2*order))))
	prefactor := coeff.RatString()
	return fmt.Sprintf("|%s| <= (%s)*%s*(%s)", label, prefactor, intervalAbs, boundExpr), nil
}

func exactConstantAbsBound(expr, variable string) (string, bool, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", false, err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	if containsVariable(parsed, variable) {
		return "", false, nil
	}
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil {
		return "", false, nil
	}
	return new(big.Rat).Abs(rat).RatString(), true, nil
}
