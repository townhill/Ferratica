package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// LegendrePString returns the classical Legendre polynomial P_n(x) for
// non-negative integer n. If x is omitted it defaults to x.
func LegendrePString(degreeExpr string, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: legendre_p(n[, x])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	degreeBig, err := parseNonNegativeIntBigExpr(degreeExpr, "Legendre degree")
	if err != nil {
		return "", err
	}
	if !degreeBig.IsInt64() {
		return "", fmt.Errorf("Legendre degree is too large")
	}
	return formatPolynomialRat(legendrePolynomialRat(int(degreeBig.Int64())), variable), nil
}

// AssociatedLegendreString returns the Ferrers associated Legendre function
// P_n^m(x) for integer n >= 0 and integer m. If x is omitted it defaults to x.
func AssociatedLegendreString(degreeExpr, orderExpr string, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: associated_legendre(n, m[, x])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	degreeBig, err := parseNonNegativeIntBigExpr(degreeExpr, "associated Legendre degree")
	if err != nil {
		return "", err
	}
	orderBig, err := parseIntBigExpr(orderExpr, "associated Legendre order")
	if err != nil {
		return "", err
	}
	if !degreeBig.IsInt64() || !orderBig.IsInt64() {
		return "", fmt.Errorf("associated Legendre degree/order are too large")
	}
	n := int(degreeBig.Int64())
	m := int(orderBig.Int64())
	if m >= 0 {
		return associatedLegendrePositiveString(n, m, variable)
	}
	q := -m
	if q > n {
		return "", fmt.Errorf("associated Legendre order requires |m| <= n for integer degree n")
	}
	base, err := associatedLegendrePositiveString(n, q, variable)
	if err != nil {
		return "", err
	}
	scale := new(big.Rat).SetFrac(factorialBigInt(n-q), factorialBigInt(n+q))
	if q%2 == 1 {
		scale.Neg(scale)
	}
	return multiplyStandaloneStrings(scale.RatString(), base, variable)
}

// LaguerreLString returns the classical Laguerre polynomial L_n(x) for
// non-negative integer n. If x is omitted it defaults to x.
func LaguerreLString(degreeExpr string, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: laguerre_l(n[, x])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	degreeBig, err := parseNonNegativeIntBigExpr(degreeExpr, "Laguerre degree")
	if err != nil {
		return "", err
	}
	if !degreeBig.IsInt64() {
		return "", fmt.Errorf("Laguerre degree is too large")
	}
	return formatPolynomialRat(laguerrePolynomialRat(int(degreeBig.Int64())), variable), nil
}

// BesselJSeriesString returns the truncated power series for J_nu(x) through the
// first N+1 terms. The second argument is the series variable.
func BesselJSeriesString(orderExpr, variable, truncExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	orderAST, err := parseStandaloneExpr(orderExpr)
	if err != nil {
		return "", err
	}
	orderAST = normalizeStandaloneExpr(orderAST, variable)
	orderText := simplifyStandaloneFormattedExpr(orderAST, variable)
	terms, err := parseNonNegativeIntExpr(truncExpr, "BesselJ series truncation")
	if err != nil {
		return "", err
	}
	return besselJSeriesText(orderAST, orderText, variable, terms), nil
}

// BesselYSeriesString returns a truncated small-argument series for Y_n(x) with
// integer n, including the logarithmic branch terms and principal part.
func BesselYSeriesString(orderExpr, variable, truncExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	orderBig, err := parseIntBigExpr(orderExpr, "BesselY integer order")
	if err != nil {
		return "", err
	}
	if !orderBig.IsInt64() {
		return "", fmt.Errorf("BesselY order is too large")
	}
	terms, err := parseNonNegativeIntExpr(truncExpr, "BesselY series truncation")
	if err != nil {
		return "", err
	}
	order := int(orderBig.Int64())
	if order < 0 {
		sign := 1
		if (-order)%2 == 1 {
			sign = -1
		}
		base, err := besselYPositiveSeriesText(-order, variable, terms)
		if err != nil {
			return "", err
		}
		if sign < 0 {
			return simplifyStandaloneText("-("+base+")", variable), nil
		}
		return base, nil
	}
	return besselYPositiveSeriesText(order, variable, terms)
}

func associatedLegendrePositiveString(n, m int, variable string) (string, error) {
	if m > n {
		return "0", nil
	}
	coeffs := legendrePolynomialRat(n)
	for i := 0; i < m; i++ {
		coeffs = ratPolyDerivative(coeffs)
	}
	polyText := formatPolynomialRat(coeffs, variable)
	if strings.TrimSpace(polyText) == "0" {
		return "0", nil
	}
	expr := polyText
	weight := associatedLegendreWeightText(variable, m)
	if weight != "1" {
		expr = "((" + expr + "))*((" + weight + "))"
	}
	if m%2 == 1 {
		expr = "-(" + expr + ")"
	}
	return simplifyStandaloneText(expr, variable), nil
}

func associatedLegendreWeightText(variable string, m int) string {
	if m <= 0 {
		return "1"
	}
	base := "(1-" + variable + "^2)"
	if m%2 == 0 {
		if m == 2 {
			return base
		}
		return base + "^" + strconv.Itoa(m/2)
	}
	if m == 1 {
		return "sqrt(" + base + ")"
	}
	return "(" + base + "^" + strconv.Itoa((m-1)/2) + ")*sqrt(" + base + ")"
}

func laguerrePolynomialRat(n int) []*big.Rat {
	switch n {
	case 0:
		return []*big.Rat{big.NewRat(1, 1)}
	case 1:
		return []*big.Rat{big.NewRat(1, 1), big.NewRat(-1, 1)}
	}
	l0 := []*big.Rat{big.NewRat(1, 1)}
	l1 := []*big.Rat{big.NewRat(1, 1), big.NewRat(-1, 1)}
	for k := 1; k < n; k++ {
		left := ratPolyScale(l1, big.NewRat(int64(2*k+1), 1))
		left = ratPolySub(left, ratPolyMulX(l1))
		right := ratPolyScale(l0, big.NewRat(int64(k), 1))
		next := ratPolyScale(ratPolySub(left, right), new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(int64(k+1))))
		l0, l1 = l1, next
	}
	return l1
}

func ratPolyDerivative(coeffs []*big.Rat) []*big.Rat {
	if len(coeffs) <= 1 {
		return []*big.Rat{big.NewRat(0, 1)}
	}
	out := make([]*big.Rat, len(coeffs)-1)
	for i := 1; i < len(coeffs); i++ {
		out[i-1] = new(big.Rat).Mul(coeffs[i], big.NewRat(int64(i), 1))
	}
	return trimTrailingRatZeros(out)
}

func besselJSeriesText(orderAST ast.Expr, orderText, variable string, terms int) string {
	if n, ok := integerExpr(orderAST); ok {
		if n >= 0 {
			return besselJIntegerSeriesText(int(n), variable, terms)
		}
		base := besselJIntegerSeriesText(int(-n), variable, terms)
		if (-n)%2 == 1 {
			return simplifyStandaloneText("-("+base+")", variable)
		}
		return base
	}
	parts := make([]string, 0, terms+1)
	for k := 0; k <= terms; k++ {
		sign := ""
		if k%2 == 1 {
			sign = "-"
		}
		coeff := "1"
		if k > 0 {
			coeff = "1/(" + factorialBigInt(k).String() + "*Gamma((" + orderText + ")+" + strconv.Itoa(k+1) + "))"
		} else {
			coeff = "1/(Gamma((" + orderText + ")+1))"
		}
		expText := "(" + orderText + ")"
		if k > 0 {
			expText = "(" + orderText + "+" + strconv.Itoa(2*k) + ")"
		}
		term := "((" + variable + ")/2)^" + expText
		if coeff != "1" {
			term = "(" + coeff + ")*" + term
		}
		if sign == "-" {
			term = "-(" + term + ")"
		}
		parts = append(parts, term)
	}
	return normalizeSeriesSigns(strings.Join(parts, " + "))
}

func besselJIntegerSeriesText(order int, variable string, terms int) string {
	parts := make([]string, 0, terms+1)
	for k := 0; k <= terms; k++ {
		power := 2*k + order
		den := new(big.Int).Mul(factorialBigInt(k), factorialBigInt(k+order))
		den.Mul(den, new(big.Int).Exp(big.NewInt(2), big.NewInt(int64(power)), nil))
		coeff := new(big.Rat).SetFrac(big.NewInt(1), den)
		if k%2 == 1 {
			coeff.Neg(coeff)
		}
		parts = append(parts, monomialSeriesTerm(coeff, variable, power))
	}
	return normalizeSeriesSigns(strings.Join(parts, " + "))
}

func monomialSeriesTerm(coeff *big.Rat, variable string, power int) string {
	coeff = new(big.Rat).Set(coeff)
	if coeff.Sign() == 0 {
		return "0"
	}
	if power == 0 {
		return coeff.RatString()
	}
	varPow := variable
	if power > 1 {
		varPow += "^" + strconv.Itoa(power)
	}
	switch coeff.Cmp(big.NewRat(1, 1)) {
	case 0:
		return varPow
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-(" + varPow + ")"
	}
	return "(" + coeff.RatString() + ")*" + varPow
}

func besselYPositiveSeriesText(order int, variable string, terms int) (string, error) {
	switch order {
	case 0:
		return besselY0SeriesText(variable, terms), nil
	case 1:
		return besselY1SeriesText(variable, terms), nil
	}
	prev := besselY0SeriesText(variable, terms)
	curr := besselY1SeriesText(variable, terms)
	for n := 1; n < order; n++ {
		raw := "((" + strconv.Itoa(2*n) + ")*(" + curr + "))/(" + variable + ") - (" + prev + ")"
		next := simplifyStandaloneText(raw, variable)
		prev, curr = curr, next
	}
	return curr, nil
}

func besselY0SeriesText(variable string, terms int) string {
	logShift := "log((" + variable + ")/2) - Digamma(1)"
	j0 := besselJIntegerSeriesText(0, variable, terms)
	correction := make([]string, 0, terms)
	for k := 1; k <= terms; k++ {
		hk := harmonicNumberRat(k)
		den := new(big.Int).Mul(factorialBigInt(k), factorialBigInt(k))
		den.Mul(den, new(big.Int).Exp(big.NewInt(2), big.NewInt(int64(2*k)), nil))
		coeff := new(big.Rat).SetFrac(hk.Num(), new(big.Int).Mul(hk.Denom(), den))
		if k%2 == 0 {
			coeff.Neg(coeff)
		}
		correction = append(correction, monomialSeriesTerm(coeff, variable, 2*k))
	}
	correctionText := "0"
	if len(correction) > 0 {
		correctionText = normalizeSeriesSigns(strings.Join(correction, " + "))
	}
	return simplifyStandaloneText("((2)/(pi))*((("+logShift+")*("+j0+")) + ("+correctionText+"))", variable)
}

func besselY1SeriesText(variable string, terms int) string {
	logShift := "log((" + variable + ")/2) - Digamma(1)"
	j1 := besselJIntegerSeriesText(1, variable, terms)
	correction := make([]string, 0, terms+1)
	for k := 0; k <= terms; k++ {
		hk := harmonicNumberRat(k)
		hk1 := harmonicNumberRat(k + 1)
		sum := new(big.Rat).Add(hk, hk1)
		den := new(big.Int).Mul(factorialBigInt(k), factorialBigInt(k+1))
		den.Mul(den, new(big.Int).Exp(big.NewInt(2), big.NewInt(int64(2*k+1)), nil))
		coeff := new(big.Rat).SetFrac(sum.Num(), new(big.Int).Mul(sum.Denom(), den))
		if k%2 == 1 {
			coeff.Neg(coeff)
		}
		correction = append(correction, monomialSeriesTerm(coeff, variable, 2*k+1))
	}
	correctionText := normalizeSeriesSigns(strings.Join(correction, " + "))
	raw := "-(2/(pi*" + variable + ")) + ((2)/(pi))*((" + logShift + ")*(" + j1 + ")) - (1/(pi))*(" + correctionText + ")"
	return simplifyStandaloneText(raw, variable)
}

func harmonicNumberRat(n int) *big.Rat {
	sum := big.NewRat(0, 1)
	for k := 1; k <= n; k++ {
		sum.Add(sum, big.NewRat(1, int64(k)))
	}
	return sum
}

func simplifyStandaloneText(expr, variable string) string {
	if out, err := SimplifyString(expr, variable); err == nil && strings.TrimSpace(out) != "" {
		return out
	}
	return expr
}
