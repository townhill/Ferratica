package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

func DiscreteUniformDataString(nExpr string) (string, error) {
	n, err := parsePositiveIntExpr(nExpr, "discrete uniform n")
	if err != nil {
		return "", err
	}
	nRat := big.NewRat(int64(n), 1)
	mean := probQuo(big.NewRat(int64(n+1), 1), big.NewRat(2, 1))
	variance := probQuo(probSub(probMul(nRat, nRat), probOne), big.NewRat(12, 1))
	return formatBlumFields(
		"distribution = DiscreteUniform(1.."+fmt.Sprint(n)+")",
		"range = {1, ..., "+fmt.Sprint(n)+"}",
		"pmf = 1/"+fmt.Sprint(n),
		"pgf = "+formatDiscreteUniformPGF(n, "s"),
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"source = M343 Book 1 lines 745-755",
	), nil
}

func BernoulliDataString(pExpr string) (string, error) {
	p, err := parseProbabilityRat(pExpr, "Bernoulli p")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	return formatBlumFields(
		"distribution = Bernoulli("+ratExpr(p)+")",
		"range = {0,1}",
		"q = "+ratExpr(q),
		"pmf = p^x*q^(1-x), x=0,1",
		"pgf = "+formatLinearPGF(q, p, "s"),
		"mean = "+ratExpr(p),
		"variance = "+ratExpr(probMul(p, q)),
		"source = M343 Book 1 lines 757-776 and 1295-1403",
	), nil
}

func BinomialDataString(nExpr, pExpr string) (string, error) {
	n, err := parseNonNegativeIntExprLocal(nExpr, "binomial n")
	if err != nil {
		return "", err
	}
	p, err := parseProbabilityRat(pExpr, "binomial p")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	nRat := big.NewRat(int64(n), 1)
	return formatBlumFields(
		"distribution = Binomial("+fmt.Sprint(n)+", "+ratExpr(p)+")",
		"range = {0, ..., "+fmt.Sprint(n)+"}",
		"q = "+ratExpr(q),
		"pmf = C(n,x)*p^x*q^(n-x)",
		"pgf = "+formatPowerExpr(formatLinearPGF(q, p, "s"), n),
		"mean = "+ratExpr(probMul(nRat, p)),
		"variance = "+ratExpr(probMul(probMul(nRat, p), q)),
		"source = M343 Book 1 lines 778-820 and 1354-1470",
	), nil
}

func GeometricG1DataString(pExpr string) (string, error) {
	p, q, err := parseStrictProbabilityWithComplement(pExpr, "geometric G1 p")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"distribution = GeometricG1("+ratExpr(p)+")",
		"range = {1,2,...}",
		"q = "+ratExpr(q),
		"pmf = q^(x-1)*p",
		"tail = P(X>=k)=q^(k-1)",
		"pgf = ("+ratExpr(p)+"*s)/(1 - "+ratExpr(q)+"*s)",
		"mean = "+ratExpr(probQuo(probOne, p)),
		"variance = "+ratExpr(probQuo(q, probMul(p, p))),
		"source = M343 Book 1 lines 839-874 and 1311-1335",
	), nil
}

func GeometricG0DataString(pExpr string) (string, error) {
	p, q, err := parseStrictProbabilityWithComplement(pExpr, "geometric G0 p")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"distribution = GeometricG0("+ratExpr(p)+")",
		"range = {0,1,...}",
		"q = "+ratExpr(q),
		"pmf = q*p^z",
		"pgf = "+ratExpr(q)+"/(1 - "+ratExpr(p)+"*s)",
		"mean = "+ratExpr(probQuo(p, q)),
		"variance = "+ratExpr(probQuo(p, probMul(q, q))),
		"source = M343 Book 1 lines 877-902 and 1398-1403",
	), nil
}

func NegativeBinomialG1DataString(kExpr, pExpr string) (string, error) {
	k, p, q, err := parseNegativeBinomialParams(kExpr, pExpr, "negative binomial G1")
	if err != nil {
		return "", err
	}
	kRat := big.NewRat(int64(k), 1)
	return formatBlumFields(
		"distribution = NegativeBinomialG1("+fmt.Sprint(k)+", "+ratExpr(p)+")",
		"range = {"+fmt.Sprint(k)+", "+fmt.Sprint(k+1)+", ...}",
		"q = "+ratExpr(q),
		"pmf = C(x-1,k-1)*p^k*q^(x-k)",
		"pgf = (("+ratExpr(p)+"*s)/(1 - "+ratExpr(q)+"*s))^"+fmt.Sprint(k),
		"mean = "+ratExpr(probQuo(kRat, p)),
		"variance = "+ratExpr(probQuo(probMul(kRat, q), probMul(p, p))),
		"source = M343 Book 1 lines 892-902 and 1398-1403",
	), nil
}

func NegativeBinomialG0DataString(rExpr, pExpr string) (string, error) {
	r, p, q, err := parseNegativeBinomialParams(rExpr, pExpr, "negative binomial G0")
	if err != nil {
		return "", err
	}
	rRat := big.NewRat(int64(r), 1)
	return formatBlumFields(
		"distribution = NegativeBinomialG0("+fmt.Sprint(r)+", "+ratExpr(p)+")",
		"range = {0,1,...}",
		"q = "+ratExpr(q),
		"pmf = C(r+z-1,r-1)*p^z*q^r",
		"pgf = ("+ratExpr(q)+"/(1 - "+ratExpr(p)+"*s))^"+fmt.Sprint(r),
		"mean = "+ratExpr(probQuo(probMul(rRat, p), q)),
		"variance = "+ratExpr(probQuo(probMul(rRat, p), probMul(q, q))),
		"source = M343 Book 1 lines 892-902 and 1398-1403",
	), nil
}

func PoissonDataString(muExpr string) (string, error) {
	mu, err := parsePositiveRat(muExpr, "Poisson mu")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"distribution = Poisson("+ratExpr(mu)+")",
		"range = {0,1,...}",
		"pmf = exp(-mu)*mu^z/z!",
		"pgf = exp(-"+ratExpr(mu)+"*(1-s))",
		"mean = "+ratExpr(mu),
		"variance = "+ratExpr(mu),
		"source = M343 Book 1 lines 903-933 and 1374-1403",
	), nil
}

func PoissonRareEventDataString(nExpr, pExpr string) (string, error) {
	n, err := parsePositiveIntExpr(nExpr, "rare-event n")
	if err != nil {
		return "", err
	}
	p, err := parseProbabilityRat(pExpr, "rare-event p")
	if err != nil {
		return "", err
	}
	mu := probMul(big.NewRat(int64(n), 1), p)
	goodRule := n >= 50 && p.Cmp(big.NewRat(1, 20)) <= 0
	return formatBlumFields(
		"exact = Binomial("+fmt.Sprint(n)+", "+ratExpr(p)+")",
		"approximation = Poisson("+ratExpr(mu)+")",
		fmt.Sprintf("rough_rule_satisfied = %t", goodRule),
		"rule = n large and p small, e.g. n>=50 and p<=0.05",
		"source = M343 Book 1 lines 930-949",
	), nil
}

func DiscreteUniformPMFString(nExpr, xExpr string) (string, error) {
	n, err := parsePositiveIntExpr(nExpr, "discrete uniform n")
	if err != nil {
		return "", err
	}
	x, err := parseIntExprToInt(xExpr, "discrete uniform x")
	if err != nil {
		return "", err
	}
	if x < 1 || x > n {
		return "0", nil
	}
	return ratExpr(big.NewRat(1, int64(n))), nil
}

func BernoulliPMFString(pExpr, xExpr string) (string, error) {
	p, err := parseProbabilityRat(pExpr, "Bernoulli p")
	if err != nil {
		return "", err
	}
	x, err := parseIntExprToInt(xExpr, "Bernoulli x")
	if err != nil {
		return "", err
	}
	switch x {
	case 0:
		return ratExpr(probSub(probOne, p)), nil
	case 1:
		return ratExpr(p), nil
	default:
		return "0", nil
	}
}

func BinomialPMFString(nExpr, pExpr, xExpr string) (string, error) {
	n, err := parseNonNegativeIntExprLocal(nExpr, "binomial n")
	if err != nil {
		return "", err
	}
	p, err := parseProbabilityRat(pExpr, "binomial p")
	if err != nil {
		return "", err
	}
	x, err := parseIntExprToInt(xExpr, "binomial x")
	if err != nil {
		return "", err
	}
	if x < 0 || x > n {
		return "0", nil
	}
	q := probSub(probOne, p)
	prob := new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(x)))
	prob.Mul(prob, ratPowNonNegative(p, x))
	prob.Mul(prob, ratPowNonNegative(q, n-x))
	return ratExpr(prob), nil
}

func GeometricG1PMFString(pExpr, xExpr string) (string, error) {
	p, q, err := parseStrictProbabilityWithComplement(pExpr, "geometric G1 p")
	if err != nil {
		return "", err
	}
	x, err := parseIntExprToInt(xExpr, "geometric G1 x")
	if err != nil {
		return "", err
	}
	if x < 1 {
		return "0", nil
	}
	return ratExpr(probMul(ratPowNonNegative(q, x-1), p)), nil
}

func GeometricG0PMFString(pExpr, zExpr string) (string, error) {
	p, q, err := parseStrictProbabilityWithComplement(pExpr, "geometric G0 p")
	if err != nil {
		return "", err
	}
	z, err := parseIntExprToInt(zExpr, "geometric G0 z")
	if err != nil {
		return "", err
	}
	if z < 0 {
		return "0", nil
	}
	return ratExpr(probMul(q, ratPowNonNegative(p, z))), nil
}

func NegativeBinomialG1PMFString(kExpr, pExpr, xExpr string) (string, error) {
	k, p, q, err := parseNegativeBinomialParams(kExpr, pExpr, "negative binomial G1")
	if err != nil {
		return "", err
	}
	x, err := parseIntExprToInt(xExpr, "negative binomial G1 x")
	if err != nil {
		return "", err
	}
	if x < k {
		return "0", nil
	}
	prob := new(big.Rat).SetInt(new(big.Int).Binomial(int64(x-1), int64(k-1)))
	prob.Mul(prob, ratPowNonNegative(p, k))
	prob.Mul(prob, ratPowNonNegative(q, x-k))
	return ratExpr(prob), nil
}

func NegativeBinomialG0PMFString(rExpr, pExpr, zExpr string) (string, error) {
	r, p, q, err := parseNegativeBinomialParams(rExpr, pExpr, "negative binomial G0")
	if err != nil {
		return "", err
	}
	z, err := parseIntExprToInt(zExpr, "negative binomial G0 z")
	if err != nil {
		return "", err
	}
	if z < 0 {
		return "0", nil
	}
	prob := new(big.Rat).SetInt(new(big.Int).Binomial(int64(r+z-1), int64(r-1)))
	prob.Mul(prob, ratPowNonNegative(p, z))
	prob.Mul(prob, ratPowNonNegative(q, r))
	return ratExpr(prob), nil
}

func PoissonPMFString(muExpr, zExpr string) (string, error) {
	mu, err := parsePositiveRat(muExpr, "Poisson mu")
	if err != nil {
		return "", err
	}
	z, err := parseIntExprToInt(zExpr, "Poisson z")
	if err != nil {
		return "", err
	}
	if z < 0 {
		return "0", nil
	}
	coeff := probQuo(ratPowNonNegative(mu, z), new(big.Rat).SetInt(probabilityFactorialBig(z)))
	expPart := "exp(" + ratExpr(new(big.Rat).Neg(mu)) + ")"
	if probEq(coeff, probOne) {
		return expPart, nil
	}
	return ratExpr(coeff) + "*" + expPart, nil
}

func PGFFromPMFString(valuesExpr, probsExpr, variable string) (string, error) {
	values, probs, err := parsePGFPMFInputs(valuesExpr, probsExpr)
	if err != nil {
		return "", err
	}
	variable = normalizeStandaloneVariable(variable, "s")
	return formatPGFPolynomial(values, probs, variable), nil
}

func PGFCoeffString(pgfExpr, variable, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "s")
	return SeriesCoeffString(pgfExpr, variable, "0", orderExpr)
}

func PGFMeanVarianceString(pgfExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "s")
	d1, err := DifferentiateString(pgfExpr, variable)
	if err != nil {
		return "", err
	}
	d2, err := DifferentiateString(d1, variable)
	if err != nil {
		return "", err
	}
	mu, err := evalStandaloneExprAt(d1, variable, "1")
	if err != nil {
		return "", err
	}
	d2AtOne, err := evalStandaloneExprAt(d2, variable, "1")
	if err != nil {
		return "", err
	}
	variance, err := SimplifyString("("+d2AtOne+") + ("+mu+") - ("+mu+")^2", variable)
	if err != nil {
		variance = "(" + d2AtOne + ") + (" + mu + ") - (" + mu + ")^2"
	}
	return formatBlumFields(
		"pgf = "+strings.TrimSpace(pgfExpr),
		"Pi_prime = "+d1,
		"Pi_second = "+d2,
		"mean = "+mu,
		"variance = "+variance,
		"source = M343 Book 1 lines 1418-1470",
	), nil
}

func PGFSumIndependentString(pgfsExpr, variable string) (string, error) {
	parts, err := parseBracketCSVList(pgfsExpr)
	if err != nil {
		return "", err
	}
	if len(parts) == 0 {
		return "", fmt.Errorf("p.g.f. list must be nonempty")
	}
	variable = normalizeStandaloneVariable(variable, "s")
	factors := make([]string, len(parts))
	for i, part := range parts {
		if _, err := parseStandaloneExpr(part); err != nil {
			return "", fmt.Errorf("p.g.f.[%d]: %w", i, err)
		}
		factors[i] = "(" + strings.TrimSpace(part) + ")"
	}
	product := strings.Join(factors, "*")
	if simplified, err := SimplifyString(product, variable); err == nil && strings.TrimSpace(simplified) != "" {
		return simplified, nil
	}
	return product, nil
}

func PGFScaleString(pgfExpr, variable, kExpr string) (string, error) {
	k, err := parsePositiveIntExpr(kExpr, "constant multiple k")
	if err != nil {
		return "", err
	}
	variable = normalizeStandaloneVariable(variable, "s")
	parsed, err := parseStandaloneExpr(pgfExpr)
	if err != nil {
		return "", err
	}
	replacement, err := parseStandaloneExpr(variable + "^" + fmt.Sprint(k))
	if err != nil {
		return "", err
	}
	out := ast.Format(substituteSymbolAST(parsed, variable, replacement))
	if simplified, err := SimplifyString(out, variable); err == nil && strings.TrimSpace(simplified) != "" {
		return simplified, nil
	}
	return out, nil
}

func PGFIdentifyString(pgfExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "s")
	parsed, err := parseStandaloneExpr(pgfExpr)
	if err != nil {
		return "", err
	}
	if p, ok := identifyBernoulliPGF(parsed, variable); ok {
		return formatBlumFields("distribution = Bernoulli("+ratExpr(p)+")", "source = M343 Book 1 lines 1295-1403"), nil
	}
	if n, p, ok := identifyBinomialPGF(parsed, variable); ok {
		return formatBlumFields("distribution = Binomial("+fmt.Sprint(n)+", "+ratExpr(p)+")", "source = M343 Book 1 lines 1354-1403"), nil
	}
	if p, ok := identifyGeometricG1PGF(parsed, variable); ok {
		return formatBlumFields("distribution = GeometricG1("+ratExpr(p)+")", "range = {1,2,...}", "source = M343 Book 1 lines 1311-1335"), nil
	}
	if p, ok := identifyGeometricG0PGF(parsed, variable); ok {
		return formatBlumFields("distribution = GeometricG0("+ratExpr(p)+")", "range = {0,1,...}", "source = M343 Book 1 lines 1398-1403"), nil
	}
	return formatBlumFields("distribution = unrecognized", "reason = no supported standard p.g.f. form proved"), nil
}

func parsePGFPMFInputs(valuesExpr, probsExpr string) ([]int, []*big.Rat, error) {
	valuesRat, err := parseExactRatVector(valuesExpr, "p.g.f. support")
	if err != nil {
		return nil, nil, err
	}
	probs, err := parseProbabilityRatVector(probsExpr, "p.g.f. probabilities")
	if err != nil {
		return nil, nil, err
	}
	if len(valuesRat) == 0 {
		return nil, nil, fmt.Errorf("p.g.f. support must be nonempty")
	}
	if len(valuesRat) != len(probs) {
		return nil, nil, fmt.Errorf("support and probability lists must have the same length")
	}
	probSum := new(big.Rat)
	values := make([]int, len(valuesRat))
	for i, v := range valuesRat {
		if !v.IsInt() || v.Sign() < 0 || !v.Num().IsInt64() {
			return nil, nil, fmt.Errorf("p.g.f. support[%d] must be a nonnegative integer", i)
		}
		values[i] = int(v.Num().Int64())
		probSum.Add(probSum, probs[i])
	}
	if !probEq(probSum, probOne) {
		return nil, nil, fmt.Errorf("p.g.f. probabilities must sum to 1, got %s", ratExpr(probSum))
	}
	return values, probs, nil
}

func parseStrictProbabilityWithComplement(pExpr, what string) (*big.Rat, *big.Rat, error) {
	p, err := parseProbabilityRat(pExpr, what)
	if err != nil {
		return nil, nil, err
	}
	if p.Sign() == 0 || probEq(p, probOne) {
		return nil, nil, fmt.Errorf("%s must satisfy 0 < p < 1", what)
	}
	return p, probSub(probOne, p), nil
}

func parseNegativeBinomialParams(kExpr, pExpr, what string) (int, *big.Rat, *big.Rat, error) {
	k, err := parsePositiveIntExpr(kExpr, what+" count")
	if err != nil {
		return 0, nil, nil, err
	}
	p, q, err := parseStrictProbabilityWithComplement(pExpr, what+" p")
	if err != nil {
		return 0, nil, nil, err
	}
	return k, p, q, nil
}

func parsePositiveRat(expr, what string) (*big.Rat, error) {
	value, err := parseExactRationalStandalone(expr, what)
	if err != nil {
		return nil, err
	}
	if value.Sign() <= 0 {
		return nil, fmt.Errorf("%s must be positive", what)
	}
	return value, nil
}

func parseNonNegativeIntExprLocal(expr, what string) (int, error) {
	n, err := parseNonNegativeIntBigExpr(expr, what)
	if err != nil {
		return 0, err
	}
	if !n.IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return int(n.Int64()), nil
}

func parseIntExprToInt(expr, what string) (int, error) {
	n, err := parseIntBigExpr(expr, what)
	if err != nil {
		return 0, err
	}
	if !n.IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return int(n.Int64()), nil
}

func ratPowNonNegative(base *big.Rat, exp int) *big.Rat {
	if exp == 0 {
		return big.NewRat(1, 1)
	}
	num := new(big.Int).Exp(base.Num(), big.NewInt(int64(exp)), nil)
	den := new(big.Int).Exp(base.Denom(), big.NewInt(int64(exp)), nil)
	return new(big.Rat).SetFrac(num, den)
}

func probabilityFactorialBig(n int) *big.Int {
	out := big.NewInt(1)
	for i := 2; i <= n; i++ {
		out.Mul(out, big.NewInt(int64(i)))
	}
	return out
}

func formatDiscreteUniformPGF(n int, variable string) string {
	return variable + "*(1 - " + variable + "^" + fmt.Sprint(n) + ")/(" + fmt.Sprint(n) + "*(1 - " + variable + "))"
}

func formatLinearPGF(q, p *big.Rat, variable string) string {
	terms := []string{}
	if q.Sign() != 0 {
		terms = append(terms, ratExpr(q))
	}
	if p.Sign() != 0 {
		terms = append(terms, formatRatTimesPower(p, variable, 1))
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

func formatPGFPolynomial(values []int, probs []*big.Rat, variable string) string {
	terms := []string{}
	for i, value := range values {
		if probs[i].Sign() == 0 {
			continue
		}
		terms = append(terms, formatRatTimesPower(probs[i], variable, value))
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

func formatRatTimesPower(coeff *big.Rat, variable string, power int) string {
	if power == 0 {
		return ratExpr(coeff)
	}
	powerExpr := variable
	if power != 1 {
		powerExpr = variable + "^" + fmt.Sprint(power)
	}
	if probEq(coeff, probOne) {
		return powerExpr
	}
	return ratExpr(coeff) + "*" + powerExpr
}

func formatPowerExpr(base string, n int) string {
	if n == 0 {
		return "1"
	}
	if n == 1 {
		return base
	}
	return "(" + base + ")^" + fmt.Sprint(n)
}

func evalStandaloneExprAt(expr, variable, valueExpr string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	value, err := parseStandaloneExpr(valueExpr)
	if err != nil {
		return "", err
	}
	subbed := ast.Format(substituteSymbolAST(parsed, variable, value))
	if simplified, err := SimplifyString(subbed, variable); err == nil && strings.TrimSpace(simplified) != "" {
		return simplified, nil
	}
	return subbed, nil
}

func identifyBernoulliPGF(expr ast.Expr, variable string) (*big.Rat, bool) {
	a, b, ok := affineCoeff(expr, variable)
	if !ok || a == nil || b == nil {
		return nil, false
	}
	if a.Sign() < 0 || b.Sign() < 0 || !probEq(probAdd(a, b), probOne) {
		return nil, false
	}
	return a, true
}

func identifyBinomialPGF(expr ast.Expr, variable string) (int, *big.Rat, bool) {
	base, exponent, ok := matchPowerBase(expr)
	if !ok {
		return 0, nil, false
	}
	expRat, ok := evalNumericRat(exponent)
	if !ok || expRat == nil || !expRat.IsInt() || expRat.Sign() <= 0 || !expRat.Num().IsInt64() {
		return 0, nil, false
	}
	p, ok := identifyBernoulliPGF(base, variable)
	if !ok {
		return 0, nil, false
	}
	return int(expRat.Num().Int64()), p, true
}

func identifyGeometricG1PGF(expr ast.Expr, variable string) (*big.Rat, bool) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return nil, false
	}
	a, b, ok := affineCoeff(num, variable)
	if !ok || b.Sign() != 0 || a.Sign() <= 0 {
		return nil, false
	}
	denSlope, denConst, ok := affineCoeff(den, variable)
	if !ok || denConst.Sign() <= 0 {
		return nil, false
	}
	p := probQuo(a, denConst)
	q := probQuo(new(big.Rat).Neg(denSlope), denConst)
	if p.Sign() <= 0 || q.Sign() < 0 || !probEq(probAdd(p, q), probOne) {
		return nil, false
	}
	return p, true
}

func identifyGeometricG0PGF(expr ast.Expr, variable string) (*big.Rat, bool) {
	num, den, ok := asNumeratorDenominator(expr)
	if !ok {
		return nil, false
	}
	numRat, ok := evalNumericRat(num)
	if !ok || numRat == nil || numRat.Sign() <= 0 {
		return nil, false
	}
	denSlope, denConst, ok := affineCoeff(den, variable)
	if !ok || denConst.Sign() <= 0 {
		return nil, false
	}
	q := probQuo(numRat, denConst)
	p := probQuo(new(big.Rat).Neg(denSlope), denConst)
	if p.Sign() <= 0 || q.Sign() <= 0 || !probEq(probAdd(p, q), probOne) {
		return nil, false
	}
	return p, true
}
