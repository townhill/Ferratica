package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func ContinuousUniformDataString(aExpr, bExpr string) (string, error) {
	a, b, width, err := parseOrderedIntervalRats(aExpr, bExpr, "continuous uniform")
	if err != nil {
		return "", err
	}
	mean := probQuo(probAdd(a, b), big.NewRat(2, 1))
	variance := probQuo(probMul(width, width), big.NewRat(12, 1))
	return formatBlumFields(
		"distribution = Uniform("+ratExpr(a)+", "+ratExpr(b)+")",
		"support = ["+ratExpr(a)+", "+ratExpr(b)+"]",
		"pdf = 1/("+ratExpr(width)+")",
		"cdf = 0 for x<"+ratExpr(a)+"; (x - "+ratExpr(a)+")/("+ratExpr(width)+") for "+ratExpr(a)+"<=x<="+ratExpr(b)+"; 1 for x>"+ratExpr(b),
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"quantile = "+ratExpr(a)+" + "+ratExpr(width)+"*u",
		"source = M343 Book 1 lines 2175-2191",
	), nil
}

func ContinuousUniformQuantileString(aExpr, bExpr, uExpr string) (string, error) {
	a, _, width, err := parseOrderedIntervalRats(aExpr, bExpr, "continuous uniform")
	if err != nil {
		return "", err
	}
	u, err := parseStrictUnitRat(uExpr, "quantile u")
	if err != nil {
		return "", err
	}
	return ratExpr(probAdd(a, probMul(width, u))), nil
}

func ExponentialDataString(lambdaExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "exponential lambda")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"distribution = Exponential("+ratExpr(lambda)+")",
		"support = [0, inf)",
		"pdf = "+ratExpr(lambda)+"*exp(-"+ratExpr(lambda)+"*x)",
		"cdf = 1 - exp(-"+ratExpr(lambda)+"*x)",
		"survival = exp(-"+ratExpr(lambda)+"*x)",
		"mean = "+ratExpr(probQuo(probOne, lambda)),
		"variance = "+ratExpr(probQuo(probOne, probMul(lambda, lambda))),
		"quantile = -log(1-u)/("+ratExpr(lambda)+")",
		"memoryless = true",
		"source = M343 Book 1 lines 2193-2260",
	), nil
}

func ExponentialQuantileString(lambdaExpr, uExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "exponential lambda")
	if err != nil {
		return "", err
	}
	u, err := parseStrictUnitRat(uExpr, "quantile u")
	if err != nil {
		return "", err
	}
	oneMinusU := probSub(probOne, u)
	return "-log(" + ratExpr(oneMinusU) + ")/(" + ratExpr(lambda) + ")", nil
}

func GammaIntegerDataString(nExpr, lambdaExpr string) (string, error) {
	n, err := parsePositiveIntExpr(nExpr, "gamma integer shape n")
	if err != nil {
		return "", err
	}
	lambda, err := parsePositiveRat(lambdaExpr, "gamma lambda")
	if err != nil {
		return "", err
	}
	nRat := big.NewRat(int64(n), 1)
	return formatBlumFields(
		"distribution = Gamma("+fmt.Sprint(n)+", "+ratExpr(lambda)+")",
		"support = [0, inf)",
		"pdf = "+gammaIntegerPDF(n, lambda),
		"cdf = "+gammaIntegerCDF(n, lambda),
		"mean = "+ratExpr(probQuo(nRat, lambda)),
		"variance = "+ratExpr(probQuo(nRat, probMul(lambda, lambda))),
		"source = M343 Book 1 lines 2262-2314",
	), nil
}

func NormalDataString(muExpr, sigmaExpr string) (string, error) {
	mu, err := parseExactRationalStandalone(muExpr, "normal mu")
	if err != nil {
		return "", err
	}
	sigma, err := parsePositiveRat(sigmaExpr, "normal sigma")
	if err != nil {
		return "", err
	}
	variance := probMul(sigma, sigma)
	return formatBlumFields(
		"distribution = Normal("+ratExpr(mu)+", "+ratExpr(variance)+")",
		"support = R",
		"pdf = 1/("+ratExpr(sigma)+"*sqrt(2*pi))*exp(-((x - "+ratExpr(mu)+")^2)/(2*"+ratExpr(variance)+"))",
		"standardization = z = (x - "+ratExpr(mu)+")/("+ratExpr(sigma)+")",
		"cdf = Phi((x - "+ratExpr(mu)+")/("+ratExpr(sigma)+"))",
		"mean = "+ratExpr(mu),
		"variance = "+ratExpr(variance),
		"quantile = "+ratExpr(mu)+" + "+ratExpr(sigma)+"*z_u where Phi(z_u)=u",
		"source = M343 Book 1 lines 2316-2372",
	), nil
}

func StandardNormalDataString() string {
	return formatBlumFields(
		"distribution = Normal(0, 1)",
		"pdf = 1/sqrt(2*pi)*exp(-z^2/2)",
		"cdf = Phi(z) = int(1/sqrt(2*pi)*exp(-u^2/2), u, -inf, z)",
		"symmetry = Phi(-z) = 1 - Phi(z)",
		"mean = 0",
		"variance = 1",
		"source = M343 Book 1 lines 2325-2372",
	)
}

func ChiSquareDataString(nuExpr string) (string, error) {
	nu, err := parsePositiveIntExpr(nuExpr, "chi-square degrees of freedom")
	if err != nil {
		return "", err
	}
	relation := "Gamma(" + fmt.Sprint(nu) + "/2, 1/2)"
	if nu%2 == 0 {
		relation = "Gamma(" + fmt.Sprint(nu/2) + ", 1/2)"
	}
	return formatBlumFields(
		"distribution = ChiSquare("+fmt.Sprint(nu)+")",
		"definition = sum of "+fmt.Sprint(nu)+" independent squared standard normals",
		"gamma_relation = "+relation,
		"support = [0, inf)",
		"mean = "+fmt.Sprint(nu),
		"variance = "+fmt.Sprint(2*nu),
		"source = M343 Book 1 lines 2390-2407",
	), nil
}

func CLTDataString(nExpr, muExpr, varianceExpr string) (string, error) {
	n, err := parsePositiveIntExpr(nExpr, "CLT n")
	if err != nil {
		return "", err
	}
	mu, err := parseExactRationalStandalone(muExpr, "CLT mu")
	if err != nil {
		return "", err
	}
	variance, err := parsePositiveRat(varianceExpr, "CLT variance")
	if err != nil {
		return "", err
	}
	nRat := big.NewRat(int64(n), 1)
	return formatBlumFields(
		"assumption = iid with mean "+ratExpr(mu)+" and variance "+ratExpr(variance),
		"sample_mean_approx = Normal("+ratExpr(mu)+", "+ratExpr(probQuo(variance, nRat))+")",
		"sum_approx = Normal("+ratExpr(probMul(nRat, mu))+", "+ratExpr(probMul(nRat, variance))+")",
		"condition = n large",
		"source = M343 Book 1 lines 2374-2388",
	), nil
}

func ExponentialMemorylessDataString(lambdaExpr, sExpr, tExpr string) (string, error) {
	lambda, err := parsePositiveRat(lambdaExpr, "exponential lambda")
	if err != nil {
		return "", err
	}
	s, err := parseNonNegativeRat(sExpr, "memoryless s")
	if err != nil {
		return "", err
	}
	t, err := parseNonNegativeRat(tExpr, "memoryless t")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"distribution = Exponential("+ratExpr(lambda)+")",
		"P(X>s+t | X>s) = exp(-"+ratExpr(lambda)+"*("+ratExpr(t)+"))",
		"P(X>t) = exp(-"+ratExpr(lambda)+"*("+ratExpr(t)+"))",
		"conditioning_time = "+ratExpr(s),
		"memoryless = true",
		"source = M343 Book 1 lines 2203-2241",
	), nil
}

func ExponentialMinimumDataString(ratesExpr string) (string, error) {
	rates, err := parsePositiveRatVector(ratesExpr, "exponential rates")
	if err != nil {
		return "", err
	}
	total := new(big.Rat)
	for _, rate := range rates {
		total.Add(total, rate)
	}
	return formatBlumFields(
		"rates = "+formatRatVector(rates),
		"minimum_distribution = Exponential("+ratExpr(total)+")",
		"survival = exp(-("+ratExpr(total)+")*t)",
		"cdf = 1 - exp(-("+ratExpr(total)+")*t)",
		"mean = "+ratExpr(probQuo(probOne, total)),
		"source = M343 Book 1 lines 2243-2260",
	), nil
}

func gammaIntegerPDF(n int, lambda *big.Rat) string {
	scale := probQuo(ratPowNonNegative(lambda, n), new(big.Rat).SetInt(probabilityFactorialBig(n-1)))
	if n == 1 {
		return ratExpr(scale) + "*exp(-" + ratExpr(lambda) + "*y)"
	}
	return ratExpr(scale) + "*y^" + fmt.Sprint(n-1) + "*exp(-" + ratExpr(lambda) + "*y)"
}

func gammaIntegerCDF(n int, lambda *big.Rat) string {
	terms := make([]string, n)
	for j := 0; j < n; j++ {
		coeff := probQuo(ratPowNonNegative(lambda, j), new(big.Rat).SetInt(probabilityFactorialBig(j)))
		switch j {
		case 0:
			terms[j] = "1"
		case 1:
			terms[j] = ratExpr(coeff) + "*y"
		default:
			terms[j] = ratExpr(coeff) + "*y^" + fmt.Sprint(j)
		}
	}
	return "1 - exp(-" + ratExpr(lambda) + "*y)*(" + strings.Join(terms, " + ") + ")"
}

func parseOrderedIntervalRats(aExpr, bExpr, what string) (*big.Rat, *big.Rat, *big.Rat, error) {
	a, err := parseExactRationalStandalone(aExpr, what+" lower endpoint")
	if err != nil {
		return nil, nil, nil, err
	}
	b, err := parseExactRationalStandalone(bExpr, what+" upper endpoint")
	if err != nil {
		return nil, nil, nil, err
	}
	if a.Cmp(b) >= 0 {
		return nil, nil, nil, fmt.Errorf("%s requires lower endpoint < upper endpoint", what)
	}
	return a, b, probSub(b, a), nil
}

func parseStrictUnitRat(expr, what string) (*big.Rat, error) {
	value, err := parseProbabilityRat(expr, what)
	if err != nil {
		return nil, err
	}
	if value.Sign() == 0 || probEq(value, probOne) {
		return nil, fmt.Errorf("%s must satisfy 0 < value < 1", what)
	}
	return value, nil
}

func parseNonNegativeRat(expr, what string) (*big.Rat, error) {
	value, err := parseExactRationalStandalone(expr, what)
	if err != nil {
		return nil, err
	}
	if value.Sign() < 0 {
		return nil, fmt.Errorf("%s must be nonnegative", what)
	}
	return value, nil
}

func parsePositiveRatVector(raw, what string) ([]*big.Rat, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	if len(parts) == 0 {
		return nil, fmt.Errorf("%s list must be nonempty", what)
	}
	values := make([]*big.Rat, len(parts))
	for i, part := range parts {
		values[i], err = parsePositiveRat(strings.TrimSpace(part), fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
	}
	return values, nil
}
