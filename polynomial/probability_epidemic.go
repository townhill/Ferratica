package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
)

type epidemicExpPoly map[string][]*big.Rat

func SimpleEpidemicRateString(betaExpr, totalSizeExpr, yExpr string) (string, error) {
	beta, totalSize, y, err := parseSimpleEpidemicRateParams(betaExpr, totalSizeExpr, yExpr)
	if err != nil {
		return "", err
	}
	rate := simpleEpidemicRate(beta, totalSize, y)
	return formatBlumFields(
		"beta = "+ratExpr(beta),
		"total_size = "+fmt.Sprint(totalSize),
		"n = "+fmt.Sprint(totalSize-1),
		"y = "+fmt.Sprint(y),
		"beta_y = "+ratExpr(rate),
		"formula = beta_y=beta*y*(n+1-y)/n",
		"source = M343 Book 4 lines 3299-3347 and 3394-3420",
	), nil
}

func SimpleEpidemicWaitingMomentsString(betaExpr, totalSizeExpr, y0Expr, newInfectionsExpr string) (string, error) {
	beta, totalSize, y0, err := parseSimpleEpidemicBase(betaExpr, totalSizeExpr, y0Expr)
	if err != nil {
		return "", err
	}
	newInfections, err := parseNonNegativeIntExprLocal(newInfectionsExpr, "new infections")
	if err != nil {
		return "", err
	}
	if y0+newInfections > totalSize {
		return "", fmt.Errorf("new infections exceed the number of remaining susceptibles")
	}
	rates, labels := simpleEpidemicRates(beta, totalSize, y0, newInfections)
	mean, variance := exponentialSumMoments(rates)
	return formatBlumFields(
		"beta = "+ratExpr(beta),
		"total_size = "+fmt.Sprint(totalSize),
		"initial_infectives = "+fmt.Sprint(y0),
		"new_infections = "+fmt.Sprint(newInfections),
		"rates = "+formatEpidemicRates(labels, rates),
		"mean_waiting_time = "+ratExpr(mean),
		"variance_waiting_time = "+ratExpr(variance),
		"formula = T_y~Exponential(beta_y), independent; means and variances add",
		"source = M343 Book 4 lines 3394-3497",
	), nil
}

func SimpleEpidemicDurationString(betaExpr, totalSizeExpr, y0Expr string) (string, error) {
	_, totalSize, y0, err := parseSimpleEpidemicBase(betaExpr, totalSizeExpr, y0Expr)
	if err != nil {
		return "", err
	}
	return SimpleEpidemicWaitingMomentsString(betaExpr, totalSizeExpr, y0Expr, fmt.Sprint(totalSize-y0))
}

func SimpleEpidemicDeterministicString(betaExpr, totalSizeExpr, y0Expr, variable string) (string, error) {
	beta, totalSize, y0, err := parseSimpleEpidemicBase(betaExpr, totalSizeExpr, y0Expr)
	if err != nil {
		return "", err
	}
	variable = normalizeStandaloneVariable(variable, "t")
	n := totalSize - 1
	k := probQuo(probMul(big.NewRat(int64(totalSize), 1), beta), big.NewRat(int64(n), 1))
	a := big.NewRat(int64(totalSize-y0), int64(y0))
	return formatBlumFields(
		"beta = "+ratExpr(beta),
		"total_size = "+fmt.Sprint(totalSize),
		"initial_infectives = "+fmt.Sprint(y0),
		"differential_equation = dy/d"+variable+" = beta*y*(n+1-y)/n",
		"solution = y("+variable+") = "+fmt.Sprint(totalSize)+"/(1 + "+ratExpr(a)+"*exp(-"+formatEpidemicRateTimesVar(k, variable)+"))",
		"limit = "+fmt.Sprint(totalSize),
		"source = M343 Book 4 lines 3356-3381",
	), nil
}

func SimpleEpidemicStatePMFString(betaExpr, totalSizeExpr, y0Expr, variable string) (string, error) {
	beta, totalSize, y0, err := parseSimpleEpidemicBase(betaExpr, totalSizeExpr, y0Expr)
	if err != nil {
		return "", err
	}
	variable = normalizeStandaloneVariable(variable, "t")
	states := simpleEpidemicStateTerms(beta, totalSize, y0)
	parts := make([]string, len(states))
	for i, terms := range states {
		y := y0 + i
		parts[i] = "p_" + fmt.Sprint(y) + "(" + variable + ")=" + formatEpidemicExpPoly(terms, variable)
	}
	return formatBlumFields(
		"beta = "+ratExpr(beta),
		"total_size = "+fmt.Sprint(totalSize),
		"initial_infectives = "+fmt.Sprint(y0),
		"forward_equations = dp_y/d"+variable+"=-beta_y*p_y+beta_{y-1}*p_{y-1}",
		"pmf = ["+strings.Join(parts, ", ")+"]",
		"P(W<="+variable+") = "+formatEpidemicExpPoly(states[len(states)-1], variable),
		"method = exact triangular solution of the Kolmogorov forward equations, including repeated-rate confluent terms",
		"source = M343 Book 4 lines 3499-3642",
	), nil
}

func GeneralEpidemicParameterString(betaExpr, gammaExpr, totalSizeExpr string) (string, error) {
	beta, gamma, totalSize, err := parseGeneralEpidemicRates(betaExpr, gammaExpr, totalSizeExpr)
	if err != nil {
		return "", err
	}
	rho := generalEpidemicRho(beta, gamma, totalSize)
	return formatBlumFields(
		"beta = "+ratExpr(beta),
		"gamma = "+ratExpr(gamma),
		"total_size = "+fmt.Sprint(totalSize),
		"n = "+fmt.Sprint(totalSize-1),
		"rho = "+ratExpr(rho),
		"formula = rho=n*gamma/beta",
		"source = M343 Book 4 lines 3667-3884",
	), nil
}

func GeneralEpidemicDeterministicString(betaExpr, gammaExpr, totalSizeExpr, x0Expr, y0Expr, iterationsExpr string) (string, error) {
	beta, gamma, totalSize, err := parseGeneralEpidemicRates(betaExpr, gammaExpr, totalSizeExpr)
	if err != nil {
		return "", err
	}
	x0, y0, err := parseGeneralEpidemicInitialCounts(x0Expr, y0Expr, totalSize)
	if err != nil {
		return "", err
	}
	iterations, err := parseNonNegativeIntExprLocal(iterationsExpr, "survivor iterations")
	if err != nil {
		return "", err
	}
	rho := generalEpidemicRho(beta, gamma, totalSize)
	x0Rat := big.NewRat(int64(x0), 1)
	ymax := "y_0"
	if x0Rat.Cmp(rho) > 0 {
		ymax = fmt.Sprint(y0+x0) + " - " + ratExpr(rho) + " - " + ratExpr(rho) + "*log(" + fmt.Sprint(x0) + "/" + ratExpr(rho) + ")"
	}
	iterates := deterministicGeneralEpidemicSurvivorIterates(rho, x0, y0, iterations)
	return formatBlumFields(
		"beta = "+ratExpr(beta),
		"gamma = "+ratExpr(gamma),
		"total_size = "+fmt.Sprint(totalSize),
		"x0 = "+fmt.Sprint(x0),
		"y0 = "+fmt.Sprint(y0),
		"rho = "+ratExpr(rho),
		"trajectory = y - y0 = x0 - x - rho*log(x0/x)",
		"y_max = "+ymax,
		"survivor_equation = x = "+fmt.Sprint(x0)+"*exp((x - "+fmt.Sprint(x0+y0)+")/"+ratExpr(rho)+")",
		"survivor_iteration_from_0 = "+strings.Join(iterates, ", "),
		"source = M343 Book 4 lines 3706-3884",
	), nil
}

func GeneralEpidemicTransitionString(rhoExpr, xExpr, yExpr string) (string, error) {
	rho, x, y, err := parseGeneralEpidemicEmbeddedState(rhoExpr, xExpr, yExpr)
	if err != nil {
		return "", err
	}
	infection, removal := generalEpidemicTransitionProbabilities(rho, x)
	return formatBlumFields(
		"rho = "+ratExpr(rho),
		"state = ("+fmt.Sprint(x)+","+fmt.Sprint(y)+")",
		"P(infection_next) = "+ratExpr(infection),
		"P(removal_next) = "+ratExpr(removal),
		"infection_transition = ("+fmt.Sprint(x)+","+fmt.Sprint(y)+")->("+fmt.Sprint(x-1)+","+fmt.Sprint(y+1)+")",
		"removal_transition = ("+fmt.Sprint(x)+","+fmt.Sprint(y)+")->("+fmt.Sprint(x)+","+fmt.Sprint(y-1)+")",
		"source = M343 Book 4 lines 3937-4102",
	), nil
}

func GeneralEpidemicPathProbabilityString(rhoExpr, x0Expr, y0Expr, pathExpr string) (string, error) {
	rho, err := parsePositiveRatExpr(rhoExpr, "rho")
	if err != nil {
		return "", err
	}
	x, err := parseNonNegativeIntExprLocal(x0Expr, "initial susceptibles")
	if err != nil {
		return "", err
	}
	y, err := parseNonNegativeIntExprLocal(y0Expr, "initial infectives")
	if err != nil {
		return "", err
	}
	path, err := parseGeneralEpidemicPath(pathExpr)
	if err != nil {
		return "", err
	}
	prob := big.NewRat(1, 1)
	states := []string{"(" + fmt.Sprint(x) + "," + fmt.Sprint(y) + ")"}
	for _, step := range path {
		if y == 0 {
			prob = big.NewRat(0, 1)
			break
		}
		infection, removal := generalEpidemicTransitionProbabilities(rho, x)
		switch step {
		case "I":
			prob = probMul(prob, infection)
			if x > 0 {
				x--
				y++
			}
		case "R":
			prob = probMul(prob, removal)
			y--
		}
		states = append(states, "("+fmt.Sprint(x)+","+fmt.Sprint(y)+")")
	}
	return formatBlumFields(
		"rho = "+ratExpr(rho),
		"path = "+strings.Join(path, ""),
		"states = ["+strings.Join(states, " -> ")+"]",
		"path_probability = "+ratExpr(prob),
		"final_state = ("+fmt.Sprint(x)+","+fmt.Sprint(y)+")",
		"source = M343 Book 4 lines 3937-4102",
	), nil
}

func GeneralEpidemicSurvivorDistributionString(rhoExpr, x0Expr, y0Expr string) (string, error) {
	rho, err := parsePositiveRatExpr(rhoExpr, "rho")
	if err != nil {
		return "", err
	}
	x0, err := parseNonNegativeIntExprLocal(x0Expr, "initial susceptibles")
	if err != nil {
		return "", err
	}
	y0, err := parseNonNegativeIntExprLocal(y0Expr, "initial infectives")
	if err != nil {
		return "", err
	}
	dist := generalEpidemicSurvivorDistribution(rho, x0, y0)
	mean := big.NewRat(0, 1)
	for x, p := range dist {
		mean = probAdd(mean, probMul(big.NewRat(int64(x), 1), p))
	}
	return formatBlumFields(
		"rho = "+ratExpr(rho),
		"initial_state = ("+fmt.Sprint(x0)+","+fmt.Sprint(y0)+")",
		"survivor_distribution = "+formatIntRatMap(dist),
		"expected_survivors = "+ratExpr(mean),
		"method = exact dynamic programming over all embedded epidemic paths",
		"source = M343 Book 4 lines 3937-4102",
	), nil
}

func GeneralEpidemicOutbreakApproxString(rhoExpr, x0Expr, y0Expr string) (string, error) {
	rho, err := parsePositiveRatExpr(rhoExpr, "rho")
	if err != nil {
		return "", err
	}
	x0, err := parsePositiveIntExpr(x0Expr, "initial susceptibles")
	if err != nil {
		return "", err
	}
	y0, err := parsePositiveIntExpr(y0Expr, "initial infectives")
	if err != nil {
		return "", err
	}
	x0Rat := big.NewRat(int64(x0), 1)
	minor := big.NewRat(1, 1)
	if x0Rat.Cmp(rho) > 0 {
		minor = ratPowNonNegative(probQuo(rho, x0Rat), y0)
	}
	major := probSub(probOne, minor)
	return formatBlumFields(
		"rho = "+ratExpr(rho),
		"x0 = "+fmt.Sprint(x0),
		"y0 = "+fmt.Sprint(y0),
		"threshold = "+thresholdClassification(x0Rat, rho),
		"minor_outbreak_probability_approx = "+ratExpr(minor),
		"major_outbreak_probability_approx = "+ratExpr(major),
		"formula = if x0>rho then P(minor)~(rho/x0)^y0 and P(major)~1-(rho/x0)^y0; if x0<=rho then P(minor)~1",
		"source = M343 Book 4 lines 4116-4182",
	), nil
}

func parseSimpleEpidemicRateParams(betaExpr, totalSizeExpr, yExpr string) (*big.Rat, int, int, error) {
	beta, totalSize, _, err := parseSimpleEpidemicBase(betaExpr, totalSizeExpr, "1")
	if err != nil {
		return nil, 0, 0, err
	}
	y, err := parseNonNegativeIntExprLocal(yExpr, "infectives y")
	if err != nil {
		return nil, 0, 0, err
	}
	if y > totalSize {
		return nil, 0, 0, fmt.Errorf("infectives y must be <= total size")
	}
	return beta, totalSize, y, nil
}

func parseSimpleEpidemicBase(betaExpr, totalSizeExpr, y0Expr string) (*big.Rat, int, int, error) {
	beta, err := parsePositiveRatExpr(betaExpr, "contact rate beta")
	if err != nil {
		return nil, 0, 0, err
	}
	totalSize, err := parsePositiveIntExpr(totalSizeExpr, "total community size")
	if err != nil {
		return nil, 0, 0, err
	}
	if totalSize < 2 {
		return nil, 0, 0, fmt.Errorf("total community size must be at least 2")
	}
	y0, err := parsePositiveIntExpr(y0Expr, "initial infectives")
	if err != nil {
		return nil, 0, 0, err
	}
	if y0 > totalSize {
		return nil, 0, 0, fmt.Errorf("initial infectives must be <= total size")
	}
	return beta, totalSize, y0, nil
}

func parseGeneralEpidemicRates(betaExpr, gammaExpr, totalSizeExpr string) (*big.Rat, *big.Rat, int, error) {
	beta, err := parsePositiveRatExpr(betaExpr, "contact rate beta")
	if err != nil {
		return nil, nil, 0, err
	}
	gamma, err := parsePositiveRatExpr(gammaExpr, "removal rate gamma")
	if err != nil {
		return nil, nil, 0, err
	}
	totalSize, err := parsePositiveIntExpr(totalSizeExpr, "total community size")
	if err != nil {
		return nil, nil, 0, err
	}
	if totalSize < 2 {
		return nil, nil, 0, fmt.Errorf("total community size must be at least 2")
	}
	return beta, gamma, totalSize, nil
}

func parseGeneralEpidemicInitialCounts(x0Expr, y0Expr string, totalSize int) (int, int, error) {
	x0, err := parsePositiveIntExpr(x0Expr, "initial susceptibles")
	if err != nil {
		return 0, 0, err
	}
	y0, err := parsePositiveIntExpr(y0Expr, "initial infectives")
	if err != nil {
		return 0, 0, err
	}
	if x0+y0 > totalSize {
		return 0, 0, fmt.Errorf("initial susceptibles plus infectives must be <= total size")
	}
	return x0, y0, nil
}

func parseGeneralEpidemicEmbeddedState(rhoExpr, xExpr, yExpr string) (*big.Rat, int, int, error) {
	rho, err := parsePositiveRatExpr(rhoExpr, "rho")
	if err != nil {
		return nil, 0, 0, err
	}
	x, err := parseNonNegativeIntExprLocal(xExpr, "susceptibles x")
	if err != nil {
		return nil, 0, 0, err
	}
	y, err := parsePositiveIntExpr(yExpr, "infectives y")
	if err != nil {
		return nil, 0, 0, err
	}
	return rho, x, y, nil
}

func parsePositiveRatExpr(raw, what string) (*big.Rat, error) {
	value, err := parseExactRationalStandalone(raw, what)
	if err != nil {
		return nil, err
	}
	if value.Sign() <= 0 {
		return nil, fmt.Errorf("%s must be positive", what)
	}
	return value, nil
}

func simpleEpidemicRate(beta *big.Rat, totalSize, y int) *big.Rat {
	n := totalSize - 1
	return probQuo(probMul(beta, big.NewRat(int64(y*(totalSize-y)), 1)), big.NewRat(int64(n), 1))
}

func simpleEpidemicRates(beta *big.Rat, totalSize, y0, count int) ([]*big.Rat, []int) {
	rates := make([]*big.Rat, count)
	labels := make([]int, count)
	for i := 0; i < count; i++ {
		y := y0 + i
		labels[i] = y
		rates[i] = simpleEpidemicRate(beta, totalSize, y)
	}
	return rates, labels
}

func exponentialSumMoments(rates []*big.Rat) (*big.Rat, *big.Rat) {
	mean := big.NewRat(0, 1)
	variance := big.NewRat(0, 1)
	for _, rate := range rates {
		if rate.Sign() == 0 {
			continue
		}
		inv := probQuo(probOne, rate)
		mean = probAdd(mean, inv)
		variance = probAdd(variance, probMul(inv, inv))
	}
	return mean, variance
}

func simpleEpidemicStateTerms(beta *big.Rat, totalSize, y0 int) []epidemicExpPoly {
	absorbingSteps := totalSize - y0
	if absorbingSteps == 0 {
		return []epidemicExpPoly{{"0": []*big.Rat{big.NewRat(1, 1)}}}
	}
	rates, _ := simpleEpidemicRates(beta, totalSize, y0, absorbingSteps)
	states := make([]epidemicExpPoly, absorbingSteps+1)
	states[0] = epidemicExpPoly{}
	epidemicExpPolyAddMonomial(states[0], rates[0], 0, big.NewRat(1, 1))
	for i := 1; i < absorbingSteps; i++ {
		states[i] = epidemicSolveForwardState(states[i-1], rates[i-1], rates[i])
	}
	final := epidemicExpPoly{"0": []*big.Rat{big.NewRat(1, 1)}}
	for i := 0; i < absorbingSteps; i++ {
		final = epidemicExpPolySub(final, states[i])
	}
	states[absorbingSteps] = epidemicExpPolyClean(final)
	return states
}

func epidemicSolveForwardState(source epidemicExpPoly, sourceScale, lambda *big.Rat) epidemicExpPoly {
	out := epidemicExpPoly{}
	for rateKey, poly := range source {
		rate := ratFromKey(rateKey)
		c := probSub(lambda, rate)
		for degree, coeff := range poly {
			if coeff.Sign() == 0 {
				continue
			}
			sourceCoeff := probMul(sourceScale, coeff)
			if c.Sign() == 0 {
				epidemicExpPolyAddMonomial(out, lambda, degree+1, probQuo(sourceCoeff, big.NewRat(int64(degree+1), 1)))
				continue
			}
			for j := 0; j <= degree; j++ {
				outDegree := degree - j
				numer := big.NewRat(int64(epidemicFallingFactorial(degree, j)), 1)
				if j%2 == 1 {
					numer.Neg(numer)
				}
				denom := ratPowGeneric(c, j+1)
				termCoeff := probMul(sourceCoeff, probQuo(numer, denom))
				epidemicExpPolyAddMonomial(out, rate, outDegree, termCoeff)
			}
			p0 := probMul(sourceCoeff, probQuo(big.NewRat(int64(epidemicFallingFactorial(degree, degree)), 1), ratPowGeneric(c, degree+1)))
			if degree%2 == 1 {
				p0.Neg(p0)
			}
			p0.Neg(p0)
			epidemicExpPolyAddMonomial(out, lambda, 0, p0)
		}
	}
	return epidemicExpPolyClean(out)
}

func epidemicExpPolyAddMonomial(terms epidemicExpPoly, rate *big.Rat, degree int, coeff *big.Rat) {
	if coeff.Sign() == 0 {
		return
	}
	key := ratExpr(rate)
	poly := terms[key]
	for len(poly) <= degree {
		poly = append(poly, big.NewRat(0, 1))
	}
	poly[degree] = probAdd(poly[degree], coeff)
	terms[key] = poly
}

func epidemicExpPolySub(a, b epidemicExpPoly) epidemicExpPoly {
	out := epidemicExpPolyClone(a)
	for key, poly := range b {
		rate := ratFromKey(key)
		for degree, coeff := range poly {
			neg := new(big.Rat).Neg(coeff)
			epidemicExpPolyAddMonomial(out, rate, degree, neg)
		}
	}
	return epidemicExpPolyClean(out)
}

func epidemicExpPolyClone(in epidemicExpPoly) epidemicExpPoly {
	out := epidemicExpPoly{}
	for key, poly := range in {
		copied := make([]*big.Rat, len(poly))
		for i, coeff := range poly {
			copied[i] = new(big.Rat).Set(coeff)
		}
		out[key] = copied
	}
	return out
}

func epidemicExpPolyClean(in epidemicExpPoly) epidemicExpPoly {
	out := epidemicExpPoly{}
	for key, poly := range in {
		last := -1
		for i, coeff := range poly {
			if coeff.Sign() != 0 {
				last = i
			}
		}
		if last < 0 {
			continue
		}
		copied := make([]*big.Rat, last+1)
		for i := 0; i <= last; i++ {
			copied[i] = new(big.Rat).Set(poly[i])
		}
		out[key] = copied
	}
	return out
}

func formatEpidemicExpPoly(terms epidemicExpPoly, variable string) string {
	type signedTerm struct {
		coeff *big.Rat
		body  string
	}
	var items []signedTerm
	keys := make([]string, 0, len(terms))
	for key := range terms {
		keys = append(keys, key)
	}
	sort.Slice(keys, func(i, j int) bool {
		return ratFromKey(keys[i]).Cmp(ratFromKey(keys[j])) < 0
	})
	for _, key := range keys {
		rate := ratFromKey(key)
		poly := terms[key]
		for degree, coeff := range poly {
			if coeff.Sign() == 0 {
				continue
			}
			bodyParts := []string{}
			if degree > 0 {
				if degree == 1 {
					bodyParts = append(bodyParts, variable)
				} else {
					bodyParts = append(bodyParts, variable+"^"+fmt.Sprint(degree))
				}
			}
			if rate.Sign() != 0 {
				bodyParts = append(bodyParts, "exp(-"+formatEpidemicRateTimesVar(rate, variable)+")")
			}
			items = append(items, signedTerm{coeff: coeff, body: strings.Join(bodyParts, "*")})
		}
	}
	if len(items) == 0 {
		return "0"
	}
	parts := make([]string, 0, len(items))
	for i, item := range items {
		sign := item.coeff.Sign()
		abs := new(big.Rat).Abs(item.coeff)
		body := item.body
		text := ratExpr(abs)
		if body != "" {
			if probEq(abs, probOne) {
				text = body
			} else {
				text += "*" + body
			}
		}
		if i == 0 {
			if sign < 0 {
				text = "-" + text
			}
			parts = append(parts, text)
			continue
		}
		if sign < 0 {
			parts = append(parts, "- "+text)
		} else {
			parts = append(parts, "+ "+text)
		}
	}
	return strings.Join(parts, " ")
}

func formatEpidemicRateTimesVar(rate *big.Rat, variable string) string {
	if probEq(rate, probOne) {
		return variable
	}
	if rate.Denom().Cmp(big.NewInt(1)) == 0 {
		return ratExpr(rate) + "*" + variable
	}
	return "(" + ratExpr(rate) + ")*" + variable
}

func generalEpidemicRho(beta, gamma *big.Rat, totalSize int) *big.Rat {
	return probQuo(probMul(big.NewRat(int64(totalSize-1), 1), gamma), beta)
}

func generalEpidemicTransitionProbabilities(rho *big.Rat, x int) (*big.Rat, *big.Rat) {
	denom := probAdd(big.NewRat(int64(x), 1), rho)
	if denom.Sign() == 0 {
		return big.NewRat(0, 1), big.NewRat(0, 1)
	}
	infection := probQuo(big.NewRat(int64(x), 1), denom)
	removal := probQuo(rho, denom)
	return infection, removal
}

func generalEpidemicSurvivorDistribution(rho *big.Rat, x0, y0 int) map[int]*big.Rat {
	type state struct {
		x int
		y int
	}
	memo := map[state]map[int]*big.Rat{}
	var solve func(x, y int) map[int]*big.Rat
	solve = func(x, y int) map[int]*big.Rat {
		st := state{x: x, y: y}
		if cached, ok := memo[st]; ok {
			return cloneIntRatMap(cached)
		}
		if y == 0 {
			out := map[int]*big.Rat{x: big.NewRat(1, 1)}
			memo[st] = cloneIntRatMap(out)
			return out
		}
		infection, removal := generalEpidemicTransitionProbabilities(rho, x)
		out := map[int]*big.Rat{}
		if x > 0 && infection.Sign() != 0 {
			for survivor, p := range solve(x-1, y+1) {
				addIntRat(out, survivor, probMul(infection, p))
			}
		}
		if removal.Sign() != 0 {
			for survivor, p := range solve(x, y-1) {
				addIntRat(out, survivor, probMul(removal, p))
			}
		}
		memo[st] = cloneIntRatMap(out)
		return out
	}
	return solve(x0, y0)
}

func deterministicGeneralEpidemicSurvivorIterates(rho *big.Rat, x0, y0, iterations int) []string {
	out := make([]string, 0, iterations)
	rhoFloat, _ := rho.Float64()
	x := 0.0
	for i := 1; i <= iterations; i++ {
		x = float64(x0) * math.Exp((x-float64(x0+y0))/rhoFloat)
		out = append(out, fmt.Sprintf("x_%d~=%.6g", i, x))
	}
	return out
}

func parseGeneralEpidemicPath(raw string) ([]string, error) {
	clean := strings.TrimSpace(raw)
	var parts []string
	if strings.HasPrefix(clean, "[") || strings.HasPrefix(clean, "{") {
		list, err := parseBracketCSVList(clean)
		if err != nil {
			return nil, err
		}
		parts = list
	} else {
		for _, r := range clean {
			if r == ' ' || r == '-' || r == '>' {
				continue
			}
			parts = append(parts, string(r))
		}
	}
	path := make([]string, len(parts))
	for i, part := range parts {
		switch strings.ToLower(strings.TrimSpace(part)) {
		case "i", "infection":
			path[i] = "I"
		case "r", "removal":
			path[i] = "R"
		default:
			return nil, fmt.Errorf("path step %q must be I/infection or R/removal", part)
		}
	}
	return path, nil
}

func thresholdClassification(x0, rho *big.Rat) string {
	if x0.Cmp(rho) <= 0 {
		return "minor-outbreak regime x0<=rho"
	}
	return "threshold-exceeding regime x0>rho"
}

func formatEpidemicRates(labels []int, rates []*big.Rat) string {
	parts := make([]string, len(rates))
	for i, rate := range rates {
		parts[i] = "beta_" + fmt.Sprint(labels[i]) + "=" + ratExpr(rate)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatIntRatMap(values map[int]*big.Rat) string {
	keys := make([]int, 0, len(values))
	for key, value := range values {
		if value.Sign() != 0 {
			keys = append(keys, key)
		}
	}
	sort.Ints(keys)
	parts := make([]string, len(keys))
	for i, key := range keys {
		parts[i] = fmt.Sprint(key) + "=" + ratExpr(values[key])
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func cloneIntRatMap(in map[int]*big.Rat) map[int]*big.Rat {
	out := map[int]*big.Rat{}
	for key, value := range in {
		out[key] = new(big.Rat).Set(value)
	}
	return out
}

func addIntRat(values map[int]*big.Rat, key int, value *big.Rat) {
	if current, ok := values[key]; ok {
		values[key] = probAdd(current, value)
		return
	}
	values[key] = new(big.Rat).Set(value)
}

func ratFromKey(key string) *big.Rat {
	out := new(big.Rat)
	if _, ok := out.SetString(key); ok {
		return out
	}
	return big.NewRat(0, 1)
}

func ratPowGeneric(base *big.Rat, exp int) *big.Rat {
	out := big.NewRat(1, 1)
	for i := 0; i < exp; i++ {
		out.Mul(out, base)
	}
	return out
}

func epidemicFallingFactorial(n, k int) int {
	out := 1
	for i := 0; i < k; i++ {
		out *= n - i
	}
	return out
}
