package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func BranchingOffspringDataString(probsExpr string) (string, error) {
	data, err := parseBranchingOffspring(probsExpr)
	if err != nil {
		return "", err
	}
	mean, variance := branchingOffspringMoments(data)
	return formatBlumFields(
		"offspring_probabilities = "+formatRatVector(data),
		"pgf = "+formatBranchingPGF(data, "s"),
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"source = M343 Book 3 lines 382-416",
	), nil
}

func BranchingRandomSumPGFString(countProbsExpr, summandProbsExpr string) (string, error) {
	count, err := parseBranchingOffspring(countProbsExpr)
	if err != nil {
		return "", err
	}
	summand, err := parseBranchingOffspring(summandProbsExpr)
	if err != nil {
		return "", err
	}
	composed := branchingRatPolyCompose(count, summand)
	return formatBlumFields(
		"count_pgf = "+formatBranchingPGF(count, "s"),
		"summand_pgf = "+formatBranchingPGF(summand, "s"),
		"random_sum_pgf = "+formatBranchingPGF(composed, "s"),
		"formula = Pi_Z(s) = Pi_N(Pi_X(s))",
		"source = M343 Book 3 lines 496-506",
	), nil
}

func BranchingGenerationPGFString(probsExpr, nExpr string) (string, error) {
	probs, n, err := parseBranchingGenerationParams(probsExpr, nExpr)
	if err != nil {
		return "", err
	}
	pgf := branchingGenerationPGF(probs, n)
	return formatBlumFields(
		"n = "+fmt.Sprint(n),
		"generation_pgf = "+formatBranchingPGF(pgf, "s"),
		"formula = Pi_n(s) = Pi(Pi_{n-1}(s))",
		"source = M343 Book 3 lines 607-681",
	), nil
}

func BranchingGenerationDistributionString(probsExpr, nExpr string) (string, error) {
	probs, n, err := parseBranchingGenerationParams(probsExpr, nExpr)
	if err != nil {
		return "", err
	}
	dist := branchingGenerationPGF(probs, n)
	return formatBlumFields(
		"n = "+fmt.Sprint(n),
		"support = {0, ..., "+fmt.Sprint(len(dist)-1)+"}",
		"probabilities = "+formatRatVector(dist),
		"pgf = "+formatBranchingPGF(dist, "s"),
		"source = M343 Book 3 lines 607-681",
	), nil
}

func BranchingGenerationMomentsString(probsExpr, nExpr string) (string, error) {
	probs, n, err := parseBranchingGenerationParams(probsExpr, nExpr)
	if err != nil {
		return "", err
	}
	mean, variance := branchingGenerationMoments(probs, n)
	offspringMean, offspringVariance := branchingOffspringMoments(probs)
	return formatBlumFields(
		"n = "+fmt.Sprint(n),
		"offspring_mean = "+ratExpr(offspringMean),
		"offspring_variance = "+ratExpr(offspringVariance),
		"generation_mean = "+ratExpr(mean),
		"generation_variance = "+ratExpr(variance),
		"source = M343 Book 3 lines 817-823",
	), nil
}

func BranchingExtinctionString(probsExpr, nExpr string) (string, error) {
	probs, n, err := parseBranchingGenerationParams(probsExpr, nExpr)
	if err != nil {
		return "", err
	}
	thetaN := branchingThetaByGeneration(probs, n)
	thetaPrev := new(big.Rat)
	if n > 0 {
		thetaPrev = branchingThetaByGeneration(probs, n-1)
	}
	return formatBlumFields(
		"n = "+fmt.Sprint(n),
		"theta_n = "+ratExpr(thetaN),
		"extinction_by_generation_n = "+ratExpr(thetaN),
		"extinction_at_generation_n = "+ratExpr(probSub(thetaN, thetaPrev)),
		"source = M343 Book 3 lines 897-949",
	), nil
}

func BranchingEventualExtinctionString(probsExpr string) (string, error) {
	probs, err := parseBranchingOffspring(probsExpr)
	if err != nil {
		return "", err
	}
	mean, _ := branchingOffspringMoments(probs)
	fields := []string{
		"offspring_mean = " + ratExpr(mean),
		"fixed_point_equation = theta = " + formatBranchingPGFWithVar(probs, "theta"),
	}
	if probs[0].Sign() == 0 {
		// theta_n = Pi(theta_(n-1)) from theta_0 = 0 stays at 0 when Pi(0) = p_0 = 0: every individual
		// has a child. The source's "smallest positive solution" (3.4) and its case mean <= 1 (3.5)
		// presume p_0 > 0, as Figure 3.3 does (Ferratica-u0t5y).
		fields = append(fields,
			"eventual_extinction_probability = 0",
			"eventual_extinction_certain = false",
		)
	} else if mean.Cmp(probOne) <= 0 {
		fields = append(fields,
			"eventual_extinction_probability = 1",
			"eventual_extinction_certain = true",
		)
	} else if theta, ok := branchingQuadraticExtinctionRoot(probs); ok {
		fields = append(fields,
			"eventual_extinction_probability = "+ratExpr(theta),
			"eventual_extinction_certain = false",
		)
	} else {
		fields = append(fields,
			"eventual_extinction_probability = smallest_positive_solution_of_fixed_point_equation",
			"eventual_extinction_certain = false",
		)
	}
	fields = append(fields, "source = M343 Book 3 lines 1116-1124")
	return formatBlumFields(fields...), nil
}

func parseBranchingOffspring(raw string) ([]*big.Rat, error) {
	probs, err := parseProbabilityRatVector(raw, "branching offspring probabilities")
	if err != nil {
		return nil, err
	}
	if len(probs) == 0 {
		return nil, fmt.Errorf("branching offspring probabilities cannot be empty")
	}
	sum := new(big.Rat)
	for _, p := range probs {
		sum.Add(sum, p)
	}
	if !probEq(sum, probOne) {
		return nil, fmt.Errorf("branching offspring probabilities must sum to 1, got %s", ratExpr(sum))
	}
	return branchingRatPolyTrim(probs), nil
}

func parseBranchingGenerationParams(probsExpr, nExpr string) ([]*big.Rat, int, error) {
	probs, err := parseBranchingOffspring(probsExpr)
	if err != nil {
		return nil, 0, err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "branching generation n")
	if err != nil {
		return nil, 0, err
	}
	return probs, n, nil
}

func branchingOffspringMoments(probs []*big.Rat) (*big.Rat, *big.Rat) {
	mean := new(big.Rat)
	second := new(big.Rat)
	for i, p := range probs {
		if p.Sign() == 0 {
			continue
		}
		x := big.NewRat(int64(i), 1)
		mean.Add(mean, probMul(x, p))
		second.Add(second, probMul(probMul(x, x), p))
	}
	return mean, probSub(second, probMul(mean, mean))
}

func branchingGenerationMoments(probs []*big.Rat, n int) (*big.Rat, *big.Rat) {
	mean, variance := branchingOffspringMoments(probs)
	meanN := ratPowNonNegative(mean, n)
	if n == 0 {
		return meanN, new(big.Rat)
	}
	if probEq(mean, probOne) {
		return meanN, probMul(big.NewRat(int64(n), 1), variance)
	}
	numerator := probMul(ratPowNonNegative(mean, n-1), variance)
	numerator.Mul(numerator, probSub(ratPowNonNegative(mean, n), probOne))
	return meanN, probQuo(numerator, probSub(mean, probOne))
}

func branchingGenerationPGF(probs []*big.Rat, n int) []*big.Rat {
	if n == 0 {
		return []*big.Rat{new(big.Rat), new(big.Rat).Set(probOne)}
	}
	out := branchingRatPolyClone(probs)
	for i := 2; i <= n; i++ {
		out = branchingRatPolyCompose(probs, out)
	}
	return branchingRatPolyTrim(out)
}

func branchingThetaByGeneration(probs []*big.Rat, n int) *big.Rat {
	if n == 0 {
		return new(big.Rat)
	}
	theta := new(big.Rat).Set(probs[0])
	for i := 2; i <= n; i++ {
		theta = branchingRatPolyEval(probs, theta)
	}
	return theta
}

func branchingQuadraticExtinctionRoot(probs []*big.Rat) (*big.Rat, bool) {
	if len(probs) != 3 || probs[2].Sign() == 0 {
		return nil, false
	}
	a := probs[2]
	b := probSub(probs[1], probOne)
	c := probs[0]
	disc := probSub(probMul(b, b), probMul(big.NewRat(4, 1), probMul(a, c)))
	if disc.Sign() < 0 {
		return nil, false
	}
	sqrtDisc, ok := sqrtRatExact(disc)
	if !ok {
		return nil, false
	}
	twoA := probMul(big.NewRat(2, 1), a)
	candidates := []*big.Rat{
		probQuo(probSub(new(big.Rat).Neg(b), sqrtDisc), twoA),
		probQuo(probAdd(new(big.Rat).Neg(b), sqrtDisc), twoA),
	}
	var best *big.Rat
	for _, candidate := range candidates {
		if candidate.Sign() <= 0 || candidate.Cmp(probOne) > 0 {
			continue
		}
		if best == nil || candidate.Cmp(best) < 0 {
			best = candidate
		}
	}
	if best == nil {
		return nil, false
	}
	return best, true
}

func sqrtRatExact(r *big.Rat) (*big.Rat, bool) {
	num := sqrtBigIntExact(r.Num())
	if num == nil {
		return nil, false
	}
	den := sqrtBigIntExact(r.Denom())
	if den == nil {
		return nil, false
	}
	return new(big.Rat).SetFrac(num, den), true
}

func sqrtBigIntExact(n *big.Int) *big.Int {
	if n.Sign() < 0 {
		return nil
	}
	root := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(root, root).Cmp(n) != 0 {
		return nil
	}
	return root
}

func branchingRatPolyClone(p []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(p))
	for i := range p {
		out[i] = new(big.Rat).Set(p[i])
	}
	return out
}

func branchingRatPolyTrim(p []*big.Rat) []*big.Rat {
	last := len(p) - 1
	for last > 0 && p[last].Sign() == 0 {
		last--
	}
	out := make([]*big.Rat, last+1)
	for i := range out {
		out[i] = new(big.Rat).Set(p[i])
	}
	return out
}

func branchingRatPolyAdd(a, b []*big.Rat) []*big.Rat {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = new(big.Rat)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			out[i].Add(out[i], b[i])
		}
	}
	return branchingRatPolyTrim(out)
}

func branchingRatPolyScale(a []*big.Rat, scalar *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i := range a {
		out[i] = probMul(a[i], scalar)
	}
	return branchingRatPolyTrim(out)
}

func branchingRatPolyMul(a, b []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i := range a {
		for j := range b {
			out[i+j].Add(out[i+j], probMul(a[i], b[j]))
		}
	}
	return branchingRatPolyTrim(out)
}

func branchingRatPolyPow(base []*big.Rat, n int) []*big.Rat {
	out := []*big.Rat{new(big.Rat).Set(probOne)}
	for n > 0 {
		if n%2 == 1 {
			out = branchingRatPolyMul(out, base)
		}
		n /= 2
		if n > 0 {
			base = branchingRatPolyMul(base, base)
		}
	}
	return out
}

func branchingRatPolyCompose(outer, inner []*big.Rat) []*big.Rat {
	out := []*big.Rat{new(big.Rat)}
	for i, coeff := range outer {
		if coeff.Sign() == 0 {
			continue
		}
		term := branchingRatPolyScale(branchingRatPolyPow(inner, i), coeff)
		out = branchingRatPolyAdd(out, term)
	}
	return branchingRatPolyTrim(out)
}

func branchingRatPolyEval(poly []*big.Rat, x *big.Rat) *big.Rat {
	out := new(big.Rat)
	for i := len(poly) - 1; i >= 0; i-- {
		out.Mul(out, x)
		out.Add(out, poly[i])
	}
	return out
}

func formatBranchingPGF(poly []*big.Rat, variable string) string {
	return formatBranchingPGFWithVar(poly, variable)
}

func formatBranchingPGFWithVar(poly []*big.Rat, variable string) string {
	terms := []string{}
	for i, coeff := range poly {
		if coeff.Sign() == 0 {
			continue
		}
		terms = append(terms, formatRatTimesPower(coeff, variable, i))
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}
