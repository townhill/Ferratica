package polynomial

import (
	"fmt"
	"math/big"
)

func GamblerRuinProbabilityString(pExpr, jExpr, aExpr string) (string, error) {
	p, j, a, err := parseGamblerRuinParams(pExpr, jExpr, aExpr, "gambler ruin")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	ruin := gamblerRuinProbability(p, j, a)
	win := probSub(probOne, ruin)
	return formatBlumFields(
		"p = "+ratExpr(p),
		"q = "+ratExpr(q),
		"initial_fortune = "+fmt.Sprint(j),
		"total_fortune = "+fmt.Sprint(a),
		"ruin_probability = "+ratExpr(ruin),
		"win_probability = "+ratExpr(win),
		"source = M343 Book 3 lines 1865-1873",
	), nil
}

func GamblerWinProbabilityString(pExpr, jExpr, aExpr string) (string, error) {
	res, err := GamblerRuinProbabilityString(pExpr, jExpr, aExpr)
	if err != nil {
		return "", err
	}
	return res, nil
}

func GamblerDurationString(pExpr, jExpr, aExpr string) (string, error) {
	p, j, a, err := parseGamblerRuinParams(pExpr, jExpr, aExpr, "gambler duration")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	duration := gamblerExpectedDuration(p, j, a)
	return formatBlumFields(
		"p = "+ratExpr(p),
		"q = "+ratExpr(q),
		"initial_fortune = "+fmt.Sprint(j),
		"total_fortune = "+fmt.Sprint(a),
		"expected_duration = "+ratExpr(duration),
		"source = M343 Book 3 lines 1987-1993",
	), nil
}

func CasinoRuinProbabilityString(pExpr, jExpr string) (string, error) {
	p, j, err := parseCasinoParams(pExpr, jExpr, "casino ruin")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	ruin := casinoRuinProbability(p, j)
	return formatBlumFields(
		"p = "+ratExpr(p),
		"q = "+ratExpr(q),
		"initial_fortune = "+fmt.Sprint(j),
		"ruin_probability = "+ratExpr(ruin),
		"source = M343 Book 3 lines 2040-2047",
	), nil
}

func CasinoDurationString(pExpr, jExpr string) (string, error) {
	p, j, err := parseCasinoParams(pExpr, jExpr, "casino duration")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	fields := []string{
		"p = " + ratExpr(p),
		"q = " + ratExpr(q),
		"initial_fortune = " + fmt.Sprint(j),
	}
	switch {
	case p.Cmp(q) < 0:
		fields = append(fields, "expected_duration = "+ratExpr(probQuo(big.NewRat(int64(j), 1), probSub(q, p))))
	case probEq(p, q):
		fields = append(fields, "expected_duration = infinity")
	default:
		fields = append(fields, "expected_duration = not_finite_positive_escape_probability")
	}
	fields = append(fields, "source = M343 Book 3 lines 2048-2050")
	return formatBlumFields(fields...), nil
}

func SimpleRandomWalkDataString(pExpr, nExpr string) (string, error) {
	p, n, err := parseSimpleWalkPAndN(pExpr, nExpr, "simple random walk")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	nRat := big.NewRat(int64(n), 1)
	mean := probMul(nRat, probSub(p, q))
	variance := probMul(big.NewRat(int64(4*n), 1), probMul(p, q))
	return formatBlumFields(
		"p = "+ratExpr(p),
		"q = "+ratExpr(q),
		"n = "+fmt.Sprint(n),
		"support = {-n, -n+2, ..., n-2, n}",
		"mean = "+ratExpr(mean),
		"variance = "+ratExpr(variance),
		"source = M343 Book 3 lines 2229-2297",
	), nil
}

func SimpleRandomWalkPMFString(pExpr, nExpr, xExpr string) (string, error) {
	p, n, x, err := parseSimpleWalkPMFParams(pExpr, nExpr, xExpr)
	if err != nil {
		return "", err
	}
	prob := simpleRandomWalkPMF(p, n, x)
	return formatBlumFields(
		"p = "+ratExpr(p),
		"q = "+ratExpr(probSub(probOne, p)),
		"n = "+fmt.Sprint(n),
		"x = "+fmt.Sprint(x),
		"probability = "+ratExpr(prob),
		"source = M343 Book 3 lines 2229-2235",
	), nil
}

func SimpleRandomWalkReturnProbabilityString(pExpr string) (string, error) {
	p, err := parseProbabilityRat(pExpr, "simple random walk p")
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	diff := probSub(p, q)
	if diff.Sign() < 0 {
		diff.Neg(diff)
	}
	ret := probSub(probOne, diff)
	recurrent := probEq(ret, probOne)
	return formatBlumFields(
		"p = "+ratExpr(p),
		"q = "+ratExpr(q),
		"eventual_return_probability = "+ratExpr(ret),
		"recurrent = "+fmt.Sprint(recurrent),
		"criterion = f = 1 - |p - q|",
		"source = M343 Book 3 lines 2561-2564 and 2625-2629",
	), nil
}

func SimpleRandomWalkReturnProbabilityNString(pExpr, nExpr string) (string, error) {
	p, n, err := parseSimpleWalkPAndN(pExpr, nExpr, "simple random walk return probability")
	if err != nil {
		return "", err
	}
	prob := simpleRandomWalkReturnProbabilityN(p, n)
	return formatBlumFields(
		"n = "+fmt.Sprint(n),
		"u_n = "+ratExpr(prob),
		"source = M343 Book 3 lines 2491-2496",
	), nil
}

func SimpleRandomWalkFirstReturnProbabilityString(pExpr, nExpr string) (string, error) {
	p, n, err := parseSimpleWalkPAndN(pExpr, nExpr, "simple random walk first return")
	if err != nil {
		return "", err
	}
	prob := simpleRandomWalkFirstReturnProbability(p, n)
	return formatBlumFields(
		"n = "+fmt.Sprint(n),
		"f_n = "+ratExpr(prob),
		"source = M343 Book 3 lines 2701-2707",
	), nil
}

func ReflectingWalkLimitingDistributionString(pExpr, aExpr string) (string, error) {
	p, a, err := parseReflectingWalkParams(pExpr, aExpr)
	if err != nil {
		return "", err
	}
	q := probSub(probOne, p)
	dist := reflectingWalkLimitingDistribution(p, a)
	return formatBlumFields(
		"p = "+ratExpr(p),
		"q = "+ratExpr(q),
		"states = {1, ..., "+fmt.Sprint(a-1)+"}",
		"limiting_distribution = "+formatRatVector(dist),
		"source = M343 Book 3 lines 2774-2868",
	), nil
}

func parseGamblerRuinParams(pExpr, jExpr, aExpr, what string) (*big.Rat, int, int, error) {
	p, err := parseProbabilityRat(pExpr, what+" p")
	if err != nil {
		return nil, 0, 0, err
	}
	j, err := parseNonNegativeIntExprLocal(jExpr, what+" initial fortune")
	if err != nil {
		return nil, 0, 0, err
	}
	a, err := parsePositiveIntExpr(aExpr, what+" total fortune")
	if err != nil {
		return nil, 0, 0, err
	}
	if j > a {
		return nil, 0, 0, fmt.Errorf("%s initial fortune must satisfy 0 <= j <= a", what)
	}
	return p, j, a, nil
}

func parseCasinoParams(pExpr, jExpr, what string) (*big.Rat, int, error) {
	p, err := parseProbabilityRat(pExpr, what+" p")
	if err != nil {
		return nil, 0, err
	}
	j, err := parseNonNegativeIntExprLocal(jExpr, what+" initial fortune")
	if err != nil {
		return nil, 0, err
	}
	return p, j, nil
}

func parseSimpleWalkPAndN(pExpr, nExpr, what string) (*big.Rat, int, error) {
	p, err := parseProbabilityRat(pExpr, what+" p")
	if err != nil {
		return nil, 0, err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, what+" n")
	if err != nil {
		return nil, 0, err
	}
	return p, n, nil
}

func parseSimpleWalkPMFParams(pExpr, nExpr, xExpr string) (*big.Rat, int, int, error) {
	p, n, err := parseSimpleWalkPAndN(pExpr, nExpr, "simple random walk pmf")
	if err != nil {
		return nil, 0, 0, err
	}
	x, err := parseIntExprToInt(xExpr, "simple random walk x")
	if err != nil {
		return nil, 0, 0, err
	}
	return p, n, x, nil
}

func parseReflectingWalkParams(pExpr, aExpr string) (*big.Rat, int, error) {
	p, err := parseProbabilityRat(pExpr, "reflecting random walk p")
	if err != nil {
		return nil, 0, err
	}
	a, err := parsePositiveIntExpr(aExpr, "reflecting random walk total fortune")
	if err != nil {
		return nil, 0, err
	}
	if a < 2 {
		return nil, 0, fmt.Errorf("reflecting random walk requires a >= 2")
	}
	return p, a, nil
}

func gamblerRuinProbability(p *big.Rat, j, a int) *big.Rat {
	if j == 0 {
		return new(big.Rat).Set(probOne)
	}
	if j == a {
		return new(big.Rat)
	}
	q := probSub(probOne, p)
	if p.Sign() == 0 {
		return new(big.Rat).Set(probOne)
	}
	if q.Sign() == 0 {
		return new(big.Rat)
	}
	if probEq(p, q) {
		return big.NewRat(int64(a-j), int64(a))
	}
	r := probQuo(q, p)
	rj := ratPowNonNegative(r, j)
	ra := ratPowNonNegative(r, a)
	return probQuo(probSub(rj, ra), probSub(probOne, ra))
}

func gamblerExpectedDuration(p *big.Rat, j, a int) *big.Rat {
	if j == 0 || j == a {
		return new(big.Rat)
	}
	q := probSub(probOne, p)
	if p.Sign() == 0 {
		return big.NewRat(int64(j), 1)
	}
	if q.Sign() == 0 {
		return big.NewRat(int64(a-j), 1)
	}
	if probEq(p, q) {
		return big.NewRat(int64(j*(a-j)), 1)
	}
	qMinusP := probSub(q, p)
	r := probQuo(q, p)
	rj := ratPowNonNegative(r, j)
	ra := ratPowNonNegative(r, a)
	first := probQuo(big.NewRat(int64(j), 1), qMinusP)
	factor := probQuo(big.NewRat(int64(a), 1), qMinusP)
	geom := probQuo(probSub(probOne, rj), probSub(probOne, ra))
	return probSub(first, probMul(factor, geom))
}

func casinoRuinProbability(p *big.Rat, j int) *big.Rat {
	if j == 0 {
		return new(big.Rat).Set(probOne)
	}
	q := probSub(probOne, p)
	if p.Cmp(q) <= 0 {
		return new(big.Rat).Set(probOne)
	}
	if q.Sign() == 0 {
		return new(big.Rat)
	}
	return ratPowNonNegative(probQuo(q, p), j)
}

func simpleRandomWalkPMF(p *big.Rat, n, x int) *big.Rat {
	if x < -n || x > n || (n+x)%2 != 0 {
		return new(big.Rat)
	}
	up := (n + x) / 2
	down := n - up
	q := probSub(probOne, p)
	prob := new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(up)))
	prob.Mul(prob, ratPowNonNegative(p, up))
	prob.Mul(prob, ratPowNonNegative(q, down))
	return prob
}

func simpleRandomWalkReturnProbabilityN(p *big.Rat, n int) *big.Rat {
	if n == 0 {
		return new(big.Rat).Set(probOne)
	}
	if n%2 != 0 {
		return new(big.Rat)
	}
	m := n / 2
	q := probSub(probOne, p)
	prob := new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(m)))
	prob.Mul(prob, ratPowNonNegative(p, m))
	prob.Mul(prob, ratPowNonNegative(q, m))
	return prob
}

func simpleRandomWalkFirstReturnProbability(p *big.Rat, n int) *big.Rat {
	if n == 0 || n%2 != 0 {
		return new(big.Rat)
	}
	return probQuo(simpleRandomWalkReturnProbabilityN(p, n), big.NewRat(int64(n-1), 1))
}

func reflectingWalkLimitingDistribution(p *big.Rat, a int) []*big.Rat {
	stateCount := a - 1
	out := make([]*big.Rat, stateCount)
	q := probSub(probOne, p)
	if p.Sign() == 0 {
		for i := range out {
			out[i] = new(big.Rat)
		}
		out[0] = new(big.Rat).Set(probOne)
		return out
	}
	if q.Sign() == 0 {
		for i := range out {
			out[i] = new(big.Rat)
		}
		out[stateCount-1] = new(big.Rat).Set(probOne)
		return out
	}
	if probEq(p, q) {
		for i := range out {
			out[i] = big.NewRat(1, int64(stateCount))
		}
		return out
	}
	r := probQuo(p, q)
	rPower := ratPowNonNegative(r, stateCount)
	pi1 := probQuo(probSub(probOne, r), probSub(probOne, rPower))
	for i := range out {
		out[i] = probMul(pi1, ratPowNonNegative(r, i))
	}
	return out
}
