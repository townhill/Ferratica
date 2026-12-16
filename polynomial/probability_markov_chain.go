package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func MarkovTransitionMatrixDataString(matrixExpr string) (string, error) {
	chain, err := parseMarkovChain(matrixExpr)
	if err != nil {
		return "", err
	}
	rowSums := make([]*big.Rat, len(chain.P))
	for i, row := range chain.P {
		rowSums[i] = ratRowSum(row)
	}
	classes := classifyMarkovChain(chain.P)
	return formatBlumFields(
		"states = "+fmt.Sprint(len(chain.P)),
		"matrix = "+formatRatMatrix(chain.P),
		"row_sums = "+formatRatVector(rowSums),
		"absorbing_states = "+formatMarkovIntVector(classes.absorbingStates),
		fmt.Sprintf("irreducible = %t", classes.irreducible),
		"closed_classes = "+formatIntClasses(classes.closedClasses()),
		"source = M343 Book 3 lines 2967-3072",
	), nil
}

func MarkovPathProbabilityString(matrixExpr, pathExpr string) (string, error) {
	chain, err := parseMarkovChain(matrixExpr)
	if err != nil {
		return "", err
	}
	path, err := parseMarkovStatePath(pathExpr, len(chain.P))
	if err != nil {
		return "", err
	}
	if len(path) < 2 {
		return "", fmt.Errorf("path must contain at least two states")
	}
	prob := big.NewRat(1, 1)
	factors := make([]string, 0, len(path)-1)
	for i := 0; i < len(path)-1; i++ {
		step := chain.P[path[i]][path[i+1]]
		prob.Mul(prob, step)
		factors = append(factors, fmt.Sprintf("p_%d%d=%s", path[i], path[i+1], ratExpr(step)))
	}
	return formatBlumFields(
		"path = "+formatMarkovIntVector(path),
		"factors = ["+strings.Join(factors, ", ")+"]",
		"probability = "+ratExpr(prob),
		"formula = product p_{x_k,x_{k+1}}",
		"source = M343 Book 3 lines 3074-3199",
	), nil
}

func MarkovNStepMatrixString(matrixExpr, nExpr string) (string, error) {
	chain, n, err := parseMarkovMatrixAndStep(matrixExpr, nExpr)
	if err != nil {
		return "", err
	}
	return formatRatMatrix(markovMatrixPow(chain.P, n)), nil
}

func MarkovNStepProbabilityString(matrixExpr, iExpr, jExpr, nExpr string) (string, error) {
	chain, n, err := parseMarkovMatrixAndStep(matrixExpr, nExpr)
	if err != nil {
		return "", err
	}
	i, err := parseMarkovStateIndex(iExpr, len(chain.P), "initial state i")
	if err != nil {
		return "", err
	}
	j, err := parseMarkovStateIndex(jExpr, len(chain.P), "target state j")
	if err != nil {
		return "", err
	}
	power := markovMatrixPow(chain.P, n)
	return ratExpr(power[i][j]), nil
}

func MarkovAbsoluteDistributionString(matrixExpr, initialExpr, nExpr string) (string, error) {
	chain, n, err := parseMarkovMatrixAndStep(matrixExpr, nExpr)
	if err != nil {
		return "", err
	}
	initial, err := parseProbabilityRatVector(initialExpr, "initial distribution")
	if err != nil {
		return "", err
	}
	if len(initial) != len(chain.P) {
		return "", fmt.Errorf("initial distribution length %d does not match matrix size %d", len(initial), len(chain.P))
	}
	if !probEq(ratRowSum(initial), probOne) {
		return "", fmt.Errorf("initial distribution probabilities must sum to 1")
	}
	power := markovMatrixPow(chain.P, n)
	dist := markovVectorMatrixMul(initial, power)
	return formatBlumFields(
		"initial = "+formatRatVector(initial),
		"n = "+fmt.Sprint(n),
		"P^n = "+formatRatMatrix(power),
		"absolute_distribution = "+formatRatVector(dist),
		"formula = a^(n)=a^(0)*P^n",
		"source = M343 Book 3 lines 3362-3471",
	), nil
}

func MarkovStationaryDistributionString(matrixExpr string) (string, error) {
	chain, err := parseMarkovChain(matrixExpr)
	if err != nil {
		return "", err
	}
	classes := classifyMarkovChain(chain.P)
	stationary, solveErr := solveUniqueStationaryDistribution(chain.P)
	if solveErr != nil {
		return formatBlumFields(
			"stationary_distribution = not_unique",
			"closed_classes = "+formatIntClasses(classes.closedClasses()),
			"reason = finite chain has "+fmt.Sprint(len(classes.closedClasses()))+" closed communicating classes",
			"criterion = unique unless there are two or more closed communicating classes",
			"source = M343 Book 3 lines 3825-3845 and 4190-4193",
		), nil
	}
	return formatBlumFields(
		"stationary_distribution = "+formatRatVector(stationary),
		"check_pi_P = "+formatRatVector(markovVectorMatrixMul(stationary, chain.P)),
		"closed_classes = "+formatIntClasses(classes.closedClasses()),
		"criterion = pi=pi*P and sum pi_i=1",
		"source = M343 Book 3 lines 3825-3845 and 4190-4193",
	), nil
}

func MarkovClassifyString(matrixExpr string) (string, error) {
	chain, err := parseMarkovChain(matrixExpr)
	if err != nil {
		return "", err
	}
	classes := classifyMarkovChain(chain.P)
	classFields := make([]string, len(classes.classes))
	for i, class := range classes.classes {
		stateType := "transient"
		if classes.closed[i] {
			stateType = "positive_recurrent"
		}
		periodText := "undefined"
		if classes.periods[i] > 0 {
			periodText = fmt.Sprint(classes.periods[i])
		}
		classFields[i] = fmt.Sprintf("%s: closed=%t, %s, period=%s", formatMarkovIntVector(class), classes.closed[i], stateType, periodText)
	}
	closed := classes.closedClasses()
	limitingByTheorem := classes.irreducible && len(classes.periods) == 1 && classes.periods[0] == 1
	return formatBlumFields(
		"classes = "+formatIntClasses(classes.classes),
		"class_data = ["+strings.Join(classFields, "; ")+"]",
		"absorbing_states = "+formatMarkovIntVector(classes.absorbingStates),
		fmt.Sprintf("irreducible = %t", classes.irreducible),
		"closed_classes = "+formatIntClasses(closed),
		fmt.Sprintf("unique_stationary_distribution = %t", len(closed) == 1),
		fmt.Sprintf("limiting_distribution_exists_by_irreducible_aperiodic_theorem = %t", limitingByTheorem),
		"source = M343 Book 3 lines 3877-4218 and 4368-4376",
	), nil
}

func MarkovLimitingDistributionString(matrixExpr string) (string, error) {
	chain, err := parseMarkovChain(matrixExpr)
	if err != nil {
		return "", err
	}
	classes := classifyMarkovChain(chain.P)
	if !classes.irreducible {
		return formatBlumFields(
			"limiting_distribution = not_certified_by_irreducible_theorem",
			"reason = chain is not irreducible",
			"classes = "+formatIntClasses(classes.classes),
			"source = M343 Book 3 lines 4210-4218",
		), nil
	}
	if len(classes.periods) != 1 || classes.periods[0] != 1 {
		return formatBlumFields(
			"limiting_distribution = does_not_exist_by_periodicity",
			"period = "+fmt.Sprint(classes.periods[0]),
			"source = M343 Book 3 lines 4089-4218",
		), nil
	}
	stationary, err := solveUniqueStationaryDistribution(chain.P)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"limiting_distribution = "+formatRatVector(stationary),
		"theorem = finite irreducible aperiodic chain has limiting distribution equal to unique stationary distribution",
		"source = M343 Book 3 lines 4210-4218",
	), nil
}

type markovChainData struct {
	P [][]*big.Rat
}

type markovClassData struct {
	classes         [][]int
	closed          []bool
	periods         []int
	absorbingStates []int
	irreducible     bool
}

func (d markovClassData) closedClasses() [][]int {
	out := [][]int{}
	for i, class := range d.classes {
		if d.closed[i] {
			out = append(out, class)
		}
	}
	return out
}

func parseMarkovChain(matrixExpr string) (*markovChainData, error) {
	matrix, err := parseProbabilityRatMatrix(matrixExpr, "transition")
	if err != nil {
		return nil, err
	}
	n := len(matrix)
	if n == 0 {
		return nil, fmt.Errorf("transition matrix must be nonempty")
	}
	for i, row := range matrix {
		if len(row) != n {
			return nil, fmt.Errorf("transition matrix must be square: row %d has length %d, expected %d", i, len(row), n)
		}
		sum := ratRowSum(row)
		if !probEq(sum, probOne) {
			return nil, fmt.Errorf("transition matrix row %d must sum to 1, got %s", i, ratExpr(sum))
		}
	}
	return &markovChainData{P: matrix}, nil
}

func parseMarkovMatrixAndStep(matrixExpr, nExpr string) (*markovChainData, int, error) {
	chain, err := parseMarkovChain(matrixExpr)
	if err != nil {
		return nil, 0, err
	}
	n, err := parseNonNegativeIntExprLocal(nExpr, "step n")
	if err != nil {
		return nil, 0, err
	}
	return chain, n, nil
}

func parseMarkovStatePath(pathExpr string, stateCount int) ([]int, error) {
	parts, err := parseBracketCSVList(pathExpr)
	if err != nil {
		return nil, err
	}
	path := make([]int, len(parts))
	for i, part := range parts {
		path[i], err = parseMarkovStateIndex(part, stateCount, fmt.Sprintf("path state %d", i))
		if err != nil {
			return nil, err
		}
	}
	return path, nil
}

func parseMarkovStateIndex(expr string, stateCount int, what string) (int, error) {
	idx, err := parseNonNegativeIntExprLocal(expr, what)
	if err != nil {
		return 0, err
	}
	if idx >= stateCount {
		return 0, fmt.Errorf("%s=%d is outside state range 0..%d", what, idx, stateCount-1)
	}
	return idx, nil
}

func ratRowSum(row []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for _, v := range row {
		sum.Add(sum, v)
	}
	return sum
}

func markovMatrixIdentity(n int) [][]*big.Rat {
	out := make([][]*big.Rat, n)
	for i := range out {
		out[i] = make([]*big.Rat, n)
		for j := range out[i] {
			if i == j {
				out[i][j] = big.NewRat(1, 1)
			} else {
				out[i][j] = new(big.Rat)
			}
		}
	}
	return out
}

func markovMatrixMul(a, b [][]*big.Rat) [][]*big.Rat {
	n := len(a)
	out := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			sum := new(big.Rat)
			for k := 0; k < n; k++ {
				sum.Add(sum, probMul(a[i][k], b[k][j]))
			}
			out[i][j] = sum
		}
	}
	return out
}

func markovMatrixPow(matrix [][]*big.Rat, exp int) [][]*big.Rat {
	result := markovMatrixIdentity(len(matrix))
	base := cloneMarkovRatMatrix(matrix)
	for exp > 0 {
		if exp%2 == 1 {
			result = markovMatrixMul(result, base)
		}
		exp /= 2
		if exp > 0 {
			base = markovMatrixMul(base, base)
		}
	}
	return result
}

func markovVectorMatrixMul(vector []*big.Rat, matrix [][]*big.Rat) []*big.Rat {
	n := len(vector)
	out := make([]*big.Rat, n)
	for j := 0; j < n; j++ {
		sum := new(big.Rat)
		for i := 0; i < n; i++ {
			sum.Add(sum, probMul(vector[i], matrix[i][j]))
		}
		out[j] = sum
	}
	return out
}

func cloneMarkovRatMatrix(matrix [][]*big.Rat) [][]*big.Rat {
	out := make([][]*big.Rat, len(matrix))
	for i := range matrix {
		out[i] = make([]*big.Rat, len(matrix[i]))
		for j := range matrix[i] {
			out[i][j] = new(big.Rat).Set(matrix[i][j])
		}
	}
	return out
}

func classifyMarkovChain(P [][]*big.Rat) markovClassData {
	n := len(P)
	reach := make([][]bool, n)
	for i := 0; i < n; i++ {
		reach[i] = markovReachableFrom(P, i)
	}
	visited := make([]bool, n)
	classes := [][]int{}
	closed := []bool{}
	periods := []int{}
	absorbing := []int{}
	for i := 0; i < n; i++ {
		if visited[i] {
			continue
		}
		class := []int{}
		for j := 0; j < n; j++ {
			if reach[i][j] && reach[j][i] {
				class = append(class, j)
				visited[j] = true
			}
		}
		isClosed := markovClassClosed(P, class)
		classes = append(classes, class)
		closed = append(closed, isClosed)
		periods = append(periods, markovClassPeriod(P, class))
		if len(class) == 1 {
			s := class[0]
			if P[s][s].Cmp(probOne) == 0 {
				absorbing = append(absorbing, s)
			}
		}
	}
	return markovClassData{
		classes:         classes,
		closed:          closed,
		periods:         periods,
		absorbingStates: absorbing,
		irreducible:     len(classes) == 1,
	}
}

func markovReachableFrom(P [][]*big.Rat, start int) []bool {
	n := len(P)
	seen := make([]bool, n)
	stack := []int{start}
	seen[start] = true
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for w := 0; w < n; w++ {
			if P[v][w].Sign() > 0 && !seen[w] {
				seen[w] = true
				stack = append(stack, w)
			}
		}
	}
	return seen
}

func markovClassClosed(P [][]*big.Rat, class []int) bool {
	inClass := make(map[int]bool, len(class))
	for _, s := range class {
		inClass[s] = true
	}
	for _, i := range class {
		for j := range P[i] {
			if P[i][j].Sign() > 0 && !inClass[j] {
				return false
			}
		}
	}
	return true
}

func markovClassPeriod(P [][]*big.Rat, class []int) int {
	if len(class) == 0 {
		return 0
	}
	inClass := make(map[int]bool, len(class))
	for _, s := range class {
		inClass[s] = true
	}
	dist := make(map[int]int, len(class))
	for _, s := range class {
		dist[s] = -1
	}
	root := class[0]
	dist[root] = 0
	stack := []int{root}
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for w := range P[v] {
			if P[v][w].Sign() <= 0 || !inClass[w] || dist[w] >= 0 {
				continue
			}
			dist[w] = dist[v] + 1
			stack = append(stack, w)
		}
	}
	period := 0
	for _, v := range class {
		for w := range P[v] {
			if P[v][w].Sign() <= 0 || !inClass[w] {
				continue
			}
			d := dist[v] + 1 - dist[w]
			if d < 0 {
				d = -d
			}
			period = intGCD(period, d)
		}
	}
	if period == 0 && len(class) == 1 && P[class[0]][class[0]].Sign() > 0 {
		return 1
	}
	return period
}

func solveUniqueStationaryDistribution(P [][]*big.Rat) ([]*big.Rat, error) {
	n := len(P)
	A := make([][]*big.Rat, n)
	b := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		A[i] = make([]*big.Rat, n)
		b[i] = new(big.Rat)
		for j := 0; j < n; j++ {
			if i == n-1 {
				A[i][j] = big.NewRat(1, 1)
				continue
			}
			A[i][j] = new(big.Rat).Set(P[j][i])
			if i == j {
				A[i][j].Sub(A[i][j], probOne)
			}
		}
	}
	b[n-1] = big.NewRat(1, 1)
	return solveExactLinearSystem(A, b)
}

func solveExactLinearSystem(A [][]*big.Rat, b []*big.Rat) ([]*big.Rat, error) {
	n := len(A)
	M := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("linear system matrix must be square")
		}
		M[i] = make([]*big.Rat, n+1)
		for j := 0; j < n; j++ {
			M[i][j] = new(big.Rat).Set(A[i][j])
		}
		M[i][n] = new(big.Rat).Set(b[i])
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for r := col; r < n; r++ {
			if M[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			return nil, fmt.Errorf("linear system is singular")
		}
		if pivot != col {
			M[col], M[pivot] = M[pivot], M[col]
		}
		pivotVal := new(big.Rat).Set(M[col][col])
		for c := col; c <= n; c++ {
			M[col][c].Quo(M[col][c], pivotVal)
		}
		for r := 0; r < n; r++ {
			if r == col || M[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(M[r][col])
			for c := col; c <= n; c++ {
				M[r][c].Sub(M[r][c], probMul(factor, M[col][c]))
			}
		}
	}
	x := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		x[i] = new(big.Rat).Set(M[i][n])
	}
	return x, nil
}

func formatMarkovIntVector(values []int) string {
	parts := make([]string, len(values))
	for i, value := range values {
		parts[i] = fmt.Sprint(value)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatIntClasses(classes [][]int) string {
	parts := make([]string, len(classes))
	for i, class := range classes {
		parts[i] = formatMarkovIntVector(class)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func intGCD(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}
