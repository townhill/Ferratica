package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

const linearProgrammingLPDefaultMaxIter = 500

type linearProgrammingLPResult struct {
	Status       string
	Iterations   int
	Basis        []int
	Solution     []*big.Rat
	Objective    *big.Rat
	ReducedCosts []*big.Rat
	ShadowPrices []*big.Rat
	Entering     int
	Leaving      int
	PhaseI       *big.Rat
}

func LPSimplexDataString(matrixRaw, rhsRaw, costRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: lp_simplex_data(A, b, c[, max_iter])")
	}
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	maxIter, err := parseLinearProgrammingLPMaxIter(optArgs)
	if err != nil {
		return "", err
	}
	eqA, eqC, basis, err := linearProgrammingBuildSlackCanonical(A, b, c)
	if err != nil {
		return "", err
	}
	allowed := make([]bool, len(eqC))
	for i := range allowed {
		allowed[i] = true
	}
	res, err := linearProgrammingRunSimplex(eqA, b, eqC, basis, allowed, maxIter)
	if err != nil {
		return "", err
	}
	return linearProgrammingFormatLPResult("exact rational simplex, standard max Ax<=b", res, len(c), nil), nil
}

func LPBasisDataString(matrixRaw, rhsRaw, costRaw, basisRaw string, decimalPlaces int) (string, error) {
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	eqA, eqC, _, err := linearProgrammingBuildSlackCanonical(A, b, c)
	if err != nil {
		return "", err
	}
	basis, err := parseLinearProgrammingIndexList(basisRaw, len(eqC))
	if err != nil {
		return "", err
	}
	if len(basis) != len(b) {
		return "", fmt.Errorf("basis length %d must match constraint count %d", len(basis), len(b))
	}
	diag, err := linearProgrammingBasisDiagnostics(eqA, b, eqC, basis)
	if err != nil {
		return "", err
	}
	fullSolution := linearProgrammingFullSolution(diag.XB, basis, len(eqC))
	primalFeasible := true
	for _, x := range diag.XB {
		if x.Sign() < 0 {
			primalFeasible = false
			break
		}
	}
	dualFeasible := true
	entering := -1
	for j := range eqC {
		if containsIntLP(basis, j) {
			continue
		}
		if diag.ReducedCosts[j].Sign() < 0 {
			dualFeasible = false
			if entering < 0 || diag.ReducedCosts[j].Cmp(diag.ReducedCosts[entering]) < 0 {
				entering = j
			}
		}
	}
	status := "pivot_available"
	if !primalFeasible {
		status = "infeasible_basis"
	} else if dualFeasible {
		status = "optimal"
	}
	fields := []string{
		"status = " + status,
		"method = exact rational basis diagnostic for slack-canonical max Ax<=b",
		"basis = " + formatLinearProgrammingBasis(basis),
		"basic_values = " + formatRatVector(diag.XB),
		"objective = " + ratExpr(diag.Objective),
		"solution = " + formatRatVector(fullSolution[:minInt(len(c), len(fullSolution))]),
		"full_solution = " + formatRatVector(fullSolution),
		"shadow_prices = " + formatRatVector(diag.W),
		"reduced_costs = " + formatRatVector(diag.ReducedCosts),
		fmt.Sprintf("primal_feasible = %t", primalFeasible),
		fmt.Sprintf("dual_feasible = %t", dualFeasible),
	}
	if entering >= 0 {
		leaveRow, ratios := linearProgrammingRatioTest(diag, basis, entering)
		if leaveRow < 0 {
			status = "unbounded_direction"
			fields[0] = "status = " + status
		}
		fields = append(fields,
			fmt.Sprintf("entering = x%d", entering+1),
			"direction = "+formatRatVector(columnRat(diag.BInvA, entering)),
			"ratio_test = "+linearProgrammingFormatRatioTest(basis, ratios),
		)
		if leaveRow >= 0 {
			fields = append(fields, fmt.Sprintf("leaving = x%d", basis[leaveRow]+1))
		}
	}
	return formatBlumFields(fields...), nil
}

func LPDualDataString(matrixRaw, rhsRaw, costRaw string, decimalPlaces int) (string, error) {
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	fields := []string{
		"status = constructed",
		"method = standard-form linear-programming duality",
		"primal = maximize c^T*x subject to A*x <= b, x >= 0",
		"dual = minimize b^T*w subject to A^T*w >= c, w >= 0",
		"dual_objective = " + linearProgrammingFormatLinearForm(b, "w"),
	}
	for j := range c {
		coeffs := make([]*big.Rat, len(A))
		for i := range A {
			coeffs[i] = cloneRatLP(A[i][j])
		}
		fields = append(fields, fmt.Sprintf("dual_constraint_%d = %s >= %s", j+1, linearProgrammingFormatLinearForm(coeffs, "w"), ratExpr(c[j])))
	}
	if res, err := linearProgrammingSolveRelaxationLE(A, b, c); err == nil && res.Status == "optimal" {
		fields = append(fields,
			"primal_objective = "+ratExpr(res.Objective),
			"shadow_price_solution = "+formatRatVector(res.ShadowPrices),
			"dual_objective_at_shadow_prices = "+ratExpr(dotRat(b, res.ShadowPrices)),
		)
	}
	return formatBlumFields(fields...), nil
}

func LPComplementarySlacknessDataString(matrixRaw, rhsRaw, costRaw, xRaw, wRaw string, decimalPlaces int) (string, error) {
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	x, err := parseLinearProgrammingRatVectorLiteral(xRaw)
	if err != nil {
		return "", err
	}
	w, err := parseLinearProgrammingRatVectorLiteral(wRaw)
	if err != nil {
		return "", err
	}
	if len(x) != len(c) {
		return "", fmt.Errorf("x length %d must match cost length %d", len(x), len(c))
	}
	if len(w) != len(b) {
		return "", fmt.Errorf("w length %d must match rhs length %d", len(w), len(b))
	}
	Ax := linearProgrammingMatVec(A, x)
	ATw := linearProgrammingTransposeMatVec(A, w)
	primalSlack := make([]*big.Rat, len(b))
	for i := range b {
		primalSlack[i] = new(big.Rat).Sub(b[i], Ax[i])
	}
	dualSlack := make([]*big.Rat, len(c))
	for j := range c {
		dualSlack[j] = new(big.Rat).Sub(ATw[j], c[j])
	}
	primalProducts := make([]*big.Rat, len(b))
	for i := range b {
		primalProducts[i] = new(big.Rat).Mul(w[i], primalSlack[i])
	}
	dualProducts := make([]*big.Rat, len(c))
	for j := range c {
		dualProducts[j] = new(big.Rat).Mul(x[j], dualSlack[j])
	}
	primalObj := dotRat(c, x)
	dualObj := dotRat(b, w)
	gap := new(big.Rat).Sub(dualObj, primalObj)
	primalFeasible := linearProgrammingAllNonnegative(x) && linearProgrammingAllNonnegative(primalSlack)
	dualFeasible := linearProgrammingAllNonnegative(w) && linearProgrammingAllNonnegative(dualSlack)
	complementary := linearProgrammingAllZero(primalProducts) && linearProgrammingAllZero(dualProducts)
	status := "not_certified"
	if primalFeasible && dualFeasible && complementary && gap.Sign() == 0 {
		status = "optimal_certificate"
	}
	return formatBlumFields(
		"status = "+status,
		"method = complementary slackness and weak-duality check",
		fmt.Sprintf("primal_feasible = %t", primalFeasible),
		fmt.Sprintf("dual_feasible = %t", dualFeasible),
		fmt.Sprintf("complementary_slackness = %t", complementary),
		"primal_slack = "+formatRatVector(primalSlack),
		"dual_slack = "+formatRatVector(dualSlack),
		"primal_complementarity_products = "+formatRatVector(primalProducts),
		"dual_complementarity_products = "+formatRatVector(dualProducts),
		"primal_objective = "+ratExpr(primalObj),
		"dual_objective = "+ratExpr(dualObj),
		"duality_gap = "+ratExpr(gap),
	), nil
}

func LPRHSRangeDataString(matrixRaw, rhsRaw, costRaw, basisRaw, rowRaw string, decimalPlaces int) (string, error) {
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	eqA, eqC, _, err := linearProgrammingBuildSlackCanonical(A, b, c)
	if err != nil {
		return "", err
	}
	basis, err := parseLinearProgrammingIndexList(basisRaw, len(eqC))
	if err != nil {
		return "", err
	}
	if len(basis) != len(b) {
		return "", fmt.Errorf("basis length %d must match constraint count %d", len(basis), len(b))
	}
	row, err := parseStandalonePositiveInt(rowRaw)
	if err != nil {
		return "", fmt.Errorf("invalid row index: %w", err)
	}
	if row < 1 || row > len(b) {
		return "", fmt.Errorf("row index %d out of range 1..%d", row, len(b))
	}
	diag, err := linearProgrammingBasisDiagnostics(eqA, b, eqC, basis)
	if err != nil {
		return "", err
	}
	v := columnRat(diag.BInvA, len(c)+row-1)
	lower, upper := linearProgrammingFeasibilityDeltaRange(diag.XB, v)
	return formatBlumFields(
		"status = computed",
		"method = RHS sensitivity with x_B(new) = x_B + delta*B^-1*e_i",
		"basis = "+formatLinearProgrammingBasis(basis),
		fmt.Sprintf("row = %d", row),
		"current_b = "+ratExpr(b[row-1]),
		"shadow_price = "+ratExpr(diag.W[row-1]),
		"basis_change_vector = "+formatRatVector(v),
		"delta_range = "+linearProgrammingFormatRange(lower, upper),
		"b_range = "+linearProgrammingFormatShiftedRange(b[row-1], lower, upper),
		"objective_change = delta*"+ratExpr(diag.W[row-1]),
	), nil
}

func LPCostRangeDataString(matrixRaw, rhsRaw, costRaw, basisRaw, columnRaw string, decimalPlaces int) (string, error) {
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	eqA, eqC, _, err := linearProgrammingBuildSlackCanonical(A, b, c)
	if err != nil {
		return "", err
	}
	basis, err := parseLinearProgrammingIndexList(basisRaw, len(eqC))
	if err != nil {
		return "", err
	}
	if len(basis) != len(b) {
		return "", fmt.Errorf("basis length %d must match constraint count %d", len(basis), len(b))
	}
	col, err := parseStandalonePositiveInt(columnRaw)
	if err != nil {
		return "", fmt.Errorf("invalid column index: %w", err)
	}
	if col < 1 || col > len(eqC) {
		return "", fmt.Errorf("column index %d out of range 1..%d", col, len(eqC))
	}
	j := col - 1
	diag, err := linearProgrammingBasisDiagnostics(eqA, b, eqC, basis)
	if err != nil {
		return "", err
	}
	var lower, upper *big.Rat
	var rho []*big.Rat
	caseLabel := "nonbasic"
	if row := indexOfIntLP(basis, j); row >= 0 {
		caseLabel = "basic"
		rho = make([]*big.Rat, len(eqC))
		for k := range eqC {
			rho[k] = cloneRatLP(diag.BInvA[row][k])
		}
		lower, upper = linearProgrammingReducedCostDeltaRange(diag.ReducedCosts, rho, basis)
	} else {
		lower = nil
		upper = cloneRatLP(diag.ReducedCosts[j])
	}
	fields := []string{
		"status = computed",
		"method = cost-coefficient sensitivity preserving nonnegative reduced costs",
		"basis = " + formatLinearProgrammingBasis(basis),
		fmt.Sprintf("column = x%d", col),
		"case = " + caseLabel,
		"current_c = " + ratExpr(eqC[j]),
		"delta_range = " + linearProgrammingFormatRange(lower, upper),
		"c_range = " + linearProgrammingFormatShiftedRange(eqC[j], lower, upper),
	}
	if rho != nil {
		fields = append(fields, "rho = "+formatRatVector(rho))
	} else {
		fields = append(fields, "reduced_cost = "+ratExpr(diag.ReducedCosts[j]))
	}
	if containsIntLP(basis, j) {
		fullSolution := linearProgrammingFullSolution(diag.XB, basis, len(eqC))
		fields = append(fields, "objective_change = delta*"+ratExpr(fullSolution[j]))
	} else {
		fields = append(fields, "objective_change = 0 while the basis is unchanged")
	}
	return formatBlumFields(fields...), nil
}

func LPTwoPhaseDataString(matrixRaw, rhsRaw, costRaw, sensesRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: lp_two_phase_data(A, b, c, senses[, max_iter])")
	}
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	senses, err := parseLinearProgrammingLPSenses(sensesRaw, len(b))
	if err != nil {
		return "", err
	}
	maxIter, err := parseLinearProgrammingLPMaxIter(optArgs)
	if err != nil {
		return "", err
	}
	model, err := linearProgrammingBuildTwoPhaseCanonical(A, b, c, senses)
	if err != nil {
		return "", err
	}
	res, err := linearProgrammingSolveTwoPhase(model, maxIter)
	if err != nil {
		return "", err
	}
	return linearProgrammingFormatLPResult("two-phase simplex", res, len(c), model.Artificial), nil
}

func IPBranchBoundDataString(matrixRaw, rhsRaw, costRaw, intIndicesRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: ip_branch_bound_data(A, b, c, int_indices[, max_nodes])")
	}
	A, b, c, err := parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw)
	if err != nil {
		return "", err
	}
	intIndices, err := parseLinearProgrammingIndexList(intIndicesRaw, len(c))
	if err != nil {
		return "", err
	}
	maxNodes := 128
	if len(optArgs) == 1 {
		maxNodes, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid max_nodes: %w", err)
		}
	}
	res, err := linearProgrammingBranchAndBound(A, b, c, intIndices, maxNodes)
	if err != nil {
		return "", err
	}
	fields := []string{
		"status = " + res.Status,
		"method = branch-and-bound over exact LP relaxations",
		fmt.Sprintf("nodes_explored = %d", res.Nodes),
		fmt.Sprintf("max_nodes = %d", maxNodes),
	}
	if res.Ray != nil {
		fields = append(fields,
			"feasible_point = "+formatRatVector(res.BestSolution),
			"unbounded_ray = "+formatRatVector(res.Ray),
		)
	} else if res.BestSolution != nil {
		fields = append(fields,
			"objective = "+ratExpr(res.BestObjective),
			"solution = "+formatRatVector(res.BestSolution),
		)
	}
	return formatBlumFields(fields...), nil
}

func EitherOrModelDataString(matrixRaw, rhsRaw, kRaw, modeRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: either_or_model_data(G, b, k, mode[, M])")
	}
	G, err := parseLinearProgrammingRatMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	b, err := parseLinearProgrammingRatVectorLiteral(rhsRaw)
	if err != nil {
		return "", err
	}
	if len(G) != len(b) {
		return "", fmt.Errorf("G row count and b length mismatch")
	}
	k, err := parseStandalonePositiveInt(kRaw)
	if err != nil {
		return "", fmt.Errorf("invalid k: %w", err)
	}
	if k > len(b) {
		return "", fmt.Errorf("k cannot exceed number of constraints")
	}
	M := make([]*big.Rat, len(b))
	for i := range M {
		M[i] = big.NewRat(1, 1)
	}
	if len(optArgs) == 1 {
		M, err = parseLinearProgrammingMaybeScalarRatVector(optArgs[0], len(b))
		if err != nil {
			return "", fmt.Errorf("invalid M: %w", err)
		}
	}
	mode := normalizeLinearProgrammingCardinalityMode(modeRaw)
	sumSense := "<="
	sumRHS := len(b) - k
	switch mode {
	case "at_least":
		sumSense = "<="
	case "exactly":
		sumSense = "="
	case "at_most":
		sumSense = ">="
	default:
		return "", fmt.Errorf("mode must be at_least, exactly, or at_most")
	}
	lines := []string{
		"status = proved_feasible",
		"method = 0-1 either/or big-M formulation",
	}
	for i := range b {
		lines = append(lines, fmt.Sprintf("constraint_%d = g_%d^T*x <= %s + %s*y%d", i+1, i+1, ratExpr(b[i]), ratExpr(M[i]), i+1))
	}
	lines = append(lines,
		fmt.Sprintf("cardinality = y1 + ... + y%d %s %d", len(b), sumSense, sumRHS),
		fmt.Sprintf("binary = y_i in {0,1}, i=1..%d", len(b)),
	)
	return formatBlumFields(lines...), nil
}

func PiecewiseLinearModelDataString(boundsRaw, slopesRaw, interceptsRaw, kindRaw string, decimalPlaces int) (string, error) {
	bounds, err := parseLinearProgrammingRatMatrixLiteral(boundsRaw)
	if err != nil {
		return "", err
	}
	slopes, err := parseLinearProgrammingRatVectorLiteral(slopesRaw)
	if err != nil {
		return "", err
	}
	intercepts, err := parseLinearProgrammingRatVectorLiteral(interceptsRaw)
	if err != nil {
		return "", err
	}
	if len(bounds) != len(slopes) || len(bounds) != len(intercepts) {
		return "", fmt.Errorf("bounds, slopes, and intercepts must have the same number of pieces")
	}
	kind := strings.ToLower(strings.Trim(strings.TrimSpace(kindRaw), `"'`))
	if kind != "integer" && kind != "continuous" {
		return "", fmt.Errorf("kind must be integer or continuous")
	}
	lines := []string{
		"status = proved_feasible",
		"method = piecewise-linear 0-1 formulation",
	}
	terms := make([]string, len(bounds))
	for i, row := range bounds {
		if len(row) != 2 {
			return "", fmt.Errorf("piece %d bound must be [lower, upper]", i+1)
		}
		terms[i] = fmt.Sprintf("%s*x%d + %s*y%d", ratExpr(slopes[i]), i+1, ratExpr(intercepts[i]), i+1)
		lines = append(lines,
			fmt.Sprintf("lower_%d = x%d >= %s*y%d", i+1, i+1, ratExpr(row[0]), i+1),
			fmt.Sprintf("upper_%d = x%d <= %s*y%d", i+1, i+1, ratExpr(row[1]), i+1),
		)
	}
	lines = append(lines,
		"u = "+strings.Join(terms, " + "),
		fmt.Sprintf("selector = y1 + ... + y%d = 1", len(bounds)),
		fmt.Sprintf("domain = x_i >= 0, y_i in {0,1}, kind = %s", kind),
	)
	return formatBlumFields(lines...), nil
}

func GoalProgrammingDataString(goalMatrixRaw, targetsRaw, underWeightsRaw, overWeightsRaw string, decimalPlaces int) (string, error) {
	G, err := parseLinearProgrammingRatMatrixLiteral(goalMatrixRaw)
	if err != nil {
		return "", err
	}
	targets, err := parseLinearProgrammingRatVectorLiteral(targetsRaw)
	if err != nil {
		return "", err
	}
	under, err := parseLinearProgrammingRatVectorLiteral(underWeightsRaw)
	if err != nil {
		return "", err
	}
	over, err := parseLinearProgrammingRatVectorLiteral(overWeightsRaw)
	if err != nil {
		return "", err
	}
	if len(G) != len(targets) || len(G) != len(under) || len(G) != len(over) {
		return "", fmt.Errorf("goal matrix, targets, and weights must have matching row counts")
	}
	obj := make([]string, len(G))
	lines := []string{
		"status = proved_feasible",
		"method = goal-programming positive/negative deviation formulation",
	}
	for i := range G {
		obj[i] = fmt.Sprintf("%s*u%d_minus + %s*u%d_plus", ratExpr(under[i]), i+1, ratExpr(over[i]), i+1)
		lines = append(lines, fmt.Sprintf("goal_%d = g_%d^T*x - %s = u%d_plus - u%d_minus", i+1, i+1, ratExpr(targets[i]), i+1, i+1))
	}
	lines = append(lines,
		"minimize = "+strings.Join(obj, " + "),
		"nonnegative = u_i_plus >= 0, u_i_minus >= 0",
	)
	return formatBlumFields(lines...), nil
}

func TSPMTZModelDataString(distanceRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: tsp_mtz_model_data(D[, max_exact_n])")
	}
	D, err := parseLinearProgrammingRatMatrixLiteral(distanceRaw)
	if err != nil {
		return "", err
	}
	n := len(D)
	if n < 2 {
		return "", fmt.Errorf("TSP requires at least two towns")
	}
	for i := range D {
		if len(D[i]) != n {
			return "", fmt.Errorf("distance matrix must be square")
		}
	}
	maxExact := 8
	if len(optArgs) == 1 {
		maxExact, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid max_exact_n: %w", err)
		}
	}
	lines := []string{
		"status = proved_feasible",
		"method = TSP Miller-Tucker-Zemlin formulation",
		fmt.Sprintf("towns = %d", n),
		fmt.Sprintf("route_variables = %d", n*(n-1)),
		fmt.Sprintf("degree_constraints = %d", 2*n-1),
		fmt.Sprintf("mtz_constraints = %d", (n-1)*(n-1)),
		"objective = minimize sum_{i!=j} d_ij*y_ij",
		"degree_model = each town has one outgoing route and each non-final town has one incoming route; one dependent incoming equation is omitted",
		"subtour_model = u_j - u_i >= -(n-1) + n*y_ij, u_1 = 1",
	}
	if n <= maxExact {
		tour, cost := linearProgrammingExactTSPTour(D)
		lines = append(lines,
			"exact_tour = "+fmt.Sprint(tour),
			"exact_cost = "+ratExpr(cost),
		)
	} else {
		lines = append(lines, fmt.Sprintf("exact_tour = omitted because n=%d exceeds max_exact_n=%d", n, maxExact))
	}
	return formatBlumFields(lines...), nil
}

type linearProgrammingTwoPhaseModel struct {
	A          [][]*big.Rat
	B          []*big.Rat
	PhaseI     []*big.Rat
	PhaseII    []*big.Rat
	Basis      []int
	Artificial map[int]bool
	// Turned marks the conditions multiplied by -1 to make their right-hand side nonnegative.
	Turned []bool
}

// turnBackPrices makes the shadow prices of res those of the conditions as they were given. With
// row i of A*x = b multiplied by -1, w_i*b_i is unchanged only if w_i changes sign too, so the
// price of the given condition is minus the price of the turned one.
func (model *linearProgrammingTwoPhaseModel) turnBackPrices(res *linearProgrammingLPResult) *linearProgrammingLPResult {
	for i, turned := range model.Turned {
		if turned {
			res.ShadowPrices[i] = new(big.Rat).Neg(res.ShadowPrices[i])
		}
	}
	return res
}

func linearProgrammingSolveTwoPhase(model *linearProgrammingTwoPhaseModel, maxIter int) (*linearProgrammingLPResult, error) {
	allowed := make([]bool, len(model.PhaseI))
	for i := range allowed {
		allowed[i] = true
	}
	phaseI, err := linearProgrammingRunSimplex(model.A, model.B, model.PhaseI, model.Basis, allowed, maxIter)
	if err != nil {
		return nil, err
	}
	if phaseI.Status != "optimal" {
		phaseI.PhaseI = cloneRatLP(phaseI.Objective)
		return model.turnBackPrices(phaseI), nil
	}
	if phaseI.Objective.Sign() != 0 {
		phaseI.Status = "infeasible"
		phaseI.PhaseI = cloneRatLP(phaseI.Objective)
		return model.turnBackPrices(phaseI), nil
	}
	basis := append([]int(nil), phaseI.Basis...)
	if err := linearProgrammingPivotArtificialBasics(model.A, model.B, basis, model.Artificial); err != nil {
		return nil, err
	}
	allowed = make([]bool, len(model.PhaseII))
	for i := range allowed {
		allowed[i] = !model.Artificial[i]
	}
	phaseII, err := linearProgrammingRunSimplex(model.A, model.B, model.PhaseII, basis, allowed, maxIter)
	if err != nil {
		return nil, err
	}
	phaseII.Iterations += phaseI.Iterations
	phaseII.PhaseI = cloneRatLP(phaseI.Objective)
	return model.turnBackPrices(phaseII), nil
}

func linearProgrammingPivotArtificialBasics(A [][]*big.Rat, b []*big.Rat, basis []int, artificial map[int]bool) error {
	for row, col := range basis {
		if !artificial[col] {
			continue
		}
		diag, err := linearProgrammingBasisDiagnostics(A, b, zeroRatVector(len(A[0])), basis)
		if err != nil {
			return err
		}
		replacement := -1
		for j := 0; j < len(A[0]); j++ {
			if artificial[j] || containsIntLP(basis, j) {
				continue
			}
			if diag.BInvA[row][j].Sign() != 0 {
				replacement = j
				break
			}
		}
		if replacement >= 0 {
			basis[row] = replacement
			continue
		}
		if diag.XB[row].Sign() != 0 {
			return fmt.Errorf("phase I left artificial variable x%d positive", col+1)
		}
		// Redundant zero row: keep the zero artificial basic, but phase II never
		// allows artificial variables to enter. This preserves feasibility while
		// avoiding a false pivot when the row has no original/surplus support.
	}
	return nil
}

type linearProgrammingBasisState struct {
	XB           []*big.Rat
	W            []*big.Rat
	ReducedCosts []*big.Rat
	BInvA        [][]*big.Rat
	Objective    *big.Rat
}

func linearProgrammingRunSimplex(A [][]*big.Rat, b, c []*big.Rat, basis []int, allowedEntering []bool, maxIter int) (*linearProgrammingLPResult, error) {
	if maxIter <= 0 {
		maxIter = linearProgrammingLPDefaultMaxIter
	}
	basis = append([]int(nil), basis...)
	nCols := len(c)
	// The rule of the largest coefficient can return to a basis, at a vertex where more constraints
	// meet than are needed, and would then go round for ever. From the first basis that comes back the entering
	// variable is the one with the smallest index: with the leaving rule below that is Bland's rule, which
	// never cycles. A run without a repeated basis is not touched.
	seen := map[string]bool{}
	smallestIndex := false
	for iter := 0; iter <= maxIter; iter++ {
		if !smallestIndex {
			key := linearProgrammingBasisKey(basis)
			smallestIndex = seen[key]
			seen[key] = true
		}
		diag, err := linearProgrammingBasisDiagnostics(A, b, c, basis)
		if err != nil {
			return nil, err
		}
		entering := -1
		for j := 0; j < nCols; j++ {
			if containsIntLP(basis, j) || (allowedEntering != nil && !allowedEntering[j]) {
				continue
			}
			if diag.ReducedCosts[j].Sign() < 0 && (entering < 0 || !smallestIndex && diag.ReducedCosts[j].Cmp(diag.ReducedCosts[entering]) < 0) {
				entering = j
			}
		}
		if entering < 0 {
			return &linearProgrammingLPResult{
				Status:       "optimal",
				Iterations:   iter,
				Basis:        basis,
				Solution:     linearProgrammingFullSolution(diag.XB, basis, nCols),
				Objective:    diag.Objective,
				ReducedCosts: diag.ReducedCosts,
				ShadowPrices: diag.W,
				Entering:     -1,
				Leaving:      -1,
			}, nil
		}
		leaveRow := -1
		var best *big.Rat
		for i := range basis {
			y := diag.BInvA[i][entering]
			if y.Sign() <= 0 {
				continue
			}
			ratio := new(big.Rat).Quo(diag.XB[i], y)
			if ratio.Sign() < 0 {
				continue
			}
			if leaveRow < 0 || ratio.Cmp(best) < 0 || (ratio.Cmp(best) == 0 && basis[i] < basis[leaveRow]) {
				leaveRow = i
				best = ratio
			}
		}
		if leaveRow < 0 {
			return &linearProgrammingLPResult{
				Status:       "unbounded",
				Iterations:   iter,
				Basis:        basis,
				Solution:     linearProgrammingFullSolution(diag.XB, basis, nCols),
				Objective:    diag.Objective,
				ReducedCosts: diag.ReducedCosts,
				ShadowPrices: diag.W,
				Entering:     entering,
				Leaving:      -1,
			}, nil
		}
		basis[leaveRow] = entering
	}
	return nil, fmt.Errorf("simplex iteration limit exceeded (%d)", maxIter)
}

// linearProgrammingBasisKey names a basis, whatever the order of its columns.
func linearProgrammingBasisKey(basis []int) string {
	sorted := append([]int(nil), basis...)
	sort.Ints(sorted)
	return fmt.Sprint(sorted)
}

func linearProgrammingBasisDiagnostics(A [][]*big.Rat, b, c []*big.Rat, basis []int) (*linearProgrammingBasisState, error) {
	m := len(A)
	if m == 0 {
		return nil, fmt.Errorf("empty constraint matrix")
	}
	if len(basis) != m || len(b) != m {
		return nil, fmt.Errorf("basis and rhs dimensions must match constraint rows")
	}
	n := len(A[0])
	B := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("ragged constraint matrix")
		}
		B[i] = make([]*big.Rat, m)
		for k, col := range basis {
			if col < 0 || col >= n {
				return nil, fmt.Errorf("basis column %d out of range", col+1)
			}
			B[i][k] = cloneRatLP(A[i][col])
		}
	}
	xB, err := SolveLinearSystemBigRat(B, b)
	if err != nil {
		return nil, fmt.Errorf("basis solve failed: %w", err)
	}
	cB := make([]*big.Rat, m)
	for i, col := range basis {
		cB[i] = cloneRatLP(c[col])
	}
	BT := transposeRatMatrix(B)
	w, err := SolveLinearSystemBigRat(BT, cB)
	if err != nil {
		return nil, fmt.Errorf("shadow-price solve failed: %w", err)
	}
	BInvA := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		BInvA[i] = make([]*big.Rat, n)
	}
	for j := 0; j < n; j++ {
		col := make([]*big.Rat, m)
		for i := 0; i < m; i++ {
			col[i] = cloneRatLP(A[i][j])
		}
		sol, err := SolveLinearSystemBigRat(B, col)
		if err != nil {
			return nil, fmt.Errorf("B^-1 column solve failed for x%d: %w", j+1, err)
		}
		for i := 0; i < m; i++ {
			BInvA[i][j] = sol[i]
		}
	}
	d := make([]*big.Rat, n)
	for j := 0; j < n; j++ {
		d[j] = new(big.Rat).Sub(dotRat(columnRat(A, j), w), c[j])
	}
	obj := dotRat(cB, xB)
	return &linearProgrammingBasisState{
		XB:           xB,
		W:            w,
		ReducedCosts: d,
		BInvA:        BInvA,
		Objective:    obj,
	}, nil
}

func linearProgrammingBuildSlackCanonical(A [][]*big.Rat, b, c []*big.Rat) ([][]*big.Rat, []*big.Rat, []int, error) {
	m := len(A)
	n := len(c)
	eqA := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		if b[i].Sign() < 0 {
			return nil, nil, nil, fmt.Errorf("lp_simplex_data requires b >= 0 for all-slack start; use lp_two_phase_data for mixed starts")
		}
		eqA[i] = make([]*big.Rat, n+m)
		for j := 0; j < n; j++ {
			eqA[i][j] = cloneRatLP(A[i][j])
		}
		for j := 0; j < m; j++ {
			eqA[i][n+j] = new(big.Rat)
		}
		eqA[i][n+i] = big.NewRat(1, 1)
	}
	eqC := make([]*big.Rat, n+m)
	for j := 0; j < n; j++ {
		eqC[j] = cloneRatLP(c[j])
	}
	for j := n; j < n+m; j++ {
		eqC[j] = new(big.Rat)
	}
	basis := make([]int, m)
	for i := range basis {
		basis[i] = n + i
	}
	return eqA, eqC, basis, nil
}

func linearProgrammingBuildTwoPhaseCanonical(A [][]*big.Rat, b, c []*big.Rat, senses []string) (*linearProgrammingTwoPhaseModel, error) {
	m := len(A)
	n := len(c)
	rows := cloneRatMatrixLP(A)
	rhs := cloneRatVectorLP(b)
	s := append([]string(nil), senses...)
	turned := make([]bool, m)
	for i := range rows {
		if rhs[i].Sign() < 0 {
			turned[i] = true
			for j := range rows[i] {
				rows[i][j].Neg(rows[i][j])
			}
			rhs[i].Neg(rhs[i])
			s[i] = flipLinearProgrammingSense(s[i])
		}
	}
	total := n
	for _, sense := range s {
		switch sense {
		case "<=":
			total++
		case ">=", "=":
			total += 2
		default:
			return nil, fmt.Errorf("unsupported constraint sense %q", sense)
		}
	}
	eqA := make([][]*big.Rat, m)
	for i := range eqA {
		eqA[i] = zeroRatVector(total)
		for j := 0; j < n; j++ {
			eqA[i][j] = cloneRatLP(rows[i][j])
		}
	}
	phaseI := zeroRatVector(total)
	phaseII := zeroRatVector(total)
	for j := 0; j < n; j++ {
		phaseII[j] = cloneRatLP(c[j])
	}
	basis := make([]int, m)
	artificial := map[int]bool{}
	next := n
	for i, sense := range s {
		switch sense {
		case "<=":
			eqA[i][next] = big.NewRat(1, 1)
			basis[i] = next
			next++
		case ">=":
			eqA[i][next] = big.NewRat(-1, 1)
			next++
			eqA[i][next] = big.NewRat(1, 1)
			phaseI[next] = big.NewRat(-1, 1)
			artificial[next] = true
			basis[i] = next
			next++
		case "=":
			// Add a zero-cost structural dummy plus an artificial column, keeping
			// the same column-count convention as >= rows for simpler diagnostics.
			next++
			eqA[i][next] = big.NewRat(1, 1)
			phaseI[next] = big.NewRat(-1, 1)
			artificial[next] = true
			basis[i] = next
			next++
		}
	}
	return &linearProgrammingTwoPhaseModel{A: eqA, B: rhs, PhaseI: phaseI, PhaseII: phaseII, Basis: basis, Artificial: artificial, Turned: turned}, nil
}

func linearProgrammingFormatLPResult(method string, res *linearProgrammingLPResult, originalVars int, artificial map[int]bool) string {
	fields := []string{
		"status = " + res.Status,
		"method = " + method,
		fmt.Sprintf("iterations = %d", res.Iterations),
	}
	if res.PhaseI != nil {
		fields = append(fields, "phase_I_objective = "+ratExpr(res.PhaseI))
	}
	fields = append(fields,
		"objective = "+ratExpr(res.Objective),
		"solution = "+formatRatVector(res.Solution[:minInt(originalVars, len(res.Solution))]),
		"full_solution = "+formatRatVector(res.Solution),
		"basis = "+formatLinearProgrammingBasis(res.Basis),
		"shadow_prices = "+formatRatVector(res.ShadowPrices),
		"reduced_costs = "+formatRatVector(res.ReducedCosts),
	)
	if len(artificial) > 0 {
		arts := make([]int, 0, len(artificial))
		for col := range artificial {
			arts = append(arts, col+1)
		}
		sort.Ints(arts)
		fields = append(fields, fmt.Sprintf("artificial_columns = %v", arts))
	}
	if res.Entering >= 0 {
		fields = append(fields, fmt.Sprintf("entering = x%d", res.Entering+1))
	}
	if res.Leaving >= 0 {
		fields = append(fields, fmt.Sprintf("leaving = x%d", res.Leaving+1))
	}
	return formatBlumFields(fields...)
}

func parseLinearProgrammingLPABC(matrixRaw, rhsRaw, costRaw string) ([][]*big.Rat, []*big.Rat, []*big.Rat, error) {
	A, err := parseLinearProgrammingRatMatrixLiteral(matrixRaw)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("invalid constraint matrix: %w", err)
	}
	b, err := parseLinearProgrammingRatVectorLiteral(rhsRaw)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("invalid rhs vector: %w", err)
	}
	c, err := parseLinearProgrammingRatVectorLiteral(costRaw)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("invalid cost vector: %w", err)
	}
	if len(A) == 0 || len(A[0]) == 0 {
		return nil, nil, nil, fmt.Errorf("constraint matrix must be non-empty")
	}
	if len(A) != len(b) {
		return nil, nil, nil, fmt.Errorf("A row count and b length mismatch")
	}
	for i := range A {
		if len(A[i]) != len(c) {
			return nil, nil, nil, fmt.Errorf("A row %d has %d entries, cost vector has %d", i+1, len(A[i]), len(c))
		}
	}
	return A, b, c, nil
}

func parseLinearProgrammingRatMatrixLiteral(raw string) ([][]*big.Rat, error) {
	rowsRaw, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	if len(rowsRaw) == 0 {
		return nil, fmt.Errorf("matrix must have at least one row")
	}
	rows := make([][]*big.Rat, len(rowsRaw))
	for i, rowRaw := range rowsRaw {
		row, err := parseLinearProgrammingRatVectorLiteral(rowRaw)
		if err != nil {
			return nil, fmt.Errorf("row %d: %w", i+1, err)
		}
		if i > 0 && len(row) != len(rows[0]) {
			return nil, fmt.Errorf("ragged matrix: row %d has %d entries, row 1 has %d", i+1, len(row), len(rows[0]))
		}
		rows[i] = row
	}
	return rows, nil
}

func parseLinearProgrammingRatVectorLiteral(raw string) ([]*big.Rat, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	out := make([]*big.Rat, len(items))
	for i, item := range items {
		expr, err := parseStandaloneExpr(item)
		if err != nil {
			return nil, fmt.Errorf("entry %d: %w", i+1, err)
		}
		r, ok := evalNumericRat(expr)
		if !ok {
			return nil, fmt.Errorf("entry %d is not an exact rational constant", i+1)
		}
		out[i] = r
	}
	return out, nil
}

func parseLinearProgrammingLPSenses(raw string, n int) ([]string, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	if len(items) != n {
		return nil, fmt.Errorf("senses length %d does not match b length %d", len(items), n)
	}
	out := make([]string, len(items))
	for i, item := range items {
		s := strings.Trim(strings.TrimSpace(item), `"'`)
		switch strings.ToLower(s) {
		case "<=", "le", "leq", "lte":
			out[i] = "<="
		case ">=", "ge", "geq", "gte":
			out[i] = ">="
		case "=", "eq":
			out[i] = "="
		default:
			return nil, fmt.Errorf("unsupported sense %q at position %d", item, i+1)
		}
	}
	return out, nil
}

func parseLinearProgrammingLPMaxIter(optArgs []string) (int, error) {
	if len(optArgs) == 0 {
		return linearProgrammingLPDefaultMaxIter, nil
	}
	n, err := parseStandalonePositiveInt(optArgs[0])
	if err != nil {
		return 0, fmt.Errorf("invalid max_iter: %w", err)
	}
	return n, nil
}

func flipLinearProgrammingSense(s string) string {
	switch s {
	case "<=":
		return ">="
	case ">=":
		return "<="
	default:
		return s
	}
}

func linearProgrammingFullSolution(xB []*big.Rat, basis []int, n int) []*big.Rat {
	x := zeroRatVector(n)
	for i, col := range basis {
		x[col] = cloneRatLP(xB[i])
	}
	return x
}

func zeroRatVector(n int) []*big.Rat {
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = new(big.Rat)
	}
	return out
}

func cloneRatLP(r *big.Rat) *big.Rat {
	if r == nil {
		return new(big.Rat)
	}
	return new(big.Rat).Set(r)
}

func cloneRatVectorLP(v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i := range v {
		out[i] = cloneRatLP(v[i])
	}
	return out
}

func cloneRatMatrixLP(A [][]*big.Rat) [][]*big.Rat {
	out := make([][]*big.Rat, len(A))
	for i := range A {
		out[i] = cloneRatVectorLP(A[i])
	}
	return out
}

func transposeRatMatrix(A [][]*big.Rat) [][]*big.Rat {
	if len(A) == 0 {
		return nil
	}
	out := make([][]*big.Rat, len(A[0]))
	for j := range out {
		out[j] = make([]*big.Rat, len(A))
		for i := range A {
			out[j][i] = cloneRatLP(A[i][j])
		}
	}
	return out
}

func columnRat(A [][]*big.Rat, j int) []*big.Rat {
	out := make([]*big.Rat, len(A))
	for i := range A {
		out[i] = cloneRatLP(A[i][j])
	}
	return out
}

func dotRat(a, b []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for i := range a {
		sum.Add(sum, new(big.Rat).Mul(a[i], b[i]))
	}
	return sum
}

func containsIntLP(xs []int, x int) bool {
	for _, y := range xs {
		if y == x {
			return true
		}
	}
	return false
}

func indexOfIntLP(xs []int, x int) int {
	for i, y := range xs {
		if y == x {
			return i
		}
	}
	return -1
}

func formatLinearProgrammingBasis(basis []int) string {
	parts := make([]string, len(basis))
	for i, col := range basis {
		parts[i] = fmt.Sprintf("x%d", col+1)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func linearProgrammingMatVec(A [][]*big.Rat, x []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(A))
	for i := range A {
		out[i] = dotRat(A[i], x)
	}
	return out
}

func linearProgrammingTransposeMatVec(A [][]*big.Rat, w []*big.Rat) []*big.Rat {
	if len(A) == 0 {
		return nil
	}
	out := make([]*big.Rat, len(A[0]))
	for j := range out {
		out[j] = new(big.Rat)
		for i := range A {
			out[j].Add(out[j], new(big.Rat).Mul(A[i][j], w[i]))
		}
	}
	return out
}

func linearProgrammingAllNonnegative(v []*big.Rat) bool {
	for _, x := range v {
		if x.Sign() < 0 {
			return false
		}
	}
	return true
}

func linearProgrammingAllZero(v []*big.Rat) bool {
	for _, x := range v {
		if x.Sign() != 0 {
			return false
		}
	}
	return true
}

func linearProgrammingFormatLinearForm(coeffs []*big.Rat, prefix string) string {
	parts := make([]string, 0, len(coeffs))
	one := big.NewRat(1, 1)
	negOne := big.NewRat(-1, 1)
	for i, coeff := range coeffs {
		if coeff.Sign() == 0 {
			continue
		}
		name := fmt.Sprintf("%s%d", prefix, i+1)
		term := name
		switch coeff.Cmp(one) {
		case 0:
			term = name
		default:
			if coeff.Cmp(negOne) == 0 {
				term = "-" + name
			} else {
				term = ratExpr(coeff) + "*" + name
			}
		}
		if len(parts) == 0 {
			parts = append(parts, term)
			continue
		}
		if strings.HasPrefix(term, "-") {
			parts = append(parts, "- "+strings.TrimPrefix(term, "-"))
		} else {
			parts = append(parts, "+ "+term)
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " ")
}

func linearProgrammingFeasibilityDeltaRange(xB, direction []*big.Rat) (*big.Rat, *big.Rat) {
	var lower, upper *big.Rat
	for i, v := range direction {
		if v.Sign() == 0 {
			continue
		}
		theta := new(big.Rat).Neg(xB[i])
		theta.Quo(theta, v)
		if v.Sign() > 0 {
			lower = linearProgrammingMaxRatPtr(lower, theta)
		} else {
			upper = linearProgrammingMinRatPtr(upper, theta)
		}
	}
	return lower, upper
}

func linearProgrammingReducedCostDeltaRange(reducedCosts, rho []*big.Rat, basis []int) (*big.Rat, *big.Rat) {
	var lower, upper *big.Rat
	for k, r := range rho {
		if containsIntLP(basis, k) || r.Sign() == 0 {
			continue
		}
		theta := new(big.Rat).Neg(reducedCosts[k])
		theta.Quo(theta, r)
		if r.Sign() > 0 {
			lower = linearProgrammingMaxRatPtr(lower, theta)
		} else {
			upper = linearProgrammingMinRatPtr(upper, theta)
		}
	}
	return lower, upper
}

func linearProgrammingMaxRatPtr(cur, candidate *big.Rat) *big.Rat {
	if cur == nil || candidate.Cmp(cur) > 0 {
		return cloneRatLP(candidate)
	}
	return cur
}

func linearProgrammingMinRatPtr(cur, candidate *big.Rat) *big.Rat {
	if cur == nil || candidate.Cmp(cur) < 0 {
		return cloneRatLP(candidate)
	}
	return cur
}

func linearProgrammingFormatRange(lower, upper *big.Rat) string {
	lowerText := "-inf"
	if lower != nil {
		lowerText = ratExpr(lower)
	}
	upperText := "inf"
	if upper != nil {
		upperText = ratExpr(upper)
	}
	return "[" + lowerText + ", " + upperText + "]"
}

func linearProgrammingFormatShiftedRange(center, lower, upper *big.Rat) string {
	var lo, hi *big.Rat
	if lower != nil {
		lo = new(big.Rat).Add(center, lower)
	}
	if upper != nil {
		hi = new(big.Rat).Add(center, upper)
	}
	return linearProgrammingFormatRange(lo, hi)
}

func linearProgrammingRatioTest(diag *linearProgrammingBasisState, basis []int, entering int) (int, []*big.Rat) {
	leaveRow := -1
	ratios := make([]*big.Rat, len(basis))
	for i := range basis {
		y := diag.BInvA[i][entering]
		if y.Sign() <= 0 {
			continue
		}
		ratio := new(big.Rat).Quo(diag.XB[i], y)
		if ratio.Sign() < 0 {
			continue
		}
		ratios[i] = ratio
		if leaveRow < 0 || ratio.Cmp(ratios[leaveRow]) < 0 || (ratio.Cmp(ratios[leaveRow]) == 0 && basis[i] < basis[leaveRow]) {
			leaveRow = i
		}
	}
	return leaveRow, ratios
}

func linearProgrammingFormatRatioTest(basis []int, ratios []*big.Rat) string {
	parts := make([]string, len(basis))
	for i, col := range basis {
		if ratios[i] == nil {
			parts[i] = fmt.Sprintf("x%d: inf", col+1)
			continue
		}
		parts[i] = fmt.Sprintf("x%d: %s", col+1, ratExpr(ratios[i]))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func ratFloorLP(r *big.Rat) *big.Int {
	q := new(big.Int).Quo(r.Num(), r.Denom())
	if r.Sign() < 0 && new(big.Int).Rem(r.Num(), r.Denom()).Sign() != 0 {
		q.Sub(q, big.NewInt(1))
	}
	return q
}

func ratCeilLP(r *big.Rat) *big.Int {
	f := ratFloorLP(r)
	if new(big.Rat).SetInt(f).Cmp(r) == 0 {
		return f
	}
	return new(big.Int).Add(f, big.NewInt(1))
}

func isRatIntegerLP(r *big.Rat) bool {
	return r != nil && r.IsInt()
}

type linearProgrammingIPBBResult struct {
	Status        string
	Nodes         int
	BestSolution  []*big.Rat
	BestObjective *big.Rat
	// Ray is set only for Status "unbounded": BestSolution + t*Ray is feasible
	// and integral on the integer indices for every t in N.
	Ray []*big.Rat
}

type linearProgrammingIPNode struct {
	A [][]*big.Rat
	B []*big.Rat
	// relaxation and relaxationErr cache the node's LP relaxation once solved
	// (nil, nil: not solved yet).
	relaxation    *linearProgrammingLPResult
	relaxationErr error
}

func linearProgrammingBranchAndBound(A [][]*big.Rat, b, c []*big.Rat, intIndices []int, maxNodes int) (*linearProgrammingIPBBResult, error) {
	nodes := []linearProgrammingIPNode{{A: cloneRatMatrixLP(A), B: cloneRatVectorLP(b)}}
	var bestSol []*big.Rat
	var bestObj *big.Rat
	explored := 0
	undecided := false
	for len(nodes) > 0 {
		if explored >= maxNodes {
			status := "node_limit"
			if bestSol != nil {
				status = "node_limit_with_incumbent"
			}
			return &linearProgrammingIPBBResult{Status: status, Nodes: explored, BestSolution: bestSol, BestObjective: bestObj}, nil
		}
		node := nodes[0]
		nodes = nodes[1:]
		explored++
		lp, err := node.relaxation, node.relaxationErr
		if lp == nil && err == nil {
			lp, err = linearProgrammingSolveRelaxationLE(node.A, node.B, c)
		}
		if err != nil {
			return nil, err
		}
		switch lp.Status {
		case "optimal":
		case "infeasible":
			continue
		case "unbounded":
			// Dropping this node would turn an unbounded program into "infeasible".
			point, ray, nodeInfeasible, used, err := linearProgrammingCertifyUnboundedNode(node, c, intIndices, maxNodes-explored)
			explored += used
			if err != nil {
				return nil, err
			}
			if ray != nil {
				return &linearProgrammingIPBBResult{Status: "unbounded", Nodes: explored, BestSolution: point, Ray: ray}, nil
			}
			if !nodeInfeasible {
				undecided = true
			}
			continue
		default:
			return nil, fmt.Errorf("unexpected LP relaxation status %q", lp.Status)
		}
		if bestObj != nil && lp.Objective.Cmp(bestObj) <= 0 {
			continue
		}
		branchVar := -1
		for _, idx := range intIndices {
			if !isRatIntegerLP(lp.Solution[idx]) && (branchVar < 0 || new(big.Rat).Abs(c[idx]).Cmp(new(big.Rat).Abs(c[branchVar])) > 0) {
				branchVar = idx
			}
		}
		if branchVar < 0 {
			bestSol = cloneRatVectorLP(lp.Solution[:len(c)])
			bestObj = cloneRatLP(lp.Objective)
			continue
		}
		floor := ratFloorLP(lp.Solution[branchVar])
		ceil := ratCeilLP(lp.Solution[branchVar])
		leftA, leftB := linearProgrammingAppendBoundLE(node.A, node.B, branchVar, big.NewRat(1, 1), new(big.Rat).SetInt(floor), len(c))
		rightA, rightB := linearProgrammingAppendBoundLE(node.A, node.B, branchVar, big.NewRat(-1, 1), new(big.Rat).Neg(new(big.Rat).SetInt(ceil)), len(c))
		nodes = append(nodes, linearProgrammingNewIPNode(leftA, leftB, c), linearProgrammingNewIPNode(rightA, rightB, c))
		sort.SliceStable(nodes, func(i, j int) bool {
			oi, ei := linearProgrammingRelaxationObjectiveNoError(nodes[i])
			oj, ej := linearProgrammingRelaxationObjectiveNoError(nodes[j])
			if ei != nil && ej != nil {
				return false
			}
			if ei != nil {
				return false
			}
			if ej != nil {
				return true
			}
			return oi.Cmp(oj) > 0
		})
	}
	status := "infeasible"
	if bestSol != nil {
		status = "optimal"
	}
	if undecided {
		// Some unbounded node was neither shown integer-infeasible nor given an
		// integer point within the budget, so the program may be unbounded.
		status = "node_limit"
		if bestSol != nil {
			status = "node_limit_with_incumbent"
		}
	}
	return &linearProgrammingIPBBResult{Status: status, Nodes: explored, BestSolution: bestSol, BestObjective: bestObj}, nil
}

// linearProgrammingCertifyUnboundedNode decides a node whose LP relaxation is
// unbounded: its integer program is then infeasible or unbounded. Unboundedness
// is certified by an integer-feasible point x and an integral recession ray D
// (D >= 0, A*D <= 0, c.D > 0): every x + t*D with t in N is feasible, integral on
// the integer indices, and has objective c.x + t*(c.D). Both are verified
// exactly. With ray == nil, nodeInfeasible reports a proof that the node has no
// integer point; otherwise the node is undecided within the budget.
func linearProgrammingCertifyUnboundedNode(node linearProgrammingIPNode, c []*big.Rat, intIndices []int, budget int) (point, ray []*big.Rat, nodeInfeasible bool, used int, err error) {
	// A zero objective keeps every relaxation of this search bounded.
	feasible, err := linearProgrammingBranchAndBound(node.A, node.B, zeroRatVector(len(c)), intIndices, budget)
	if err != nil {
		return nil, nil, false, 0, err
	}
	switch feasible.Status {
	case "infeasible":
		return nil, nil, true, feasible.Nodes, nil
	case "optimal":
	default:
		return nil, nil, false, feasible.Nodes, nil
	}
	ray, err = linearProgrammingIntegralRecessionRay(node, c)
	if err != nil || ray == nil {
		return nil, nil, false, feasible.Nodes, err
	}
	if !linearProgrammingUnboundedCertificateHolds(node, c, intIndices, feasible.BestSolution, ray) {
		return nil, nil, false, feasible.Nodes, fmt.Errorf("unbounded integer-program certificate failed exact verification")
	}
	return feasible.BestSolution, ray, false, feasible.Nodes, nil
}

// linearProgrammingIntegralRecessionRay solves max c.d s.t. A*d <= 0, c.d <= 1,
// d >= 0, and scales a positive optimum to an integral ray.
func linearProgrammingIntegralRecessionRay(node linearProgrammingIPNode, c []*big.Rat) ([]*big.Rat, error) {
	rayA := append(cloneRatMatrixLP(node.A), cloneRatVectorLP(c))
	rayB := append(zeroRatVector(len(node.B)), big.NewRat(1, 1))
	lp, err := linearProgrammingSolveRelaxationLE(rayA, rayB, c)
	if err != nil {
		return nil, err
	}
	if lp.Status != "optimal" || lp.Objective.Sign() <= 0 {
		return nil, nil
	}
	direction := lp.Solution[:len(c)]
	scale := big.NewInt(1)
	for _, v := range direction {
		g := new(big.Int).GCD(nil, nil, scale, v.Denom())
		scale.Mul(scale, new(big.Int).Quo(v.Denom(), g))
	}
	scaleRat := new(big.Rat).SetInt(scale)
	ray := make([]*big.Rat, len(direction))
	for i, v := range direction {
		ray[i] = new(big.Rat).Mul(v, scaleRat)
	}
	return ray, nil
}

func linearProgrammingUnboundedCertificateHolds(node linearProgrammingIPNode, c []*big.Rat, intIndices []int, point, ray []*big.Rat) bool {
	if len(point) != len(c) || len(ray) != len(c) {
		return false
	}
	for i, row := range node.A {
		if dotRat(row, point).Cmp(node.B[i]) > 0 || dotRat(row, ray).Sign() > 0 {
			return false
		}
	}
	for j := range c {
		if point[j].Sign() < 0 || ray[j].Sign() < 0 || !ray[j].IsInt() {
			return false
		}
	}
	for _, idx := range intIndices {
		if !point[idx].IsInt() {
			return false
		}
	}
	return dotRat(c, ray).Sign() > 0
}

// linearProgrammingNewIPNode solves a node's relaxation once, when the node is
// queued, so ordering the queue reads the cached result instead of re-solving
// an exact LP on every comparison. A solve error is kept and returned when the
// node is popped, as before.
func linearProgrammingNewIPNode(A [][]*big.Rat, b, c []*big.Rat) linearProgrammingIPNode {
	lp, err := linearProgrammingSolveRelaxationLE(A, b, c)
	return linearProgrammingIPNode{A: A, B: b, relaxation: lp, relaxationErr: err}
}

func linearProgrammingRelaxationObjectiveNoError(node linearProgrammingIPNode) (*big.Rat, error) {
	if node.relaxationErr != nil {
		return nil, node.relaxationErr
	}
	if node.relaxation == nil || node.relaxation.Status != "optimal" {
		return new(big.Rat).SetInt64(-1 << 30), nil
	}
	return node.relaxation.Objective, nil
}

func linearProgrammingSolveRelaxationLE(A [][]*big.Rat, b, c []*big.Rat) (*linearProgrammingLPResult, error) {
	senses := make([]string, len(b))
	for i := range senses {
		senses[i] = "<="
	}
	model, err := linearProgrammingBuildTwoPhaseCanonical(A, b, c, senses)
	if err != nil {
		return nil, err
	}
	return linearProgrammingSolveTwoPhase(model, linearProgrammingLPDefaultMaxIter)
}

func linearProgrammingAppendBoundLE(A [][]*big.Rat, b []*big.Rat, idx int, coeff, rhs *big.Rat, n int) ([][]*big.Rat, []*big.Rat) {
	outA := cloneRatMatrixLP(A)
	outB := cloneRatVectorLP(b)
	// coeff*x_idx <= rhs on top of an existing row coeff*x_idx <= b_i is the row
	// coeff*x_idx <= min(b_i, rhs): tighten it in place. The node's feasible set
	// is unchanged, but the exact relaxations no longer grow by a row per level
	// of a long branching chain.
	for i, existing := range outA {
		if linearProgrammingIsSingleVariableRow(existing, idx, coeff) {
			if rhs.Cmp(outB[i]) < 0 {
				outB[i] = cloneRatLP(rhs)
			}
			return outA, outB
		}
	}
	row := zeroRatVector(n)
	row[idx] = cloneRatLP(coeff)
	outA = append(outA, row)
	outB = append(outB, cloneRatLP(rhs))
	return outA, outB
}

// linearProgrammingIsSingleVariableRow reports whether row is coeff*e_idx.
func linearProgrammingIsSingleVariableRow(row []*big.Rat, idx int, coeff *big.Rat) bool {
	if idx >= len(row) || row[idx].Cmp(coeff) != 0 {
		return false
	}
	for j, v := range row {
		if j != idx && v.Sign() != 0 {
			return false
		}
	}
	return true
}

func parseLinearProgrammingIndexList(raw string, n int) ([]int, error) {
	vals, err := parseLinearProgrammingRatVectorLiteral(raw)
	if err != nil {
		return nil, err
	}
	out := make([]int, len(vals))
	seen := map[int]bool{}
	for i, r := range vals {
		if !r.IsInt() {
			return nil, fmt.Errorf("index %d is not an integer", i+1)
		}
		v := int(r.Num().Int64())
		if v < 1 || v > n {
			return nil, fmt.Errorf("index %d out of range 1..%d", v, n)
		}
		if seen[v-1] {
			return nil, fmt.Errorf("duplicate index %d", v)
		}
		seen[v-1] = true
		out[i] = v - 1
	}
	return out, nil
}

func parseLinearProgrammingMaybeScalarRatVector(raw string, n int) ([]*big.Rat, error) {
	if strings.HasPrefix(strings.TrimSpace(raw), "[") {
		v, err := parseLinearProgrammingRatVectorLiteral(raw)
		if err != nil {
			return nil, err
		}
		if len(v) != n {
			return nil, fmt.Errorf("vector length %d does not match required length %d", len(v), n)
		}
		return v, nil
	}
	expr, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	r, ok := evalNumericRat(expr)
	if !ok {
		return nil, fmt.Errorf("M must be an exact rational scalar or vector")
	}
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = cloneRatLP(r)
	}
	return out, nil
}

func normalizeLinearProgrammingCardinalityMode(raw string) string {
	mode := strings.ToLower(strings.Trim(strings.TrimSpace(raw), `"'`))
	switch mode {
	case "atleast", "at_least", "min", "minimum":
		return "at_least"
	case "exact", "exactly", "eq":
		return "exactly"
	case "atmost", "at_most", "max", "maximum":
		return "at_most"
	default:
		return mode
	}
}

func linearProgrammingExactTSPTour(D [][]*big.Rat) ([]int, *big.Rat) {
	n := len(D)
	perm := make([]int, n-1)
	for i := range perm {
		perm[i] = i + 1
	}
	var best []int
	var bestCost *big.Rat
	var visit func(int)
	visit = func(k int) {
		if k == len(perm) {
			tour := append([]int{0}, perm...)
			cost := new(big.Rat)
			prev := 0
			for _, city := range perm {
				cost.Add(cost, D[prev][city])
				prev = city
			}
			cost.Add(cost, D[prev][0])
			if bestCost == nil || cost.Cmp(bestCost) < 0 {
				bestCost = cost
				best = append([]int(nil), tour...)
				best = append(best, 0)
			}
			return
		}
		for i := k; i < len(perm); i++ {
			perm[k], perm[i] = perm[i], perm[k]
			visit(k + 1)
			perm[k], perm[i] = perm[i], perm[k]
		}
	}
	visit(0)
	for i := range best {
		best[i]++
	}
	return best, bestCost
}
