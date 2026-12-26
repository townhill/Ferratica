package polynomial

import (
	"math/big"
	"math/rand"
	"strings"
	"testing"
)

func TestLinearProgrammingLPSimplexData(t *testing.T) {
	out, err := LPSimplexDataString("[[2,3],[16/3,4],[2/3,2]]", "[30,64,16]", "[120,150]", 8)
	if err != nil {
		t.Fatalf("LPSimplexDataString returned error: %v", err)
	}
	for _, want := range []string{
		"status = optimal",
		"objective = 1680",
		"solution = [9, 4]",
		"shadow_prices = [40, 15/2, 0]",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("simplex output missing %q:\n%s", want, out)
		}
	}
}

func TestLinearProgrammingLPBasisData(t *testing.T) {
	out, err := LPBasisDataString("[[2,3],[16/3,4],[2/3,2]]", "[30,64,16]", "[120,150]", "[3,4,5]", 8)
	if err != nil {
		t.Fatalf("LPBasisDataString returned error: %v", err)
	}
	for _, want := range []string{
		"status = pivot_available",
		"basis = [x3, x4, x5]",
		"basic_values = [30, 64, 16]",
		"reduced_costs = [-120, -150, 0, 0, 0]",
		"entering = x2",
		"ratio_test = [x3: 10, x4: 16, x5: 8]",
		"leaving = x5",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("basis output missing %q:\n%s", want, out)
		}
	}
}

func TestLinearProgrammingLPTwoPhaseData(t *testing.T) {
	out, err := LPTwoPhaseDataString("[[1],[1]]", "[1,3]", "[1]", "[le,ge]", 8)
	if err != nil {
		t.Fatalf("LPTwoPhaseDataString returned error: %v", err)
	}
	for _, want := range []string{
		"status = infeasible",
		"phase_I_objective = -2",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("two-phase infeasible output missing %q:\n%s", want, out)
		}
	}

	out, err = LPTwoPhaseDataString("[[1],[1]]", "[3,1]", "[1]", "[le,ge]", 8)
	if err != nil {
		t.Fatalf("LPTwoPhaseDataString feasible returned error: %v", err)
	}
	for _, want := range []string{
		"status = optimal",
		"phase_I_objective = 0",
		"objective = 3",
		"solution = [3]",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("two-phase feasible output missing %q:\n%s", want, out)
		}
	}
}

func TestLinearProgrammingLPDualityAndSensitivityData(t *testing.T) {
	A := "[[2,3],[16/3,4],[2/3,2]]"
	b := "[30,64,16]"
	c := "[120,150]"
	basis := "[1,2,5]"

	dual, err := LPDualDataString(A, b, c, 8)
	if err != nil {
		t.Fatalf("LPDualDataString returned error: %v", err)
	}
	for _, want := range []string{
		"dual = minimize b^T*w subject to A^T*w >= c, w >= 0",
		"dual_constraint_1 = 2*w1 + 16/3*w2 + 2/3*w3 >= 120",
		"shadow_price_solution = [40, 15/2, 0]",
	} {
		if !strings.Contains(dual, want) {
			t.Fatalf("dual output missing %q:\n%s", want, dual)
		}
	}

	cert, err := LPComplementarySlacknessDataString(A, b, c, "[9,4]", "[40,15/2,0]", 8)
	if err != nil {
		t.Fatalf("LPComplementarySlacknessDataString returned error: %v", err)
	}
	for _, want := range []string{
		"status = optimal_certificate",
		"primal_slack = [0, 0, 2]",
		"dual_slack = [0, 0]",
		"duality_gap = 0",
	} {
		if !strings.Contains(cert, want) {
			t.Fatalf("complementary slackness output missing %q:\n%s", want, cert)
		}
	}

	rhs, err := LPRHSRangeDataString(A, b, c, basis, "1", 8)
	if err != nil {
		t.Fatalf("LPRHSRangeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"shadow_price = 40",
		"basis_change_vector = [-1/2, 2/3, -1]",
		"delta_range = [-6, 2]",
		"b_range = [24, 32]",
	} {
		if !strings.Contains(rhs, want) {
			t.Fatalf("rhs range output missing %q:\n%s", want, rhs)
		}
	}

	cost, err := LPCostRangeDataString(A, b, c, basis, "2", 8)
	if err != nil {
		t.Fatalf("LPCostRangeDataString returned error: %v", err)
	}
	for _, want := range []string{
		"case = basic",
		"delta_range = [-60, 30]",
		"c_range = [90, 180]",
		"objective_change = delta*4",
	} {
		if !strings.Contains(cost, want) {
			t.Fatalf("cost range output missing %q:\n%s", want, cost)
		}
	}
}

func TestLinearProgrammingIntegerProgrammingAndModelHelpers(t *testing.T) {
	ip, err := IPBranchBoundDataString("[[10,19],[20,7]]", "[190,140]", "[100,40]", "[1,2]", 8, "64")
	if err != nil {
		t.Fatalf("IPBranchBoundDataString returned error: %v", err)
	}
	for _, want := range []string{"status = optimal", "objective = 700", "solution = [5, 5]"} {
		if !strings.Contains(ip, want) {
			t.Fatalf("branch-and-bound output missing %q:\n%s", want, ip)
		}
	}

	eitherOr, err := EitherOrModelDataString("[[1,0],[0,1]]", "[0,0]", "1", "at_least", 8, "[10,20]")
	if err != nil {
		t.Fatalf("EitherOrModelDataString returned error: %v", err)
	}
	if !strings.Contains(eitherOr, "cardinality = y1 + ... + y2 <= 1") {
		t.Fatalf("either/or cardinality missing:\n%s", eitherOr)
	}

	piecewise, err := PiecewiseLinearModelDataString("[[0,4],[5,7]]", "[100,85]", "[0,0]", "integer", 8)
	if err != nil {
		t.Fatalf("PiecewiseLinearModelDataString returned error: %v", err)
	}
	if !strings.Contains(piecewise, "u = 100*x1 + 0*y1 + 85*x2 + 0*y2") {
		t.Fatalf("piecewise formulation missing objective expression:\n%s", piecewise)
	}

	goal, err := GoalProgrammingDataString("[[12,15],[2,8]]", "[50,18]", "[2,3]", "[0,1]", 8)
	if err != nil {
		t.Fatalf("GoalProgrammingDataString returned error: %v", err)
	}
	if !strings.Contains(goal, "minimize = 2*u1_minus + 0*u1_plus + 3*u2_minus + 1*u2_plus") {
		t.Fatalf("goal programming objective missing:\n%s", goal)
	}

	tsp, err := TSPMTZModelDataString("[[0,2,3],[2,0,1],[3,1,0]]", 8)
	if err != nil {
		t.Fatalf("TSPMTZModelDataString returned error: %v", err)
	}
	for _, want := range []string{"route_variables = 6", "exact_tour = [1 2 3 1]", "exact_cost = 6"} {
		if !strings.Contains(tsp, want) {
			t.Fatalf("tsp output missing %q:\n%s", want, tsp)
		}
	}
}

func TestIPBranchBoundUnboundedRelaxations(t *testing.T) {
	cases := []struct {
		name, A, b, c, ints string
		want                []string
	}{
		// max x s.t. -x <= 0: the relaxation is unbounded and 0 is an integer point.
		{"ray x", "[[-1]]", "[0]", "[1]", "[1]", []string{"status = unbounded", "feasible_point = [0]", "unbounded_ray = [1]"}},
		{"ray x+y", "[[1,-1]]", "[1/2]", "[1,1]", "[1,2]", []string{"status = unbounded"}},
		// Mixed: y continuous and unbounded, x forced to 1/2, so no integer x.
		{"no integer point", "[[2,0],[-2,0]]", "[1,-1]", "[0,1]", "[1]", []string{"status = infeasible"}},
		// Unbounded relaxation on x - y = 1/2, which has no integer point; branch
		// and bound cannot prove that, so the answer is "node_limit", never
		// "infeasible" by default.
		{"undecided", "[[1,-1],[-1,1]]", "[1/2,-1/2]", "[1,1]", "[1,2]", []string{"status = node_limit"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out, err := IPBranchBoundDataString(tc.A, tc.b, tc.c, tc.ints, 8, "32")
			if err != nil {
				t.Fatalf("IPBranchBoundDataString error: %v", err)
			}
			for _, w := range tc.want {
				if !strings.Contains(out, w) {
					t.Fatalf("output missing %q:\n%s", w, out)
				}
			}
		})
	}
}

// TestLinearProgrammingShadowPriceSigns: a condition with a negative right-hand side is turned
// round for phase I, and its price must still be that of the condition as it was given.
func TestLinearProgrammingShadowPriceSigns(t *testing.T) {
	twoPhase := []struct{ A, b, c, senses, prices string }{
		{"[[1,1],[-1,0]]", "[4,-1]", "[1,2]", "[le,le]", "[2, 1]"},
		{"[[-1]]", "[-1]", "[-1]", "[eq]", "[1]"},
		{"[[2,3,3,2,2],[6,5,4,1,4],[-3,-2,-3,-4,0],[-1,-1,0,-1,0]]", "[10,30,-5,-10]",
			"[-5,7,-7,-5,-6]", "[ge,ge,ge,ge]", "[0, -3/2, -29/4, 0]"},
	}
	for _, tc := range twoPhase {
		out, err := LPTwoPhaseDataString(tc.A, tc.b, tc.c, tc.senses, 8)
		if err != nil {
			t.Fatal(err)
		}
		if want := "  shadow_prices = " + tc.prices; !strings.Contains(out, want) {
			t.Errorf("lp_two_phase_data(%s, %s, %s, %s): missing %q:\n%s", tc.A, tc.b, tc.c, tc.senses, want, out)
		}
	}
	dual := []struct{ A, b, c, prices, value string }{
		{"[[1,1],[-1,0]]", "[4,-1]", "[1,2]", "[2, 1]", "7"},
		{"[[-1]]", "[-1]", "[-1]", "[1]", "-1"},
	}
	for _, tc := range dual {
		out, err := LPDualDataString(tc.A, tc.b, tc.c, 8)
		if err != nil {
			t.Fatal(err)
		}
		for _, want := range []string{
			"  primal_objective = " + tc.value + ",",
			"  shadow_price_solution = " + tc.prices + ",",
			"  dual_objective_at_shadow_prices = " + tc.value + "\n",
		} {
			if !strings.Contains(out, want) {
				t.Errorf("lp_dual_data(%s, %s, %s): missing %q:\n%s", tc.A, tc.b, tc.c, want, out)
			}
		}
	}
}

// TestLinearProgrammingShadowPricesAreDualOptimal checks the prices of random programs by what
// they mean, without the simplex tables: b^T*w is the objective, w_i has the sign of its
// condition, and A^T*w >= c. By weak duality these three together prove w optimal for the dual.
func TestLinearProgrammingShadowPricesAreDualOptimal(t *testing.T) {
	rng := rand.New(rand.NewSource(21))
	names := []string{"<=", ">=", "="}
	optimal, turned := 0, map[string]int{}
	for trial := 0; trial < 600; trial++ {
		m, n := 1+rng.Intn(4), 1+rng.Intn(4)
		small := func(span int) *big.Rat { return big.NewRat(int64(rng.Intn(2*span+1)-span), int64(1+rng.Intn(2))) }
		A := make([][]*big.Rat, m)
		b, senses := make([]*big.Rat, m), make([]string, m)
		for i := range A {
			A[i] = make([]*big.Rat, n)
			for j := range A[i] {
				A[i][j] = small(4)
			}
			b[i], senses[i] = small(9), names[rng.Intn(3)]
		}
		c := make([]*big.Rat, n)
		for j := range c {
			c[j] = small(5)
		}
		model, err := linearProgrammingBuildTwoPhaseCanonical(A, b, c, senses)
		if err != nil {
			t.Fatal(err)
		}
		res, err := linearProgrammingSolveTwoPhase(model, linearProgrammingLPDefaultMaxIter)
		if err != nil {
			t.Fatalf("A=%v b=%v c=%v %v: %v", A, b, c, senses, err)
		}
		if res.Status != "optimal" {
			continue
		}
		optimal++
		w := res.ShadowPrices
		bad := dotRat(b, w).Cmp(res.Objective) != 0
		for i, s := range senses {
			if b[i].Sign() < 0 && w[i].Sign() != 0 {
				turned[s]++
			}
			bad = bad || s == "<=" && w[i].Sign() < 0 || s == ">=" && w[i].Sign() > 0
		}
		for j, v := range linearProgrammingTransposeMatVec(A, w) {
			bad = bad || v.Cmp(c[j]) < 0
		}
		if bad {
			t.Fatalf("A=%v b=%v c=%v %v: objective %v, prices %v", A, b, c, senses, res.Objective, w)
		}
	}
	// The programs must reach the case in question often enough for each kind of condition.
	if optimal < 100 || turned["<="] < 10 || turned[">="] < 10 || turned["="] < 10 {
		t.Fatalf("too few cases: %d optimal, binding with a negative right-hand side %v", optimal, turned)
	}
}

// The example of Beale: with the rule of the largest coefficient the simplex method returns to its first basis after six steps, and
// would go round for ever (Nocedal and Wright, Numerical Optimization, 2nd ed., pp. 381-382, on cycling).
func TestLinearProgrammingDoesNotCycle(t *testing.T) {
	got, err := LPSimplexDataString("[[1/4,-60,-1/25,9],[1/2,-90,-1/50,3],[0,0,1,0]]", "[0,0,1]", "[3/4,-150,1/50,-6]", 6)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(got, "objective = 1/20") {
		t.Errorf("the largest value is 1/20:\n%s", got)
	}
}
