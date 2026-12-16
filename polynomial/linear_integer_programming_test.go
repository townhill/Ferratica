package polynomial

import (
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
