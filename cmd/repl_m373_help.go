package cmd

func init() {
	entries := []replCommandHelpEntry{
		{Name: "root_condition_data", Usage: "root_condition_data(f, alpha[, var])", Description: "M373 scalar root conditioning diagnostic", Example: "root_condition_data(x^2-2, 1.41421356237)", Topic: "roots"},
		{Name: "expression_condition_data", Usage: "expression_condition_data(f, x0[, var])", Description: "M373 expression-evaluation absolute/relative condition numbers", Example: "expression_condition_data(x^2, 10)", Topic: "roots"},
		{Name: "linear_residual_bound_data", Usage: "linear_residual_bound_data(A, b, xhat[, tol[, N]])", Description: "M373 linear-system residual and condition-number error bound", Example: "linear_residual_bound_data([[2,0],[0,1]],[2,1],[1,1])", Topic: "linear"},
		{Name: "p_figure_round_data", Usage: "p_figure_round_data(x, p[, exact])", Description: "M373 p-figure arithmetic rounding and error diagnostic", Example: "p_figure_round_data(123.456, 4)", Topic: "linear"},
		{Name: "induced_instability_data", Usage: "induced_instability_data(f, x0, dx[, var])", Description: "M373 perturbation-amplification experiment for induced instability", Example: "induced_instability_data(1/(x-1), 1.01, 0.001)", Topic: "roots"},
		{Name: "nonlinear_jacobian_data", Usage: "nonlinear_jacobian_data(F, vars, point)", Description: "M373 nonlinear-system Jacobian and row-sum norm diagnostic", Example: "nonlinear_jacobian_data([x/2+y/4,y/3],[x,y],[0,0])", Topic: "nonlinear"},
		{Name: "nonlinear_contraction_box_data", Usage: "nonlinear_contraction_box_data(G, vars, box)", Description: "M373 contraction certificate for supported affine fixed-point systems on boxes", Example: "nonlinear_contraction_box_data([x/2+y/4,y/3],[x,y],[[0,1],[0,1]])", Topic: "nonlinear"},
		{Name: "add_nx_system_iteration", Usage: "add_nx_system_iteration(F, vars, x0, N[, tol[, max_iter]])", Description: "M373 add-Nx nonlinear-system iteration transcript", Example: "add_nx_system_iteration([x^2-2],[x],[1],[[-1/2]],1e-6,5)", Topic: "nonlinear"},
		{Name: "nonlinear_stopping_data", Usage: "nonlinear_stopping_data(prev, curr, residual, L)", Description: "M373 contraction-based nonlinear-system stopping bound", Example: "nonlinear_stopping_data([0,0],[0.1,0.05],[0.01,0.02],0.5)", Topic: "nonlinear"},
		{Name: "vector_norm_data", Usage: "vector_norm_data(v[, norm])", Description: "M373 vector norm diagnostic for 1, 2, and infinity norms", Example: "vector_norm_data([1,-2,3], inf)", Topic: "linear"},
		{Name: "matrix_norm_data", Usage: "matrix_norm_data(A[, norm])", Description: "M373 induced matrix norm diagnostic", Example: "matrix_norm_data([[1,-2],[3,4]], inf)", Topic: "linear"},
		{Name: "linear_iteration_matrix_data", Usage: "linear_iteration_matrix_data(A, method[, omega])", Description: "M373 Jacobi/Gauss-Seidel/SOR iteration matrix diagnostic", Example: "linear_iteration_matrix_data([[4,1],[2,3]], jacobi)", Topic: "linear"},
		{Name: "diagonal_dominance_data", Usage: "diagonal_dominance_data(A)", Description: "M373 strict diagonal-dominance convergence criterion", Example: "diagonal_dominance_data([[4,1],[2,3]])", Topic: "linear"},
		{Name: "linear_iteration_convergence_data", Usage: "linear_iteration_convergence_data(G[, norm])", Description: "M373 sufficient convergence certificate from a matrix norm", Example: "linear_iteration_convergence_data([[0,0.25],[0.666667,0]], inf)", Topic: "linear"},
		{Name: "linear_iteration_stopping_data", Usage: "linear_iteration_stopping_data(prev, curr, lambda)", Description: "M373 displacement-ratio stopping bound for linear iterations", Example: "linear_iteration_stopping_data([0,0],[0.1,0.05],0.5)", Topic: "linear"},
		{Name: "lp_simplex_data", Usage: "lp_simplex_data(A, b, c[, max_iter])", Description: "Exact rational simplex diagnostic for max Ax<=b, x>=0", Example: "lp_simplex_data([[2,3],[1,1]],[30,12],[120,150])", Topic: "linear"},
		{Name: "lp_basis_data", Usage: "lp_basis_data(A, b, c, basis)", Description: "Slack-canonical simplex basis, reduced-cost, and ratio-test diagnostic", Example: "lp_basis_data([[2,3],[16/3,4],[2/3,2]],[30,64,16],[120,150],[3,4,5])", Topic: "linear"},
		{Name: "lp_dual_data", Usage: "lp_dual_data(A, b, c)", Description: "Standard-form primal-dual construction and shadow-price diagnostic", Example: "lp_dual_data([[2,3],[16/3,4],[2/3,2]],[30,64,16],[120,150])", Topic: "linear"},
		{Name: "lp_complementary_slackness_data", Usage: "lp_complementary_slackness_data(A, b, c, x, w)", Description: "Weak-duality and complementary-slackness certificate checker", Example: "lp_complementary_slackness_data([[2,3],[16/3,4],[2/3,2]],[30,64,16],[120,150],[9,4],[40,15/2,0])", Topic: "linear"},
		{Name: "lp_rhs_range_data", Usage: "lp_rhs_range_data(A, b, c, basis, row)", Description: "RHS sensitivity range preserving the current optimal basis", Example: "lp_rhs_range_data([[2,3],[16/3,4],[2/3,2]],[30,64,16],[120,150],[1,2,5],1)", Topic: "linear"},
		{Name: "lp_cost_range_data", Usage: "lp_cost_range_data(A, b, c, basis, column)", Description: "Objective-coefficient sensitivity range preserving nonnegative reduced costs", Example: "lp_cost_range_data([[2,3],[16/3,4],[2/3,2]],[30,64,16],[120,150],[1,2,5],2)", Topic: "linear"},
		{Name: "lp_two_phase_data", Usage: "lp_two_phase_data(A, b, c, senses[, max_iter])", Description: "Two-phase simplex diagnostic for <=, >=, and = rows", Example: "lp_two_phase_data([[1],[1]],[1,3],[1],[le,ge])", Topic: "linear"},
		{Name: "ip_branch_bound_data", Usage: "ip_branch_bound_data(A, b, c, int_indices[, max_nodes])", Description: "Branch-and-bound over exact LP relaxations", Example: "ip_branch_bound_data([[10,19],[20,7]],[190,140],[100,40],[1,2])", Topic: "linear"},
		{Name: "either_or_model_data", Usage: "either_or_model_data(G, b, k, mode[, M])", Description: "Big-M 0-1 either/or constraint builder", Example: "either_or_model_data([[1,0],[0,1]],[0,0],1,at_least,[10,10])", Topic: "linear"},
		{Name: "piecewise_linear_model_data", Usage: "piecewise_linear_model_data(bounds, slopes, intercepts, kind)", Description: "0-1 piecewise-linear formulation helper", Example: "piecewise_linear_model_data([[0,4],[5,7]],[100,85],[0,0],integer)", Topic: "linear"},
		{Name: "goal_programming_data", Usage: "goal_programming_data(G, targets, under_weights, over_weights)", Description: "Goal-programming deviation-variable formulation", Example: "goal_programming_data([[12,15],[2,8]],[50,18],[2,3],[0,1])", Topic: "linear"},
		{Name: "tsp_mtz_model_data", Usage: "tsp_mtz_model_data(D[, max_exact_n])", Description: "Travelling-salesman MTZ formulation and small exact tour check", Example: "tsp_mtz_model_data([[0,2,3],[2,0,1],[3,1,0]])", Topic: "linear"},
		{Name: "root_tolerance_data", Usage: "root_tolerance_data(kind, digits)", Description: "M373 decimal-place/significant-figure tolerance helper", Example: "root_tolerance_data(decimal, 6)", Topic: "roots"},
		{Name: "simple_iteration_stopping_data", Usage: "simple_iteration_stopping_data(L, target_error)", Description: "M373 simple-iteration stopping tolerance from contraction constant", Example: "simple_iteration_stopping_data(15/16, 5e-7)", Topic: "roots"},
		{Name: "add_nx_iteration", Usage: "add_nx_iteration(f, x0, n[, tol[, max_iter]])", Description: "M373 scalar add-nx iteration", Example: "add_nx_iteration(x^2-2, 1, -2, 1e-6, 5)", Topic: "roots"},
		{Name: "contraction_interval_data", Usage: "contraction_interval_data(g, a, b[, var])", Description: "M373 affine fixed-point contraction interval certificate", Example: "contraction_interval_data(x/2+1/4, 0, 1)", Topic: "roots"},
		{Name: "iteration_rate_data", Usage: "iteration_rate_data(g, alpha[, var])", Description: "M373 local fixed-point convergence-rate diagnostic", Example: "iteration_rate_data(x-(x^2-2)/(2*x), 1.41421356237)", Topic: "roots"},
		{Name: "diffusion_process_data", Usage: "diffusion_process_data(process)", Description: "M343 Book 5 diffusion-process certificate for Brownian-family process names", Example: "diffusion_process_data(brownian)", Topic: "probability"},
		{Name: "is_diffusion_process", Usage: "is_diffusion_process(process)", Description: "Alias for diffusion_process_data", Example: "is_diffusion_process(geometric_brownian)", Topic: "probability"},
		{Name: "stopping_time_data", Usage: "stopping_time_data(time, process)", Description: "M343 Book 5 stopping-time certificate for supported Brownian hitting/future-dependent forms", Example: "stopping_time_data(hit(a), brownian)", Topic: "probability"},
		{Name: "is_stopping_time", Usage: "is_stopping_time(time, process)", Description: "Alias for stopping_time_data", Example: "is_stopping_time(last_zero_before_hit(1), brownian)", Topic: "probability"},
		{Name: "strong_markov_data", Usage: "strong_markov_data(process, time)", Description: "Strong Markov applicability certificate once a supported stopping time is certified", Example: "strong_markov_data(brownian, hit(a))", Topic: "probability"},
		{Name: "stationary_point_classify", Usage: "stationary_point_classify(f, x0, y0[, xvar[, yvar]])", Description: "M373 Hessian stationary-point classifier", Example: "stationary_point_classify(x^2+y^2, 0, 0)", Topic: "approx"},
		{Name: "normal_equations_data", Usage: "normal_equations_data(xs, ys, degree)", Description: "M373 least-squares normal-equation builder", Example: "normal_equations_data([0,1,2],[1,2,5],1)", Topic: "approx"},
		{Name: "model_sensitivity_data", Usage: "model_sensitivity_data(f, x0, dx[, var])", Description: "M373 modelling sensitivity diagnostic", Example: "model_sensitivity_data(x^2, 10, 0.1)", Topic: "approx"},
		{Name: "dimensional_consistency_data", Usage: "dimensional_consistency_data(left_units, right_units)", Description: "M373 dimensional-consistency check for simple unit products", Example: "dimensional_consistency_data(L/T, L*T^-1)", Topic: "approx"},
		{Name: "inventory_eoq_data", Usage: "inventory_eoq_data(demand, setup_cost, holding_cost)", Description: "M373 inventory EOQ model diagnostic", Example: "inventory_eoq_data(1000, 50, 2)", Topic: "approx"},
	}
	for _, entry := range entries {
		replCommandHelpRegistry[entry.Name] = entry
		replStandaloneCommands[entry.Name] = true
		replCommandTopics[entry.Name] = entry.Topic
	}
}
