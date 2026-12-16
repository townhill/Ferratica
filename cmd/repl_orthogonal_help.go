package cmd

func init() {
	entries := []replCommandHelpEntry{
		{
			Name:        "orthogonal_families",
			Usage:       "orthogonal_families()",
			Description: "List the registered NIST Chapter 18 orthogonal-polynomial families",
			Theory:      "Groups the table-driven registry by classical, Hahn, Wilson, q-Hahn, Askey-Wilson, unit-circle, and multivariate families.",
			Example:     "orthogonal_families()",
			Output:      "families_by_class",
			Topic:       "calculus",
		},
		{
			Name:        "orthogonal_family",
			Usage:       "orthogonal_family(family)",
			Description: "Full metadata for one orthogonal-polynomial family",
			Theory:      "Returns support, weight, norm, orthogonality, recurrence, differential or difference equation, generating data, limits, zeros, and source references where available.",
			Example:     "orthogonal_family(jacobi)",
			Output:      "family = Jacobi polynomials",
			Topic:       "calculus",
		},
		{Name: "orthogonal_recurrence", Usage: "orthogonal_recurrence(family)", Description: "Three-term or family recurrence data", Example: "orthogonal_recurrence(jacobi)", Output: "recurrence =", Topic: "calculus"},
		{Name: "orthogonal_orthogonality", Usage: "orthogonal_orthogonality(family)", Description: "Support, weight, norm, and inner-product relation", Example: "orthogonal_orthogonality(krawtchouk)", Output: "orthogonality =", Topic: "calculus"},
		{Name: "orthogonal_weight", Usage: "orthogonal_weight(family)", Description: "Orthogonality support and weight", Example: "orthogonal_weight(askey_wilson)", Output: "weight =", Topic: "calculus"},
		{Name: "orthogonal_norm", Usage: "orthogonal_norm(family)", Description: "Family norm or normalization formula", Example: "orthogonal_norm(hermite)", Output: "h_n =", Topic: "calculus"},
		{Name: "orthogonal_derivative", Usage: "orthogonal_derivative(family)", Description: "Derivative or lowering-difference formula", Example: "orthogonal_derivative(laguerre)", Output: "derivative_or_difference =", Topic: "calculus"},
		{Name: "orthogonal_differential_equation", Usage: "orthogonal_differential_equation(family)", Description: "Classical ODE recognition formula", Example: "orthogonal_differential_equation(hermite)", Output: "differential_equation =", Topic: "calculus"},
		{Name: "orthogonal_difference_equation", Usage: "orthogonal_difference_equation(family)", Description: "Discrete/q/imaginary-difference equation formula", Example: "orthogonal_difference_equation(hahn)", Output: "difference_equation =", Topic: "calculus"},
		{Name: "orthogonal_generating_function", Usage: "orthogonal_generating_function(family)", Description: "Generating-function formula where recorded", Example: "orthogonal_generating_function(charlier)", Output: "generating_function =", Topic: "calculus"},
		{Name: "christoffel_darboux", Usage: "christoffel_darboux([family])", Description: "General Christoffel-Darboux kernel identity", Example: "christoffel_darboux(jacobi)", Output: "christoffel_darboux =", Topic: "calculus"},
		{Name: "askey_scheme", Usage: "askey_scheme()", Description: "Askey and q-Askey hierarchy map", Example: "askey_scheme()", Output: "scheme = Askey hierarchy", Topic: "calculus"},
		{Name: "op_application", Usage: "op_application([topic])", Description: "Andrews-Askey orthogonal-polynomial application theorem data", Example: "op_application(matching_polynomial)", Output: "complete_graph_relation", Topic: "calculus"},
		{Name: "jacobi_connection_coeff", Usage: "jacobi_connection_coeff(n, k, alpha, beta, gamma, delta)", Description: "Jacobi-to-Jacobi connection coefficient formula", Example: "jacobi_connection_coeff(3, 1, alpha, beta, gamma, delta)", Output: "coefficient_c_3_1", Topic: "calculus"},
		{Name: "gegenbauer_connection", Usage: "gegenbauer_connection(n, lambda, mu)", Description: "Gegenbauer connection expansion", Example: "gegenbauer_connection(4, lambda, mu)", Output: "expanded_n_4", Topic: "calculus"},
		{Name: "laguerre_connection", Usage: "laguerre_connection(n, beta, alpha)", Description: "Generalized Laguerre connection expansion", Example: "laguerre_connection(3, beta, alpha)", Output: "expanded_n_3", Topic: "calculus"},
		{Name: "hermite_linearization", Usage: "hermite_linearization(m, n)", Description: "Hermite product linearization coefficients", Example: "hermite_linearization(2, 3)", Output: "H_5(x) + 12*H_3(x) + 24*H_1(x)", Topic: "calculus"},
		{Name: "gegenbauer_linearization", Usage: "gegenbauer_linearization(m, n, lambda)", Description: "Dougall/Bailey Gegenbauer product linearization", Example: "gegenbauer_linearization(2, 1, lambda)", Output: "a(k,m,n)", Topic: "calculus"},
		{Name: "wilson_recurrence_data", Usage: "wilson_recurrence_data([a, b, c, d])", Description: "Wilson polynomial recurrence and orthogonality data", Example: "wilson_recurrence_data(a,b,c,d)", Output: "A_n =", Topic: "calculus"},
		{Name: "ultraspherical_positive_sum", Usage: "ultraspherical_positive_sum(n, nu, x)", Description: "Kogbetliantz positive Cesaro means for ultraspherical polynomials", Example: "ultraspherical_positive_sum(n, nu, x)", Output: "positivity = sum >= 0", Topic: "calculus"},
		{Name: "vietoris_inequality_data", Usage: "vietoris_inequality_data()", Description: "Vietoris sine/cosine positivity inequalities", Example: "vietoris_inequality_data()", Output: "sigma_n(x)", Topic: "calculus"},
		{Name: "turan_theorem_data", Usage: "turan_theorem_data()", Description: "Turan positivity transfer theorem", Example: "turan_theorem_data()", Output: "conclusion =", Topic: "calculus"},
		{Name: "apery_zeta3_data", Usage: "apery_zeta3_data()", Description: "Beukers-Apery zeta(3) irrationality route via Legendre polynomials", Example: "apery_zeta3_data()", Output: "zeta(3)", Topic: "calculus"},
		{Name: "matching_polynomial", Usage: "matching_polynomial(edge_list[, x])", Description: "Exact matching polynomial of a finite graph", Example: "matching_polynomial([(a,b),(b,c)])", Output: "alpha(G,x) = x^3 - 2*x", Topic: "calculus"},
	}
	for _, entry := range entries {
		replCommandHelpRegistry[entry.Name] = entry
		replStandaloneCommands[entry.Name] = true
		replCommandTopics[entry.Name] = entry.Topic
	}
}
