package cmd

func init() {
	calculus := []string{
		"is_connected_set", "is_path_connected", "components", "connected_component",
		"is_totally_disconnected", "connected_image_data", "homeomorphism_data",
		"is_compact_set", "is_sequentially_compact", "compactness_data", "is_totally_bounded",
		"epsilon_net", "lebesgue_number_data", "arzela_ascoli_data", "is_equicontinuous",
		"is_cauchy_sequence", "is_complete_metric_space", "complete_subspace_data",
		"is_contraction", "contraction_ratio", "banach_fixed_point_data", "fixed_point_error_bound",
		"point_set_distance", "set_distance", "hausdorff_distance", "compact_set_metric_data",
		"is_hausdorff_cauchy", "similarity_ratio", "similarity_dimension", "self_similar_dimension",
		"box_dimension_data", "open_set_condition_data", "fractal_dimension_certificate",
		"ifs_data", "ifs_iterate", "invariant_set_data", "is_self_similar", "standard_fractal",
	}
	for _, name := range calculus {
		replCommandTopics[name] = "calculus"
	}
	algebra := []string{
		"is_constructible_number", "constructibility_degree_data", "constructibility_obstruction",
		"classical_construction_impossible", "is_constructible_angle", "is_constructible_point",
		"field_generated_by", "polynomial_for_element", "algebraic_element_data", "generated_field_basis",
		"elliptic_curve", "elliptic_add", "elliptic_double", "elliptic_neg", "elliptic_mul",
		"elliptic_points", "elliptic_group_data", "elliptic_tangent_data", "ecc_public_key",
		"ecc_shared_secret", "ecc_elgamal_encrypt", "ecc_elgamal_decrypt", "menezes_vanstone_encrypt",
		"menezes_vanstone_decrypt", "elliptic_discrete_log_data", "elliptic_find_point",
		"elliptic_encode_integer", "elliptic_decode_integer", "elliptic_quadratic_residue_scan",
	}
	for _, name := range algebra {
		replCommandTopics[name] = "algebra"
	}
}
