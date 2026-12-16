package cmd

func init() {
	entries := []replCommandHelpEntry{
		{Name: "coordinate_chart_data", Usage: "coordinate_chart_data(coords[, domain])", Description: "Formal coordinate chart basis data", Example: "coordinate_chart_data([r,theta], r>0)", Topic: "geometry"},
		{Name: "vector_field_data", Usage: "vector_field_data(vector, coords)", Description: "Coordinate vector-field components and basis expansion", Example: "vector_field_data([x,y], [x,y])", Topic: "geometry"},
		{Name: "one_form_data", Usage: "one_form_data(form, coords)", Description: "Coordinate one-form basis expansion", Example: "one_form_data([P,Q], [x,y])", Topic: "geometry"},
		{Name: "exterior_derivative", Usage: "exterior_derivative(form, degree, coords)", Description: "Exterior derivative in the lexicographic coordinate-form basis", Example: "exterior_derivative(x^2+y^2, 0, [x,y])", Topic: "geometry"},
		{Name: "wedge_product", Usage: "wedge_product(alpha, deg_alpha, beta, deg_beta, coords)", Description: "Exterior wedge product of coordinate differential forms", Example: "wedge_product([0,1], 1, [1,0], 1, [x,y])", Topic: "geometry"},
		{Name: "interior_product", Usage: "interior_product(vector, form, degree, coords)", Description: "Contraction of a vector field into a coordinate differential form", Example: "interior_product([x,y], [1], 2, [x,y])", Topic: "geometry"},
		{Name: "lie_bracket", Usage: "lie_bracket(X, Y, coords)", Description: "Lie bracket of two coordinate vector fields", Example: "lie_bracket([1,0], [0,x], [x,y])", Topic: "geometry"},
		{Name: "metric_tensor_data", Usage: "metric_tensor_data(metric, coords)", Description: "Metric determinant, inverse metric, and volume-density data", Example: "metric_tensor_data([[1,0],[0,r^2]], [r,theta])", Topic: "geometry"},
		{Name: "christoffel_symbols", Usage: "christoffel_symbols(metric, coords)", Description: "Levi-Civita Christoffel symbols for a coordinate metric", Example: "christoffel_symbols([[1,0],[0,r^2]], [r,theta])", Topic: "geometry"},
		{Name: "riemann_curvature", Usage: "riemann_curvature(metric, coords)", Description: "Riemann curvature tensor diagnostics for a coordinate metric", Example: "riemann_curvature([[1,0],[0,r^2]], [r,theta])", Topic: "geometry"},
		{Name: "ricci_tensor", Usage: "ricci_tensor(metric, coords)", Description: "Ricci tensor contraction of the Riemann tensor", Example: "ricci_tensor([[1,0],[0,sin(theta)^2]], [theta,phi])", Topic: "geometry"},
		{Name: "scalar_curvature", Usage: "scalar_curvature(metric, coords)", Description: "Scalar curvature g^{ij}Ric_ij", Example: "scalar_curvature([[1,0],[0,sin(theta)^2]], [theta,phi])", Topic: "geometry"},
		{Name: "curvature_diagnostics", Usage: "curvature_diagnostics(metric, coords)", Description: "Combined Christoffel, Riemann, Ricci, and scalar-curvature diagnostics", Example: "curvature_diagnostics([[1,0],[0,sin(theta)^2]], [theta,phi])", Topic: "geometry"},
	}
	for _, entry := range entries {
		replCommandHelpRegistry[entry.Name] = entry
		replStandaloneCommands[entry.Name] = true
		replCommandTopics[entry.Name] = entry.Topic
	}
}
