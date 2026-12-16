package algebraic_test

import "testing"

// Exercise the public API with the registered algebraic integrator present.
// Independently differentiate the printed AST at complex points, including
// points outside the real conic interval, using the complex AD test harness.
func TestQuadraticAffinePoleBranchRegression(t *testing.T) {
	for _, input := range []string{
		"sqrt(3-x-10*x^2)/(2+3*x)",
		"sqrt(3-x-10*x^2)/(1+x)",
		"(1+x)*sqrt(3-x-10*x^2)/(2+3*x)",
		"sqrt(2-x^2)/(x+2)",
		"sqrt(2-x^2)/(x-2)",
	} {
		t.Run(input, func(t *testing.T) { assertMixedResiduePrimitive(t, input) })
	}
}
