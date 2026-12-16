package polynomial

// AlgebraicIntegratorForTest exposes the registered algebraic integrator to external-package
// tests (package polynomial_test) so they can wrap it with a call counter.
func AlgebraicIntegratorForTest() AlgebraicIntegrator { return getAlgebraicIntegrator() }
