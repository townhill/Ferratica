package algebraic

// GenusFull computes the genus using the best available method.
// For quadratic/hyperelliptic curves it delegates to Genus(basis).
// For higher degree, it tries a Puiseux-based genus and falls back to GenusGeneral.
func GenusFull(basis *IntegralBasis) (int, error) {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return 0, nil
	}
	min := basis.Extension.MinimalPoly
	if min.Degree() <= 2 {
		return Genus(basis), nil
	}
	if g, err := GenusViaPuiseux(min, basis.Extension.BaseVar, basis.Extension.ExtVar); err == nil {
		return g, nil
	}
	return GenusGeneral(basis.Extension)
}
