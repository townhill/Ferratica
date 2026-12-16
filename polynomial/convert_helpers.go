package polynomial

// PolyOverFieldToRationalFuncMultivariate converts a PolyOverField polynomial
// (with RationalFunc coefficients) into a single RationalFunc by clearing
// coefficient denominators. This is the exported wrapper for internal use.
func PolyOverFieldToRationalFuncMultivariate(p *PolyOverField) (*RationalFunc, error) {
	return polyOverFieldToRationalFuncMultivariate(p)
}

// RationalFuncToAlgebraicElementPOF converts r into its reduced PolyOverField
// representative in K[theta]/<minPoly>. This is a wrapper for internal use.
func RationalFuncToAlgebraicElementPOF(r *RationalFunc, fieldVar string, minPoly *PolyOverField) (*PolyOverField, error) {
	return rationalFuncToAlgebraicElementPOF(r, fieldVar, minPoly)
}

// rationalFuncFromPolyOverFieldQuotient builds the rational function num/den,
// where num is a PolyOverField whose coefficients may be non-polynomial rational
// functions (non-constant denominators) and den is a PolyMV denominator. It
// clears any coefficient denominators in num via the denominator-clearing
// multivariate conversion, so it never panics on rational coefficients — unlike
// NewRationalFunc(num.ToPolyMV(), den).
//
// On the inputs that NewRationalFunc(num.ToPolyMV(), den) already supported (num a
// genuine polynomial) the result is the same rational-function value.
func rationalFuncFromPolyOverFieldQuotient(num *PolyOverField, den *PolyMV) *RationalFunc {
	numRF, err := polyOverFieldToRationalFuncMultivariate(num)
	if err != nil || numRF == nil {
		numRF = rationalZero
	}
	if den == nil || den.IsZero() {
		den = polyOne
	}
	if den.IsOne() {
		return numRF
	}
	return numRF.Div(NewRationalFunc(den, polyOne))
}

// rationalFuncFromPolyOverFieldRatio builds the rational function num/den where
// both num and den are PolyOverFields whose coefficients may be non-polynomial
// rational functions. Both are converted via the denominator-clearing multivariate
// conversion, so it never panics on rational coefficients — unlike
// NewRationalFunc(num.ToPolyMV(), den.ToPolyMV()).
func rationalFuncFromPolyOverFieldRatio(num, den *PolyOverField) *RationalFunc {
	numRF, err := polyOverFieldToRationalFuncMultivariate(num)
	if err != nil || numRF == nil {
		numRF = rationalZero
	}
	denRF, err := polyOverFieldToRationalFuncMultivariate(den)
	if err != nil || denRF == nil || denRF.IsZero() {
		return rationalZero
	}
	return numRF.Div(denRF)
}
