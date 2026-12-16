package polynomial

// RischDEParametricTan solves a*Dy + b*y = g + Σ c_i*w_i for a hypertangent monomial t
// (Dt = η(t²+1)).
//
// Bronstein Ch.7 has no separate hypertangent algorithm for this equation: the hypertangent
// monomial enters only through the special part of the denominator (ParamRdeSpecialDenomTan,
// p.222) and the cancellation case deg(b) = 1 = δ(t)-1 (p.244, eqs. (7.28)-(7.29)). Both are
// handled by the Chapter 7 driver (param_rde_ch7.go), so this entry point delegates to it.
//
// The historic body divided b, g and the w_i by t²+1 while keeping a ("trySolveHypertangent
// ParametricDE"). That is not an equivalence of equations (a*Dy + (b/p)*y = rhs/p differs from
// a*Dy + b*y = rhs), and its result was returned unverified; it was removed with
// Ferratica-vut4j.
func RischDEParametricTan(a, b, g *PolyOverField, cList []*PolyOverField,
	D *DiffOperator, fieldVar string, n int, field *DifferentialField) (
	*PolyOverField, []*RationalFunc, bool, error) {
	return rischDEParametricCh7(a, b, g, cList, D, fieldVar, n, field)
}
