package polynomial

// negateIntegrationLogPart changes the sign of a logarithmic contribution while
// retaining its coefficient representation. For a generalized RootSum
// sum_{P(z)=0} c(z)*log(v), negation changes c alone; P describes the poles,
// rather than the residues, and must keep its pairing with v.
func negateIntegrationLogPart(lp LogPart) LogPart {
	out := lp
	if lp.HasAlgebraicCoeff() {
		out.AlgebraicCoeff = lp.AlgebraicCoeff.Neg()
		return out
	}
	if lp.RootCoeffPoly != nil && !lp.RootCoeffPoly.IsZero() {
		out.RootCoeffPoly = lp.RootCoeffPoly.Neg()
		return out
	}
	if lp.CoeffPoly == nil {
		return out
	}

	// In the historical bare-root representation the coefficient is z itself.
	// Replace z by -z in both the defining polynomial and the logarithm argument.
	out.CoeffPoly = negateResiduePoly(lp.CoeffPoly)
	if lp.CoeffPoly.Degree() > 0 && lp.CoeffPoly.Var != "" && lp.ArgPoly != nil {
		out.ArgPoly = substituteNegVarInPolyOverField(lp.ArgPoly, lp.CoeffPoly.Var)
	}
	return out
}
