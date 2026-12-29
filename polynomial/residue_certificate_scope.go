package polynomial

// residueCertificateInField keeps the certificate of a failed residue criterion (Bronstein,
// Theorem 5.6.1(ii), p.149) only when the arithmetic behind it was exact. ResidueReduce decides
// deg_z(r_n) > 0 with gcds that treat every variable of the coefficients as an indeterminate. When
// h = num/den or the derivatives of its generators mention an algebraic function generator s, a
// special factor can then look normal: d/dx of exp(1/sqrt(log(x)+1))/(exp(x)+1) got a certificate
// although it is an exact derivative (Ferratica-bst9g). Such a failure is a decline.
//
// functionResidueReduce (residue_reduce_function_field.go) decides the criterion over the actual field k and
// runs first; this is the guard for what it declines.
func residueCertificateInField(cert *NoSolutionCertificate, num, den *PolyOverField, D *DiffOperator, field *DifferentialField) *NoSolutionCertificate {
	if cert == nil || field == nil {
		return cert
	}
	data := append(polyCoefficients(num), polyCoefficients(den)...)
	if den != nil && D != nil {
		data = append(data, D.VarDeriv[den.Var])
	}
	if functionGeneratorReachable(D, field, data...) != "" {
		return nil
	}
	return cert
}
