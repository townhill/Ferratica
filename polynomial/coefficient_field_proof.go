package polynomial

import (
	"strings"
)

// A proof in the coefficient field, carried up to k(t) (Ferratica-uj1wd).
//
// SOURCE. Bronstein, printed p.136 (Bronstein/Images/Chapter 5/page_152.png): "If t is elementary over k,
// then having an elementary integral over k(t) is equivalent to having an elementary integral over k."
// The same page extends this to every hyperexponential monomial (Exercise 5.5), and says that the
// reduction "is complete for tangents and hyperbolic tangents"; "arc-tangents" are in its list of
// complete cases. For a nonelementary primitive (erf, Ei, Li_2, ...) it "cannot however always provide a
// proof".
//
// Each case of the recursive algorithm subtracts from f the derivative of an elementary function and
// leaves a in k: the box of IntegratePrimitive (p.160), the term of degree 0 of
// IntegrateHyperexponentialPolynomial (p.162) and the last step of IntegrateHypertangent (p.172). So a
// proof that a has no elementary integral over k is one that f has none. asin(log(x)) is the smallest
// example: with t = asin(log(x)) the box leaves a = -1/sqrt(1-log(x)^2), which the logarithmic mixed
// case (Bronstein 1990) proves non-elementary over k, and the verdict used to stop there.
//
// The proof travels as residueCriterionProof, the verdict that is shipped only when no route found an
// antiderivative, and not as NonElementaryReason: see the comment on that field.

// provenInCoefficientField returns the proof that base carries for its own integrand, or "". A bare "not
// elementary" is a failure to decide.
func provenInCoefficientField(base *IntegrationResult) string {
	if base == nil || base.IsElementary {
		return ""
	}
	if base.residueCriterionProof != "" {
		return base.residueCriterionProof
	}
	return strings.TrimSpace(base.NonElementaryReason)
}

// coefficientFieldCertificate is base's certificate with the proof of its verdict attached, for the
// hyperexponential case, whose steps pass certificates on. Without a proof it is base's certificate.
func coefficientFieldCertificate(base *IntegrationResult) *NoSolutionCertificate {
	proof := provenInCoefficientField(base)
	if proof == "" {
		if base == nil {
			return nil
		}
		return base.NonElementaryCertificate
	}
	cert := newNoSolution("coefficient field", "Bronstein, p.136", "%s", proof)
	if base.NonElementaryCertificate != nil {
		copied := *base.NonElementaryCertificate
		cert = &copied
	}
	cert.coefficientFieldProof = proof
	return cert
}

// liftedCoefficientFieldProof returns the verdict for fNum/fDen in field = k(t) that a proof about its
// remainder in k gives, or "" when p.136 does not cover t or when the constants of the field are not
// known to be generic. The constants matter for t itself: it must be a monomial at their values.
func liftedCoefficientFieldProof(proof string, fNum, fDen *PolyOverField, field *DifferentialField) string {
	if proof == "" || field == nil || field.DerivOp == nil || field.HasAlgebraicConstants() || fNum == nil || fDen == nil {
		return ""
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, field.DerivOp, field)
	if !ok || !genericProofCoversBuilderConstants(inIntegrand, inDerivation, field) || !topIsCompleteOverCoefficientField(field) {
		return ""
	}
	return proof
}

// topIsCompleteOverCoefficientField reports that "elementary over k(t)" and "elementary over k" are the
// same for elements of k.
func topIsCompleteOverCoefficientField(field *DifferentialField) bool {
	top := field.GetTopExtension()
	if top == nil {
		return false
	}
	return top.Type.isElementaryMonomial() || top.Type == ExtensionPrimitive && primitiveIsElementary(top, field)
}

// primitiveIsElementary reports that the primitive t is elementary over k: Dt has an elementary integral
// over k, found and checked exactly. asinh(x*exp(-x/2)) is a generator of this kind.
func primitiveIsElementary(t *Extension, field *DifferentialField) bool {
	if t.Deriv == nil || t.OpenDerivative || rationalFuncDependsOnVar(t.Deriv, t.Var) {
		return false
	}
	k := cloneFieldWithoutTopExtension(field)
	carrier := k.GetTopVariable()
	if carrier == "" {
		carrier = k.BaseVar
	}
	num, e1 := PolyMVToPolyOverFieldSafe(t.Deriv.Num, carrier)
	den, e2 := PolyMVToPolyOverFieldSafe(t.Deriv.Den, carrier)
	if e1 != nil || e2 != nil {
		return false
	}
	res, err := Integrate(num, den, k, NoOpTracer{})
	if err != nil || res == nil || !res.IsElementary {
		return false
	}
	if res.CertifiedInFunctionField || VerifyIntegrationResult(res, num, den, k, &VerificationOptions{SkipNonElementary: true}).AcceptsUnskipped() {
		return true
	}
	ver, _ := verifyInMixedTower(res, num, den, k)
	return ver != nil && ver.Certifies()
}

// provesNoElementaryIntegral reports that the core proved its whole integrand non-elementary by a proof
// that is shipped only at the end of the request.
func (r *IntegrationResult) provesNoElementaryIntegral() bool {
	return r != nil && !r.IsElementary && r.residueCriterionProof != ""
}

// summandsAreIndependent reports that c + G, with c free of the top radical y and G = num/den, splits the
// integrand by the powers of y: G has no term free of y in K[y]/(y^n - R). Then a proof about one of the
// two is a proof about the sum (Trager App. A.1, printed p.289). Otherwise the two can cancel. y must be a
// certified radical over the field K below it: for y^2 = 4*x above sqrt(x), y is 2*sqrt(x) or -2*sqrt(x),
// and c and G can cancel although no power of y is shared.
func summandsAreIndependent(num, den *PolyOverField, field *DifferentialField) bool {
	if field == nil || field.DerivOp == nil {
		return false
	}
	top := field.GetTopExtension()
	if top == nil {
		return false
	}
	n, R, ok := pureRadicalGenerator(top)
	if !ok {
		return false
	}
	if _, certified := rdeRadicalGenerator(field.DerivOp, field, top.Var, 0); !certified {
		return false
	}
	G, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil || G == nil {
		return false
	}
	terms, err := radicalAlgebraNormalForm(G.Num, G.Den, []radicalCompositumGenerator{{Var: top.Var, N: n, R: R}})
	return err == nil && (terms[0] == nil || terms[0].IsZero())
}
