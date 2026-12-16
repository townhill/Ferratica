package polynomial

import (
	"fmt"
)

// logPartsDerivativePolynomialPart returns the POLYNOMIAL PART, in the monomial tVar, of D(g2)
// where g2 = Σ LogParts is the logarithmic part returned by ResidueReduce:
//
//	g2 = Σ_i Σ_{s_i(α)=0} c_i(α) · log S_i(α, t),      c_i(z) = z unless RootCoeffPoly is set.
//
// SOURCE. Bronstein, Symbolic Integration I, Ch. 5:
//   - IntegratePrimitive (printed p.160, Bronstein/Images/Chapter 5/page_176.png) and
//     IntegrateHyperexponential (printed p.163, page_179.png, with Theorem 5.9.2) continue with
//     h - Dg2 + r. By Theorem 5.6.1 (printed pp.151-153) h - Dg2 lies in k[t]: the proper part
//     of Dg2 cancels h exactly, so h - Dg2 = (polynomial part of h) - (polynomial part of Dg2).
//     beta = 1 says only that this remainder is a polynomial; it does NOT say it is zero.
//   - Example 5.6.3 (printed pp.153-154, page_170.png): S_i(α, t) need not be monic. Writing
//     D(S) = Q·S + R with deg_t R < deg_t S, the polynomial part of D(S)/S is Q. For a monomial
//     with Dt = a·t + b (a, b in k: primitive a = 0, hyperexponential b = 0) the leading
//     coefficient of D(S) is D(lc S) + deg_t(S)·a·lc S, so Q = D(lc S)/lc S + deg_t(S)·a ∈ k,
//     generally NONZERO when lc S is not constant. This is the term the primitive and
//     hyperexponential cases used to drop (review findings P1, H1; bead Ferratica-pqu2o).
//
// The sum over the roots α is computed EXACTLY, without extracting roots, as the trace of the
// residue algebra k[z]/(s(z)) over k:
//
//	Σ_{s(α)=0} c(α)·Q(α) = Tr_{k[z]/(s)/k}( c(z)·Q(z) mod s ).
//
// Q is computed generically over k(z) (z a new constant) by Euclidean division of D(S) by S and
// then reduced into k[z]/(s); the reduction inverts denominators modulo s. The trace uses the
// Newton power sums of s (verification_trace.go). The trace counts each root once only when s
// is squarefree, so that is checked, and the leading coefficient lc_t S(z) must be invertible
// modulo s so that deg_t S(α, t) is the same at every root α (otherwise the generic quotient
// is wrong at the roots where lc S vanishes).
//
// Any shape this cannot handle exactly (arctan-flagged parts, algebraic-constant coefficients,
// a non-squarefree residue polynomial, a non-invertible leading coefficient, a log argument that
// is not polynomial in tVar) returns an error. Callers must treat that as "not handled" and
// decline; it is never evidence about elementarity.
func logPartsDerivativePolynomialPart(logParts []LogPart, D *DiffOperator, tVar string) (*PolyOverField, error) {
	total := NewPolyOverFieldZero()
	if len(logParts) == 0 {
		return total, nil
	}
	if D == nil {
		return nil, fmt.Errorf("logPartsDerivativePolynomialPart: nil derivation")
	}
	for i, lp := range logParts {
		part, err := logPartDerivativePolynomialPart(lp, D, tVar)
		if err != nil {
			return nil, fmt.Errorf("logPartsDerivativePolynomialPart: log part %d: %w", i, err)
		}
		total = total.Add(part)
	}
	return normalizePolyOverFieldInput(total), nil
}

func logPartDerivativePolynomialPart(lp LogPart, D *DiffOperator, tVar string) (*PolyOverField, error) {
	if lp.IsArctan {
		return nil, fmt.Errorf("arctan-flagged log part is not a ResidueReduce logarithm")
	}
	arg := normalizePolyOverFieldInput(lp.ArgPoly)
	if arg.IsZero() {
		// differentiateLogParts treats a missing argument as contributing nothing.
		return NewPolyOverFieldZero(), nil
	}
	if lp.HasAlgebraicCoeff() {
		// c·log S with c an algebraic constant (D c = 0): the contribution is c·Q(S). This
		// representation is not multiplied out here, so it is supported exactly only when Q(S)
		// vanishes; otherwise decline.
		S, err := logArgumentAsPolynomialIn(arg, tVar)
		if err != nil {
			return nil, err
		}
		q, err := logDerivativeQuotient(S, D)
		if err != nil {
			return nil, err
		}
		if !q.IsZero() {
			return nil, fmt.Errorf("log part with an algebraic-constant coefficient has a nonzero coefficient-field part")
		}
		return NewPolyOverFieldZero(), nil
	}
	coeff := normalizePolyOverFieldInput(lp.CoeffPoly)
	if coeff.IsZero() {
		return nil, fmt.Errorf("log part has no coefficient")
	}
	hasRootCoeff := lp.RootCoeffPoly != nil && !normalizePolyOverFieldInput(lp.RootCoeffPoly).IsZero()

	S, err := logArgumentAsPolynomialIn(arg, tVar)
	if err != nil {
		return nil, err
	}

	if coeff.Degree() <= 0 {
		// A plain c·log S with c in the constant field.
		if hasRootCoeff {
			return nil, fmt.Errorf("generalized RootSum coefficient with a constant residue polynomial")
		}
		if z := findZVariable(S); z != "" {
			return nil, fmt.Errorf("log argument depends on %s but the coefficient is not a RootSum", z)
		}
		q, err := logDerivativeQuotient(S, D)
		if err != nil {
			return nil, err
		}
		c := coeff.Const
		if c == nil || c.IsZero() {
			return nil, fmt.Errorf("log part has a zero constant coefficient")
		}
		return q.Mul(NewPolyOverFieldConst(c)), nil
	}

	// A RootSum over the roots of s(z).
	zVar := findZVariable(S)
	if zVar == "" {
		zVar = coeff.Var
	}
	if zVar == "" {
		return nil, fmt.Errorf("RootSum residue polynomial has no variable")
	}
	s := coeff
	if s.Var != zVar {
		s = clonePolyOverFieldWithVar(s, zVar)
	}
	if polyOverFieldCoeffsDependOnVar(s, zVar) {
		return nil, fmt.Errorf("residue polynomial has coefficients depending on %s", zVar)
	}
	if polyOverFieldDependsOnVar(s, tVar) {
		return nil, fmt.Errorf("residue polynomial depends on the monomial %s", tVar)
	}
	ds, err := s.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("d/dz of the residue polynomial: %w", err)
	}
	g, err := PolyGCD(s, ds)
	if err != nil {
		return nil, fmt.Errorf("squarefree check of the residue polynomial: %w", err)
	}
	if g != nil && g.Degree() > 0 {
		return nil, fmt.Errorf("residue polynomial %s is not squarefree", s.String())
	}
	sMonic, _, err := PolyMonic(s)
	if err != nil {
		return nil, fmt.Errorf("monic residue polynomial: %w", err)
	}

	// c(z) as an element of k[z]/(s).
	cZ := NewPolyOverFieldVar(zVar)
	if hasRootCoeff {
		rc := normalizePolyOverFieldInput(lp.RootCoeffPoly)
		if rc.Var != "" && rc.Var != zVar {
			rc = clonePolyOverFieldWithVar(rc, zVar)
		}
		if polyOverFieldCoeffsDependOnVar(rc, zVar) || polyOverFieldDependsOnVar(rc, tVar) {
			return nil, fmt.Errorf("generalized RootSum coefficient is not a polynomial in %s over the constants", zVar)
		}
		if cZ, err = polyReduceMod(rc, sMonic); err != nil {
			return nil, fmt.Errorf("reduce RootSum coefficient: %w", err)
		}
	}

	// deg_t S(α, t) must not drop at any root: lc_t S(z) must be a unit of k[z]/(s).
	lcZ, err := rationalFuncToZElement(S.LeadingCoeff(), zVar, sMonic)
	if err != nil {
		return nil, fmt.Errorf("leading coefficient of the log argument in k[%s]/(s): %w", zVar, err)
	}
	if lcZ == nil || lcZ.IsZero() {
		return nil, fmt.Errorf("leading coefficient of the log argument vanishes at every root")
	}
	// Certified by a gcd over Q at a specialization point, with the exact extended Euclidean
	// algorithm as the fallback (log_part_unit_certificate.go): over Q(a,b) that algorithm alone
	// took 9.7 s per log part on RUBI 6.1.7 1/(a+b*sinh(x)^8), for an inverse never used here.
	if err := certifyUnitModuloResiduePolynomial(lcZ, sMonic, zVar); err != nil {
		return nil, fmt.Errorf("leading coefficient of the log argument is not invertible modulo the residue polynomial: %w", err)
	}

	q, err := logDerivativeQuotient(S, D)
	if err != nil {
		return nil, err
	}

	// Trace each t-coefficient of c(z)·Q(z, t).
	out := NewPolyOverFieldZero()
	addCoeff := func(rf *RationalFunc, exp int) error {
		if rf == nil || rf.IsZero() {
			return nil
		}
		elem, err := rationalFuncToZElement(rf, zVar, sMonic)
		if err != nil {
			return fmt.Errorf("polynomial part of D(S)/S in k[%s]/(s): %w", zVar, err)
		}
		elem, err = polyReduceMod(cZ.Mul(elem), sMonic)
		if err != nil {
			return err
		}
		tr, err := traceOfZElement(elem, sMonic)
		if err != nil {
			return fmt.Errorf("trace over k[%s]/(s): %w", zVar, err)
		}
		if rationalFuncDependsOnVar(tr, zVar) {
			return fmt.Errorf("trace still depends on %s", zVar)
		}
		if tr.IsZero() {
			return nil
		}
		if exp == 0 {
			out = out.Add(NewPolyOverFieldConst(tr))
		} else {
			out = out.Add(NewPolyOverFieldMonomial(tVar, tr, exp))
		}
		return nil
	}
	if q.Var == "" || q.Head == nil {
		if err := addCoeff(q.Const, 0); err != nil {
			return nil, err
		}
		return out, nil
	}
	for term := q.Head; term != nil; term = term.Next {
		if err := addCoeff(term.Coeff, term.Exp); err != nil {
			return nil, err
		}
	}
	if err := addCoeff(q.Const, 0); err != nil {
		return nil, err
	}
	return out, nil
}

// logArgumentAsPolynomialIn returns the log argument as a polynomial in tVar whose coefficients
// are free of tVar. An argument that does not involve tVar is a polynomial of degree 0.
func logArgumentAsPolynomialIn(arg *PolyOverField, tVar string) (*PolyOverField, error) {
	if arg.Var == tVar || arg.Var == "" {
		if polyOverFieldCoeffsDependOnVar(arg, tVar) {
			return nil, fmt.Errorf("log argument has coefficients depending on %s", tVar)
		}
		return arg, nil
	}
	rf, err := polyOverFieldToRationalFuncMultivariate(arg)
	if err != nil || rf == nil {
		return nil, fmt.Errorf("log argument in %s could not be converted: %v", arg.Var, err)
	}
	if polyMVDependsOnVar(rf.Den, tVar) {
		return nil, fmt.Errorf("log argument is not polynomial in %s", tVar)
	}
	S := RationalFuncToPolyOverField(rf, tVar)
	if S == nil {
		return nil, fmt.Errorf("log argument could not be expressed in %s", tVar)
	}
	S = normalizePolyOverFieldInput(S)
	if (S.Var != tVar && S.Var != "" && S.Head != nil) || polyOverFieldCoeffsDependOnVar(S, tVar) {
		return nil, fmt.Errorf("log argument is not polynomial in %s", tVar)
	}
	return S, nil
}

// logDerivativeQuotient returns Q with D(S) = Q·S + R, deg R < deg S: the polynomial part of
// D(S)/S. For deg S = 0 this is D(S)/S itself.
func logDerivativeQuotient(S *PolyOverField, D *DiffOperator) (*PolyOverField, error) {
	S = normalizePolyOverFieldInput(S)
	if S.IsZero() {
		return nil, fmt.Errorf("zero log argument")
	}
	if S.Degree() <= 0 {
		c := S.Const
		if c == nil || c.IsZero() {
			return nil, fmt.Errorf("zero log argument")
		}
		return NewPolyOverFieldConst(D.DerivRationalFunc(c).Div(c).Simplify()), nil
	}
	dS, err := D.DerivPolyOverField(S)
	if err != nil {
		return nil, fmt.Errorf("D(log argument): %w", err)
	}
	q, _, err := PolyDivide(dS, S)
	if err != nil {
		return nil, fmt.Errorf("polynomial part of D(S)/S: %w", err)
	}
	return normalizePolyOverFieldInput(q), nil
}
