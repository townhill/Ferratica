package polynomial

// A residue witness that holds at the ACTUAL values of the builder's constants
// (Ferratica-91xpl).
//
// WHY. residueCriterionProofFor ships the failed residue criterion only when the integrand carries
// no builder constant, or one whose values are known (residue_criterion_verdict.go): the criterion
// is computed with every constant an indeterminate, and two constants may be related. So
// 1/((x+1)*log(x)) + 1/((x+1)*log(2*x^2)) + 1/((x+1)*log(3*x^3)), which builds over t = log(x) as
// (1/(x+1))*(1/t + 1/(2t + c1) + 1/(3t + c2)) with c1 = log 2, c2 = log 3 on x > 0, printed
// "Undecided". But the pole t = 0 does not involve the constants at all: its residue is x/(x+1),
// which is not a constant, whatever relation holds between c1 and c2. All it needs from them is
// that the other poles stay away from it, c1 != 0 and c2 != 0.
//
// THE PROOF (a derivation from the cited results; the local statement is not a box in the book).
// Let t be a monomial over k, f = N/d in k(t), and d = p*E with p squarefree and normal,
// gcd(p, E) = 1. Write N/(p*E) = B/p + T/E with deg B < deg p. Suppose f + h0 has an elementary
// integral over k(t) for some h0 in k<t>. Hermite reduction (Bronstein Theorem 5.3.1, p.139) gives
// f = Dg + hs + r with hs simple and r reduced, so hs + (r + h0) has an elementary integral, and by
// Theorem 5.6.1(ii), printed p.149 (Bronstein/Images/Chapter 5/page_165.png), the normal part
// r_n of resultant_t(a - z*D(ds), ds) lies in k, where hs = poly + a/ds.
//   - f has order >= -1 at every irreducible factor q of p, and so do hs and r; hence Dg = f - hs - r
//     does, which forces nu_q(g) >= 0 (a pole of order m >= 1 of g at a normal q is a pole of order
//     m + 1 of Dg, Theorem 4.4.2(i), p.119), so Dg has no pole at q. Therefore hs has the same
//     principal part at p as f: ds = p*E' with gcd(p, E') = 1 and a = B*E' mod p.
//   - Modulo p, a - z*D(p*E') = E'*(B - z*Dp), so resultant_t(a - z*D(ds), p) =
//     resultant(E', p) * resultant_t(B - z*Dp, p), a unit of k times the resultant r^(p) of the
//     simple function B/p. The resultant over ds = p*E' is the product of the two over p and over
//     E' (up to sign), and a splitting factorization is multiplicative, so r_n in k forces
//     r^(p)_n in k.
// Hence r^(p)_n NOT in k, which is what residueReduceCertified(B, p) certifies, proves that f has
// no elementary integral over k(t). (Lemma 5.6.2, printed p.148, is the same statement for one
// irreducible p over an algebraically closed constant field.)
//
// WHERE THE CONSTANTS ENTER. p is taken to be the part of the denominator that divides every
// coefficient of d as a polynomial in the builder constants, so p, and then B, the derivation and
// the whole computation of r^(p), are required to be FREE of the builder constants: they are the
// same objects at the actual values. The only statement that involves the constants is
// gcd(p, E) = 1, i.e. resultant_t(p, E) != 0, and it is accepted only when that resultant is
// PROVABLY nonzero at the actual values (provablyNonzeroAtConstantValues).
//
// CLAUDE.md section 7 (scope): the nonvanishing test is a sufficient condition. A constant of the
// transcendental class takes values transcendental over the algebraic closure of Q(params)
// (dependentLogConstantClass, builder.go), so a nonzero polynomial in ONE such constant, and a
// single power product of such constants, do not vanish. A general polynomial in two or more
// constants is not decided (it would need their algebraic independence), and declines. Declining
// leaves the verdict "Undecided".

// residueCriterionProofAtConstantFreePole returns the verdict proved by a constant-free pole of the
// integrand fNum/fDen of the primitive case over field, or "".
func residueCriterionProofAtConstantFreePole(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField) string {
	if fNum == nil || fDen == nil || fDen.IsZero() || D == nil || field == nil ||
		field.FreeParameters == nil || fieldHasAlgebraicExtension(field) {
		return ""
	}
	top := field.GetTopVariable()
	if top == "" || top == field.BaseVar {
		return ""
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, D, field)
	if !ok || len(inIntegrand) == 0 || len(inDerivation) > 0 {
		return ""
	}
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || f == nil || f.Num == nil || f.Den == nil || f.Num.IsZero() || f.Den.IsZero() {
		return ""
	}
	// p0: the gcd of the coefficients of the denominator as a polynomial in the constants.
	leaves := constantCoefficientLeaves(f.Den, inIntegrand)
	if len(leaves) == 0 {
		return ""
	}
	p0 := leaves[0]
	for _, leaf := range leaves[1:] {
		p0 = PolyMVGCD(p0, leaf)
		if p0 == nil || p0.IsZero() {
			return ""
		}
	}
	if polyMVDegreeIn(p0, top) <= 0 || polyMVMentionsAnyOf(p0, inIntegrand) {
		return ""
	}
	eMV, err := PolyMVExactDiv(f.Den, p0)
	if err != nil || eMV == nil {
		return ""
	}
	p, err := polyMVToPolyOverFieldInVar(p0, top)
	if err != nil || p == nil || p.Degree() <= 0 {
		return ""
	}
	E, err := polyMVToPolyOverFieldInVar(eMV, top)
	if err != nil || E == nil || E.IsZero() {
		return ""
	}
	N, err := polyMVToPolyOverFieldInVar(f.Num, top)
	if err != nil || N == nil {
		return ""
	}
	// p squarefree and normal: gcd(p, Dp) = 1 (Definition 3.4.2). p is free of the constants, so
	// this holds at their values too.
	Dp, err := D.DerivPolyOverField(p)
	if err != nil || Dp == nil || Dp.IsZero() {
		return ""
	}
	if g, gErr := PolyGCD(p, Dp); gErr != nil || g == nil || g.Degree() != 0 {
		return ""
	}
	// gcd(p, E) = 1 at the actual values of the constants.
	res, err := resultantWithCoefficientWorkLimit(p, E, maxIntegralSubresultantPseudoDivisionWork)
	if err != nil || res == nil || res.Degree() > 0 || res.Const == nil {
		return ""
	}
	rc := res.Const.Simplify()
	if rc == nil || rc.Num == nil || rc.Den == nil || rc.Den.IsZero() ||
		!provablyNonzeroAtConstantValues(rc.Num, inIntegrand, field.FreeParameters) {
		return ""
	}
	// N/(p*E) = B/p + T/E, generically; B must be free of the constants, and then the identity
	// B*E + T*p = N holds at their values (it is checked below with no division by a constant).
	B, T, err := PolyExtendedDiophantine(E, p, N)
	if err != nil || B == nil || T == nil || B.IsZero() {
		return ""
	}
	bVars := map[string]bool{}
	addPolyOverFieldCoefficientVariables(B, bVars)
	for _, c := range inIntegrand {
		if bVars[c] {
			return ""
		}
	}
	if !polyOverFieldCoefficientDenominatorsFreeOf(T, inIntegrand) ||
		!normalizePolyOverFieldInput(B.Mul(E).Add(T.Mul(p)).Sub(N)).IsZero() {
		return ""
	}
	_, elementary, cert, err := residueReduceCertified(B, p, D, nil)
	if err != nil || elementary || cert == nil {
		return ""
	}
	return cert.String() + "; at the pole " + p.String() + " = 0, which does not involve the locally constant terms, and which the other poles do not meet at their values"
}

// constantCoefficientLeaves returns the coefficients of p as a polynomial in the variables
// constants: polynomials free of them. nil when a conversion fails.
func constantCoefficientLeaves(p *PolyMV, constants []string) []*PolyMV {
	if p == nil || p.IsZero() {
		return nil
	}
	for _, c := range constants {
		if !polyMVDependsOnVar(p, c) {
			continue
		}
		inC, err := polyMVToPolyOverFieldInVar(p, c)
		if err != nil || inC == nil {
			return nil
		}
		var out []*PolyMV
		for _, coeff := range polyOverFieldCoefficients(inC) {
			num, ok := rationalFuncAsPolynomial(coeff)
			if !ok {
				return nil
			}
			sub := constantCoefficientLeaves(num, constants)
			if sub == nil {
				return nil
			}
			out = append(out, sub...)
		}
		return out
	}
	return []*PolyMV{p}
}

// polyOverFieldCoefficients returns the nonzero coefficients of p.
func polyOverFieldCoefficients(p *PolyOverField) []*RationalFunc {
	var out []*RationalFunc
	if p == nil {
		return out
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !term.Coeff.IsZero() {
			out = append(out, term.Coeff)
		}
	}
	if p.Const != nil && !p.Const.IsZero() {
		out = append(out, p.Const)
	}
	return out
}

// rationalFuncAsPolynomial returns r as a polynomial when its denominator is a nonzero rational
// number.
func rationalFuncAsPolynomial(r *RationalFunc) (*PolyMV, bool) {
	if r == nil {
		return nil, false
	}
	s := r.Simplify()
	if s == nil || s.Num == nil || s.Den == nil || s.Den.IsZero() || len(collectPolyVariables(s.Den)) > 0 {
		return nil, false
	}
	if s.Den.IsOne() {
		return s.Num, true
	}
	q, err := PolyMVExactDiv(s.Num, s.Den)
	if err != nil || q == nil {
		return nil, false
	}
	return q, true
}

func polyMVMentionsAnyOf(p *PolyMV, names []string) bool {
	for _, n := range names {
		if polyMVDependsOnVar(p, n) {
			return true
		}
	}
	return false
}

func polyOverFieldCoefficientDenominatorsFreeOf(p *PolyOverField, names []string) bool {
	for _, coeff := range polyOverFieldCoefficients(p) {
		s := coeff.Simplify()
		if s == nil || s.Den == nil || polyMVMentionsAnyOf(s.Den, names) {
			return false
		}
	}
	return true
}

// provablyNonzeroAtConstantValues reports, as a proof, that the polynomial p does not vanish (as an
// element of the field) when the builder constants take their actual values. Every other variable
// of p is an indeterminate there (x, a tower generator, a declared parameter), so it is enough
// that ONE coefficient of p with respect to those variables does not vanish; such a coefficient
// is accepted when it is a nonzero rational number, a polynomial in a single constant of the
// transcendental class, or a single power product of constants of that class. false proves nothing.
func provablyNonzeroAtConstantValues(p *PolyMV, constants []string, reg *ParameterRegistry) bool {
	if p == nil || p.IsZero() {
		return false
	}
	isConstant := map[string]bool{}
	for _, c := range constants {
		isConstant[c] = true
	}
	for _, v := range collectPolyVariables(p) {
		if isConstant[v] {
			continue
		}
		inV, err := polyMVToPolyOverFieldInVar(p, v)
		if err != nil || inV == nil {
			return false
		}
		for _, coeff := range polyOverFieldCoefficients(inV) {
			if num, ok := rationalFuncAsPolynomial(coeff); ok && provablyNonzeroAtConstantValues(num, constants, reg) {
				return true
			}
		}
		return false
	}
	// p is a nonzero polynomial in the constants alone.
	vars := collectPolyVariables(p)
	for _, c := range vars {
		if class, dependent := reg.dependentLogConstantClassOf(c); !dependent || class != dependentLogConstantTranscendental {
			return false
		}
	}
	return len(vars) <= 1 || polyMVIsSingleTerm(p)
}

// polyMVIsSingleTerm reports whether the nonzero polynomial p is one power product times a number.
func polyMVIsSingleTerm(p *PolyMV) bool {
	if p == nil || p.IsZero() {
		return false
	}
	vars := collectPolyVariables(p)
	if len(vars) == 0 {
		return true
	}
	inV, err := polyMVToPolyOverFieldInVar(p, vars[0])
	if err != nil || inV == nil {
		return false
	}
	coeffs := polyOverFieldCoefficients(inV)
	if len(coeffs) != 1 {
		return false
	}
	num, ok := rationalFuncAsPolynomial(coeffs[0])
	return ok && polyMVIsSingleTerm(num)
}
