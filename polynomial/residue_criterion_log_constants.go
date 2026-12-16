package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// The residue criterion at the ACTUAL values of logarithms of rational numbers
// (Ferratica-qt94p).
//
// WHY. 1/((x+1)*(log(x)+log(2))*(log(x)+log(3))) builds over t = log(x) with two builder constants
// c2 = Log 2 and c3 = Log 3, and its residue at t = -c2 is x/((x+1)*(c3-c2)), which is not a
// constant. residueCriterionProofFor declined it (two builder constants may be related, as
// log 4 = 2*log 2 is), and so did the constant-free pole witness (every pole involves a constant),
// so the verdict was "Undecided". The constants here are not unknown numbers: the builder knows
// each one is Log r for a positive rational r, and the relations among such logarithms are
// decidable in the cases below.
//
// CANONICAL FORM. Let b_1, ..., b_m > 1 be a coprime base of the numerators and denominators of
// the arguments r (pairwise coprime integers of which every one of those integers is a product;
// gcd-refinement, below). Then Log r = Σ e_j Log b_j with e_j the exponent of b_j in r (real
// logarithms of positive rationals add). Substituting fresh symbols L_j for the Log b_j makes every
// relation of the kind log 4 = 2*log 2, log 6 = log 2 + log 3 an identity of polynomials in the L_j.
//
// WHAT IS KNOWN ABOUT THE L_j at their values λ_j = Log b_j (Hermite-Lindemann: e^α is
// transcendental for algebraic α != 0):
//   - each λ_j is transcendental (b_j = e^{λ_j} is algebraic), so a nonzero polynomial in ONE L_j
//     does not vanish;
//   - a nonzero affine form q_0 + Σ q_j L_j (q rational) does not vanish: if Σ q_j λ_j = 0 then
//     Π b_j^{N q_j} = 1 for a common denominator N, which forces every q_j = 0 since the b_j are
//     pairwise coprime; if q_0 != 0 then e^{-q_0} = Π b_j^{q_j} would be algebraic;
//   - hence a product of such factors does not vanish. A polynomial in two L_j is accepted when its
//     factors over Q (FactorBivariateQ, the product checked exactly) are all of these two kinds.
//     Anything else -- a nonlinear irreducible polynomial in two or more logarithms -- would need
//     their algebraic independence (Schanuel's conjecture, open) and declines.
// A polynomial in x, the tower's generators and the declared parameters with coefficients in
// Q[L] does not vanish when one of those coefficients provably does not: they are algebraically
// independent over the constants.
//
// THE PROOF. Write the canonical integrand as N/M over k_L(t), t = log(u) the top (primitive)
// monomial, N and M polynomials, and φ for the substitution L_j -> λ_j, a homomorphism of
// differential rings since D(L_j) = 0 = D(λ_j). The checks, each made at the values:
//   1. φ(M) != 0 and φ(lc_t M) != 0, so φ(N)/φ(M) is the integrand and deg_t φ(M) = deg_t M.
//   2. φ(Res_t(M, DM)) != 0. A resultant specializes up to a power of φ(lc_t M) when the degree of
//      the first argument is kept, so φ(M) and Dφ(M) are coprime: φ(M) is squarefree and normal
//      (Definition 3.4.2), and N/M = P + A/M (P in k[t], deg_t A < deg_t M) is P plus a simple
//      element.
//   3. With R(z) = Res_t(M, A - z*DM) = Σ R_i z^i, φ(R) is a nonzero multiple of the resultant at
//      the values (check 1 again), so the coefficient ratios are those of the actual resultant.
//      If φ(R_j) != 0 and D(R_i/R_j) != 0 at the values for some i != j, the monic resultant has a
//      nonconstant coefficient, so its normal part r_n is not in k (a monic factor with constant
//      coefficients is special for the coefficient derivation, and the constants are algebraically
//      closed in k).
// By Theorem 5.6.1(ii), printed p.149 (Bronstein/Images/Chapter 5/page_165.png), applied to the
// simple element A/M with h = P in k<t> = k[t] (t primitive), A/M + P = f has no elementary
// integral over k(t), hence none at all.
//
// CLAUDE.md section 7 (scope): the top generator must be a logarithm, the tower must be purely
// transcendental with a derivation free of constants, and every builder constant in the integrand
// must be Log r for a positive rational r != 1 (a negative r has the imaginary part i*pi, a
// different kind of constant, and declines). The witness uses the whole denominator, so a repeated
// pole at the values (log 4 and 2*log 2 written in two places) fails check 2 and declines: it
// would need Hermite reduction at the values. Declining leaves the verdict "Undecided".

// residueCriterionProofAtLogConstants returns the verdict proved for the integrand fNum/fDen of the
// primitive case when every builder constant in it is the logarithm of a positive rational number,
// or "".
func residueCriterionProofAtLogConstants(fNum, fDen *PolyOverField, D *DiffOperator, field *DifferentialField) string {
	if fNum == nil || fDen == nil || fNum.IsZero() || fDen.IsZero() || D == nil || field == nil ||
		field.FreeParameters == nil || fieldHasAlgebraicExtension(field) || field.HasAlgebraicConstants() {
		return ""
	}
	top := field.GetTopExtension()
	if top == nil || top.Type != ExtensionLog {
		return ""
	}
	t := top.Var
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, D, field)
	if !ok || len(inIntegrand) == 0 || len(inDerivation) > 0 {
		return ""
	}
	forms, logVars, ok := primeLogCanonicalForms(inIntegrand, field.FreeParameters)
	if !ok {
		return ""
	}
	lv := newPrimeLogValues(logVars, forms)
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || f == nil || f.Num == nil || f.Den == nil {
		return ""
	}
	num, okN := substituteLinearForms(f.Num, forms)
	den, okD := substituteLinearForms(f.Den, forms)
	if !okN || !okD || num.IsZero() || !provablyNonzeroAtLogValues(den, lv) {
		return ""
	}
	canonical := NewRationalFunc(num, den).Simplify()
	N, err := polyMVToPolyOverFieldInVar(canonical.Num, t)
	if err != nil || N == nil || N.IsZero() {
		return ""
	}
	M, err := polyMVToPolyOverFieldInVar(canonical.Den, t)
	if err != nil || M == nil || M.Degree() <= 0 {
		return ""
	}
	// 1. The leading coefficient keeps the degree at the values.
	if !rationalProvablyNonzeroAtLogValues(M.LeadingCoeff(), lv) {
		return ""
	}
	DL := D.Clone()
	for v := range logVars {
		DL.ConstantVars[v] = true
	}
	DM, err := DL.DerivPolyOverField(M)
	if err != nil || DM == nil || DM.IsZero() {
		return ""
	}
	// 2. Squarefree and normal at the values.
	if rc, ok := resultantConstant(M, DM); !ok || !rationalProvablyNonzeroAtLogValues(rc, lv) {
		return ""
	}
	_, A, err := PolyDivide(N, M)
	if err != nil || A == nil || normalizePolyOverFieldInput(A).IsZero() {
		return ""
	}
	// 3. A nonconstant coefficient ratio of the resultant at the values.
	zVar := generateUniqueVarName(N, M, "z")
	z := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(zVar), polyOne))
	R, ok := resultantConstant(M, A.Sub(DM.Mul(z)))
	if !ok || R.IsZero() || !rationalProvablyNonzeroAtLogValues(NewRationalFunc(R.Simplify().Den, polyOne), lv) {
		return ""
	}
	inZ, err := polyMVToPolyOverFieldInVar(R.Simplify().Num, zVar)
	if err != nil || inZ == nil || inZ.Degree() <= 0 {
		return ""
	}
	i, j, ok := nonconstantCoefficientRatioAtLogValues(inZ, DL, lv)
	if !ok {
		return ""
	}
	return fmt.Sprintf("ResidueReduce (Bronstein p.153): Theorem 5.6.1(ii), p.149: the residues of the simple part over %s are the roots of %s, and the ratio of its coefficients of z^%d and z^%d is not a constant at the values %s (logarithms of rationals written in the coprime base %s; nonvanishing by Hermite-Lindemann), so r_n is not in k",
		certValue(M), certValue(inZ), i, j, strings.Join(formDescriptions(inIntegrand, field.FreeParameters), ", "), strings.Join(sortedKeys(logVars), ", "))
}

// resultantConstant returns Res_t(A, B) as an element of the coefficient field.
func resultantConstant(A, B *PolyOverField) (*RationalFunc, bool) {
	res, err := resultantWithCoefficientWorkLimit(A, B, maxIntegralSubresultantPseudoDivisionWork)
	if err != nil || res == nil {
		return nil, false
	}
	res = normalizePolyOverFieldInput(res)
	if res.Degree() > 0 {
		return nil, false
	}
	if res.Const == nil {
		return rationalZero, true
	}
	return res.Const, true
}

// nonconstantCoefficientRatioAtLogValues returns i != j such that the coefficient c_j of p does not
// vanish at the values and D(c_i/c_j) does not either.
func nonconstantCoefficientRatioAtLogValues(p *PolyOverField, D *DiffOperator, lv *primeLogValues) (int, int, bool) {
	coeffs := map[int]*RationalFunc{}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !term.Coeff.IsZero() {
			coeffs[term.Exp] = term.Coeff
		}
	}
	if p.Const != nil && !p.Const.IsZero() {
		coeffs[0] = p.Const
	}
	var exps []int
	for e := range coeffs {
		exps = append(exps, e)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(exps)))
	for _, j := range exps {
		cj := coeffs[j]
		if !rationalProvablyNonzeroAtLogValues(cj, lv) {
			continue
		}
		dcj := D.DerivRationalFunc(cj)
		for _, i := range exps {
			if i == j {
				continue
			}
			ci := coeffs[i]
			if !rationalDefinedAtLogValues(ci, lv) {
				continue
			}
			// D(c_i/c_j) = (D(c_i)*c_j - c_i*D(c_j))/c_j^2.
			w := D.DerivRationalFunc(ci).Mul(cj).Sub(ci.Mul(dcj))
			if rationalProvablyNonzeroAtLogValues(w, lv) {
				return i, j, true
			}
		}
	}
	return 0, 0, false
}

// primeLogCanonicalForms returns, for each constant name standing for Log r (r > 0 rational,
// r != 1), the linear form Σ e_j L_j over a coprime base b_j of the integers involved, and the
// names L_j. false when a name is not such a constant.
func primeLogCanonicalForms(names []string, reg *ParameterRegistry) (map[string]*PolyMV, map[string]bool, bool) {
	args := map[string]*big.Rat{}
	var ints []*big.Int
	for _, n := range names {
		r, ok := reg.logOfRationalArg(n)
		if !ok || r.Sign() <= 0 || r.Cmp(big.NewRat(1, 1)) == 0 {
			return nil, nil, false
		}
		args[n] = r
		ints = append(ints, new(big.Int).Set(r.Num()), new(big.Int).Set(r.Denom()))
	}
	base := coprimeBase(ints)
	logVars := map[string]bool{}
	baseVar := func(b *big.Int) string { return "__plog_" + b.String() }
	for _, b := range base {
		logVars[baseVar(b)] = true
	}
	for _, n := range names {
		if logVars[n] {
			return nil, nil, false
		}
	}
	forms := map[string]*PolyMV{}
	for _, n := range names {
		r := args[n]
		form := NewPolyConst(new(big.Rat))
		check := big.NewRat(1, 1)
		for _, b := range base {
			e := multiplicity(r.Num(), b) - multiplicity(r.Denom(), b)
			if e == 0 {
				continue
			}
			form = form.Add(NewPolyVar(baseVar(b)).Mul(NewPolyConst(big.NewRat(int64(e), 1))))
			power := new(big.Rat).SetInt(new(big.Int).Exp(b, big.NewInt(int64(absInt(e))), nil))
			if e < 0 {
				power.Inv(power)
			}
			check.Mul(check, power)
		}
		if check.Cmp(r) != 0 || form.IsZero() {
			return nil, nil, false
		}
		forms[n] = form
	}
	return forms, logVars, true
}

// coprimeBase refines the integers > 1 of ns into pairwise coprime integers > 1 of which each of
// them is a product: replace a, b with gcd g > 1 by a/g, b/g, g until no two share a factor. The
// product of the list drops by g at each step, so this terminates.
func coprimeBase(ns []*big.Int) []*big.Int {
	one := big.NewInt(1)
	var base []*big.Int
	for _, n := range ns {
		if n != nil && n.Cmp(one) > 0 {
			base = append(base, new(big.Int).Set(n))
		}
	}
	for refined := true; refined; {
		refined = false
	search:
		for i := 0; i < len(base); i++ {
			for j := i + 1; j < len(base); j++ {
				g := new(big.Int).GCD(nil, nil, base[i], base[j])
				if g.Cmp(one) == 0 {
					continue
				}
				a := new(big.Int).Quo(base[i], g)
				b := new(big.Int).Quo(base[j], g)
				next := make([]*big.Int, 0, len(base)+1)
				for k, v := range base {
					if k != i && k != j {
						next = append(next, v)
					}
				}
				for _, v := range []*big.Int{a, b, g} {
					if v.Cmp(one) > 0 {
						next = append(next, v)
					}
				}
				base, refined = next, true
				break search
			}
		}
	}
	sort.Slice(base, func(i, j int) bool { return base[i].Cmp(base[j]) < 0 })
	return base
}

// multiplicity returns the largest e with b^e | n, for b > 1.
func multiplicity(n, b *big.Int) int {
	m := new(big.Int).Abs(n)
	e := 0
	q, r := new(big.Int), new(big.Int)
	for m.Sign() != 0 {
		q.QuoRem(m, b, r)
		if r.Sign() != 0 {
			break
		}
		m.Set(q)
		e++
	}
	return e
}

// substituteLinearForms replaces each variable named in forms by its polynomial.
func substituteLinearForms(p *PolyMV, forms map[string]*PolyMV) (*PolyMV, bool) {
	if p == nil {
		return nil, false
	}
	out := NewPolyConst(new(big.Rat))
	for key, coeff := range polyMVToDense(p) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		term := NewPolyConst(coeff)
		for v, e := range decodeMonomial(key) {
			base, ok := forms[v]
			if !ok {
				base = NewPolyVar(v)
			}
			term = term.Mul(polyMVPow(base, e))
		}
		out = out.Add(term)
	}
	return out, true
}

// provablyNonzeroAtLogValues reports, as a proof, that p does not vanish when each L_j in lv.vars
// takes its value Log b_j; every other variable is an indeterminate. See the file comment.
func provablyNonzeroAtLogValues(p *PolyMV, lv *primeLogValues) bool {
	if p == nil || p.IsZero() {
		return false
	}
	for _, v := range collectPolyVariables(p) {
		if lv.vars[v] {
			continue
		}
		inV, err := polyMVToPolyOverFieldInVar(p, v)
		if err != nil || inV == nil {
			return false
		}
		for _, coeff := range polyOverFieldCoefficients(inV) {
			if c, ok := rationalFuncAsPolynomial(coeff); ok && provablyNonzeroAtLogValues(c, lv) {
				return true
			}
		}
		return false
	}
	return primeLogPolynomialNonzero(p, lv.affine)
}

// primeLogPolynomialNonzero decides the nonzero polynomial p in the L_j alone at their values. It
// accepts a number, a polynomial in one L_j, an affine form, and a product of powers of such
// factors: the candidate factors come from a squarefree decomposition and, for two L_j, from
// FactorBivariateQ, and the product is checked exactly by dividing them out of p until a nonzero
// number is left. Neither decomposition has to be complete or certified: only the exact division
// is relied on.
func primeLogPolynomialNonzero(p *PolyMV, affine []*PolyMV) bool {
	if p == nil || p.IsZero() {
		return false
	}
	if primeLogFactorAccepted(p) {
		return true
	}
	if dividesOutToNumber(p, affine) {
		return true
	}
	if sqf, ok := squarefreeFactorsMV(p); ok && dividesOutToNumber(p, append(primeLogCandidateFactors(sqf), affine...)) {
		return true
	}
	if len(collectPolyVariables(p)) == 2 {
		if factors, err := FactorBivariateQ(p); err == nil && dividesOutToNumber(p, append(primeLogCandidateFactors(factors), affine...)) {
			return true
		}
	}
	return false
}

// primeLogValues names the symbols L_j and lists affine forms in them that are tried as factors:
// the constants' canonical forms and their pairwise differences, which is where the poles of a
// resultant over -Log r_1, ..., -Log r_n come together. Any nonzero affine form is nonzero at the
// values, so the list only adds candidates; the exact division decides.
type primeLogValues struct {
	vars   map[string]bool
	affine []*PolyMV
}

func newPrimeLogValues(vars map[string]bool, forms map[string]*PolyMV) *primeLogValues {
	names := make([]string, 0, len(forms))
	for n := range forms {
		names = append(names, n)
	}
	sort.Strings(names)
	lv := &primeLogValues{vars: vars}
	for a, na := range names {
		lv.affine = append(lv.affine, forms[na])
		for _, nb := range names[a+1:] {
			if d := forms[na].Sub(forms[nb]); !d.IsZero() && !d.IsConstant() {
				lv.affine = append(lv.affine, d)
			}
		}
	}
	return lv
}

// primeLogFactorAccepted: g is a nonzero number, a polynomial in one L_j, or of total degree 1.
func primeLogFactorAccepted(g *PolyMV) bool {
	if g == nil || g.IsZero() {
		return false
	}
	deg := polyMVTotalDegree(g)
	return deg >= 0 && (len(collectPolyVariables(g)) <= 1 || deg == 1)
}

// primeLogCandidateFactors returns the nonconstant polynomials among gs, splitting a bivariate one
// that is not accepted by FactorBivariateQ; nil when some factor is not of an accepted kind.
func primeLogCandidateFactors(gs []*PolyMV) []*PolyMV {
	var out []*PolyMV
	for _, g := range gs {
		if g == nil || g.IsZero() || g.IsConstant() {
			continue
		}
		if primeLogFactorAccepted(g) {
			out = append(out, g)
			continue
		}
		if len(collectPolyVariables(g)) != 2 {
			return nil
		}
		parts, err := FactorBivariateQ(g)
		if err != nil {
			return nil
		}
		for _, h := range parts {
			if h == nil || h.IsZero() || h.IsConstant() {
				continue
			}
			if !primeLogFactorAccepted(h) {
				return nil
			}
			out = append(out, h)
		}
	}
	return out
}

// dividesOutToNumber reports that dividing p by the factors, each as often as it divides exactly
// (checked by multiplying back), leaves a nonzero number.
func dividesOutToNumber(p *PolyMV, factors []*PolyMV) bool {
	if len(factors) == 0 {
		return false
	}
	rest := p
	for _, g := range factors {
		for !rest.IsConstant() {
			q, err := PolyMVExactDiv(rest, g)
			if err != nil || q == nil || q.IsZero() || !q.Mul(g).Sub(rest).IsZero() {
				break
			}
			rest = q
		}
	}
	return rest != nil && !rest.IsZero() && rest.IsConstant()
}

// rationalProvablyNonzeroAtLogValues: r is defined and nonzero at the values.
func rationalProvablyNonzeroAtLogValues(r *RationalFunc, lv *primeLogValues) bool {
	if r == nil || r.IsZero() {
		return false
	}
	s := r.Simplify()
	return s != nil && provablyNonzeroAtLogValues(s.Num, lv) && provablyNonzeroAtLogValues(s.Den, lv)
}

// rationalDefinedAtLogValues: r is defined at the values.
func rationalDefinedAtLogValues(r *RationalFunc, lv *primeLogValues) bool {
	if r == nil {
		return false
	}
	if r.IsZero() {
		return true
	}
	s := r.Simplify()
	return s != nil && provablyNonzeroAtLogValues(s.Den, lv)
}

func formDescriptions(names []string, reg *ParameterRegistry) []string {
	var out []string
	for _, n := range names {
		if r, ok := reg.logOfRationalArg(n); ok {
			out = append(out, n+" = Log("+r.RatString()+")")
		}
	}
	return out
}
