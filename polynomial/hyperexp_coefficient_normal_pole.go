package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// An independently rechecked Theorem 5.9.1 obstruction over a transcendental coefficient field
// (Ferratica-s8fvi).
//
// WHY. hyperexpPolynomialProofFor ships the core's Theorem 5.9.1 certificate only when every
// generator below the top exponential t is algebraic. Over k = Q(x)(log x) the core proves
// ∫exp(x)/log(x) dx non-elementary (Dv + v = 1/log(x) has no solution in k, RdeNormalDenominator,
// Corollary 6.1.1(ii), p.185) and the verdict was printed "Undecided". The scope guard exists
// because a tower with a logarithm below t can carry the builder's locally constant log
// differences (x^x*(log(x^2)/2+1) builds with c = log(x^2) - 2*log(x), and is elementary at c = 0);
// those show up as builder constants, which this path refuses outright.
//
// WHAT IS CHECKED HERE, from the integrand alone (the core's certificate is only the trigger).
// Let t be the top exponential with Dt/t = η in k, and let the integrand p lie in k<t> = k[t, 1/t]
// (its denominator is a monomial in t: the "reduced input", so Hermite and residue reduction do
// nothing and the a_i below are the integrand's own Laurent coefficients). By Theorem 5.9.1,
// printed pp.160-161 (Bronstein/Images/Chapter 5/page_176.png, page_177.png), if p has an
// elementary integral over k(t) then for every i != 0 the equation (5.16)/(5.17)
//
//	Dv_i + i·η·v_i = a_i
//
// has a solution v_i in k. So ONE i != 0 for which that equation provably has no solution in k
// proves that p has no elementary integral over k(t), hence none at all (an elementary integral
// over the integrand's field would be one over k(t)).
//
// THE LOCAL OBSTRUCTION. Let s be any generator of k = L(s) with D(L) ⊆ L, a logarithm or an exponential
// over L, so s is a monomial over L and D maps L[s] into itself. Let q in L[s] be an irreducible
// factor of the denominator of a_i that is NORMAL (q does not divide Dq, Definition 3.4.2), occurs
// there exactly once and does not divide the numerator, so ν_q(a_i) = -1, and that does not divide
// the denominator of f = i·η, so ν_q(f) >= 0. For any v in k: if ν_q(v) = -m < 0 then
// ν_q(Dv) = -m - 1 (Theorem 4.4.2(i), printed p.119 of the book; book text in
// "Symbolic Integration I Transcendental Functions - Bronstein/", Theorem 4.4.2) while
// ν_q(f·v) >= -m, so ν_q(Dv + f·v) = -m - 1 <= -2; if ν_q(v) >= 0 then ν_q(Dv) >= 0 (same theorem)
// and ν_q(Dv + f·v) >= 0. Neither is -1 = ν_q(a_i), so the equation has no solution in k.
//
// No factorization is needed. With Den the denominator of a_i in L[s] and G = gcd(Den, dDen/ds),
// M1 = (Den/G) / gcd(Den/G, G) is the product of the irreducible factors of multiplicity exactly
// one; dividing out gcd(M1, numerator) leaves those with ν_q(a_i) = -1. For the squarefree M2 so
// obtained an irreducible factor q divides DM2 exactly when it divides Dq (DM2 = Dq·(M2/q) +
// q·D(M2/q) and q does not divide M2/q), so M2/gcd(M2, DM2) is the product of its normal factors;
// dividing out the gcd with the denominator of f leaves the factors where f is regular. Any factor
// of positive degree left is a witness. Every step is a gcd or an exact division over the
// coefficient field of L[s], which is exact here: the tower is purely transcendental over
// Q(params), with no algebraic constant and no builder constant (both refused by the caller).
//
// CLAUDE.md section 7 (scope): any generator s of k with D(L) ⊆ L can be examined. Only reduced inputs are
// rechecked, and only logarithms and exponentials may sit below t (their monomial property is the
// builder's structure-theorem certificate, Corollary 9.3.1, printed p.284). Anything else
// declines and keeps "Undecided". The correct wider version would recheck every RDE certificate
// kind of Chapter 6 in its own coefficient field.

// hyperexpCoefficientNormalPoleProof returns the proof that the integrand fNum/fDen of the
// hyperexponential case has no elementary integral, read off a simple normal pole of one of its
// Laurent coefficients, or "".
func hyperexpCoefficientNormalPoleProof(fNum, fDen *PolyOverField, field *DifferentialField) string {
	if fNum == nil || fDen == nil || fDen.IsZero() || fNum.IsZero() || field == nil || field.DerivOp == nil {
		return ""
	}
	n := len(field.Extensions)
	if n < 2 {
		return ""
	}
	top, below := field.Extensions[n-1], field.Extensions[n-2]
	if top == nil || top.Type != ExtensionExp || top.Deriv == nil || below == nil ||
		(below.Type != ExtensionLog && below.Type != ExtensionExp) {
		return ""
	}
	t := top.Var
	eta := top.Deriv.Div(NewRationalFunc(newPolyVarExp(t, 1), polyOne)).Simplify()
	if eta == nil || eta.IsZero() || rationalFuncDependsOn(eta, t) {
		return ""
	}
	coeffs, ok := laurentCoefficientsInTop(fNum, fDen, t)
	if !ok {
		return ""
	}
	for _, i := range sortedNonzeroLaurentExponents(coeffs) {
		a := coeffs[i]
		f := eta.Mul(NewRationalConst(big.NewRat(int64(i), 1))).Simplify()
		// Reorder s to the top of the coefficient field only when the
		// remaining generators are closed under D. Otherwise differentiation
		// of a regular coefficient could itself introduce a pole in s.
		for j := n - 2; j >= 0; j-- {
			s := field.Extensions[j].Var
			if !polyMVDependsOnVar(a.Den, s) {
				continue
			}
			closed := true
			for _, higher := range field.Extensions[j+1 : n-1] {
				d := field.DerivOp.VarDeriv[higher.Var]
				if d == nil || rationalFuncDependsOn(d, s) {
					closed = false
					break
				}
			}
			if !closed {
				continue
			}
			q, found := simpleNormalPoleWhereRegular(a, f, s, field.DerivOp)
			if !found {
				continue
			}
			return fmt.Sprintf("IntegrateHyperexponentialPolynomial (Bronstein p.162): the coefficient of %s^%d: Dv + (%s)·v = %s has no solution in k (Theorem 5.9.1, pp.160-161), because the right-hand side has a simple pole at the normal factor %s of its denominator, where %s is regular, while for v in k the order of Dv + (%s)·v there is either >= 0 or <= -2 (Theorem 4.4.2(i), p.119)",
				t, i, certValue(f), certValue(a), certValue(q), certValue(f), certValue(f))
		}
	}
	return ""
}

// laurentCoefficientsInTop returns the coefficients a_i of num/den = Σ a_i t^i when den is a single
// monomial c·t^m (c free of t); false otherwise.
func laurentCoefficientsInTop(num, den *PolyOverField, t string) (map[int]*RationalFunc, bool) {
	num, den = normalizePolyOverFieldInput(num), normalizePolyOverFieldInput(den)
	if (den.Degree() > 0 && den.Var != t) || (num.Degree() > 0 && num.Var != t) {
		return nil, false
	}
	var m int
	var c *RationalFunc
	switch {
	case den.Head == nil:
		c = den.Const
	case den.Head.Next == nil && (den.Const == nil || den.Const.IsZero()):
		m, c = den.Head.Exp, den.Head.Coeff
	default:
		return nil, false
	}
	if c == nil || c.IsZero() || rationalFuncDependsOn(c, t) {
		return nil, false
	}
	out := map[int]*RationalFunc{}
	add := func(e int, coeff *RationalFunc) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		if rationalFuncDependsOn(coeff, t) {
			return false
		}
		out[e-m] = coeff.Div(c).Simplify()
		return true
	}
	for term := num.Head; term != nil; term = term.Next {
		if !add(term.Exp, term.Coeff) {
			return nil, false
		}
	}
	if !add(0, num.Const) {
		return nil, false
	}
	return out, true
}

func rationalFuncDependsOn(r *RationalFunc, v string) bool {
	return r != nil && (polyMVDependsOnVar(r.Num, v) || polyMVDependsOnVar(r.Den, v))
}

// sortedNonzeroLaurentExponents lists the exponents i != 0 of coeffs, smallest first.
func sortedNonzeroLaurentExponents(coeffs map[int]*RationalFunc) []int {
	var out []int
	for i := range coeffs {
		if i != 0 {
			out = append(out, i)
		}
	}
	sort.Ints(out)
	return out
}

// simpleNormalPoleWhereRegular returns the product q of the normal irreducible factors (as
// polynomials in s over the rest of the field) at which a has a simple pole and f is regular, and
// whether it has positive degree. See the file comment for why each step is exact.
func simpleNormalPoleWhereRegular(a, f *RationalFunc, s string, D *DiffOperator) (*PolyOverField, bool) {
	if a == nil || a.IsZero() || D == nil {
		return nil, false
	}
	a = a.Simplify()
	num, err := polyMVToPolyOverFieldInVar(a.Num, s)
	if err != nil || num == nil || num.IsZero() {
		return nil, false
	}
	den, err := polyMVToPolyOverFieldInVar(a.Den, s)
	if err != nil || den == nil || den.Degree() <= 0 {
		return nil, false
	}
	dDen, err := den.Differentiate()
	if err != nil || dDen == nil {
		return nil, false
	}
	g, ok := polyGCDOK(den, dDen)
	if !ok {
		return nil, false
	}
	radical, ok := polyExactQuotient(den, g)
	if !ok {
		return nil, false
	}
	m1, ok := polyDivideOutGCD(radical, g)
	if !ok {
		return nil, false
	}
	m2, ok := polyDivideOutGCD(m1, num)
	if !ok || m2.Degree() <= 0 {
		return nil, false
	}
	dm2, err := D.DerivPolyOverField(m2)
	if err != nil || dm2 == nil {
		return nil, false
	}
	q, ok := polyDivideOutGCD(m2, dm2)
	if !ok || q.Degree() <= 0 {
		return nil, false
	}
	if f != nil && !f.IsZero() {
		fs := f.Simplify()
		fDen, err := polyMVToPolyOverFieldInVar(fs.Den, s)
		if err != nil || fDen == nil || fDen.IsZero() {
			return nil, false
		}
		if q, ok = polyDivideOutGCD(q, fDen); !ok {
			return nil, false
		}
	}
	return q, q.Degree() > 0
}

func polyGCDOK(a, b *PolyOverField) (*PolyOverField, bool) {
	if a == nil || a.IsZero() {
		return nil, false
	}
	if b == nil || b.IsZero() {
		return a, true
	}
	g, err := PolyGCD(a, b)
	if err != nil || g == nil || g.IsZero() {
		return nil, false
	}
	return g, true
}

// polyExactQuotient returns a/b when b divides a exactly.
func polyExactQuotient(a, b *PolyOverField) (*PolyOverField, bool) {
	if b == nil || b.IsZero() {
		return nil, false
	}
	q, r, err := PolyDivide(a, b)
	if err != nil || q == nil || (r != nil && !normalizePolyOverFieldInput(r).IsZero()) {
		return nil, false
	}
	return q, true
}

// polyDivideOutGCD returns a/gcd(a, b); gcd(a, 0) = a.
func polyDivideOutGCD(a, b *PolyOverField) (*PolyOverField, bool) {
	g, ok := polyGCDOK(a, b)
	if !ok {
		return nil, false
	}
	return polyExactQuotient(a, g)
}

// Reconstruct each nonzero Laurent mode from the input and ask the Part 3
// solver to prove the actual equation in the coefficient field. The older
// algebraic solvers can decline without a proof. Their results are not used.
func hyperexpMixedRadicalProof(num, den *PolyOverField, field *DifferentialField) string {
	if len(field.Extensions) != 3 {
		return ""
	}
	top := field.GetTopExtension()
	k := field.GetSubField()
	y := k.GetTopExtension()
	if y == nil || y.Type != ExtensionAlgebraic || y.MinimalPoly == nil || top.Deriv == nil {
		return ""
	}
	coeffs, ok := laurentCoefficientsInTop(num, den, top.Var)
	if !ok {
		return ""
	}
	eta := top.Deriv.Div(NewRationalFunc(newPolyVarExp(top.Var, 1), polyOne)).Simplify()
	if eta.IsZero() || rationalFuncDependsOn(eta, top.Var) {
		return ""
	}
	for _, i := range sortedNonzeroLaurentExponents(coeffs) {
		f := eta.Mul(NewRationalConst(big.NewRat(int64(i), 1))).Simplify()
		b, err := rationalFuncToAlgebraicElementPOF(f, y.Var, y.MinimalPoly)
		if err != nil {
			continue
		}
		c, err := rationalFuncToAlgebraicElementPOF(coeffs[i], y.Var, y.MinimalPoly)
		if err != nil {
			continue
		}
		res, handled := rischDEMixedRadical(b, c, y.MinimalPoly, y.Var, k.DerivOp, k)
		if handled && res != nil && !res.HasSolution && res.Certificate != nil {
			return fmt.Sprintf("Theorem 5.9.1 (Bronstein pp.160-161): the coefficient of %s^%d requires Dv + (%s)·v = %s, which has no solution by %s", top.Var, i, certValue(f), certValue(coeffs[i]), res.Certificate.String())
		}
	}
	return ""
}
