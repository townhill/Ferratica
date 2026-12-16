package polynomial

import (
	"fmt"
	"math/big"
)

// verifyResidueLogParts certifies a Rothstein-Trager / Lazard-Rioboo-Trager / Czichowski
// logarithmic part exactly, by differentiation (Ferratica-0y53q.4).
//
// Each part denotes L = Σ_{q(α)=0} α·log S(α, t), q = CoeffPoly squarefree, S = ArgPoly. The
// check is that the proper part of D(Σ L) equals a/den, where deg a < deg den: that is the
// defining property of the log part returned by ResidueReduce when every residue is a constant
// (Bronstein Thm 2.4.1/2.5.1 over K(x), pp.47-51; ResidueReduce, Ch.5 p.153, in a monomial
// extension, where f - Dg lies in k[t]).
//
// Everything is computed in R = K[z]/(q) without choosing roots:
//
//   - S is made monic in t over R and checked to divide den in R[t], so for every root α,
//     S(α, t) | den(t) and C = den/S is a polynomial;
//   - Σ_α α·D(S_α)/S_α = (Σ_α α·D(S_α)·C_α)/den = Tr_{R/K}(z·D(S)·C)/den, where the trace of
//     Σ_j c_j z^j (j < deg q) is Σ_j c_j p_j with p_j the power sums of the roots of q
//     (Newton's identities);
//   - the sum over all parts, N, must satisfy N ≡ a (mod den).
//
// Dividing S by its leading coefficient c(z) changes D(S)/S by D(c)/c, a polynomial in t that
// vanishes modulo den, so the monic normalization is harmless. A part this verifier cannot read
// (arctan, a RootCoeffPoly, an algebraic coefficient, a non-squarefree q, a leading coefficient
// not invertible modulo q) makes the check fail: failing to verify is never a proof of anything.
func verifyResidueLogParts(a, den *PolyOverField, D *DiffOperator, zVar string, parts []LogPart, field *DifferentialField) error {
	a = normalizePolyOverFieldInput(a)
	den = normalizePolyOverFieldInput(den)
	if den.Degree() < 1 || den.Var == "" {
		return fmt.Errorf("verifyResidueLogParts: denominator must have positive degree")
	}
	if D == nil {
		return fmt.Errorf("verifyResidueLogParts: nil derivation")
	}
	tVar := den.Var
	zConst := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(zVar), polyOne))

	sum := NewPolyOverFieldZero()
	for idx, part := range parts {
		if part.IsArctan || part.RootCoeffPoly != nil || part.AlgebraicCoeff != nil {
			return fmt.Errorf("verifyResidueLogParts: part %d has an unsupported shape", idx)
		}
		if part.CoeffPoly == nil || part.ArgPoly == nil {
			return fmt.Errorf("verifyResidueLogParts: part %d is incomplete", idx)
		}
		q, _, err := PolyMonic(normalizePolyOverFieldInput(part.CoeffPoly))
		if err != nil {
			return err
		}
		if q.Degree() < 1 || q.Var != zVar {
			return fmt.Errorf("verifyResidueLogParts: part %d: residue polynomial %s is not a polynomial in %s", idx, q, zVar)
		}
		dq, err := q.Differentiate()
		if err != nil {
			return err
		}
		if g, err := PolyGCD(q, dq); err != nil || g.Degree() != 0 {
			return fmt.Errorf("verifyResidueLogParts: part %d: residue polynomial %s is not squarefree", idx, q)
		}

		s, err := reduceArgPolyModQ(part.ArgPoly, q, zVar)
		if err != nil {
			return fmt.Errorf("verifyResidueLogParts: part %d: %w", idx, err)
		}
		if s.Degree() < 1 || s.Var != tVar {
			return fmt.Errorf("verifyResidueLogParts: part %d: log argument %s has no positive degree in %s", idx, s, tVar)
		}
		lcInv, err := inverseModQ(s.LeadingCoeff(), q, zVar)
		if err != nil {
			return fmt.Errorf("verifyResidueLogParts: part %d: leading coefficient: %w", idx, err)
		}
		s, err = reduceArgPolyModQ(s.Mul(NewPolyOverFieldConst(lcInv)), q, zVar)
		if err != nil {
			return err
		}
		cofactor, err := divideByMonicModQ(den, s, q, zVar)
		if err != nil {
			return fmt.Errorf("verifyResidueLogParts: part %d: %w", idx, err)
		}
		ds, err := D.DerivPolyOverField(s)
		if err != nil {
			return err
		}
		contribution, err := reduceArgPolyModQ(zConst.Mul(ds).Mul(cofactor), q, zVar)
		if err != nil {
			return err
		}
		trace, err := traceModQ(contribution, q, zVar)
		if err != nil {
			return fmt.Errorf("verifyResidueLogParts: part %d: %w", idx, err)
		}
		sum = sum.Add(trace)
	}

	_, residual, err := PolyDivide(sum.Sub(a), den)
	if err != nil {
		return err
	}
	if field != nil && !residual.IsZero() {
		if reduced, rerr := reducePolyOverFieldForExactArithmetic(residual, field); rerr == nil {
			residual = reduced
		}
	}
	if !normalizePolyOverFieldInput(residual).IsZero() {
		return fmt.Errorf("verifyResidueLogParts: D(log part) - a/den has polar part %s / %s", residual, den)
	}
	return nil
}

// reduceRationalFuncModQ returns the canonical representative (a polynomial in zVar of degree
// < deg q) of c in K[z]/(q). A z-dependent denominator is inverted modulo q.
func reduceRationalFuncModQ(c *RationalFunc, q *PolyOverField, zVar string) (*RationalFunc, error) {
	if c == nil || c.IsZero() {
		return rationalZero, nil
	}
	num, err := polyMVToPolyOverFieldByVar(c.Num, zVar)
	if err != nil {
		return nil, err
	}
	den, err := polyMVToPolyOverFieldByVar(c.Den, zVar)
	if err != nil {
		return nil, err
	}
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return nil, fmt.Errorf("zero denominator")
	}
	if den.Degree() > 0 {
		r, _, err := ExtendedEuclidean(den, q, NewPolyOverFieldConst(rationalOne))
		if err != nil {
			return nil, fmt.Errorf("denominator %s is not invertible modulo %s: %w", den, q, err)
		}
		num = num.Mul(r)
	} else {
		num = num.Mul(NewPolyOverFieldConst(den.LeadingCoeff().Inv()))
	}
	_, rem, err := PolyDivide(num, q)
	if err != nil {
		return nil, err
	}
	return polyOverFieldToRationalFuncMultivariate(rem)
}

// inverseModQ returns c^{-1} in K[z]/(q), or an error when c is a zero divisor there.
func inverseModQ(c *RationalFunc, q *PolyOverField, zVar string) (*RationalFunc, error) {
	reduced, err := reduceRationalFuncModQ(c, q, zVar)
	if err != nil {
		return nil, err
	}
	if reduced.IsZero() {
		return nil, fmt.Errorf("zero modulo %s", q)
	}
	return reduceRationalFuncModQ(reduced.Inv(), q, zVar)
}

// reduceArgPolyModQ reduces every coefficient of p (a polynomial in its main variable whose
// coefficients may involve zVar) to its canonical representative in K[z]/(q).
func reduceArgPolyModQ(p *PolyOverField, q *PolyOverField, zVar string) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	out := NewPolyOverFieldZero()
	if p.IsZero() {
		return out, nil
	}
	if p.Const != nil && !p.Const.IsZero() {
		c, err := reduceRationalFuncModQ(p.Const, q, zVar)
		if err != nil {
			return nil, err
		}
		out = out.Add(NewPolyOverFieldConst(c))
	}
	for t := p.Head; t != nil; t = t.Next {
		c, err := reduceRationalFuncModQ(t.Coeff, q, zVar)
		if err != nil {
			return nil, err
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return normalizePolyOverFieldInput(out), nil
}

// divideByMonicModQ divides num by the monic s in (K[z]/(q))[t] and returns the quotient. It is
// an error when the remainder is nonzero, i.e. when S(α, t) fails to divide num for some root α.
func divideByMonicModQ(num, s, q *PolyOverField, zVar string) (*PolyOverField, error) {
	rem, err := reduceArgPolyModQ(num, q, zVar)
	if err != nil {
		return nil, err
	}
	quo := NewPolyOverFieldZero()
	for rem.Degree() >= s.Degree() {
		prevDeg := rem.Degree()
		m := NewPolyOverFieldMonomial(s.Var, rem.LeadingCoeff(), prevDeg-s.Degree())
		quo = quo.Add(m)
		rem, err = reduceArgPolyModQ(rem.Sub(m.Mul(s)), q, zVar)
		if err != nil {
			return nil, err
		}
		if !rem.IsZero() && rem.Degree() >= prevDeg {
			return nil, fmt.Errorf("division by %s made no progress", s)
		}
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("log argument %s does not divide the denominator modulo %s (remainder %s)", s, q, rem)
	}
	return quo, nil
}

// traceModQ applies Tr_{K[z]/(q)/K} to every coefficient of p, which must already be reduced
// modulo the monic squarefree q. Tr(z^j) is the j-th power sum of the roots of q, computed by
// Newton's identities p_k + e_1 p_{k-1} + ... + e_{k-1} p_1 + k e_k = 0 for
// q = z^n + e_1 z^{n-1} + ... + e_n.
func traceModQ(p, q *PolyOverField, zVar string) (*PolyOverField, error) {
	n := q.Degree()
	e := make([]*RationalFunc, n+1)
	for j := 1; j <= n; j++ {
		e[j] = polyOverFieldCoeffAt(q, n-j)
	}
	powerSums := make([]*RationalFunc, n)
	powerSums[0] = NewRationalConst(big.NewRat(int64(n), 1))
	for k := 1; k < n; k++ {
		acc := e[k].Mul(NewRationalConst(big.NewRat(int64(k), 1)))
		for j := 1; j < k; j++ {
			acc = acc.Add(e[j].Mul(powerSums[k-j]))
		}
		powerSums[k] = acc.Neg().Simplify()
	}
	traceOf := func(c *RationalFunc) (*RationalFunc, error) {
		if c == nil || c.IsZero() {
			return rationalZero, nil
		}
		cz, err := rationalFuncToZPoly(c, zVar)
		if err != nil {
			return nil, err
		}
		cz = normalizePolyOverFieldInput(cz)
		if cz.Degree() >= n {
			return nil, fmt.Errorf("trace argument %s is not reduced modulo %s", cz, q)
		}
		tr := rationalZero
		for j := 0; j <= cz.Degree(); j++ {
			cj := polyOverFieldCoeffAt(cz, j)
			if cj.IsZero() {
				continue
			}
			tr = tr.Add(cj.Mul(powerSums[j]))
		}
		return tr.Simplify(), nil
	}

	p = normalizePolyOverFieldInput(p)
	out := NewPolyOverFieldZero()
	if p.IsZero() {
		return out, nil
	}
	if p.Const != nil && !p.Const.IsZero() {
		c, err := traceOf(p.Const)
		if err != nil {
			return nil, err
		}
		out = out.Add(NewPolyOverFieldConst(c))
	}
	for t := p.Head; t != nil; t = t.Next {
		c, err := traceOf(t.Coeff)
		if err != nil {
			return nil, err
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return normalizePolyOverFieldInput(out), nil
}
