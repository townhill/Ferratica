package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// NewtonSums computes the first k Newton sums of the polynomial P.
// S_i = sum of i-th powers of roots.
// P must be monic. If not, we should probably handle it or assume monic.
// Trager's algorithm usually works with monic f(y).
func NewtonSums(P *polynomial.PolyOverField, k int) ([]*polynomial.RationalFunc, error) {
	n := P.Degree()
	sums := make([]*polynomial.RationalFunc, k+1)
	sums[0] = polynomial.NewRationalConst(big.NewRat(int64(n), 1))

	// Get coefficients a_0, ..., a_n. P(y) = a_n y^n + ... + a_0
	// We assume P is monic, so a_n = 1.
	coeffs := make([]*polynomial.RationalFunc, n+1)
	for i := 0; i <= n; i++ {
		// We need a helper to get coefficient of degree i
		// PolyOverField doesn't have GetCoeff(i) easily.
		// We can iterate.
		coeffs[i] = polynomial.NewRationalZero()
	}

	if P.Const != nil {
		coeffs[0] = P.Const
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Exp <= n {
			coeffs[t.Exp] = t.Coeff
		}
	}

	// Newton's Identities:
	// S_1 + a_{n-1} = 0  => S_1 = -a_{n-1}
	// S_2 + a_{n-1}S_1 + 2a_{n-2} = 0
	// ...
	// S_m + a_{n-1}S_{m-1} + ... + a_{n-m+1}S_1 + m a_{n-m} = 0 (for m <= n)

	// We need to be careful with signs and indices.
	// Let P(x) = x^n + c_1 x^{n-1} + ... + c_n
	// Then S_k + c_1 S_{k-1} + ... + k c_k = 0
	// Our coeffs array has coeffs[i] as coeff of x^i.
	// So c_k corresponds to coeffs[n-k].

	// Check if monic
	if !coeffs[n].IsOne() {
		// If not monic, we can divide everything by lc, but Newton sums are for the monic version usually.
		// Or we use the generalized form.
		// For Integral Basis, we usually assume f is monic in y.
		// Let's enforce monic or normalize.
		invLc := coeffs[n].Inv()
		for i := 0; i < n; i++ {
			coeffs[i] = coeffs[i].Mul(invLc)
		}
		coeffs[n] = polynomial.NewRationalOne()
	}

	for m := 1; m <= k; m++ {
		sum := polynomial.NewRationalZero()
		// Term: c_1 S_{m-1} + ...
		// c_j is coeffs[n-j]

		limit := m
		if limit > n {
			limit = n
		}

		for j := 1; j < limit; j++ {
			// c_j * S_{m-j}
			c_j := coeffs[n-j]
			term := c_j.Mul(sums[m-j])
			sum = sum.Add(term)
		}

		// Last term depends on if m <= n
		if m <= n {
			// + m * c_m
			c_m := coeffs[n-m]
			mRat := polynomial.NewRationalConst(big.NewRat(int64(m), 1))
			term := c_m.Mul(mRat)
			sum = sum.Add(term)
		} else {
			// + c_n * S_{m-n} + ...
			// The loop above goes up to n-1?
			// If m > n, the relation is S_m + c_1 S_{m-1} + ... + c_n S_{m-n} = 0
			// So we sum j from 1 to n.
			for j := limit; j <= n; j++ {
				c_j := coeffs[n-j]
				term := c_j.Mul(sums[m-j])
				sum = sum.Add(term)
			}
		}

		sums[m] = sum.Neg()
	}

	return sums, nil
}

// Trace computes the trace of an algebraic function element.
// Trace(g) = sum of conjugates of g.
func (ext *AlgebraicExtension) Trace(g *AlgebraicFunction) (*polynomial.RationalFunc, error) {
	// g is a polynomial in y, say g(y) = b_0 + b_1 y + ... + b_{n-1} y^{n-1}
	// Trace(g) = sum b_i Trace(y^i)
	// Trace(y^i) = S_i (Newton sum)

	// We need Newton sums up to degree of g.
	// Max degree is n-1. So we need S_0, ..., S_{n-1}.

	n := ext.MinimalPoly.Degree()
	sums, err := NewtonSums(ext.MinimalPoly, n) // We might need up to 2n-2 for Trace(w_i w_j)
	if err != nil {
		return nil, err
	}

	// But wait, Trace(w_i w_j) involves product, degree up to 2n-2.
	// So we should precompute Newton sums up to 2n.

	// For this specific function, we just need up to g.Rep.Degree().
	// But let's assume we use a cached or precomputed set if possible.
	// For now, just compute what's needed.

	deg := g.Rep.Degree()
	if deg >= len(sums) {
		sums, err = NewtonSums(ext.MinimalPoly, deg)
		if err != nil {
			return nil, err
		}
	}

	trace := polynomial.NewRationalZero()

	// Constant term
	if g.Rep.Const != nil {
		// Trace(c) = n * c
		nRat := polynomial.NewRationalConst(big.NewRat(int64(n), 1))
		term := g.Rep.Const.Mul(nRat)
		trace = trace.Add(term)
	}

	for t := g.Rep.Head; t != nil; t = t.Next {
		// Coeff * S_{exp}
		term := t.Coeff.Mul(sums[t.Exp])
		trace = trace.Add(term)
	}

	return trace, nil
}

// NormGeneral computes the norm of an algebraic element using the resultant.
// It works for any degree minimal polynomial.
func NormGeneral(f *AlgebraicFunction) (*polynomial.RationalFunc, error) {
	if f == nil || f.Extension == nil {
		return nil, fmt.Errorf("NormGeneral: nil input")
	}
	// The field norm of g(y) over k(x) is Res_y(M, g)/lc(M)^deg(g); for the monic
	// minimal polynomial M this equals Res_y(M, g) = ∏_j g(α_j). Argument ORDER
	// matters: the resultant is antisymmetric, Res(g,M) = (-1)^{deg M·deg g}·Res(M,g),
	// so the previous Res(f.Rep, M) flipped the sign whenever deg(M)·deg(g) was odd
	// (e.g. Norm(y) for y^3=x gave -x instead of x). See Ferratica-qxtl.
	resPoly, err := polynomial.Resultant(f.Extension.MinimalPoly, f.Rep)
	if err != nil {
		return nil, fmt.Errorf("NormGeneral: resultant failed: %w", err)
	}
	if resPoly == nil {
		return nil, fmt.Errorf("NormGeneral: nil resultant")
	}
	if resPoly.Degree() > 0 {
		return nil, fmt.Errorf("NormGeneral: resultant has positive degree (%d)", resPoly.Degree())
	}
	if resPoly.Const == nil {
		return polynomial.NewRationalZero(), nil
	}
	return resPoly.Const, nil
}

// TraceGeneral computes the trace of an algebraic element for any degree extension.
// It delegates to the Newton-sum based Trace method on the extension.
func TraceGeneral(f *AlgebraicFunction) (*polynomial.RationalFunc, error) {
	if f == nil || f.Extension == nil {
		return nil, fmt.Errorf("TraceGeneral: nil input")
	}
	return f.Extension.Trace(f)
}
