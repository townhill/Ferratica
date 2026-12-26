package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Normalized version of the finite residue computation in Bronstein
// 1990, Def 2.3 and Prop 2.6. In the integral basis an ordinary
// remainder has a squarefree denominator. The power basis alone
// need not have this property at singularities of the plane model.
func mixedNormalizedResidues(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) ([]mixedResidueGroup, string) {
	ext := f.Extension
	cv, ok := mixedIntegrationCurveBase(ext, D, field)
	if !ok || !cv.validCoefficients(f.Rep, ext.ExtVar) || ext.ExtVar == mixedResultantZVar {
		return nil, "unsupported coefficient field for normalized residues"
	}
	p := &globalAlgebraicPartProblem{ext: ext, theta: cv.theta}
	if why := p.setRadicalBasis(); why != "" {
		return nil, why
	}
	comps, why := p.components(f)
	if why != "" {
		return nil, why
	}
	T := mxOne()
	for _, v := range comps {
		a, b, err := mxFromRF(v, cv.theta)
		if err != nil {
			return nil, err.Error()
		}
		den, ok := mxExactDiv(b, mxGCD(a, b))
		if !ok {
			return nil, "cannot reduce the integral denominator"
		}
		T = mxLCM(T, den)
	}
	if !mxCoprime(T, mxDerivative(T)) {
		return nil, "the remainder needs Hermite reduction"
	}
	g, err := mxFromPolyOverField(p.radicand, cv.theta)
	if err != nil {
		return nil, err.Error()
	}
	var out []mixedResidueGroup
	for _, piece := range mxRefineByMultiplicity(T, g) {
		groups, why := cv.normalResidueFibre(f, g, piece.piece, piece.mult)
		if why != "" {
			return nil, why
		}
		out = append(out, groups...)
	}
	return out, ""
}

// For P^m || g write h=gcd(n,m), e=n/h. W=y^e/P^(m/h)
// has separable equation W^h = g/P^m at P. Only powers y^(ej)
// contribute to the value of P f. The residue is e P f / DP.
// This also works for m=0 and for a product of coprime primes
// with the same multiplicity. Count each normalized place once.
func (cv *mrCurve) normalResidueFibre(f *AlgebraicFunction, g, P mxPoly, m int) ([]mixedResidueGroup, string) {
	h := gcdInt(cv.n, m)
	e := cv.n / h
	u, ok := mxExactDiv(g, mxPow(P, m))
	if !ok || !mxCoprime(P, u) {
		return nil, "inconsistent normal multiplicity"
	}
	in := &mixedResultantInput{n: h, t: cv.theta, y: f.Extension.ExtVar, D: cv.D, exponential: cv.isExp}
	if why := in.setDenominator(mrAsPolynomial(P, cv.theta)); why != "" {
		return nil, why
	}
	dt, err := mxFromPolyOverField(in.TPrime, cv.theta)
	if err != nil || !mxCoprime(P, dt) {
		return nil, "the pole is not normal"
	}
	F := make(mxYPoly, h+1)
	F[0], F[h] = mxNeg(mxMod(u, P)), mxOne()
	A := make(mxYPoly, h)
	c := coeffsFromPoly(f.Rep, cv.n)
	for j := range A {
		a, b, err := mxFromRF(c[e*j], cv.theta)
		if err != nil {
			return nil, err.Error()
		}
		a = mxMul(a, mxPow(P, 1+j*(m/h)))
		common := mxGCD(a, b)
		a, ok = mxExactDiv(a, common)
		if !ok {
			return nil, "could not cancel the residue numerator"
		}
		b, ok = mxExactDiv(b, common)
		if !ok {
			return nil, "could not cancel the residue denominator"
		}
		inv, ok := mxInvMod(b, P)
		if !ok {
			return nil, "the residue denominator is not a unit"
		}
		A[j] = mxMod(mxScale(mxMul(a, inv), mxRatConst(int64(e))), P)
	}
	in.F = mxResidueFactor(F, cv.theta, in.y)
	in.A = mxResidueFactor(A, cv.theta, in.y)
	R, why := in.residuePolynomial()
	if why != "" {
		return nil, why
	}
	roots, mults, why := mixedRationalRootMultiplicities(R)
	if why != "" {
		return nil, why
	}
	equations := make([]mxYPoly, len(roots))
	for i, tau := range roots {
		equations[i] = append(mxYPoly(nil), A...)
		equations[i][0] = mxSub(A[0], mxScale(dt, polynomial.NewRationalConst(tau)))
	}
	var out []mixedResidueGroup
	// Every nonunit pivot splits the base. Restart ALL residue
	// equations on the same partition so divisor groups are disjoint.
	pending := []mxPoly{P}
	for len(pending) > 0 {
		Q := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		factors := make([]mxYPoly, len(roots))
		var split mxPoly
		for i, b := range equations {
			factors[i], split, ok = mxResidueGCD(F, b, Q)
			if !ok {
				return nil, "failed to separate residue factors"
			}
			if mxDeg(split) > 0 {
				break
			}
		}
		if mxDeg(split) > 0 {
			other, ok := mxExactDiv(Q, split)
			if !ok || mxDeg(other) < 1 {
				return nil, "invalid residue refinement"
			}
			pending = append(pending, split, other)
			continue
		}
		for i, factor := range factors {
			d := mxYDeg(factor)
			if d < 1 {
				continue
			}
			degree := d * mxDeg(Q)
			mults[i] -= degree
			if roots[i].Sign() == 0 {
				continue
			}
			group := MixedPlaceGroup{Prime: mxToRF(Q, cv.theta)}
			if d < h {
				// Divisor coordinates refer to Q, whereas our W used P.
				// W_Q=(P/Q)^(m/h) W_P, so transport the monic factor.
				co, ok := mxExactDiv(P, Q)
				if !ok {
					return nil, "lost a normal factor"
				}
				scale := mxMod(mxPow(co, m/h), Q)
				for j := 0; j < d; j++ {
					factor[j] = mxMod(mxMul(factor[j], mxPow(scale, d-j)), Q)
				}
				group.Factor = mxResidueFactor(factor, cv.theta, in.y)
			}
			out = append(out, mixedResidueGroup{group: group, tau: new(big.Rat).Set(roots[i]), degree: degree})
		}
	}
	for i, residual := range mults {
		if residual != 0 {
			return nil, fmt.Sprintf("multiplicity mismatch at residue %v", roots[i])
		}
	}
	return out, ""
}

func mxResidueFactor(f mxYPoly, t, y string) *polynomial.PolyOverField {
	a := make(mxPoly, len(f))
	for i, c := range f {
		a[i] = mxToRF(c, t)
	}
	return mrAsPolynomial(a, y)
}

// Euclidean algorithm in (k[θ]/P)[W]. A nonzero zero divisor
// separates the components on which the next degree is different.
func mxResidueGCD(a, b mxYPoly, P mxPoly) (mxYPoly, mxPoly, bool) {
	a, b = mxYReduceCoeffs(a, P), mxYReduceCoeffs(b, P)
	for mxYDeg(b) >= 0 {
		lc := b[mxYDeg(b)]
		if split := mxGCD(lc, P); mxDeg(split) > 0 {
			return nil, split, true
		}
		inv, ok := mxInvMod(lc, P)
		if !ok {
			return nil, nil, false
		}
		for i, c := range b {
			b[i] = mxMod(mxMul(c, inv), P)
		}
		_, r, err := mxYDivMonic(a, b, P)
		if err != nil {
			return nil, nil, false
		}
		a, b = b, r
	}
	return a, nil, true
}
