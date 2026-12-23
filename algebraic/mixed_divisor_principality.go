// algebraic/mixed_divisor_principality.go
//
// Principality of a degree-zero divisor on the mixed-case curve y^n = g over k = Q(params)
// (Bronstein 1990, Prop 2.13 p.142 needs n_i·D_i principal; mixed_divisor_curve.go for the
// curve class and its sources).
//
// DECISION. D is principal iff L(−D) = {u : div(u) >= D} is nonzero: a nonzero u there has
// div(u) − D effective of degree 0, hence zero (Stichtenoth Thm 1.4.11, p.19). We compute
// L(−D) EXACTLY by linear algebra over k:
//
//  1. Finite poles. d = Π P^r_P with r_P = max(0, ⌈−q/e⌉) over the groups at P (e = n/gcd(n,m)).
//     Then A = u·d is integral at every finite place, i.e. A = Σ β_i·y^i/d_i with β_i ∈ k[θ]
//     (Trager §2.5, p.255: y^i/d_i is a k[θ]-basis of the integral closure).
//  2. Infinity. The infinite integral basis y^i/θ^ρ_i is diagonal in the same y^i (Trager's
//     basis is normal at infinity, Prop 2.11), so the conditions at infinity are degree bounds
//     deg β_i <= B_i, one per i, plus linear conditions when the places at infinity are
//     split and carry different coefficients.
//  3. Zeros. At an unramified group the condition v(A) >= t on every place of the group is
//     "every coefficient of A·T^t mod F is divisible by P^t" (the cofactor T of
//     mixed_divisor_verify.go). At a totally ramified place it is ν_P(β_i) >= τ_i for each i
//     (v_p(β_i y^i/d_i) = n·ν_P(β_i) − n·⌊im/n⌋ + i·m). All are k-linear in the coefficients
//     of the β_i. Intermediate indices use one congruence block per valuation
//     class modulo e in mixed_divisor_partial.go.
//
// A nonzero nullspace vector gives the generator, which is then VERIFIED independently
// (mixed_divisor_verify.go) before it is returned. An empty nullspace proves L(−D) = {0} over K;
// it is reported as "not principal" only when k is certified to be the full constant field of
// K, because only then does the verdict hold over C̄K (Bronstein Lemma 1.15, Stichtenoth
// Thm 3.6.3(f)). Otherwise the result is undecided.
package algebraic

import (
	"fmt"

	"ferratica/polynomial"
)

// MixedPrincipalityStatus is the outcome of DecidePrincipal.
type MixedPrincipalityStatus int

const (
	// MixedPrincipalityUndecided is a decline: no verdict.
	MixedPrincipalityUndecided MixedPrincipalityStatus = iota
	// MixedPrincipal means D = div(Generator), verified exactly.
	MixedPrincipal
	// MixedNotPrincipal means D is not principal over C̄K (proved).
	MixedNotPrincipal
)

func (s MixedPrincipalityStatus) String() string {
	switch s {
	case MixedPrincipal:
		return "principal"
	case MixedNotPrincipal:
		return "not principal"
	default:
		return "undecided"
	}
}

// MixedPrincipalityResult is the verdict of DecidePrincipal.
type MixedPrincipalityResult struct {
	Status    MixedPrincipalityStatus
	Generator *AlgebraicFunction // div(Generator) = D, verified exactly (MixedPrincipal only)
	Reason    string
}

// DecidePrincipal decides whether the degree-zero divisor D is principal and returns a verified
// generator when it is. A divisor of nonzero degree returns ErrMixedDivisorNonzeroDegree;
// malformed or unsupported input returns an error wrapping ErrMixedDivisorInvalid or
// ErrMixedDivisorUnsupported.
func (c *MixedRadicalCurve) DecidePrincipal(groups []MixedPlaceGroup) (*MixedPrincipalityResult, error) {
	D, err := c.resolveDivisor(groups)
	if err != nil {
		return nil, err
	}
	if D.degree != 0 {
		return nil, fmt.Errorf("%w: deg D = %d", ErrMixedDivisorNonzeroDegree, D.degree)
	}
	return c.decidePrincipalResolved(D)
}

func (c *MixedRadicalCurve) decidePrincipalResolved(D *mxDivisor) (*MixedPrincipalityResult, error) {
	u, err := c.solveLMinusD(D)
	if err != nil {
		return nil, err
	}
	if u != nil {
		ok, why, err := c.verifyElem(D, u)
		if err != nil {
			return nil, err
		}
		if !ok {
			return &MixedPrincipalityResult{Status: MixedPrincipalityUndecided,
				Reason: "internal inconsistency: the Riemann-Roch element failed exact verification: " + why}, nil
		}
		return &MixedPrincipalityResult{Status: MixedPrincipal, Generator: c.elemToAlgebraic(u)}, nil
	}
	if !c.regular && !D.hasDegreeOnePlace() {
		return &MixedPrincipalityResult{Status: MixedPrincipalityUndecided,
			Reason: "L(-D) = 0 over K, but " + c.regularReason +
				", so the verdict need not hold over the algebraic closure of the constants (Bronstein Lemma 1.15)"}, nil
	}
	if c.genus == 0 {
		// Riemann's theorem (Stichtenoth Thm 1.5.17, p.31): in genus 0 every divisor of degree 0
		// has ℓ = 1. An empty space here is a bug, never a verdict.
		return &MixedPrincipalityResult{Status: MixedPrincipalityUndecided,
			Reason: "internal inconsistency: genus 0 but L(-D) computed as zero"}, nil
	}
	return &MixedPrincipalityResult{Status: MixedNotPrincipal,
		Reason: "L(-D) = 0 (exact Riemann-Roch computation), k is the full constant field"}, nil
}

// mxCoeffVector returns the coefficients 0..L−1 of a (deg a < L).
func mxCoeffVector(a mxPoly, L int) []*polynomial.RationalFunc {
	out := make([]*polynomial.RationalFunc, L)
	for i := range out {
		out[i] = mxAt(a, i)
	}
	return out
}

// mxUnitY returns y^i as an mxYPoly of length n.
func mxUnitY(i, n int) mxYPoly {
	out := make(mxYPoly, n)
	out[i] = mxOne()
	return out
}

// solveLMinusD returns a nonzero element of L(−D) (div(u) >= D), or nil when L(−D) = {0}.
func (c *MixedRadicalCurve) solveLMinusD(D *mxDivisor) (*mxElem, error) {
	n := c.n
	d := mxOne()
	r := make([]int, len(D.finite))
	for k, row := range D.finite {
		e := 1
		if row[0].kind != mxUnramified {
			e = n / gcdInt(n, row[0].m)
		}
		for _, grp := range row {
			if need := ceilDivInt(-grp.coeff, e); need > r[k] {
				r[k] = need
			}
		}
		d = c.F.mul(d, c.F.pow(row[0].P, r[k]))
	}
	Dfull := make([]mxPoly, n)
	degD := make([]int, n)
	for i := 0; i < n; i++ {
		Dfull[i] = c.F.mul(c.d[i], d)
		degD[i] = mxDeg(Dfull[i])
	}
	bound := make([]int, n)
	lambda := 0
	switch {
	case !D.infiniteSupport():
		for i := range bound {
			bound[i] = degD[i] - c.rho[i]
		}
	case c.infKind == mxTotallyRamified:
		q := D.infinite[0].coeff
		for i := range bound {
			bound[i] = degD[i] + floorDivInt(-q-i*c.delta, n)
		}
	default:
		e := n / gcdInt(c.mInf, n)
		for _, grp := range D.infinite {
			lambda = min(lambda, floorDivInt(grp.coeff, e))
		}
		for i := range bound {
			bound[i] = degD[i] - c.rho[i] - lambda
		}
	}
	offset := make([]int, n)
	m := 0
	for i := 0; i < n; i++ {
		offset[i] = m
		if bound[i] >= 0 {
			m += bound[i] + 1
		}
	}
	if m == 0 {
		return nil, nil
	}
	var rows [][]*polynomial.RationalFunc
	addBlock := func(block [][]*polynomial.RationalFunc) { rows = append(rows, block...) }
	for k, row := range D.finite {
		for _, grp := range row {
			var block [][]*polynomial.RationalFunc
			var err error
			if grp.kind == mxPartiallyRamified {
				block, err = c.partialConditions(grp, grp.coeff+(n/gcdInt(n, grp.m))*r[k], Dfull, bound, offset, m)
			} else if grp.kind == mxTotallyRamified {
				block = c.ramifiedConditions(grp, grp.coeff+n*r[k], bound, offset, m)
			} else {
				block, err = c.unramifiedConditions(grp, grp.coeff+r[k], bound, offset, m)
			}
			if err != nil {
				return nil, err
			}
			addBlock(block)
		}
	}
	if D.infiniteSupport() && c.infKind == mxPartiallyRamified {
		for _, grp := range D.infinite {
			block, err := c.partialConditions(grp, grp.coeff-(n/gcdInt(n, grp.m))*lambda, Dfull, bound, offset, m)
			if err != nil {
				return nil, err
			}
			addBlock(block)
		}
	} else if D.infiniteSupport() && c.infKind == mxUnramified {
		for _, grp := range D.infinite {
			block, err := c.infinityConditions(grp, grp.coeff-lambda, Dfull, degD, bound, offset, m)
			if err != nil {
				return nil, err
			}
			addBlock(block)
		}
	}
	basis := c.F.nullspace(rows, m)
	if len(basis) == 0 {
		return nil, nil
	}
	v := basis[0]
	fr := make([]mxFrac, n)
	for i := 0; i < n; i++ {
		var beta mxPoly
		if bound[i] >= 0 {
			beta = mxDense(append(mxPoly(nil), v[offset[i]:offset[i]+bound[i]+1]...))
		}
		f, err := c.F.fracOf(beta, Dfull[i])
		if err != nil {
			return nil, err
		}
		fr[i] = f
	}
	return c.F.elemFromFracs(fr), nil
}

// unramifiedConditions imposes v(A) >= t on the places of an unramified finite group, A = Σ β_i
// y^i/d_i: every coefficient of A·T^t mod F vanishes modulo P^t.
func (c *MixedRadicalCurve) unramifiedConditions(grp *mxGroup, t int, bound, offset []int, m int) ([][]*polynomial.RationalFunc, error) {
	if t <= 0 {
		return nil, nil
	}
	n := c.n
	M := c.F.pow(grp.P, t)
	L := mxDeg(M)
	gM := c.F.mod(c.g, M)
	tt := c.F.yPowMod(c.F.yReduce(c.F.yReduceCoeffs(grp.T, M), n, gM, M), t, n, gM, M)
	block := make([][]*polynomial.RationalFunc, n*L)
	for i := range block {
		block[i] = make([]*polynomial.RationalFunc, m)
	}
	for i := 0; i < n; i++ {
		if bound[i] < 0 {
			continue
		}
		inv, ok := c.F.invMod(c.d[i], M)
		if !ok {
			return nil, fmt.Errorf("mixed divisor: d_%d is not invertible modulo an unramified prime", i)
		}
		yi := c.F.yMulMod(mxUnitY(i, n), tt, n, gM, M)
		for k := 0; k <= bound[i]; k++ {
			base := c.F.mod(c.F.mul(mxMonomial(polynomial.NewRationalOne(), k), inv), M)
			for j := 0; j < n; j++ {
				vec := mxCoeffVector(c.F.mod(c.F.mul(base, yi[j]), M), L)
				for l := 0; l < L; l++ {
					block[j*L+l][offset[i]+k] = vec[l]
				}
			}
		}
	}
	return block, nil
}

// ramifiedConditions imposes v_p(A) >= t at the totally ramified places over P (P^m ∥ g):
// ν_P(β_i) >= τ_i = ⌈(t − i·m)/n⌉ + ⌊i·m/n⌋ for each i.
func (c *MixedRadicalCurve) ramifiedConditions(grp *mxGroup, t int, bound, offset []int, m int) [][]*polynomial.RationalFunc {
	if t <= 0 {
		return nil
	}
	var block [][]*polynomial.RationalFunc
	for i := 0; i < c.n; i++ {
		if bound[i] < 0 {
			continue
		}
		tau := ceilDivInt(t-i*grp.m, c.n) + floorDivInt(i*grp.m, c.n)
		if tau <= 0 {
			continue
		}
		M := c.F.pow(grp.P, tau)
		L := mxDeg(M)
		rowsI := make([][]*polynomial.RationalFunc, L)
		for l := range rowsI {
			rowsI[l] = make([]*polynomial.RationalFunc, m)
		}
		for k := 0; k <= bound[i]; k++ {
			vec := mxCoeffVector(c.F.mod(mxMonomial(polynomial.NewRationalOne(), k), M), L)
			for l := 0; l < L; l++ {
				rowsI[l][offset[i]+k] = vec[l]
			}
		}
		block = append(block, rowsI...)
	}
	return block
}

// infinityConditions imposes min over an unramified group at infinity of v(u·s^(−λ)) >= t in the
// chart Y = y/θ^c: β_i·θ^(c·i+λ)/D_i at θ = 1/s is s^(B_i − k)/rev(D_i)(s) for β_i = θ^k.
func (c *MixedRadicalCurve) infinityConditions(grp *mxGroup, t int, Dfull []mxPoly, degD, bound, offset []int, m int) ([][]*polynomial.RationalFunc, error) {
	if t <= 0 {
		return nil, nil
	}
	n := c.n
	s := mxChartS()
	M := c.F.pow(s, t)
	gM := c.F.mod(c.ghat, M)
	tt := c.F.yPowMod(c.F.yReduce(c.F.yReduceCoeffs(grp.T, M), n, gM, M), t, n, gM, M)
	block := make([][]*polynomial.RationalFunc, n*t)
	for i := range block {
		block[i] = make([]*polynomial.RationalFunc, m)
	}
	for i := 0; i < n; i++ {
		if bound[i] < 0 {
			continue
		}
		inv, ok := c.F.invMod(mxReverse(Dfull[i], degD[i]), M)
		if !ok {
			return nil, fmt.Errorf("mixed divisor: reversed denominator not invertible at infinity")
		}
		yi := c.F.yMulMod(mxUnitY(i, n), tt, n, gM, M)
		for k := 0; k <= bound[i]; k++ {
			base := c.F.mod(c.F.mul(mxMonomial(polynomial.NewRationalOne(), bound[i]-k), inv), M)
			for j := 0; j < n; j++ {
				vec := mxCoeffVector(c.F.mod(c.F.mul(base, yi[j]), M), t)
				for l := 0; l < t; l++ {
					block[j*t+l][offset[i]+k] = vec[l]
				}
			}
		}
	}
	return block, nil
}
