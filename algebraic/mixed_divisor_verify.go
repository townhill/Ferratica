// algebraic/mixed_divisor_verify.go
//
// Exact verification that div(u) = D on the mixed-case curve y^n = g over k = Q(params)
// (mixed_divisor_curve.go). This is the acceptance test for every generator the mixed-case
// principality and torsion decisions return; it shares no code with the Riemann-Roch search
// (mixed_divisor_principality.go) beyond the polynomial arithmetic, so a bug in the search
// cannot certify its own output.
//
// The check proves v_p(u) = D_p at EVERY place p of K, finite and infinite, without factoring
// over k. Write u = A/den with A = Σ A_i y^i, A_i, den ∈ k[θ]. Both u and 1/u are tested:
// min over a set of places of v(u) = q together with min of v(1/u) = −q gives v = q at each
// place of the set.
//
//   - Off the support (finite). The Trager basis y^i/d_i is an integral basis at every finite
//     prime (Trager §2.5, p.255), so u is integral at a prime P iff every coordinate A_i·d_i/den
//     is P-integral. A coordinate denominator with a factor outside the support primes is a pole
//     there (refuted); otherwise u and 1/u are integral off the support, so v = 0 there.
//   - An unramified group [P, φ] (P ∤ g). The power basis is integral at P, so for an integral
//     B = Σ b_i y^i the minimum of v_p(B) over ALL places p | P equals min_i ν_P(b_i), with
//     ν_P(b) the largest j such that P^j | b (Stichtenoth Thm 3.3.7 with Cor 3.3.5: P^j·O'_P =
//     ∩ p^j and O'_P = ⊕ O_P·y^i). With T ≡ (F mod P)/φ, T is a unit at the places of the
//     group and has v ≥ 1 at the others (F mod P is squarefree), so the minimum over the GROUP
//     of v(A) is min_i ν_P(coef_i(A·T^N mod F)) whenever that value is below N.
//     Denominators are handled by refining P into pieces on which den has uniform
//     multiplicity μ (gcd only), where v_p(den) = μ.
//   - A totally ramified place over P (P^m ∥ g, gcd(m, n) = 1). v_p(y) = m and v_p(a) = n·v_P(a)
//     for a ∈ k(θ); the terms a_i y^i have valuations distinct modulo n, so the Strict Triangle
//     Inequality (Stichtenoth Lemma 1.1.11, p.5) gives v_p(u) = min_i (n·v_P(a_i) + i·m).
//   - Infinity. In the chart s = 1/θ, Y = y/θ^c the curve is Y^n = s^mInf·ĝ(s), a radical of the
//     same kind, and the three cases above apply verbatim (v_∞(y) = −deg g when totally ramified).
package algebraic

import (
	"fmt"

	"ferratica/polynomial"
)

// mxElem is u = Σ A[i]·y^i / den with A[i], den ∈ k[θ], den monic, len(A) = n.
type mxElem struct {
	A   []mxPoly
	den mxPoly
}

func (e *mxElem) isZero() bool {
	for _, a := range e.A {
		if !mxIsZero(a) {
			return false
		}
	}
	return true
}

func (F *mxField) lcm(a, b mxPoly) mxPoly {
	g := F.gcd(a, b)
	q, _ := F.exactDiv(F.mul(a, b), g)
	return F.monic(q)
}

// elemFromFracs puts Σ fr[i]·y^i over a common monic denominator.
func (F *mxField) elemFromFracs(fr []mxFrac) *mxElem {
	den := mxOne()
	for _, f := range fr {
		if !f.isZero() {
			den = F.lcm(den, f.den)
		}
	}
	out := &mxElem{A: make([]mxPoly, len(fr)), den: den}
	for i, f := range fr {
		if f.isZero() {
			continue
		}
		cof, _ := F.exactDiv(den, f.den)
		out.A[i] = F.mul(f.num, cof)
	}
	return out
}

func (c *MixedRadicalCurve) elemFromAlgebraic(u *AlgebraicFunction) (*mxElem, error) {
	if u == nil || u.Rep == nil {
		return nil, fmt.Errorf("%w: nil element", ErrMixedDivisorInvalid)
	}
	if ext := u.Extension; ext != nil {
		if ext.BaseVar != c.thetaVar || ext.ExtVar != c.yVar ||
			ext.MinimalPoly == nil || !ext.MinimalPoly.Sub(c.ext.MinimalPoly).IsZero() {
			return nil, fmt.Errorf("%w: the element lives in another extension", ErrMixedDivisorInvalid)
		}
	}
	rep := u.Rep
	if rep.Head != nil && rep.Var != c.yVar {
		return nil, fmt.Errorf("%w: element is not a polynomial in %q", ErrMixedDivisorInvalid, c.yVar)
	}
	coeffs := make([]*polynomial.RationalFunc, c.n)
	for i := range coeffs {
		coeffs[i] = polynomial.NewRationalZero()
	}
	if rep.Const != nil {
		coeffs[0] = coeffs[0].Add(rep.Const)
	}
	for t := rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			continue
		}
		if t.Exp < 0 || t.Exp >= c.n {
			return nil, fmt.Errorf("%w: element is not reduced modulo y^%d - g", ErrMixedDivisorInvalid, c.n)
		}
		coeffs[t.Exp] = coeffs[t.Exp].Add(t.Coeff)
	}
	fr := make([]mxFrac, c.n)
	for i, coef := range coeffs {
		if mxRFContainsVar(coef, c.yVar) {
			return nil, fmt.Errorf("%w: coefficient mentions %q", ErrMixedDivisorInvalid, c.yVar)
		}
		num, den, err := c.F.fromRF(coef, c.thetaVar)
		if err != nil {
			return nil, fmt.Errorf("%w: %v", ErrMixedDivisorInvalid, err)
		}
		if fr[i], err = c.F.fracOf(num, den); err != nil {
			return nil, fmt.Errorf("%w: %v", ErrMixedDivisorInvalid, err)
		}
	}
	return c.F.elemFromFracs(fr), nil
}

func (c *MixedRadicalCurve) elemToAlgebraic(e *mxElem) *AlgebraicFunction {
	den := mxToRF(e.den, c.thetaVar)
	rep := polynomial.NewPolyOverFieldZero()
	for i, a := range e.A {
		if mxIsZero(a) {
			continue
		}
		coef := mxToRF(a, c.thetaVar).Div(den)
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial(c.yVar, coef, i))
	}
	return NewAlgebraicFunction(rep, c.ext)
}

// elemInverse returns 1/u. The matrix of multiplication by A = Σ A_i y^i on the power basis is
// solved against e_0 by fraction-free (Bareiss) Gauss-Jordan elimination over k[θ], every
// division exact, giving 1/A = adj(M_A)·e_0 / det(M_A); then 1/u = den/A. M_A is invertible
// because K is a field (the curve's irreducibility is certified) and A ≠ 0. The result is
// accepted only after the exact check u·(1/u) = 1, so an arithmetic slip can only surface as an
// error, never as a wrong inverse; and an error never becomes a verdict.
func (c *MixedRadicalCurve) elemInverse(e *mxElem) (*mxElem, error) {
	if e.isZero() {
		return nil, fmt.Errorf("mixed divisor: inverting zero")
	}
	w, ok := c.F.fractionFreeSolve(c.inverseSystem(e), c.n)
	if !ok {
		return nil, fmt.Errorf("mixed divisor: fraction-free elimination of the multiplication matrix did not complete")
	}
	w.A = c.F.scaleElemCoeffs(w.A, e.den)
	if !c.elemIsOne(c.elemMul(e, w)) {
		return nil, fmt.Errorf("mixed divisor: computed inverse fails u·(1/u) = 1")
	}
	return w, nil
}

// inverseSystem is the augmented system M_A·x = e_0, M_A the matrix of multiplication by
// A = Σ A_i y^i on the power basis (column j holds A·y^j reduced by y^n = g).
func (c *MixedRadicalCurve) inverseSystem(e *mxElem) [][]mxPoly {
	n := c.n
	m := make([][]mxPoly, n)
	for i := range m {
		m[i] = make([]mxPoly, n+1)
	}
	for j := 0; j < n; j++ {
		for i := 0; i < n; i++ {
			if mxIsZero(e.A[i]) {
				continue
			}
			entry := e.A[i]
			if i+j >= n {
				entry = c.F.mul(entry, c.g)
			}
			row := (i + j) % n
			m[row][j] = mxAdd(m[row][j], entry)
		}
	}
	m[0][n] = mxOne()
	return m
}

func (F *mxField) scaleElemCoeffs(a []mxPoly, f mxPoly) []mxPoly {
	out := make([]mxPoly, len(a))
	for i := range a {
		out[i] = F.mul(a[i], f)
	}
	return out
}

// mxFractionFreeSolve runs fraction-free Gauss-Jordan elimination on the n×(n+1) augmented
// polynomial matrix m (modified in place); on success every diagonal entry is ±det and the last
// column holds the corresponding multiple of the solution. ok=false on a singular matrix or an
// inexact division.
func (F *mxField) fractionFreeSolve(m [][]mxPoly, n int) (*mxElem, bool) {
	prev := mxOne()
	for k := 0; k < n; k++ {
		piv := -1
		for r := k; r < n; r++ {
			if !mxIsZero(m[r][k]) {
				piv = r
				break
			}
		}
		if piv < 0 {
			return nil, false
		}
		m[k], m[piv] = m[piv], m[k]
		for i := 0; i < n; i++ {
			if i == k {
				continue
			}
			for j := 0; j <= n; j++ {
				if j == k {
					continue
				}
				num := mxSub(F.mul(m[k][k], m[i][j]), F.mul(m[i][k], m[k][j]))
				q, ok := F.exactDiv(num, prev)
				if !ok {
					return nil, false
				}
				m[i][j] = q
			}
			m[i][k] = nil
		}
		prev = m[k][k]
	}
	det := m[0][0]
	if mxIsZero(det) {
		return nil, false
	}
	out := &mxElem{A: make([]mxPoly, n)}
	for i := 0; i < n; i++ {
		switch {
		case mxEqual(m[i][i], det):
			out.A[i] = m[i][n]
		case mxEqual(m[i][i], mxNeg(det)):
			out.A[i] = mxNeg(m[i][n])
		default:
			return nil, false
		}
	}
	lcInv := F.cinv(mxLC(det))
	out.den = F.scale(det, lcInv)
	for i := range out.A {
		out.A[i] = F.scale(out.A[i], lcInv)
	}
	return out, true
}

// elemMul returns a·b, reduced by y^n = g, over the product denominator.
func (c *MixedRadicalCurve) elemMul(a, b *mxElem) *mxElem {
	prod := c.F.yMulMod(mxYPoly(a.A), mxYPoly(b.A), c.n, c.g, nil)
	return &mxElem{A: []mxPoly(prod), den: c.F.mul(a.den, b.den)}
}

func (c *MixedRadicalCurve) elemIsOne(e *mxElem) bool {
	for i := 1; i < len(e.A); i++ {
		if !mxIsZero(e.A[i]) {
			return false
		}
	}
	return mxEqual(e.A[0], e.den)
}

// unramifiedGroupMin returns min over the places of a group of v(B), B = Σ b_i y^i integral at P,
// for the radicand gRed of this chart: (val, true) when that minimum is val < N, (N, false) when
// it is at least N. T is the group's cofactor (F mod P)/φ.
func (c *MixedRadicalCurve) unramifiedGroupMin(P mxPoly, T mxYPoly, B []mxPoly, gRed mxPoly, N int) (int, bool) {
	if N <= 0 {
		return 0, false
	}
	M := c.F.pow(P, N)
	gM := c.F.mod(gRed, M)
	bRed := make(mxYPoly, c.n)
	for i := 0; i < c.n && i < len(B); i++ {
		bRed[i] = c.F.mod(B[i], M)
	}
	tRed := c.F.yReduce(c.F.yReduceCoeffs(T, M), c.n, gM, M)
	prod := c.F.yMulMod(bRed, c.F.yPowMod(tRed, N, c.n, gM, M), c.n, gM, M)
	val := N
	for _, coef := range prod {
		if mxIsZero(coef) {
			continue
		}
		if v := c.F.multiplicity(P, coef); v < val {
			val = v
		}
	}
	return val, val < N
}

// checkFinitePrime verifies v = sign·coeff at every place over the prime of the groups gs.
func (c *MixedRadicalCurve) checkFinitePrime(gs []*mxGroup, x *mxElem, sign int) (bool, string) {
	P := gs[0].P
	pieces, mults := c.F.refineByAll(P, []mxPoly{x.den})
	for k, pc := range pieces {
		mu := mults[0][k]
		for _, grp := range gs {
			t := sign * grp.coeff
			switch grp.kind {
			case mxPartiallyRamified:
				if !c.checkPartial(grp, pc, x, mu, sign) {
					return false, "incorrect valuation over a partially ramified prime"
				}
			case mxTotallyRamified:
				v, ok := c.F.ramifiedMinValuation(c.n, grp.m, pc, x.A)
				if !ok || v-c.n*mu != t {
					return false, fmt.Sprintf("valuation %d (not %d) at the ramified place over %v",
						v-c.n*mu, t, mxToRF(pc, c.thetaVar))
				}
			default:
				if t+mu < 0 {
					return false, fmt.Sprintf("valuation at least %d (not %d) at a group over %v",
						-mu, t, mxToRF(pc, c.thetaVar))
				}
				val, exact := c.unramifiedGroupMin(pc, grp.T, x.A, c.g, t+mu+1)
				if !exact || val != t+mu {
					return false, fmt.Sprintf("minimal valuation %d (not %d) at a group over %v",
						val-mu, t, mxToRF(pc, c.thetaVar))
				}
			}
		}
	}
	return true, ""
}

// ramifiedMinValuation is min_i (n·ν_P(a_i) + i·m) over the nonzero a_i: the minimum over the
// totally ramified places over the factors of P of v_p(Σ a_i y^i).
func (F *mxField) ramifiedMinValuation(n, m int, P mxPoly, a []mxPoly) (int, bool) {
	best, found := 0, false
	for i, ai := range a {
		if mxIsZero(ai) {
			continue
		}
		v := n*F.multiplicity(P, ai) + i*m
		if !found || v < best {
			best, found = v, true
		}
	}
	return best, found
}

// checkOffSupport proves x integral at every finite prime outside the support.
func (c *MixedRadicalCurve) checkOffSupport(D *mxDivisor, x *mxElem) (bool, string) {
	for i, a := range x.A {
		if mxIsZero(a) {
			continue
		}
		num := c.F.mul(a, c.d[i])
		bad, _ := c.F.exactDiv(x.den, c.F.gcd(x.den, num))
		for _, row := range D.finite {
			P := row[0].P
			for {
				gg := c.F.gcd(bad, P)
				if mxDeg(gg) < 1 {
					break
				}
				bad, _ = c.F.exactDiv(bad, gg)
			}
		}
		if mxDeg(bad) >= 1 {
			return false, fmt.Sprintf("pole at a place over %v outside the support", mxToRF(c.F.monic(bad), c.thetaVar))
		}
	}
	return true, ""
}

// checkInfinity verifies v = sign·coeff at every place at infinity (coefficient 0 when D has no
// infinite group).
func (c *MixedRadicalCurve) checkInfinity(D *mxDivisor, x *mxElem, sign int) (bool, string) {
	degDen := mxDeg(x.den)
	if !D.infiniteSupport() {
		// u integral at infinity: coordinates a_i·θ^ρ_i in the infinite integral basis y^i/θ^ρ_i
		// have degree <= 0.
		for i, a := range x.A {
			if !mxIsZero(a) && mxDeg(a)-degDen+c.rho[i] > 0 {
				return false, "pole at infinity"
			}
		}
		return true, ""
	}
	switch c.infKind {
	case mxPartiallyRamified:
		for _, grp := range D.infinite {
			if !c.checkPartial(grp, grp.P, x, 0, sign) {
				return false, "incorrect valuation over a partially ramified infinity"
			}
		}
		return true, ""
	case mxTotallyRamified:
		t := sign * D.infinite[0].coeff
		best, found := 0, false
		for i, a := range x.A {
			if mxIsZero(a) {
				continue
			}
			v := -c.n*(mxDeg(a)-degDen) - i*c.delta
			if !found || v < best {
				best, found = v, true
			}
		}
		if !found || best != t {
			return false, fmt.Sprintf("valuation %d (not %d) at infinity", best, t)
		}
		return true, ""
	case mxUnramified:
		mu, B, ok := c.chartCoefficients(x, D)
		if !ok {
			return false, "could not expand at infinity"
		}
		for _, grp := range D.infinite {
			t := sign * grp.coeff
			target := t - mu
			if target < 0 {
				return false, fmt.Sprintf("valuation at least %d (not %d) at a group at infinity", mu, t)
			}
			Bt := B(target + 1)
			val, exact := c.unramifiedGroupMin(mxChartS(), grp.T, Bt, c.ghat, target+1)
			if !exact || val != target {
				return false, fmt.Sprintf("minimal valuation %d (not %d) at a group at infinity", val+mu, t)
			}
		}
		return true, ""
	default:
		return false, "the places at infinity are partially ramified"
	}
}

func mxChartS() mxPoly {
	return mxPoly{polynomial.NewRationalZero(), polynomial.NewRationalOne()}
}

// chartCoefficients writes x = s^μ·Σ B_i(s)·Y^i in the chart at infinity (unramified case,
// mInf = 0, y = Y·θ^c) with B_i ∈ k[[s]]: a_i(θ)θ^(c·i) = s^(e_i)·rev(A_i)/rev(den) with
// e_i = deg den − deg A_i − c·i, and μ = min e_i. The returned closure gives the B_i modulo s^N.
func (c *MixedRadicalCurve) chartCoefficients(x *mxElem, _ *mxDivisor) (int, func(int) []mxPoly, bool) {
	degDen := mxDeg(x.den)
	e := make([]int, c.n)
	mu, found := 0, false
	for i, a := range x.A {
		if mxIsZero(a) {
			continue
		}
		e[i] = degDen - mxDeg(a) - c.c*i
		if !found || e[i] < mu {
			mu, found = e[i], true
		}
	}
	if !found {
		return 0, nil, false
	}
	revDen := mxReverse(x.den, degDen)
	return mu, func(N int) []mxPoly {
		M := c.F.pow(mxChartS(), N)
		inv, ok := c.F.invMod(revDen, M)
		if !ok {
			return nil
		}
		out := make([]mxPoly, c.n)
		for i, a := range x.A {
			if mxIsZero(a) {
				continue
			}
			term := c.F.mul(mxMonomial(polynomial.NewRationalOne(), e[i]-mu), mxReverse(a, mxDeg(a)))
			out[i] = c.F.mod(c.F.mul(term, inv), M)
		}
		return out
	}, true
}

// verifyElem proves div(u) = D exactly, or refutes it with a reason.
func (c *MixedRadicalCurve) verifyElem(D *mxDivisor, u *mxElem) (bool, string, error) {
	if u.isZero() {
		return false, "the zero element has no divisor", nil
	}
	w, err := c.elemInverse(u)
	if err != nil {
		return false, "", err
	}
	for _, side := range []struct {
		x    *mxElem
		sign int
		name string
	}{{u, 1, "u"}, {w, -1, "1/u"}} {
		if ok, why := c.checkOffSupport(D, side.x); !ok {
			return false, side.name + ": " + why, nil
		}
		for _, row := range D.finite {
			if ok, why := c.checkFinitePrime(row, side.x, side.sign); !ok {
				return false, side.name + ": " + why, nil
			}
		}
		if ok, why := c.checkInfinity(D, side.x, side.sign); !ok {
			return false, side.name + ": " + why, nil
		}
	}
	return true, "", nil
}

// VerifyPrincipalGenerator decides exactly whether div(u) = D. It returns (true, "", nil) when
// every place has the prescribed order, (false, reason, nil) when some place does not, and an
// error for malformed or unsupported input.
func (c *MixedRadicalCurve) VerifyPrincipalGenerator(groups []MixedPlaceGroup, u *AlgebraicFunction) (bool, string, error) {
	D, err := c.resolveDivisor(groups)
	if err != nil {
		return false, "", err
	}
	e, err := c.elemFromAlgebraic(u)
	if err != nil {
		return false, "", err
	}
	return c.verifyElem(D, e)
}
