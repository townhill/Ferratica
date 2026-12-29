package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// The coupled differential system of Bronstein, Symbolic Integration I (2nd ed.), Chapter 8
// (Ferratica-nesgr). Read from Bronstein/Images/Chapter 8/ and Chapter 6/ (page_N.png is
// printed page N-16):
//
//	p.257 (8.1)-(8.3): with y = y1 + y2*s, s^2 = a in Const(K), sqrt(a) not in K, the system
//	        Dy1 + f1*y1 + a*f2*y2 = g1,  Dy2 + f2*y1 + f1*y2 = g2               (8.2)
//	      is the Risch differential equation Dy + (f1 + f2*s)y = g1 + g2*s over K(s) (8.3);
//	      (8.1) is a = -1.
//	p.258: run Chapter 6 on (8.3) up to and including SPDE. That either proves (8.3) has no
//	      solution, or reduces it to Dq + bq = c over k(s)[t] with an upper bound n on deg q
//	      (n is an INPUT from Chapter 6, never invented). The non-cancellation cases (Sect. 6.5)
//	      then apply unchanged; only the cancellation cases need the direct algorithms below,
//	      which recurse into coupled systems over k instead of Risch equations over k(s).
//	p.259 (8.4): Dq + bq = c over k(s)[t] as a system over k[t].
//	p.260 CoupledDECancelPrim, p.262 CoupledDECancelExp, pp.263-264 the nonlinear case (no
//	      general algorithm), p.265 CoupledDECancelTan; Ex 8.4.1 pp.265-267.
//	Chapter 6: WeakNormalizer p.183, Theorem 6.1.2 p.184, Corollary 6.1.1 and RdeNormalDenominator
//	      p.185, RdeBoundDegreeBase p.199 (Corollary 6.3.1), SPDE p.203 (Theorem 6.4.1),
//	      PolyRischDENoCancel1/2/3 pp.208-210 (Lemma 6.5.1, p.206).
//
// Every arithmetic operation is EXACT in k(s): an element is a pair (u, v) = u + v*s of elements
// of k, multiplied with s^2 = a and inverted through the norm u^2 - a*v^2, which is nonzero for a
// nonzero element because sqrt(a) is not in k. s is never a free symbol: treating it as one would
// compute gcds over k(s)[t] as if s were transcendental, where gcd(t - s, t^2 - a) = 1, and a
// too-small gcd turns into a false "no solution".
//
// What is decided:
//   - the system over a field of constants (D = 0 on k): it reads f*y = g;
//   - the system over k = C(x), D = d/dx, C = Q(free parameters) (the base case), by Chapter 6 over
//     C(s)(x) (weak normalizer, normal denominator, Corollary 6.3.1, SPDE, Lemma 6.5.1);
//   - the polynomial problem (8.4) over k[t] for a monomial t over such a k, by the bound of
//     Sect. 6.3, the non-cancellation boxes and the three cancellation boxes.
// Everything else (a coefficient field higher in a tower, a nonlinear cancellation, a constant
// a other than -1) is rdeUndecided with a reason, never "no solution" (CLAUDE.md: declining is not
// a proof).
//
// Printed typos read on the page images and NOT propagated (Bronstein map §9, items 8-9):
//   - p.265, CoupledDECancelTan, the system in the box comment prints entry (2,2) as b0 + n*eta*t.
//     (8.4) with a = -1 has b1 = b0 - n*eta*t on both diagonal entries (p.264, and (8.15) in
//     Ex 8.4.1 has -2t on both).
//   - p.262, CoupledDECancelExp, tests deg(p2) <= n where deg(q2) <= n is meant.
//   - p.209, PolyRischDENoCancel2 computes m <- deg(c) - delta + 1 whenever n != 0 and reports
//     "no solution" when m < 0. But deg(c) < delta - 1 forces q in k (Lemma 6.5.1(ii): a q of
//     positive degree gives deg(Dq + bq) >= delta), the case of the box's m = 0 branch. It occurs
//     with n = +infinity (Dq = 1, t = tan(x), q = x) and also mid-loop with an exact bound:
//     t = tan(x), b = 1, q = t^2 + 2 gives n = 2, removes t^2, and is left with c = 2 and n = 1,
//     where the box reports "no solution". Here m = max(0, deg(c) - delta + 1). The m = 0 branch
//     with b = 0 is the integration problem Dq = c in k, which the box's deg(b) != deg(c) test
//     (deg 0 = -infinity) would reject.
// The boxes accept n = +infinity; n is taken from the bound of Sect. 6.3 when no bound is given.

// NoSolutionCertificate records why a step of the decision procedure proved that an equation has
// no solution: the algorithm box, the theorem that turns the failed test into a proof, and the
// instance's failed test. It is the structured counterpart of a "no solution" verdict; steps mode
// (Ferratica-6ebwt) renders it.
type NoSolutionCertificate struct {
	// StepID links the certificate to the DerivationStep that produced it in a steps-mode
	// derivation run (derivation.go); empty outside one.
	StepID    string
	Step      string // the algorithm box, e.g. "RdeNormalDenominator (Bronstein p.185)"
	Theorem   string // e.g. "Corollary 6.1.1(ii), p.185"
	Statement string // the failed test for this instance
	// Inner is the certificate of the sub-problem whose failure this step turned into its own,
	// e.g. the coupled system (5.20) inside IntegrateHypertangentReduced.
	Inner *NoSolutionCertificate
	// coefficientFieldProof is the verdict proved for the integrand of the coefficient field, when this
	// is its certificate (coefficient_field_proof.go).
	coefficientFieldProof string
}

func (c *NoSolutionCertificate) String() string {
	if c == nil {
		return ""
	}
	s := c.Step + ": " + c.Statement + " (" + c.Theorem + ")"
	if c.Inner != nil {
		s += "; because " + c.Inner.String()
	}
	return s
}

func newNoSolution(step, theorem, format string, args ...any) *NoSolutionCertificate {
	return &NoSolutionCertificate{Step: step, Theorem: theorem, Statement: fmt.Sprintf(format, args...)}
}

// ---------------------------------------------------------------------------------------------
// Exact arithmetic in k(s), s^2 = a.
// ---------------------------------------------------------------------------------------------

// ksElem is u + v*s.
type ksElem struct{ u, v *RationalFunc }

// ksPoly is P1 + P2*s with P1, P2 in k[t].
type ksPoly struct{ p1, p2 *PolyOverField }

// ksArith is the arithmetic of k(s)[t].
type ksArith struct {
	a *RationalFunc // s^2 = a
	t string        // the polynomial variable
}

func ksZero() ksElem                     { return ksElem{rationalZero, rationalZero} }
func ksReal(u *RationalFunc) ksElem      { return ksElem{u, rationalZero} }
func (e ksElem) isZero() bool            { return e.u.IsZero() && e.v.IsZero() }
func (e ksElem) String() string          { return fmt.Sprintf("(%v) + (%v)*s", e.u, e.v) }
func (q ksArith) add(x, y ksElem) ksElem { return ksElem{x.u.Add(y.u), x.v.Add(y.v)} }
func (q ksArith) sub(x, y ksElem) ksElem { return ksElem{x.u.Sub(y.u), x.v.Sub(y.v)} }
func (q ksArith) neg(x ksElem) ksElem    { return ksElem{x.u.Neg(), x.v.Neg()} }

func (q ksArith) mul(x, y ksElem) ksElem {
	return ksElem{x.u.Mul(y.u).Add(q.a.Mul(x.v).Mul(y.v)), x.u.Mul(y.v).Add(x.v.Mul(y.u))}
}

// norm is u^2 - a*v^2, nonzero for x != 0 because sqrt(a) is not in k.
func (q ksArith) norm(x ksElem) *RationalFunc {
	return x.u.Mul(x.u).Sub(q.a.Mul(x.v).Mul(x.v))
}

func (q ksArith) inv(x ksElem) (ksElem, error) {
	n := q.norm(x)
	if n.IsZero() {
		return ksElem{}, fmt.Errorf("coupled system: inverse of zero in k(sqrt(%v))", q.a)
	}
	return ksElem{x.u.Div(n), x.v.Neg().Div(n)}, nil
}

func (q ksArith) div(x, y ksElem) (ksElem, error) {
	yi, err := q.inv(y)
	if err != nil {
		return ksElem{}, err
	}
	return q.mul(x, yi), nil
}

func kspZero() ksPoly { return ksPoly{NewPolyOverFieldZero(), NewPolyOverFieldZero()} }

func kspNorm(p ksPoly) ksPoly {
	return ksPoly{normalizePolyOverFieldInput(p.p1), normalizePolyOverFieldInput(p.p2)}
}

func (q ksArith) pconst(e ksElem) ksPoly {
	return kspNorm(ksPoly{NewPolyOverFieldConst(e.u), NewPolyOverFieldConst(e.v)})
}

func (q ksArith) pmono(e ksElem, deg int) ksPoly {
	return kspNorm(ksPoly{NewPolyOverFieldMonomial(q.t, e.u, deg), NewPolyOverFieldMonomial(q.t, e.v, deg)})
}

func (p ksPoly) isZero() bool { return p.p1.IsZero() && p.p2.IsZero() }

// deg is the degree in t; -1 for the zero polynomial (callers that need deg(0) = -infinity check
// isZero first).
func (p ksPoly) deg() int {
	d := p.p1.Degree()
	if e := p.p2.Degree(); e > d {
		d = e
	}
	return d
}

func (p ksPoly) coeff(i int) ksElem {
	return ksElem{getCoeffAtDegree(p.p1, i), getCoeffAtDegree(p.p2, i)}
}

func (p ksPoly) lc() ksElem { return p.coeff(p.deg()) }

func (p ksPoly) String() string { return fmt.Sprintf("(%v) + (%v)*s", p.p1, p.p2) }

func (q ksArith) padd(x, y ksPoly) ksPoly {
	return kspNorm(ksPoly{x.p1.Add(y.p1), x.p2.Add(y.p2)})
}

func (q ksArith) psub(x, y ksPoly) ksPoly {
	return kspNorm(ksPoly{x.p1.Sub(y.p1), x.p2.Sub(y.p2)})
}

func (q ksArith) pmul(x, y ksPoly) ksPoly {
	aP := NewPolyOverFieldConst(q.a)
	return kspNorm(ksPoly{
		x.p1.Mul(y.p1).Add(aP.Mul(x.p2).Mul(y.p2)),
		x.p1.Mul(y.p2).Add(x.p2.Mul(y.p1)),
	})
}

func (q ksArith) pscale(e ksElem, x ksPoly) ksPoly { return q.pmul(q.pconst(e), x) }

func (q ksArith) pderiv(D *DiffOperator, x ksPoly) (ksPoly, error) {
	d1, err := D.DerivPolyOverField(x.p1)
	if err != nil {
		return ksPoly{}, err
	}
	d2, err := D.DerivPolyOverField(x.p2)
	if err != nil {
		return ksPoly{}, err
	}
	return kspNorm(ksPoly{d1, d2}), nil // D(s) = 0 (Lemma 3.3.2)
}

// pdivmod is division with remainder in k(s)[t].
func (q ksArith) pdivmod(A, B ksPoly) (ksPoly, ksPoly, error) {
	if B.isZero() {
		return ksPoly{}, ksPoly{}, fmt.Errorf("coupled system: division by zero in k(s)[%s]", q.t)
	}
	lbi, err := q.inv(B.lc())
	if err != nil {
		return ksPoly{}, ksPoly{}, err
	}
	Q, R := kspZero(), kspNorm(A)
	db := B.deg()
	for !R.isZero() && R.deg() >= db {
		term := q.pmono(q.mul(R.lc(), lbi), R.deg()-db)
		Q = q.padd(Q, term)
		next := q.psub(R, q.pmul(term, B))
		if !next.isZero() && next.deg() >= R.deg() {
			return ksPoly{}, ksPoly{}, fmt.Errorf("coupled system: division in k(s)[%s] did not lower the degree", q.t)
		}
		R = next
	}
	return Q, R, nil
}

// pmonic divides p by its leading coefficient.
func (q ksArith) pmonic(p ksPoly) (ksPoly, error) {
	if p.isZero() {
		return p, nil
	}
	li, err := q.inv(p.lc())
	if err != nil {
		return ksPoly{}, err
	}
	return q.pscale(li, p), nil
}

// pgcd is the monic gcd in k(s)[t] (Euclid over the field k(s)).
func (q ksArith) pgcd(A, B ksPoly) (ksPoly, error) {
	A, B = kspNorm(A), kspNorm(B)
	for !B.isZero() {
		_, R, err := q.pdivmod(A, B)
		if err != nil {
			return ksPoly{}, err
		}
		A, B = B, R
	}
	return q.pmonic(A)
}

// pexquo divides A by B, reporting whether the division is exact.
func (q ksArith) pexquo(A, B ksPoly) (ksPoly, bool, error) {
	Q, R, err := q.pdivmod(A, B)
	if err != nil {
		return ksPoly{}, false, err
	}
	return Q, R.isZero(), nil
}

// pextEuclid is Bronstein's ExtendedEuclidean(a, b, c): (s, t) with s*a + t*b = c and
// deg(s) < deg(b), or ok = false when gcd(a, b) does not divide c.
func (q ksArith) pextEuclid(a, b, c ksPoly) (ksPoly, ksPoly, bool, error) {
	// Extended Euclid: r0 = a = s0*a + t0*b, r1 = b = s1*a + t1*b.
	r0, r1 := kspNorm(a), kspNorm(b)
	s0, s1 := q.pconst(ksReal(rationalOne)), kspZero()
	t0, t1 := kspZero(), q.pconst(ksReal(rationalOne))
	for !r1.isZero() {
		Q, R, err := q.pdivmod(r0, r1)
		if err != nil {
			return ksPoly{}, ksPoly{}, false, err
		}
		r0, r1 = r1, R
		s0, s1 = s1, q.psub(s0, q.pmul(Q, s1))
		t0, t1 = t1, q.psub(t0, q.pmul(Q, t1))
	}
	// r0 = g = s0*a + t0*b.
	cq, exact, err := q.pexquo(c, r0)
	if err != nil {
		return ksPoly{}, ksPoly{}, false, err
	}
	if !exact {
		return ksPoly{}, ksPoly{}, false, nil
	}
	s := q.pmul(s0, cq)
	t := q.pmul(t0, cq)
	if !b.isZero() && b.deg() > 0 {
		qq, rr, err := q.pdivmod(s, b)
		if err != nil {
			return ksPoly{}, ksPoly{}, false, err
		}
		s = rr
		t = q.padd(t, q.pmul(qq, a))
	}
	return s, t, true, nil
}

// presultant is resultant_t(A, B) over the field k(s) (Euclid's recurrence).
func (q ksArith) presultant(A, B ksPoly) (ksElem, error) {
	A, B = kspNorm(A), kspNorm(B)
	if A.isZero() || B.isZero() {
		return ksZero(), nil
	}
	res := ksReal(rationalOne)
	for {
		m, n := A.deg(), B.deg()
		if n == 0 {
			return q.mul(res, q.pow(B.lc(), m)), nil
		}
		if m == 0 {
			return q.mul(res, q.pow(A.lc(), n)), nil
		}
		_, R, err := q.pdivmod(A, B)
		if err != nil {
			return ksElem{}, err
		}
		if R.isZero() {
			return ksZero(), nil
		}
		// res(A, B) = (-1)^(mn) lc(B)^(m - deg R) res(B, R).
		f := q.pow(B.lc(), m-R.deg())
		if (m*n)%2 == 1 {
			f = q.neg(f)
		}
		res = q.mul(res, f)
		A, B = B, R
	}
}

func (q ksArith) pow(e ksElem, n int) ksElem {
	out := ksReal(rationalOne)
	for i := 0; i < n; i++ {
		out = q.mul(out, e)
	}
	return out
}

// ppow is p^n in k(s)[t].
func (q ksArith) ppow(p ksPoly, n int) ksPoly {
	out := q.pconst(ksReal(rationalOne))
	for i := 0; i < n; i++ {
		out = q.pmul(out, p)
	}
	return out
}

// evalAtS evaluates p in k[t] at t = s: sum_j p_j s^j = (sum_{j even} p_j a^(j/2)) +
// (sum_{j odd} p_j a^((j-1)/2)) s.
func (q ksArith) evalAtS(p *PolyOverField) ksElem {
	p = normalizePolyOverFieldInput(p)
	out := ksZero()
	for j := 0; j <= p.Degree(); j++ {
		c := getCoeffAtDegree(p, j)
		if c == nil || c.IsZero() {
			continue
		}
		pw := rationalOne
		for i := 0; i < j/2; i++ {
			pw = pw.Mul(q.a)
		}
		if j%2 == 0 {
			out.u = out.u.Add(c.Mul(pw))
		} else {
			out.v = out.v.Add(c.Mul(pw))
		}
	}
	return out
}

// ---------------------------------------------------------------------------------------------
// Rational functions over k(s): N/Dn with N, Dn in k(s)[t], Dn monic and coprime to N.
// ---------------------------------------------------------------------------------------------

type ksRat struct{ num, den ksPoly }

func (q ksArith) reduceRat(num, den ksPoly) (ksRat, error) {
	if num.isZero() {
		return ksRat{kspZero(), q.pconst(ksReal(rationalOne))}, nil
	}
	g, err := q.pgcd(num, den)
	if err != nil {
		return ksRat{}, err
	}
	n, ok1, err := q.pexquo(num, g)
	if err != nil {
		return ksRat{}, err
	}
	d, ok2, err := q.pexquo(den, g)
	if err != nil {
		return ksRat{}, err
	}
	if !ok1 || !ok2 {
		return ksRat{}, fmt.Errorf("coupled system: gcd does not divide")
	}
	li, err := q.inv(d.lc())
	if err != nil {
		return ksRat{}, err
	}
	return ksRat{q.pscale(li, n), q.pscale(li, d)}, nil
}

// ratFromComponents returns f1 + f2*s for f1, f2 in k(t) = Frac(k[t]).
func (q ksArith) ratFromComponents(f1, f2 *RationalFunc) (ksRat, error) {
	n1 := convertPolyMVToPolyOverField(f1.Num, q.t)
	d1 := convertPolyMVToPolyOverField(f1.Den, q.t)
	n2 := convertPolyMVToPolyOverField(f2.Num, q.t)
	d2 := convertPolyMVToPolyOverField(f2.Den, q.t)
	g, err := PolyGCD(d1, d2)
	if err != nil {
		return ksRat{}, err
	}
	d2g, rem, err := PolyDivide(d2, g)
	if err != nil || !normalizePolyOverFieldInput(rem).IsZero() {
		return ksRat{}, fmt.Errorf("coupled system: gcd does not divide a denominator")
	}
	L := d1.Mul(d2g)
	m1, r1, err := PolyDivide(L, d1)
	if err != nil || !normalizePolyOverFieldInput(r1).IsZero() {
		return ksRat{}, fmt.Errorf("coupled system: lcm is not a multiple of a denominator")
	}
	m2, r2, err := PolyDivide(L, d2)
	if err != nil || !normalizePolyOverFieldInput(r2).IsZero() {
		return ksRat{}, fmt.Errorf("coupled system: lcm is not a multiple of a denominator")
	}
	num := kspNorm(ksPoly{n1.Mul(m1), n2.Mul(m2)})
	return q.reduceRat(num, kspNorm(ksPoly{L, NewPolyOverFieldZero()}))
}

// components returns (y1, y2) with y = y1 + y2*s, y = N/Dn: y = N*conj(Dn)/norm(Dn).
func (q ksArith) components(r ksRat) (*RationalFunc, *RationalFunc, error) {
	conj := ksPoly{r.den.p1, r.den.p2.Neg()}
	top := q.pmul(r.num, conj)
	nrm := q.pmul(r.den, conj) // in k[t]: its s-part is zero
	if !nrm.p2.IsZero() {
		return nil, nil, fmt.Errorf("coupled system: norm has an s-part")
	}
	den, err := PolyOverFieldToRationalFuncMultivariate(nrm.p1)
	if err != nil {
		return nil, nil, err
	}
	u, err := PolyOverFieldToRationalFuncMultivariate(top.p1)
	if err != nil {
		return nil, nil, err
	}
	v, err := PolyOverFieldToRationalFuncMultivariate(top.p2)
	if err != nil {
		return nil, nil, err
	}
	return u.Div(den), v.Div(den), nil
}

// ---------------------------------------------------------------------------------------------
// Results.
// ---------------------------------------------------------------------------------------------

// coupledFieldResult is a solution (y1, y2) in k x k, a proof that none exists, or undecided.
type coupledFieldResult struct {
	Y1, Y2      *RationalFunc
	Decision    rdeDecision
	Certificate *NoSolutionCertificate
	Reason      string
}

func coupledUndecided(format string, args ...any) *coupledFieldResult {
	return &coupledFieldResult{Decision: rdeUndecided, Reason: fmt.Sprintf(format, args...)}
}

func coupledNone(c *NoSolutionCertificate) *coupledFieldResult {
	return &coupledFieldResult{Decision: rdeDecidedNoSolution, Certificate: c}
}

// coupledMinusOne reports whether a is the constant -1, the only s^2 the callers use ((8.1)).
// sqrt(-1) is not in C(params)(x) (C real), and not in any purely transcendental tower over it.
func coupledMinusOne(a *RationalFunc) bool {
	r, ok := rationalFuncAsRat(a)
	return ok && r.Cmp(big.NewRat(-1, 1)) == 0
}

// ---------------------------------------------------------------------------------------------
// The field problem: (y1, y2) in k x k.
// ---------------------------------------------------------------------------------------------

// coupledSystemOverField solves (8.2) for (y1, y2) in k x k, k the coefficient field described by
// kf, with f1, f2, g1, g2 in k and s^2 = a.
func coupledSystemOverField(kf *rdeCoeffField, a, f1, f2, g1, g2 *RationalFunc) *coupledFieldResult {
	if !coupledMinusOne(a) {
		return coupledUndecided("coupled system: s^2 = %v; only s^2 = -1 is implemented", a)
	}
	for _, r := range []*RationalFunc{f1, f2, g1, g2} {
		if r == nil {
			return coupledUndecided("coupled system: missing coefficient")
		}
	}
	f1, f2, g1, g2 = f1.Simplify(), f2.Simplify(), g1.Simplify(), g2.Simplify()
	if g1.IsZero() && g2.IsZero() {
		return &coupledFieldResult{Y1: rationalZero, Y2: rationalZero, Decision: rdeSolved}
	}
	if kf == nil {
		return coupledUndecided("coupled system: no coefficient field")
	}
	if !kf.pure(f1, f2, g1, g2) {
		return coupledUndecided("coupled system: coefficients involve an algebraic constant or generator")
	}
	q := ksArith{a: a, t: kf.top}
	switch {
	case kf.constant:
		// D vanishes on k: (8.3) reads (f1 + f2 s) y = g1 + g2 s.
		f, g := ksElem{f1, f2}, ksElem{g1, g2}
		if f.isZero() {
			return coupledNone(newNoSolution("CoupledDESystem over a field of constants", "D = 0 on k (p.257)",
				"the system reads 0*y = %v != 0", g))
		}
		y, err := q.div(g, f)
		if err != nil {
			return coupledUndecided("%v", err)
		}
		return &coupledFieldResult{Y1: y.u, Y2: y.v, Decision: rdeSolved}
	case kf.base:
		return coupledSystemBase(q, kf.D, f1, f2, g1, g2)
	}
	return coupledUndecided("coupled system over k = k0(%s): Chapter 6 over k0(sqrt(%v))(%s) up to SPDE (Bronstein p.258) is not implemented above the base field", kf.top, a, kf.top)
}

// coupledSystemBase solves (8.2) over k = C(x), D = d/dx, as the Risch differential equation (8.3)
// over C(s)(x) by Chapter 6 (p.258). D = d/dx has no special polynomials (Corollary 3.4.2, p.95),
// so the normal part of a denominator is the whole denominator and there is no special part.
//
// The system is first put in normal form (coupled_de_ch8_normalize.go): a parametric centroid of
// the poles of f is moved to the origin and the constants are compressed.
func coupledSystemBase(q ksArith, D *DiffOperator, f1, f2, g1, g2 *RationalFunc) *coupledFieldResult {
	if res, ok := coupledSystemBaseNormalized(q, D, f1, f2, g1, g2); ok {
		return res
	}
	return coupledSystemBaseAsGiven(q, D, f1, f2, g1, g2)
}

// coupledSystemBaseAsGiven is coupledSystemBase without the translation.
func coupledSystemBaseAsGiven(q ksArith, D *DiffOperator, f1, f2, g1, g2 *RationalFunc) *coupledFieldResult {
	f, err := q.ratFromComponents(f1, f2)
	if err != nil {
		return coupledUndecided("%v", err)
	}
	g, err := q.ratFromComponents(g1, g2)
	if err != nil {
		return coupledUndecided("%v", err)
	}
	y, dec, cert, reason, err := q.baseRDE(D, f, g)
	if err != nil {
		return coupledUndecided("%v", err)
	}
	switch dec {
	case rdeDecidedNoSolution:
		return coupledNone(cert)
	case rdeUndecided:
		return coupledUndecided("%s", reason)
	}
	y1, y2, err := q.components(y)
	if err != nil {
		return coupledUndecided("%v", err)
	}
	// Every solution is checked against (8.2) before it is returned.
	r1 := D.DerivRationalFunc(y1).Add(f1.Mul(y1)).Add(q.a.Mul(f2).Mul(y2)).Sub(g1).Simplify()
	r2 := D.DerivRationalFunc(y2).Add(f2.Mul(y1)).Add(f1.Mul(y2)).Sub(g2).Simplify()
	if !r1.IsZero() || !r2.IsZero() {
		return coupledUndecided("coupled system: candidate (%v, %v) fails (8.2)", y1, y2)
	}
	return &coupledFieldResult{Y1: y1, Y2: y2, Decision: rdeSolved}
}

// baseRDE solves Dy + f y = g over C(s)(x), D = d/dx: the five steps of p.181 in the base case.
func (q ksArith) baseRDE(D *DiffOperator, f, g ksRat) (ksRat, rdeDecision, *NoSolutionCertificate, string, error) {
	one := q.pconst(ksReal(rationalOne))
	if g.num.isZero() {
		return ksRat{kspZero(), one}, rdeSolved, nil, "", nil
	}
	// Step 1a: weak normalization (Theorem 6.1.1, WeakNormalizer p.183).
	qw, dec, reason, err := q.weakNormalizer(D, f)
	if err != nil || dec == rdeUndecided {
		return ksRat{}, rdeUndecided, nil, reason, err
	}
	fBar, gBar := f, g
	if qw.deg() > 0 {
		dqw, err := q.pderiv(D, qw)
		if err != nil {
			return ksRat{}, rdeUndecided, nil, "", err
		}
		// f - Dqw/qw = (fnum*qw - fden*Dqw)/(fden*qw); g*qw.
		fBar, err = q.reduceRat(q.psub(q.pmul(f.num, qw), q.pmul(f.den, dqw)), q.pmul(f.den, qw))
		if err != nil {
			return ksRat{}, rdeUndecided, nil, "", err
		}
		gBar, err = q.reduceRat(q.pmul(g.num, qw), g.den)
		if err != nil {
			return ksRat{}, rdeUndecided, nil, "", err
		}
	}
	// Step 1b: RdeNormalDenominator (Theorem 6.1.2, Corollary 6.1.1, p.185).
	dn, en := fBar.den, gBar.den
	p, err := q.pgcd(dn, en)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	den, err := q.pderiv(D, en)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	g1, err := q.pgcd(en, den)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	dp, err := q.pderiv(D, p)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	g2, err := q.pgcd(p, dp)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	h, ok, err := q.pexquo(g1, g2)
	if err != nil || !ok {
		return ksRat{}, rdeUndecided, nil, "RdeNormalDenominator: gcd(p, Dp) does not divide gcd(e_n, De_n)", err
	}
	dnh2 := q.pmul(dn, q.pmul(h, h))
	cofactor, divides, err := q.pexquo(dnh2, en)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	if !divides {
		return ksRat{}, rdeDecidedNoSolution, newNoSolution("RdeNormalDenominator (Bronstein p.185)", "Corollary 6.1.1(ii), p.185",
			"e_n = %v does not divide d_n*h^2 = %v in C(sqrt(-1))[%s]", en, dnh2, q.t), "", nil
	}
	dh, err := q.pderiv(D, h)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	A := q.pmul(dn, h)                               // d_n h
	B := q.psub(q.pmul(h, fBar.num), q.pmul(dn, dh)) // d_n h f - d_n Dh
	C := q.pmul(cofactor, gBar.num)                  // d_n h^2 g
	// Step 3: RdeBoundDegreeBase (Corollary 6.3.1, p.199).
	n, ndec, nreason := q.boundDegreeBase(A, B, C)
	if ndec != rdeSolved {
		return ksRat{}, rdeUndecided, nil, nreason, nil
	}
	// Step 4: SPDE (Theorem 6.4.1, p.203).
	bbar, cbar, m, alpha, beta, sdec, scert, err := q.spde(D, A, B, C, n)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	if sdec == rdeDecidedNoSolution {
		return ksRat{}, rdeDecidedNoSolution, scert, "", nil
	}
	// Step 5: Dh + bbar h = cbar with D = d/dx (Lemma 6.5.1).
	hh, pdec, pcert, err := q.basePolyRDE(D, bbar, cbar, m)
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	if pdec == rdeDecidedNoSolution {
		return ksRat{}, rdeDecidedNoSolution, pcert, "", nil
	}
	top := q.padd(q.pmul(alpha, hh), beta)
	y, err := q.reduceRat(top, q.pmul(h, qw))
	if err != nil {
		return ksRat{}, rdeUndecided, nil, "", err
	}
	return y, rdeSolved, nil, "", nil
}

// weakNormalizer is WeakNormalizer (p.183) over C(s)(x) with D = d/dx: every polynomial is normal,
// so d_n is the whole denominator.
func (q ksArith) weakNormalizer(D *DiffOperator, f ksRat) (ksPoly, rdeDecision, string, error) {
	one := q.pconst(ksReal(rationalOne))
	if f.num.isZero() || f.den.deg() <= 0 {
		return one, rdeSolved, "", nil
	}
	dn := f.den
	ddn, err := q.pderiv(D, dn)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	g, err := q.pgcd(dn, ddn)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	dstar, _, err := q.pexquo(dn, g)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	gg, err := q.pgcd(dstar, g)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	d1, _, err := q.pexquo(dstar, gg)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	if d1.deg() <= 0 {
		return one, rdeSolved, "", nil
	}
	// (a, b) <- ExtendedEuclidean(denominator(f)/d1, d1, numerator(f)).
	cof, _, err := q.pexquo(dn, d1)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	aw, _, ok, err := q.pextEuclid(cof, d1, f.num)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	if !ok {
		return ksPoly{}, rdeUndecided, "", fmt.Errorf("weak normalizer: den(f)/d1 and d1 are not coprime")
	}
	dd1, err := q.pderiv(D, d1)
	if err != nil {
		return ksPoly{}, rdeUndecided, "", err
	}
	cands, ok, reason := q.positiveIntegerResidues(aw, d1, dd1)
	if !ok {
		return ksPoly{}, rdeUndecided, reason, nil
	}
	out := one
	for _, n := range cands {
		shift := q.psub(aw, q.pscale(ksReal(NewRationalFuncFromInt(n)), dd1))
		G, err := q.pgcd(shift, d1)
		if err != nil {
			return ksPoly{}, rdeUndecided, "", err
		}
		if G.deg() <= 0 {
			continue // n is not a root of r
		}
		out = q.pmul(out, q.ppow(G, n))
	}
	return out, rdeSolved, "", nil
}

// positiveIntegerResidues returns a finite set containing every positive integer root of
// r(z) = resultant_x(a - z*Dd1, d1) in C(s)[z]. r = r1 + r2*s with r1, r2 in C[z]; an integer n is
// a root of r iff it is a root of both, since 1, s are linearly independent over C. Spurious
// candidates are harmless (the caller keeps n only when gcd(a - n Dd1, d1) is nontrivial).
func (q ksArith) positiveIntegerResidues(a, d1, dd1 ksPoly) ([]int, bool, string) {
	zName := generateUniqueVarName(d1.p1, a.p1, "cplZ")
	z := ksReal(NewRationalFunc(NewPolyVar(zName), polyOne))
	P := q.psub(a, q.pscale(z, dd1))
	r, err := q.presultant(P, d1)
	if err != nil {
		return nil, false, fmt.Sprintf("weak normalizer: resultant failed: %v", err)
	}
	rr := r.u
	if rr.IsZero() {
		rr = r.v
	}
	if rr.IsZero() {
		return nil, false, "weak normalizer: resultant vanishes identically"
	}
	rz, err := rdeRationalFuncAsPolyIn(rr.Simplify(), zName)
	if err != nil {
		return nil, false, fmt.Sprintf("weak normalizer: %v", err)
	}
	return coupledIntegerRootCandidates(rz)
}

// coupledIntegerRootCandidates returns the positive integers that may be roots of p in C[z],
// C = Q(free parameters). With parameters, a substitution of integers that keeps deg p is a ring
// homomorphism C -> Q, so every integer root of p is a root of the specialized polynomial.
func coupledIntegerRootCandidates(p *PolyOverField) ([]int, bool, string) {
	p = normalizePolyOverFieldInput(p)
	if p.Degree() <= 0 {
		return nil, true, ""
	}
	params := map[string]bool{}
	for j := 0; j <= p.Degree(); j++ {
		for _, v := range rdeSortedVariables(getCoeffAtDegree(p, j)) {
			params[v] = true
		}
	}
	names := make([]string, 0, len(params))
	for v := range params {
		names = append(names, v)
	}
	// The specialization primes below are assigned by index, so the order must not be the map's.
	sort.Strings(names)
	primes := rtSpecializationPrimes(8*len(names) + 8)
	for attempt := 0; attempt < 8; attempt++ {
		sp := p
		if len(names) > 0 {
			subs := map[string]*RationalFunc{}
			for i, v := range names {
				subs[v] = NewRationalConst(big.NewRat(int64(primes[i+attempt*len(names)]+attempt), 1))
			}
			var err error
			sp, err = substituteInPolyOverFieldCoeffs(p, subs)
			if err != nil || sp == nil || normalizePolyOverFieldInput(sp).Degree() != p.Degree() {
				continue
			}
		}
		roots, _, decided := rdeIntegerRootsQ(normalizePolyOverFieldInput(sp))
		if !decided {
			return nil, false, "integer roots of a residue polynomial not decided"
		}
		out := []int{}
		for _, r := range roots {
			if r.Sign() <= 0 {
				continue
			}
			if !r.IsInt64() || r.Int64() > rdeMaxIndex {
				return nil, false, fmt.Sprintf("integer residue %v exceeds the index cap %d (CLAUDE.md §7 override, rdeMaxIndex)", r, rdeMaxIndex)
			}
			out = append(out, int(r.Int64()))
		}
		return out, true, ""
	}
	return nil, false, "no degree-preserving specialization of the parameters found"
}

// boundDegreeBase is RdeBoundDegreeBase (p.199) over C(s)[x]. deg(0) = -infinity.
func (q ksArith) boundDegreeBase(A, B, C ksPoly) (int, rdeDecision, string) {
	const negInf = -1 << 30
	deg := func(p ksPoly) int {
		if p.isZero() {
			return negInf
		}
		return p.deg()
	}
	da, db, dc := deg(A), deg(B), deg(C)
	n := dc - imax(db, da-1)
	if n < 0 {
		n = 0
	}
	if db == da-1 {
		// m = -lc(B)/lc(A) in C(s); m is in Z iff its s-part vanishes and its C-part is an integer.
		m, err := q.div(q.neg(B.lc()), A.lc())
		if err != nil {
			return 0, rdeUndecided, err.Error()
		}
		if mi, ok := coupledIntegerOf(m); ok {
			if mi > rdeMaxIndex {
				return 0, rdeUndecided, fmt.Sprintf("degree bound %d exceeds the index cap (CLAUDE.md §7 override, rdeMaxIndex)", mi)
			}
			n = imax(n, imax(mi, dc-db))
		}
	}
	return n, rdeSolved, ""
}

// coupledIntegerOf reports whether e = u + v s is a rational integer: v = 0 and u in Z. u is in
// C = Q(free parameters), where an element that mentions a parameter is not a rational number.
func coupledIntegerOf(e ksElem) (int, bool) {
	if !e.v.IsZero() {
		return 0, false
	}
	r, ok := rationalFuncAsRat(e.u)
	if !ok || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	return int(r.Num().Int64()), true
}

func imax(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// spde is SPDE(a, b, c, D, n) (p.203) over k(s)[t].
func (q ksArith) spde(D *DiffOperator, a, b, c ksPoly, n int) (ksPoly, ksPoly, int, ksPoly, ksPoly, rdeDecision, *NoSolutionCertificate, error) {
	zero, one := kspZero(), q.pconst(ksReal(rationalOne))
	if n < 0 {
		if c.isZero() {
			return zero, zero, 0, zero, zero, rdeSolved, nil, nil
		}
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeDecidedNoSolution,
			newNoSolution("SPDE (Bronstein p.203)", "Theorem 6.4.1, p.202", "the degree bound is negative and c = %v != 0", c), nil
	}
	g, err := q.pgcd(a, b)
	if err != nil {
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeUndecided, nil, err
	}
	cg, divides, err := q.pexquo(c, g)
	if err != nil {
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeUndecided, nil, err
	}
	if !divides {
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeDecidedNoSolution,
			newNoSolution("SPDE (Bronstein p.203)", "Theorem 6.4.1, p.202", "g = gcd(a, b) = %v does not divide c = %v", g, c), nil
	}
	a, _, _ = q.pexquo(a, g)
	b, _, _ = q.pexquo(b, g)
	c = cg
	if a.deg() == 0 {
		ai, err := q.inv(a.lc())
		if err != nil {
			return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeUndecided, nil, err
		}
		return q.pscale(ai, b), q.pscale(ai, c), n, one, zero, rdeSolved, nil, nil
	}
	// (r, z) <- ExtendedEuclidean(b, a, c): b r + a z = c, deg r < deg a.
	r, z, ok, err := q.pextEuclid(b, a, c)
	if err != nil {
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeUndecided, nil, err
	}
	if !ok {
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeUndecided, nil, fmt.Errorf("SPDE: gcd(a, b) = 1 but c is not in (a, b)")
	}
	da, err := q.pderiv(D, a)
	if err != nil {
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeUndecided, nil, err
	}
	dr, err := q.pderiv(D, r)
	if err != nil {
		return ksPoly{}, ksPoly{}, 0, ksPoly{}, ksPoly{}, rdeUndecided, nil, err
	}
	bb, cc, m, alpha, beta, dec, cert, err := q.spde(D, a, q.padd(b, da), q.psub(z, dr), n-a.deg())
	if err != nil || dec != rdeSolved {
		return bb, cc, m, alpha, beta, dec, cert, err
	}
	return bb, cc, m, q.pmul(a, alpha), q.padd(q.pmul(a, beta), r), rdeSolved, nil, nil
}

// basePolyRDE solves Dq + bq = c in C(s)[x], deg q <= n, D = d/dx: PolyRischDENoCancel1 (p.208)
// when b != 0, and for b = 0 the integration Dq = c, which PolyRischDENoCancel2 (p.209) computes
// with delta = 0 and lambda = lc(Dx) = 1.
func (q ksArith) basePolyRDE(D *DiffOperator, b, c ksPoly, n int) (ksPoly, rdeDecision, *NoSolutionCertificate, error) {
	if c.isZero() {
		return kspZero(), rdeSolved, nil, nil
	}
	if !b.isZero() {
		return q.noCancel1(D, b, c, n)
	}
	m := c.deg() + 1
	if n < 0 || m > n {
		return ksPoly{}, rdeDecidedNoSolution, newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "Lemma 6.5.1(ii), p.206",
			"b = 0 and the integral of c = %v has degree %d > n = %d", c, m, n), nil
	}
	out := kspZero()
	for j := 0; j <= c.deg(); j++ {
		e := c.coeff(j)
		if e.isZero() {
			continue
		}
		inv := NewRationalConst(big.NewRat(1, int64(j+1)))
		out = q.padd(out, q.pmono(ksElem{e.u.Mul(inv), e.v.Mul(inv)}, j+1))
	}
	return out, rdeSolved, nil, nil
}

// noCancel1 is PolyRischDENoCancel1 (p.208) over k(s)[t]: b != 0 and either D = d/dt or
// deg b > max(0, delta - 1).
func (q ksArith) noCancel1(D *DiffOperator, b, c ksPoly, n int) (ksPoly, rdeDecision, *NoSolutionCertificate, error) {
	out := kspZero()
	lbi, err := q.inv(b.lc())
	if err != nil {
		return ksPoly{}, rdeUndecided, nil, err
	}
	for !c.isZero() {
		m := c.deg() - b.deg()
		if n < 0 || m < 0 || m > n {
			return ksPoly{}, rdeDecidedNoSolution, newNoSolution("PolyRischDENoCancel1 (Bronstein p.208)", "Lemma 6.5.1(i), p.206",
				"m = deg(c) - deg(b) = %d with c = %v, against the bound n = %d", m, c, n), nil
		}
		p := q.pmono(q.mul(c.lc(), lbi), m)
		out = q.padd(out, p)
		n = m - 1
		dp, err := q.pderiv(D, p)
		if err != nil {
			return ksPoly{}, rdeUndecided, nil, err
		}
		next := q.psub(q.psub(c, dp), q.pmul(b, p))
		if !next.isZero() && next.deg() >= c.deg() {
			return ksPoly{}, rdeUndecided, nil, fmt.Errorf("PolyRischDENoCancel1: the degree of c did not drop")
		}
		c = next
	}
	return out, rdeSolved, nil, nil
}
