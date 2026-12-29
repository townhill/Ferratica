package polynomial

import (
	"errors"
	"fmt"
)

// The polynomial problem (8.4) of Bronstein Ch.8 (p.259) and the adapters that the integrator's
// callers use (Ferratica-nesgr). See coupled_de_ch8.go for the sources and the arithmetic.

// errCoupledSystemUndecided reports that the coupled system was neither solved nor proved to have
// no solution. It is a decline, never "no solution".
var errCoupledSystemUndecided = errors.New("coupled differential system not decided")

// coupledPolyResult is a solution q = q1 + q2*s in k(s)[t] of degree <= n, a proof that none
// exists, or undecided.
type coupledPolyResult struct {
	Q           ksPoly
	Decision    rdeDecision
	Certificate *NoSolutionCertificate
	Reason      string
}

func coupledPolyUndecided(format string, args ...any) *coupledPolyResult {
	return &coupledPolyResult{Decision: rdeUndecided, Reason: fmt.Sprintf(format, args...)}
}

func coupledPolyNone(c *NoSolutionCertificate) *coupledPolyResult {
	return &coupledPolyResult{Decision: rdeDecidedNoSolution, Certificate: c}
}

func coupledPolySolved(q ksPoly) *coupledPolyResult {
	return &coupledPolyResult{Q: q, Decision: rdeSolved}
}

// coupledPolyCtx is a monomial t over k with the data the boxes need.
type coupledPolyCtx struct {
	q      ksArith
	D      *DiffOperator
	field  *DifferentialField
	info   *MonomialInfo
	lambda *RationalFunc  // lambda(t) = lc(Dt)
	k      *rdeCoeffField // the coefficient field below t
	base   bool           // Dt = 1 over a field of constants (D = d/dt)
}

func newCoupledPolyCtx(field *DifferentialField, t string) (*coupledPolyCtx, error) {
	if field == nil || field.DerivOp == nil {
		return nil, fmt.Errorf("coupled system: no derivation")
	}
	D := field.DerivOp
	dt := D.VarDeriv[t]
	if dt == nil || dt.IsZero() {
		return nil, fmt.Errorf("coupled system: %s is not a monomial (D(%s) = 0)", t, t)
	}
	info, err := AnalyzeMonomialWithField(D, t, field)
	if err != nil {
		return nil, err
	}
	if info.Type == MonomialTypeAlgebraic {
		return nil, fmt.Errorf("coupled system: %s is algebraic, not a monomial", t)
	}
	lambda, err := rdeLeadingCoefficientOfDt(D, t)
	if err != nil {
		return nil, err
	}
	k, _, err := newRDECoeffField(D, field, t, 0)
	if err != nil {
		return nil, err
	}
	return &coupledPolyCtx{
		q:      ksArith{a: NewRationalFuncFromInt(-1), t: t},
		D:      D,
		field:  field,
		info:   info,
		lambda: lambda,
		k:      k,
		base:   dt.IsOne() && k.constant,
	}, nil
}

// fieldSolve is CoupledDESystem over k: Dy + b0 y = c0 with b0, c0 in k(s), y in k(s).
func (c *coupledPolyCtx) fieldSolve(b0, c0 ksElem) *coupledFieldResult {
	return coupledSystemOverField(c.k, c.q.a, b0.u, b0.v, c0.u, c0.v)
}

// eta is Dt/t for a hyperexponential t and Dt/(t^2+1) for a hypertangent t (= lambda(t) for both).
func (c *coupledPolyCtx) eta() *RationalFunc {
	if c.info.Eta != nil {
		return c.info.Eta
	}
	return c.lambda
}

// solve finds q in k(s)[t] with Dq + bq = cc and deg q <= n; n < 0 means that no bound was given,
// and the bound of Sect. 6.3 (with a = 1) is used (Bronstein p.258: n comes from Chapter 6).
func (c *coupledPolyCtx) solve(b, cc ksPoly, n int, nKnown bool) *coupledPolyResult {
	b, cc = kspNorm(b), kspNorm(cc)
	if cc.isZero() {
		return coupledPolySolved(kspZero())
	}
	if !c.k.purePoly(b.p1, b.p2, cc.p1, cc.p2) {
		return coupledPolyUndecided("coupled system: coefficients involve an algebraic constant or generator")
	}
	// The coefficients can be free of an algebraic function generator s and their derivatives not
	// (Dt = (x/s)*t for t = exp(s)); the loops below would then read s as a free symbol.
	data := []*RationalFunc{c.D.VarDeriv[c.q.t]}
	for _, p := range []*PolyOverField{b.p1, b.p2, cc.p1, cc.p2} {
		data = append(data, polyCoefficients(p)...)
	}
	if gen := functionGeneratorReachable(c.D, c.field, data...); gen != "" {
		return coupledPolyUndecided("coupled system: derivatives involve the algebraic generator %s", gen)
	}
	if !nKnown {
		bound, dec, reason := c.bound(b, cc)
		if dec != rdeSolved {
			return coupledPolyUndecided("degree bound: %s", reason)
		}
		n = bound
	}
	if c.base {
		if b.isZero() {
			return c.wrapPoly(c.q.basePolyRDE(c.D, b, cc, n))
		}
		return c.wrapPoly(c.q.noCancel1(c.D, b, cc, n))
	}
	const negInf = -1 << 30
	db := negInf
	if !b.isZero() {
		db = b.deg()
	}
	delta := c.info.Delta
	switch {
	case delta <= 1:
		if db > 0 {
			return c.wrapPoly(c.q.noCancel1(c.D, b, cc, n))
		}
		// b in k(s): the cancellation case (p.258, case 1).
		bElem := b.coeff(0)
		switch {
		case b.isZero():
			return c.integrateComponents(cc, n)
		case c.info.Type == MonomialTypePrimitive:
			return c.cancelPrim(bElem, cc, n)
		case c.info.Type == MonomialTypeHyperexponential:
			return c.cancelExp(bElem, cc, n)
		}
		return coupledPolyUndecided("coupled system: monomial %s of kind %v with delta <= 1 is neither primitive nor hyperexponential", c.q.t, c.info.Type)
	case db > delta-1:
		return c.wrapPoly(c.q.noCancel1(c.D, b, cc, n))
	case db < delta-1:
		return c.noCancel2(b, cc, n)
	}
	return c.noCancel3(b, cc, n)
}

func (c *coupledPolyCtx) wrapPoly(q ksPoly, dec rdeDecision, cert *NoSolutionCertificate, err error) *coupledPolyResult {
	if err != nil {
		return coupledPolyUndecided("%v", err)
	}
	switch dec {
	case rdeSolved:
		return coupledPolySolved(q)
	case rdeDecidedNoSolution:
		return coupledPolyNone(cert)
	}
	return coupledPolyUndecided("not decided")
}

// bound is the degree bound of Sect. 6.3 for Dq + bq = c (a = 1) over k(s)[t]:
// RdeBoundDegreePrim p.198, RdeBoundDegreeBase p.199, RdeBoundDegreeExp p.200,
// RdeBoundDegreeNonLinear p.201. deg(0) = -infinity.
func (c *coupledPolyCtx) bound(b, cc ksPoly) (int, rdeDecision, string) {
	const negInf = -1 << 30
	deg := func(p ksPoly) int {
		if p.isZero() {
			return negInf
		}
		return p.deg()
	}
	one := c.q.pconst(ksReal(rationalOne))
	if c.base {
		return c.q.boundDegreeBase(one, b, cc)
	}
	db, dc := deg(b), deg(cc)
	switch {
	case c.info.Type == MonomialTypePrimitive:
		// d_a = 0. If d_b > 0: n = max(0, d_c - d_b); else n = max(0, d_c + 1). With b in k(s)*,
		// alpha = -b and, if alpha = Dz/z, beta = -(Dz + bz)/z = 0 = m Dt + Dw only for m = 0
		// (Dt is not a derivative in k, Theorem 5.1.1): the refinements never raise n.
		if db > 0 {
			return imax(0, dc-db), rdeSolved, ""
		}
		return imax(0, dc+1), rdeSolved, ""
	case c.info.Type == MonomialTypeHyperexponential:
		n := imax(0, dc-imax(db, 0))
		if db == 0 {
			// alpha = -b; if alpha = m*eta + Dz/z (z in k(s)*) then n = max(n, m). Its real part
			// gives -2 b1 = 2m*eta + Dv/v with v = norm(z) in k*, whose m is unique (Lemma 6.2.2,
			// p.189); taking that candidate over-estimates n at worst, which is still a bound.
			b1 := b.coeff(0).u
			m, dec := c.k.parametricLogDerivative(b1.Mul(NewRationalFuncFromInt(-2)), c.eta().Mul(NewRationalFuncFromInt(2)))
			switch dec {
			case rdeSolved:
				if m > rdeMaxIndex {
					return 0, rdeUndecided, fmt.Sprintf("bound %d exceeds the index cap (CLAUDE.md §7 override, rdeMaxIndex)", m)
				}
				n = imax(n, m)
			case rdeUndecided:
				return 0, rdeUndecided, "RdeBoundDegreeExp: parametric logarithmic derivative in k not decided"
			}
		}
		return n, rdeSolved, ""
	}
	delta := c.info.Delta
	n := imax(0, dc-imax(delta-1, db))
	if db == delta-1 {
		m, err := c.q.div(c.q.neg(b.lc()), ksReal(c.lambda))
		if err != nil {
			return 0, rdeUndecided, err.Error()
		}
		if mi, ok := coupledIntegerOf(m); ok {
			if mi > rdeMaxIndex {
				return 0, rdeUndecided, fmt.Sprintf("bound %d exceeds the index cap (CLAUDE.md §7 override, rdeMaxIndex)", mi)
			}
			n = imax(n, imax(mi, dc-db))
		}
	}
	return n, rdeSolved, ""
}

// integrateComponents solves Dq1 = c1, Dq2 = c2 in k[t] with deg <= n (b = 0, p.259/p.261: two
// integration problems in k[t], decided by the Chapter 6 driver's in-field integration).
func (c *coupledPolyCtx) integrateComponents(cc ksPoly, n int) *coupledPolyResult {
	d, err := newRDEDriverForStep(c.D, c.field, c.q.t)
	if err != nil {
		return coupledPolyUndecided("%v", err)
	}
	out := [2]*PolyOverField{}
	for j, comp := range []*PolyOverField{cc.p1, cc.p2} {
		qj, dec, err := d.polyRDE(NewPolyOverFieldZero(), comp, n)
		if err != nil {
			return coupledPolyUndecided("integration problem D(q) = %v in k[%s]: %v", comp, c.q.t, err)
		}
		switch dec {
		case rdeDecidedNoSolution:
			return coupledPolyNone(newNoSolution("CoupledDESystem, b = 0 (Bronstein p.259)", "in-field integration, Sect. 5.12",
				"D(q) = %v has no solution of degree <= %d in k[%s]", comp, n, c.q.t))
		case rdeUndecided:
			return coupledPolyUndecided("integration problem D(q) = %v in k[%s]: %s", comp, c.q.t, d.reason())
		}
		out[j] = qj
	}
	return coupledPolySolved(kspNorm(ksPoly{out[0], out[1]}))
}

// advance subtracts D(s t^m) + b s t^m from cc and adds s t^m to q (the loop step of the boxes
// p.260 and p.262).
func (c *coupledPolyCtx) advance(b ksElem, q, cc ksPoly, s ksElem, m int) (ksPoly, ksPoly, error) {
	p := c.q.pmono(s, m)
	dp, err := c.q.pderiv(c.D, p)
	if err != nil {
		return ksPoly{}, ksPoly{}, err
	}
	next := c.q.psub(c.q.psub(cc, dp), c.q.pscale(b, p))
	if !next.isZero() && next.deg() >= cc.deg() {
		return ksPoly{}, ksPoly{}, fmt.Errorf("coupled system: the leading coefficient solution did not lower deg(c)")
	}
	return c.q.padd(q, p), next, nil
}

// isLogDerivativeKS decides b = Dz/z for z in k(s)*. Its real part gives the necessary condition
// 2*b1 = Dv/v in k (v = norm(z), p.259), decided in k; the full test is decided when k is the base
// field (Rothstein-Trager over C(s)(x), ksBaseLogDerivative).
func (c *coupledPolyCtx) isLogDerivativeKS(b ksElem) (ksRat, rdeDecision, string) {
	if _, dec := c.k.logDerivative(b.u.Mul(NewRationalFuncFromInt(2))); dec != rdeSolved {
		return ksRat{}, dec, "the necessary condition 2*b1 = Dv/v in k was not decided"
	}
	if !c.k.base {
		return ksRat{}, rdeUndecided, "b = Dz/z over k(sqrt(-1)) is decided only over the base field"
	}
	kq := ksArith{a: c.q.a, t: c.k.top}
	z, dec, reason := kq.ksBaseLogDerivative(c.k.D, b)
	return z, dec, reason
}

// cancelPrim is CoupledDECancelPrim (p.260): t primitive, b = b1 + b2 s in k(s)*.
func (c *coupledPolyCtx) cancelPrim(b ksElem, cc ksPoly, n int) *coupledPolyResult {
	z, dec, reason := c.isLogDerivativeKS(b)
	switch dec {
	case rdeUndecided:
		return coupledPolyUndecided("CoupledDECancelPrim: %s", reason)
	case rdeSolved:
		return c.cancelByIntegration(z, 0, cc, n, "CoupledDECancelPrim (Bronstein p.260)")
	}
	if n < cc.deg() {
		return coupledPolyNone(newNoSolution("CoupledDECancelPrim (Bronstein p.260)", "Lemma 5.9.1 and (6.23), p.259",
			"deg(c) = %d exceeds the bound n = %d while b = %v is not Dz/z", cc.deg(), n, b))
	}
	q := kspZero()
	for !cc.isZero() {
		m := cc.deg()
		if n < m {
			return coupledPolyNone(newNoSolution("CoupledDECancelPrim (Bronstein p.260)", "Lemma 5.9.1 and (6.23), p.259",
				"m = %d > n = %d", m, n))
		}
		sub := c.fieldSolve(b, cc.coeff(m))
		switch sub.Decision {
		case rdeDecidedNoSolution:
			cert := newNoSolution("CoupledDECancelPrim (Bronstein p.260)", "(6.23) and Lemma 5.9.1, pp.259-260",
				"the leading coefficient system for t^%d has no solution in k", m)
			cert.Inner = sub.Certificate
			return coupledPolyNone(cert)
		case rdeUndecided:
			return coupledPolyUndecided("CoupledDECancelPrim: leading coefficient system for t^%d: %s", m, sub.Reason)
		}
		var err error
		q, cc, err = c.advance(b, q, cc, ksElem{sub.Y1, sub.Y2}, m)
		if err != nil {
			return coupledPolyUndecided("CoupledDECancelPrim: %v", err)
		}
		n = m - 1
	}
	return coupledPolySolved(q)
}

// cancelExp is CoupledDECancelExp (p.262): t hyperexponential, eta = Dt/t, b in k(s)*.
func (c *coupledPolyCtx) cancelExp(b ksElem, cc ksPoly, n int) *coupledPolyResult {
	eta := c.eta()
	// b = Dz/z + m*eta: its real part gives 2*b1 = Dv/v + 2m*eta in k with a unique m (p.261).
	m, dec := c.k.parametricLogDerivative(b.u.Mul(NewRationalFuncFromInt(2)), eta.Mul(NewRationalFuncFromInt(2)))
	switch dec {
	case rdeUndecided:
		return coupledPolyUndecided("CoupledDECancelExp: 2*b1 = Dv/v + 2m*eta not decided in k")
	case rdeSolved:
		bm := c.q.sub(b, ksReal(NewRationalFuncFromInt(m).Mul(eta)))
		if !c.k.base {
			return coupledPolyUndecided("CoupledDECancelExp: b - m*eta = Dz/z over k(sqrt(-1)) is decided only over the base field")
		}
		kq := ksArith{a: c.q.a, t: c.k.top}
		z, zdec, reason := kq.ksBaseLogDerivative(c.k.D, bm)
		switch zdec {
		case rdeUndecided:
			return coupledPolyUndecided("CoupledDECancelExp: %s", reason)
		case rdeSolved:
			return c.cancelByIntegration(z, m, cc, n, "CoupledDECancelExp (Bronstein p.262)")
		}
	}
	if cc.isZero() {
		return coupledPolySolved(kspZero())
	}
	if n < cc.deg() {
		return coupledPolyNone(newNoSolution("CoupledDECancelExp (Bronstein p.262)", "Lemma 5.9.1 and (6.24), pp.261-262",
			"deg(c) = %d exceeds the bound n = %d", cc.deg(), n))
	}
	q := kspZero()
	for !cc.isZero() {
		mm := cc.deg()
		if n < mm {
			return coupledPolyNone(newNoSolution("CoupledDECancelExp (Bronstein p.262)", "Lemma 5.9.1 and (6.24), pp.261-262",
				"m = %d > n = %d", mm, n))
		}
		sub := c.fieldSolve(c.q.add(b, ksReal(NewRationalFuncFromInt(mm).Mul(eta))), cc.coeff(mm))
		switch sub.Decision {
		case rdeDecidedNoSolution:
			cert := newNoSolution("CoupledDECancelExp (Bronstein p.262)", "(6.24) and Lemma 5.9.1, p.262",
				"the leading coefficient system for t^%d has no solution in k", mm)
			cert.Inner = sub.Certificate
			return coupledPolyNone(cert)
		case rdeUndecided:
			return coupledPolyUndecided("CoupledDECancelExp: leading coefficient system for t^%d: %s", mm, sub.Reason)
		}
		var err error
		q, cc, err = c.advance(b, q, cc, ksElem{sub.Y1, sub.Y2}, mm)
		if err != nil {
			return coupledPolyUndecided("CoupledDECancelExp: %v", err)
		}
		n = mm - 1
	}
	return coupledPolySolved(q)
}

// cancelByIntegration is the first branch of CoupledDECancelPrim/Exp: with b = Dz/z + m*eta,
// p = z*q*t^m satisfies Dp = z*c*t^m, a pair of integration problems in k<t> (Sect. 5.12),
// and q = p*t^(-m)/z ((8.5), (8.6)).
func (c *coupledPolyCtx) cancelByIntegration(z ksRat, m int, cc ksPoly, n int, box string) *coupledPolyResult {
	z1, z2, err := ksArith{a: c.q.a, t: c.k.top}.components(z)
	if err != nil {
		return coupledPolyUndecided("%s: %v", box, err)
	}
	zz := ksElem{z1, z2}
	rhs := c.q.pscale(zz, cc)
	tm := NewRationalFunc(NewPolyVar(c.q.t), polyOne)
	tmPow := rationalOne
	for i := 0; i < m; i++ {
		tmPow = tmPow.Mul(tm)
	}
	for i := 0; i > m; i-- {
		tmPow = tmPow.Div(tm)
	}
	ps := [2]*RationalFunc{}
	for j, comp := range []*PolyOverField{rhs.p1, rhs.p2} {
		compRF, err := PolyOverFieldToRationalFuncMultivariate(comp)
		if err != nil {
			return coupledPolyUndecided("%s: %v", box, err)
		}
		y, dec, reason, inner, err := rischDEChapter6(rationalZero, compRF.Mul(tmPow), c.D, c.field, c.q.t, 0)
		if err != nil {
			return coupledPolyUndecided("%s: integration problem: %v", box, err)
		}
		switch dec {
		case rdeDecidedNoSolution:
			return coupledPolyNone(withInner(newNoSolution(box, "(8.5)/(8.6) and in-field integration, Sect. 5.12",
				"b = Dz/z + %d*eta and the integration problem D(p) = (%v)*%s^%d has no solution in k<%s>", m, compRF, c.q.t, m, c.q.t), inner))
		case rdeUndecided:
			return coupledPolyUndecided("%s: integration problem: %s", box, reason)
		}
		ps[j] = y
	}
	// q = p * t^(-m) / z: q1 + q2 s = (p1 + p2 s)(z1 - z2 s)/N(z) t^(-m).
	N := z1.Mul(z1).Sub(c.q.a.Mul(z2).Mul(z2))
	q1 := z1.Mul(ps[0]).Sub(c.q.a.Mul(z2).Mul(ps[1])).Div(N).Div(tmPow).Simplify()
	q2 := z1.Mul(ps[1]).Sub(z2.Mul(ps[0])).Div(N).Div(tmPow).Simplify()
	// The integrals are unique up to a constant of k; a constant term of p at t^0 maps to a
	// t^(-m) term of q, so it is dropped when it is a constant (it is the free constant).
	poly := [2]*PolyOverField{}
	for j, qj := range []*RationalFunc{q1, q2} {
		p, err := rationalToPolyOverFieldExact(qj, c.q.t)
		if err != nil {
			return coupledPolyNone(newNoSolution(box, "(8.5)/(8.6), p.259 and p.261",
				"the solution of the integration problems gives q = %v, which is not in k[%s]", qj, c.q.t))
		}
		poly[j] = p
	}
	out := kspNorm(ksPoly{poly[0], poly[1]})
	if !out.isZero() && out.deg() > n {
		return coupledPolyNone(newNoSolution(box, "(8.5)/(8.6), p.259 and p.261", "the solution has degree %d > n = %d", out.deg(), n))
	}
	return coupledPolySolved(out)
}

// noCancel2 is PolyRischDENoCancel2 (p.209) over k(s)[t]: deg b < delta - 1, delta >= 2. Its
// final (h, b0, c0) branch leaves Dy + b0 y = c0 in k(s), a coupled system over k.
func (c *coupledPolyCtx) noCancel2(b, cc ksPoly, n int) *coupledPolyResult {
	delta := c.info.Delta
	lam := ksReal(c.lambda)
	q := kspZero()
	for !cc.isZero() {
		// The box prints m <- deg(c) - delta + 1 for n != 0, which is negative when deg(c) <
		// delta - 1 and then reports "no solution". But by Lemma 6.5.1(ii) deg(c) < delta - 1
		// forces q in k, which the box's m = 0 branch handles (see coupled_de_ch8.go).
		m := imax(0, cc.deg()-delta+1)
		if n == 0 {
			m = 0
		}
		if n < 0 || m > n {
			return coupledPolyNone(newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "Lemma 6.5.1(ii), p.206",
				"m = %d with c = %v, against the bound n = %d", m, cc, n))
		}
		var p ksPoly
		if m > 0 {
			den := c.q.mul(ksReal(NewRationalFuncFromInt(m)), lam)
			coef, err := c.q.div(cc.lc(), den)
			if err != nil {
				return coupledPolyUndecided("%v", err)
			}
			p = c.q.pmono(coef, m)
		} else {
			if b.isZero() {
				// q in k with b = 0: Dq = c, an integration problem in k (the box's deg(b) != deg(c)
				// test would reject it, deg(0) being -infinity).
				if cc.deg() > 0 {
					return coupledPolyNone(newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "Lemma 6.5.1(ii), p.206, and p.209",
						"q in k forces Dq = c in k, but c = %v has degree %d", cc, cc.deg()))
				}
				sub := c.fieldSolve(ksZero(), cc.coeff(0))
				switch sub.Decision {
				case rdeDecidedNoSolution:
					cert := newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "p.209: q - h is in k",
						"D(y) = c0 has no solution in k(sqrt(-1))")
					cert.Inner = sub.Certificate
					return coupledPolyNone(cert)
				case rdeUndecided:
					return coupledPolyUndecided("PolyRischDENoCancel2: %s", sub.Reason)
				}
				return coupledPolySolved(c.q.padd(q, c.q.pconst(ksElem{sub.Y1, sub.Y2})))
			}
			if b.deg() != cc.deg() {
				return coupledPolyNone(newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "Lemma 6.5.1(ii), p.206, and p.209",
					"q in k and deg(b) = %d != deg(c) = %d", b.deg(), cc.deg()))
			}
			if b.deg() == 0 {
				sub := c.fieldSolve(b.coeff(0), cc.coeff(0))
				switch sub.Decision {
				case rdeDecidedNoSolution:
					cert := newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "p.209: q - h solves Dy + b0 y = c0 in k",
						"Dy + b0 y = c0 has no solution in k(sqrt(-1))")
					cert.Inner = sub.Certificate
					return coupledPolyNone(cert)
				case rdeUndecided:
					return coupledPolyUndecided("PolyRischDENoCancel2: %s", sub.Reason)
				}
				return coupledPolySolved(c.q.padd(q, c.q.pconst(ksElem{sub.Y1, sub.Y2})))
			}
			coef, err := c.q.div(cc.lc(), b.lc())
			if err != nil {
				return coupledPolyUndecided("%v", err)
			}
			p = c.q.pconst(coef)
		}
		q = c.q.padd(q, p)
		n = m - 1
		dp, err := c.q.pderiv(c.D, p)
		if err != nil {
			return coupledPolyUndecided("%v", err)
		}
		cc = c.q.psub(c.q.psub(cc, dp), c.q.pmul(b, p))
	}
	return coupledPolySolved(q)
}

// noCancel3 is PolyRischDENoCancel3 (p.210) over k(s)[t]: delta >= 2, deg b = delta - 1. Its
// (h, m, cbar) branch is the cancellation case; for a hypertangent t it is CoupledDECancelTan
// (p.265), for another nonlinear t there is no general algorithm (p.263).
func (c *coupledPolyCtx) noCancel3(b, cc ksPoly, n int) *coupledPolyResult {
	delta := c.info.Delta
	lam := ksReal(c.lambda)
	M := -1
	if mm, err := c.q.div(c.q.neg(b.lc()), lam); err == nil {
		if mi, ok := coupledIntegerOf(mm); ok && mi >= 0 {
			M = mi
		}
	}
	q := kspZero()
	for !cc.isZero() {
		m := imax(M, cc.deg()-delta+1)
		if n < 0 || m < 0 || m > n {
			return coupledPolyNone(newNoSolution("PolyRischDENoCancel3 (Bronstein p.210)", "Lemma 6.5.1(iii), p.206",
				"m = %d with c = %v, against the bound n = %d", m, cc, n))
		}
		u := c.q.add(c.q.mul(ksReal(NewRationalFuncFromInt(m)), lam), b.lc())
		if u.isZero() {
			rest := c.cancelTanOrNonlinear(b, cc, m)
			if rest.Decision != rdeSolved {
				return rest
			}
			return coupledPolySolved(c.q.padd(q, rest.Q))
		}
		var p ksPoly
		if m > 0 {
			coef, err := c.q.div(cc.lc(), u)
			if err != nil {
				return coupledPolyUndecided("%v", err)
			}
			p = c.q.pmono(coef, m)
		} else {
			if cc.deg() != delta-1 {
				return coupledPolyNone(newNoSolution("PolyRischDENoCancel3 (Bronstein p.210)", "p.210: q in k forces deg(c) = delta - 1",
					"deg(c) = %d != %d", cc.deg(), delta-1))
			}
			coef, err := c.q.div(cc.lc(), b.lc())
			if err != nil {
				return coupledPolyUndecided("%v", err)
			}
			p = c.q.pconst(coef)
		}
		q = c.q.padd(q, p)
		n = m - 1
		dp, err := c.q.pderiv(c.D, p)
		if err != nil {
			return coupledPolyUndecided("%v", err)
		}
		cc = c.q.psub(c.q.psub(cc, dp), c.q.pmul(b, p))
	}
	return coupledPolySolved(q)
}

// cancelTanOrNonlinear solves the cancellation case Dy + by = cc, deg y <= m, left by NoCancel3.
func (c *coupledPolyCtx) cancelTanOrNonlinear(b, cc ksPoly, m int) *coupledPolyResult {
	if c.info.Type != MonomialTypeHypertangent || c.info.IsHyperbolic {
		return coupledPolyUndecided("coupled system: nonlinear cancellation case; Bronstein p.263 gives no general algorithm")
	}
	// p.264: the only cancellation case is b2 in k and b1 = b0 - m*eta*t.
	eta := c.eta()
	if b.p2.Degree() > 0 || b.p1.Degree() != 1 ||
		!getCoeffAtDegree(b.p1, 1).Add(NewRationalFuncFromInt(m).Mul(eta)).Simplify().IsZero() {
		return coupledPolyUndecided("coupled system: cancellation with b = %v is not of the form b0 - m*eta*t + b2*sqrt(-1)", b)
	}
	return c.cancelTan(getCoeffAtDegree(b.p1, 0), getCoeffAtDegree(b.p2, 0), cc, m)
}

// cancelTan is CoupledDECancelTan (p.265) for the system
//
//	(Dq1, Dq2) + [[b0 - n*eta*t, -b2], [b2, b0 - n*eta*t]] (q1, q2) = (c1, c2)
//
// (the box prints entry (2,2) as b0 + n*eta*t, a typo: see coupled_de_ch8.go).
func (c *coupledPolyCtx) cancelTan(b0, b2 *RationalFunc, cc ksPoly, n int) *coupledPolyResult {
	cc = kspNorm(cc)
	if cc.isZero() {
		return coupledPolySolved(kspZero())
	}
	if n < 0 {
		return coupledPolyNone(newNoSolution("CoupledDECancelTan (Bronstein p.265)", "p.264", "n < 0 and c = %v != 0", cc))
	}
	if n == 0 {
		if cc.deg() > 0 {
			return coupledPolyNone(newNoSolution("CoupledDECancelTan (Bronstein p.265)", "p.265, n = 0 branch",
				"n = 0 and c = %v is not in k", cc))
		}
		sub := c.fieldSolve(ksElem{b0, b2}, cc.coeff(0))
		switch sub.Decision {
		case rdeDecidedNoSolution:
			cert := newNoSolution("CoupledDECancelTan (Bronstein p.265)", "p.265, n = 0 branch",
				"CoupledDESystem(%v, %v, c1, c2) has no solution in k", b0, b2)
			cert.Inner = sub.Certificate
			return coupledPolyNone(cert)
		case rdeUndecided:
			return coupledPolyUndecided("CoupledDECancelTan: %s", sub.Reason)
		}
		return coupledPolySolved(c.q.pconst(ksElem{sub.Y1, sub.Y2}))
	}
	eta := c.eta()
	// z1 + z2 s = c1(s) + c2(s) s, s = sqrt(-1).
	e1, e2 := c.q.evalAtS(cc.p1), c.q.evalAtS(cc.p2)
	z := c.q.add(e1, c.q.mul(e2, ksElem{rationalZero, rationalOne}))
	nEta := NewRationalFuncFromInt(n).Mul(eta)
	sub := c.fieldSolve(ksElem{b0, b2.Sub(nEta)}, z)
	switch sub.Decision {
	case rdeDecidedNoSolution:
		cert := newNoSolution("CoupledDECancelTan (Bronstein p.265)", "(8.9)-(8.10), p.264",
			"(8.10) with n = %d has no solution in k, so (8.4) has none in k[%s]", n, c.q.t)
		cert.Inner = sub.Certificate
		return coupledPolyNone(cert)
	case rdeUndecided:
		return coupledPolyUndecided("CoupledDECancelTan: (8.10): %s", sub.Reason)
	}
	s1, s2 := sub.Y1, sub.Y2
	t := NewPolyOverFieldMonomial(c.q.t, rationalOne, 1)
	s1P, s2P := NewPolyOverFieldConst(s1), NewPolyOverFieldConst(s2)
	nEtaP := NewPolyOverFieldConst(nEta)
	num := kspNorm(ksPoly{
		cc.p1.Sub(NewPolyOverFieldConst(z.u)).Add(nEtaP.Mul(s1P.Mul(t).Add(s2P))),
		cc.p2.Sub(NewPolyOverFieldConst(z.v)).Add(nEtaP.Mul(s2P.Mul(t).Sub(s1P))),
	})
	pp := kspNorm(ksPoly{t, NewPolyOverFieldConst(NewRationalFuncFromInt(-1))}) // t - sqrt(-1)
	d, exact, err := c.q.pexquo(num, pp)
	if err != nil {
		return coupledPolyUndecided("CoupledDECancelTan: %v", err)
	}
	if !exact {
		return coupledPolyUndecided("CoupledDECancelTan: the division by t - sqrt(-1) is not exact (the box says it always is)")
	}
	rec := c.cancelTan(b0, b2.Add(eta), d, n-1)
	if rec.Decision != rdeSolved {
		if rec.Decision == rdeDecidedNoSolution {
			cert := newNoSolution("CoupledDECancelTan (Bronstein p.265)", "(6.26), p.264",
				"the reduced system for h of degree <= %d has no solution", n-1)
			cert.Inner = rec.Certificate
			return coupledPolyNone(cert)
		}
		return rec
	}
	h1, h2 := rec.Q.p1, rec.Q.p2
	// return (h1 t + h2 + s1, h2 t - h1 + s2): q = h*(t - sqrt(-1)) + r, r = s1 + s2 sqrt(-1).
	return coupledPolySolved(kspNorm(ksPoly{h1.Mul(t).Add(h2).Add(s1P), h2.Mul(t).Sub(h1).Add(s2P)}))
}

// ksBaseLogDerivative decides b = Dz/z for z in C(s)(x)*, b in C(s)(x), D = d/dx, and returns z.
// Dz/z = sum n_i Dp_i/p_i is proper with a squarefree denominator, and its residues are the
// integers n_i (Rothstein-Trager, Theorem 2.4.1, p.47): the roots of
// r(Z) = resultant_x(den, num - Z*Dden) must all be integers, and then
// z = prod gcd(den, num - n_i*Dden)^(n_i).
func (q ksArith) ksBaseLogDerivative(D *DiffOperator, b ksElem) (ksRat, rdeDecision, string) {
	one := q.pconst(ksReal(rationalOne))
	if b.isZero() {
		return ksRat{one, one}, rdeSolved, ""
	}
	br, err := q.ratFromComponents(b.u, b.v)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	num, den := br.num, br.den
	if den.deg() <= 0 || (!num.isZero() && num.deg() >= den.deg()) {
		return ksRat{}, rdeDecidedNoSolution, "" // a nonzero polynomial part
	}
	dd, err := q.pderiv(D, den)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	g, err := q.pgcd(den, dd)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	if g.deg() > 0 {
		return ksRat{}, rdeDecidedNoSolution, "" // a multiple pole
	}
	zName := generateUniqueVarName(den.p1, num.p1, "cplR")
	Z := ksReal(NewRationalFunc(NewPolyVar(zName), polyOne))
	r, err := q.presultant(q.psub(num, q.pscale(Z, dd)), den)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	ru, err := rdeRationalFuncAsPolyIn(r.u.Simplify(), zName)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	rv, err := rdeRationalFuncAsPolyIn(r.v.Simplify(), zName)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	dz := imax(ru.Degree(), rv.Degree())
	if dz <= 0 {
		return ksRat{}, rdeUndecided, "resultant has no Z-dependence"
	}
	lc := ksElem{getCoeffAtDegree(ru, dz), getCoeffAtDegree(rv, dz)}
	lci, err := q.inv(lc)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	// The monic R = r/lc(r) must have rational coefficients for its roots to be integers.
	S := NewPolyOverFieldZero()
	for j := 0; j <= dz; j++ {
		cj := q.mul(ksElem{getCoeffAtDegree(ru, j), getCoeffAtDegree(rv, j)}, lci)
		if !cj.v.IsZero() {
			return ksRat{}, rdeDecidedNoSolution, ""
		}
		qr, ok := rationalFuncAsRat(cj.u)
		if !ok {
			return ksRat{}, rdeDecidedNoSolution, ""
		}
		if qr.Sign() != 0 {
			S = S.Add(NewPolyOverFieldMonomial(zName, NewRationalConst(qr), j))
		}
	}
	roots, all, decided := rdeIntegerRootsQ(S)
	if !decided {
		return ksRat{}, rdeUndecided, "integer roots of the residue polynomial not decided"
	}
	if !all {
		return ksRat{}, rdeDecidedNoSolution, ""
	}
	zn, zd := one, one
	for _, root := range roots {
		if root.Sign() == 0 {
			continue
		}
		if !root.IsInt64() || root.Int64() > rdeMaxIndex || root.Int64() < -rdeMaxIndex {
			return ksRat{}, rdeUndecided, "residue exceeds the index cap (CLAUDE.md §7 override, rdeMaxIndex)"
		}
		ni := int(root.Int64())
		G, err := q.pgcd(den, q.psub(num, q.pscale(ksReal(NewRationalFuncFromInt(ni)), dd)))
		if err != nil {
			return ksRat{}, rdeUndecided, err.Error()
		}
		if ni > 0 {
			zn = q.pmul(zn, q.ppow(G, ni))
		} else {
			zd = q.pmul(zd, q.ppow(G, -ni))
		}
	}
	// Check Dz/z = b: (Dzn*zd - zn*Dzd)*den = num*zn*zd.
	dzn, err := q.pderiv(D, zn)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	dzd, err := q.pderiv(D, zd)
	if err != nil {
		return ksRat{}, rdeUndecided, err.Error()
	}
	lhs := q.pmul(q.psub(q.pmul(dzn, zd), q.pmul(zn, dzd)), den)
	rhs := q.pmul(num, q.pmul(zn, zd))
	if !q.psub(lhs, rhs).isZero() {
		return ksRat{}, rdeUndecided, "the candidate z does not satisfy Dz/z = b"
	}
	return ksRat{zn, zd}, rdeSolved, ""
}

// ---------------------------------------------------------------------------------------------
// Adapters.
// ---------------------------------------------------------------------------------------------

// coupledSystemPolyCh8 solves (8.1) for (y1, y2) in k[t] x k[t], t a monomial over k, with
// deg <= n, or with the bound of Sect. 6.3 when n < 0.
func coupledSystemPolyCh8(field *DifferentialField, t string, f1, f2, g1, g2 *PolyOverField, n int) *coupledPolyResult {
	ctx, err := newCoupledPolyCtx(field, t)
	if err != nil {
		return coupledPolyUndecided("%v", err)
	}
	b := kspNorm(ksPoly{normalizePolyOverFieldInput(f1), normalizePolyOverFieldInput(f2)})
	cc := kspNorm(ksPoly{normalizePolyOverFieldInput(g1), normalizePolyOverFieldInput(g2)})
	res := ctx.solve(b, cc, n, n >= 0)
	if res.Decision == rdeSolved {
		// Every solution is checked against (8.1) before it is returned.
		if !coupledPolyResidualZero(field.DerivOp, f1, f2, g1, g2, res.Q.p1, res.Q.p2) {
			return coupledPolyUndecided("coupled system: candidate (%v, %v) fails (8.1)", res.Q.p1, res.Q.p2)
		}
	}
	return res
}

// coupledPolyResidualZero checks Dy1 + f1 y1 - f2 y2 = g1 and Dy2 + f2 y1 + f1 y2 = g2 exactly.
func coupledPolyResidualZero(D *DiffOperator, f1, f2, g1, g2, y1, y2 *PolyOverField) bool {
	dy1, err1 := D.DerivPolyOverField(y1)
	dy2, err2 := D.DerivPolyOverField(y2)
	if err1 != nil || err2 != nil {
		return false
	}
	r1 := normalizePolyOverFieldInput(dy1.Add(f1.Mul(y1)).Sub(f2.Mul(y2)).Sub(g1))
	r2 := normalizePolyOverFieldInput(dy2.Add(f2.Mul(y1)).Add(f1.Mul(y2)).Sub(g2))
	return r1.IsZero() && r2.IsZero()
}

// polyCoefficientInK returns the element of k that p represents when deg p <= 0 and its
// coefficient does not mention t.
func polyCoefficientInK(p *PolyOverField, t string) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return rationalZero, true
	}
	if p.Degree() > 0 {
		return nil, false
	}
	c := p.LeadingCoeff()
	if c == nil || rationalFuncDependsOnVar(c, t) {
		return nil, false
	}
	return c, true
}

// CoupledDESystemInK solves (8.1) for (y1, y2) in k x k, k the coefficient field of the monomial
// fieldVar, with f1, f2, g1, g2 in k (polynomials of degree <= 0 in fieldVar). This is the problem of
// IntegrateHypertangentReduced (5.20), p.169, and of PolyRischDECancelTan (6.28), p.215: c, d (or
// u, v) are asked for in k. The result is Chapter 8 (coupledSystemOverField): a solution, a
// certified "no solution", or, when that is not decided, a VERIFIED solution of the legacy search
// (CoupledDESystem's historical code); otherwise errCoupledSystemUndecided. A legacy "no solution"
// is never trusted: its leading-term loop solved an algebraic 2x2 system where Bronstein p.260
// solves a coupled differential system over k, and it returned "no solution" for planted solutions.
func CoupledDESystemInK(f1, f2, g1, g2 *PolyOverField, field *DifferentialField, fieldVar string, _ int) (*CoupledDESystemResult, error) {
	if field == nil || field.DerivOp == nil {
		return nil, fmt.Errorf("CoupledDESystemInK: nil field")
	}
	var cs [4]*RationalFunc
	for i, p := range []*PolyOverField{f1, f2, g1, g2} {
		c, ok := polyCoefficientInK(p, fieldVar)
		if !ok {
			return nil, fmt.Errorf("CoupledDESystemInK: %v is not in k (the coefficient field of %s)", p, fieldVar)
		}
		cs[i] = c
	}
	k, _, err := newRDECoeffField(field.DerivOp, field, fieldVar, 0)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", errCoupledSystemUndecided, err)
	}
	res := coupledSystemOverField(k, NewRationalFuncFromInt(-1), cs[0], cs[1], cs[2], cs[3])
	switch res.Decision {
	case rdeSolved:
		return &CoupledDESystemResult{Y1: NewPolyOverFieldConst(res.Y1), Y2: NewPolyOverFieldConst(res.Y2), HasSolution: true, Decision: rdeSolved}, nil
	case rdeDecidedNoSolution:
		return &CoupledDESystemResult{HasSolution: false, Decision: rdeDecidedNoSolution, Certificate: res.Certificate}, nil
	}
	if legacy, lerr := legacyCoupledDESystemSearch(f1, f2, g1, g2, field, fieldVar, 0); lerr == nil && legacy != nil && legacy.HasSolution {
		_, ok1 := polyCoefficientInK(legacy.Y1, fieldVar)
		_, ok2 := polyCoefficientInK(legacy.Y2, fieldVar)
		if ok1 && ok2 && coupledPolyResidualZero(field.DerivOp, f1, f2, g1, g2, legacy.Y1, legacy.Y2) {
			legacy.Decision = rdeSolved
			return legacy, nil
		}
	}
	return nil, fmt.Errorf("%w: %s", errCoupledSystemUndecided, res.Reason)
}
