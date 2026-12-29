package polynomial

import (
	"errors"
	"fmt"
)

// Step 5 of the Chapter 6 driver (Bronstein p.181): the polynomial equation Dq + bq = c of bounded
// degree, by the non-cancellation boxes (Sect. 6.5, pp.208-210) and the cancellation cases
// (Sect. 6.6, pp.211-215). Moved out of rde_driver.go unchanged except for the certificates of a
// decided "no solution" (steps mode, Ferratica-2tlmv: each site names its failed test), the
// derivation record (steps_rde.go) and the faithful base case (PolyRischDENoCancel1 for D = d/dt,
// below); the shipped run computes exactly what it computed before.

// polyRDE is step 5: solutions q in k[t] with deg(q) <= n of Dq + bq = c. In a derivation run it
// records the step "rde.poly", named for the box that runs.
func (d *rdeDriver) polyRDE(b, c *PolyOverField, n int) (*PolyOverField, rdeDecision, error) {
	s := rdeBeginPoly(d, b, c, n)
	if s == nil {
		return d.polyRDEBody(b, c, n)
	}
	defer d.field.recorder().End(s)
	prev := d.polyS
	d.polyS = s
	defer func() { d.polyS = prev }()
	q, decision, err := d.polyRDEBody(b, c, n)
	rdeEndPoly(s, q, decision, d.cert, err)
	return q, decision, err
}

func (d *rdeDriver) polyRDEBody(b, c *PolyOverField, n int) (*PolyOverField, rdeDecision, error) {
	b, c = d.reduce(b), d.reduce(c)
	if c.IsZero() {
		return NewPolyOverFieldZero(), rdeSolved, nil
	}
	if n < 0 {
		return nil, d.noSolution("PolyRischDE (Bronstein pp.208-210)", d.boundTheorem(),
			"the degree bound is n = %d < 0 and c = %s != 0", n, certValue(c)), nil
	}
	delta := d.monomialDelta()
	switch {
	case delta >= 2 && b.IsZero():
		return d.integrateNonLinearPoly(c, n)
	case delta >= 2 || b.Degree() > 0:
		// Lemma 6.5.1: PolyRischDENoCancel1 (deg b > max(0, delta-1)), NoCancel2 / NoCancel3
		// (delta >= 2), with their continuations finished.
		res, err := PolyRischDENoCancelWithField(b, c, d.D, d.t, n, d.field)
		return d.noCancelOutcome(res, err)
	case d.baseCaseNoCancel1(b):
		// D = d/dt over constants, b != 0: the book's hypothesis for PolyRischDENoCancel1 (p.208).
		// A faithful (steps-mode) run follows it; the shipped run solves this as a cancellation case.
		res, err := polyRischDENoCancel1(b, c, d.D, d.t, n, d.field)
		return d.noCancelOutcome(res, err)
	case d.info.Type == MonomialTypeHyperexponential:
		return d.cancelExp(getCoeffAtDegree(b, 0), c, n)
	default:
		return d.cancelPrim(getCoeffAtDegree(b, 0), c, n)
	}
}

// noCancelOutcome turns the result of a non-cancellation box into step 5's result.
func (d *rdeDriver) noCancelOutcome(res *PolyRischDENoCancelResult, err error) (*PolyOverField, rdeDecision, error) {
	if err != nil {
		if errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, rdeUndecided, err
		}
		d.undecided("%v", err)
		return nil, rdeUndecided, nil
	}
	if res.HasSolution {
		return normalizePolyOverFieldInput(res.Q), rdeSolved, nil
	}
	return nil, d.noSolutionWith(res.Certificate), nil
}

// monomialDelta is delta(t) as step 5 uses it: 0 for a primitive and 1 for a hyperexponential
// monomial, otherwise deg(Dt).
func (d *rdeDriver) monomialDelta() int {
	switch d.info.Type {
	case MonomialTypeHyperexponential:
		return 1
	case MonomialTypePrimitive:
		return 0
	}
	return d.info.Delta
}

// cancelExp solves Dq + b0 q = c, b0 in k, for a hyperexponential t (p.211-213). Since
// D(q_i t^i) = (Dq_i + i*eta*q_i) t^i, the coefficient q_i solves Dy + (b0 + i*eta) y = c_i in k
// and the equations are independent. For i > deg c the homogeneous equation is allowed the zero
// solution, so the solution set is nonempty iff every coefficient equation is solvable, and then
// deg(c) is the least degree of a solution.
func (d *rdeDriver) cancelExp(b0 *RationalFunc, c *PolyOverField, n int) (*PolyOverField, rdeDecision, error) {
	if b0 == nil {
		b0 = rationalZero
	}
	if c.Degree() > n {
		return nil, d.noSolution("PolyRischDECancelExp (Bronstein p.213)", "pp.212-213: a cancellation solution has deg q = deg c",
			"deg(c) = %d > n = %d", c.Degree(), n), nil
	}
	eta := d.info.Lambda
	q := NewPolyOverFieldZero()
	for i := 0; i <= c.Degree(); i++ {
		ci := getCoeffAtDegree(c, i)
		if ci == nil || ci.IsZero() {
			continue
		}
		bi := b0.Add(NewRationalFuncFromInt(i).Mul(eta)).Simplify()
		s, dec, reason, inner, err := d.k.solveRDE(bi, ci)
		if err != nil {
			if errors.Is(err, errRischDEAlgebraicCoefficientField) {
				return nil, rdeUndecided, err
			}
			d.undecided("coefficient of %s^%d: %v", d.t, i, err)
			return nil, rdeUndecided, nil
		}
		switch dec {
		case rdeDecidedNoSolution:
			cert := newNoSolution("PolyRischDECancelExp (Bronstein p.213)", "(6.24), p.213",
				"the coefficient of %s^%d: Dy + (%s)y = %s has no solution in k", d.t, i, certValue(bi), certValue(ci))
			return nil, d.noSolutionWith(withInner(cert, inner)), nil
		case rdeUndecided:
			d.undecided("coefficient of %s^%d: Dy + (%v)y = %v in k: %s", d.t, i, bi, ci, reason)
			return nil, rdeUndecided, nil
		}
		rdeNoteCoefficient(d.polyS, d.t, i, bi, ci, s)
		q = q.Add(NewPolyOverFieldMonomial(d.t, s, i))
	}
	return normalizePolyOverFieldInput(q), rdeSolved, nil
}

// cancelPrim solves Dq + b0 q = c, b0 in k, for a primitive t (p.211-212). b0 = 0 is the
// integration problem Dq = c in k[t]; if b0 = Dz/z then D(zq) = zc is one; otherwise the leading
// coefficient of Dq + b0 q is D(lc q) + b0 lc(q) != 0, so deg q = deg c and lc(q) is the unique
// solution of Dy + b0 y = lc(c) in k (PolyRischDECancelPrim).
func (d *rdeDriver) cancelPrim(b0 *RationalFunc, c *PolyOverField, n int) (*PolyOverField, rdeDecision, error) {
	if b0 == nil || b0.IsZero() {
		return d.integratePrimitivePoly(c, n)
	}
	z, dec := d.k.logDerivative(b0)
	switch dec {
	case rdeSolved:
		p, dec2, err := d.integratePrimitivePoly(c.Mul(NewPolyOverFieldConst(z)), n)
		if err != nil || dec2 != rdeSolved {
			return nil, dec2, err
		}
		return normalizePolyOverFieldInput(p.Mul(NewPolyOverFieldConst(z.Inv()))), rdeSolved, nil
	case rdeUndecided:
		d.undecided("PolyRischDECancelPrim: is %v = Dz/z with z in k*?", b0)
		// Without the answer the leading-coefficient recursion below is only a search.
		q, dec2, err := d.cancelPrimGreedy(b0, c, n)
		if err == nil && dec2 == rdeSolved {
			return q, rdeSolved, nil
		}
		return nil, rdeUndecided, nil
	}
	return d.cancelPrimGreedy(b0, c, n)
}

func (d *rdeDriver) cancelPrimGreedy(b0 *RationalFunc, c *PolyOverField, n int) (*PolyOverField, rdeDecision, error) {
	q := NewPolyOverFieldZero()
	bPoly := NewPolyOverFieldConst(b0)
	for !c.IsZero() {
		m := c.Degree()
		if n < 0 || m > n {
			return nil, d.noSolution("PolyRischDECancelPrim (Bronstein p.212)", "pp.211-212: a cancellation solution has deg q = deg c",
				"deg(c) = %d > n = %d", m, n), nil
		}
		s, dec, reason, inner, err := d.k.solveRDE(b0, c.LeadingCoeff())
		if err != nil {
			if errors.Is(err, errRischDEAlgebraicCoefficientField) {
				return nil, rdeUndecided, err
			}
			d.undecided("PolyRischDECancelPrim: %v", err)
			return nil, rdeUndecided, nil
		}
		switch dec {
		case rdeDecidedNoSolution:
			cert := newNoSolution("PolyRischDECancelPrim (Bronstein p.212)", "(6.23), p.212",
				"the leading coefficient of q: Dy + (%s)y = %s has no solution in k", certValue(b0), certValue(c.LeadingCoeff()))
			return nil, d.noSolutionWith(withInner(cert, inner)), nil
		case rdeUndecided:
			d.undecided("PolyRischDECancelPrim: Dy + (%v)y = %v in k: %s", b0, c.LeadingCoeff(), reason)
			return nil, rdeUndecided, nil
		}
		rdeNoteCoefficient(d.polyS, d.t, m, b0, c.LeadingCoeff(), s)
		term := NewPolyOverFieldMonomial(d.t, s, m)
		q = q.Add(term)
		dTerm, err := d.D.DerivPolyOverField(term)
		if err != nil {
			return nil, rdeUndecided, err
		}
		c = d.reduce(c.Sub(dTerm).Sub(bPoly.Mul(term)))
		n = m - 1
	}
	return normalizePolyOverFieldInput(q), rdeSolved, nil
}

// integratePrimitivePoly solves Dp = w for p in k[t] with deg(p) <= n, t primitive with
// Dt = eta in k (the b = 0 case of p.211; Bronstein's in-field integration, Sect. 5.12).
//
// With w = sum w_i t^i of degree e, a solution has degree at most e+1 and its coefficients satisfy
// D(p_{e+1}) = 0 and D(p_i) + (i+1)*eta*p_{i+1} = w_i. Writing p_{i+1} = v_{i+1} + kappa_{i+1}
// with kappa_{i+1} an unknown constant, level i is the limited integration problem
// D(v_i) + (i+1)*kappa_{i+1}*eta = w_i - (i+1)*eta*v_{i+1}, whose constant is unique because eta
// is not a derivative in k (Lemma 6.3.2). So p is unique up to an additive constant, and its
// degree decides the bound.
func (d *rdeDriver) integratePrimitivePoly(w *PolyOverField, n int) (*PolyOverField, rdeDecision, error) {
	w = d.reduce(w)
	if w.IsZero() {
		return NewPolyOverFieldZero(), rdeSolved, nil
	}
	eta := d.info.Eta
	e := w.Degree()
	v := make([]*RationalFunc, e+2)
	kappa := make([]*RationalFunc, e+2)
	v[e+1] = rationalZero
	kappa[0] = rationalZero
	for i := e; i >= 0; i-- {
		wi := getCoeffAtDegree(w, i)
		if wi == nil {
			wi = rationalZero
		}
		fi, err := d.reduceFunctionRelations(wi.Sub(NewRationalFuncFromInt(i + 1).Mul(eta).Mul(v[i+1])).Simplify())
		if err != nil {
			return nil, rdeUndecided, err
		}
		vi, ci, dec, err := d.k.limitedIntegrate(fi, eta)
		if err != nil {
			return nil, rdeUndecided, err
		}
		switch dec {
		case rdeDecidedNoSolution:
			return nil, d.noSolution("integration in k[t] (Bronstein p.211, b = 0; Sect. 5.12)", "Lemma 6.3.2, p.194 (the constant c is unique)",
				"coefficient %d: %s = Dv + c·(%s) has no solution with v in k and c constant", i, certValue(fi), certValue(eta)), nil
		case rdeUndecided:
			d.undecided("integration in k[%s]: is %v = Dv + c*(%v) with v in k, c constant?", d.t, fi, eta)
			return nil, rdeUndecided, nil
		}
		v[i] = vi
		kappa[i+1] = ci.Div(NewRationalFuncFromInt(i + 1)).Simplify()
	}
	p := NewPolyOverFieldZero()
	for i := 0; i <= e+1; i++ {
		coeff := v[i].Add(kappa[i]).Simplify()
		if coeff.IsZero() {
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial(d.t, coeff, i))
	}
	p = d.reduce(p)
	dp, err := d.D.DerivPolyOverField(p)
	if err != nil {
		return nil, rdeUndecided, err
	}
	if !d.reduce(dp.Sub(w)).IsZero() {
		return nil, rdeUndecided, fmt.Errorf("integratePrimitivePoly: D(%v) != %v", p, w)
	}
	if p.Degree() > n {
		return nil, d.noSolution("integration in k[t] (Bronstein p.211, b = 0; Sect. 5.12)", "Lemma 6.3.2, p.194 (the constant c is unique)",
			"deg(p) = %d > n = %d", p.Degree(), n), nil
	}
	rdeNoteIntegral(d.polyS, w, p)
	return p, rdeSolved, nil
}

// integrateNonLinearPoly solves Dq = c for q in k[t], deg(q) <= n, when deg(Dt) = delta >= 2
// (PolyRischDENoCancel2 with b = 0, p.209). For deg q >= 1, D(q) has degree deg(q) + delta - 1
// and leading coefficient deg(q)*lambda*lc(q); D(k) is contained in k. So a c of degree between 1
// and delta - 1 has no antiderivative in k[t], and c in k needs one in k.
func (d *rdeDriver) integrateNonLinearPoly(c *PolyOverField, n int) (*PolyOverField, rdeDecision, error) {
	const (
		step    = "PolyRischDENoCancel2 with b = 0 (Bronstein p.209)"
		theorem = "Lemma 6.5.1(ii), p.206"
	)
	delta := d.info.Delta
	lambda, err := rdeLeadingCoefficientOfDt(d.D, d.t)
	if err != nil {
		return nil, rdeUndecided, err
	}
	q := NewPolyOverFieldZero()
	for !c.IsZero() {
		if n < 0 {
			return nil, d.noSolution(step, theorem, "n = %d < 0 and c = %s != 0", n, certValue(c)), nil
		}
		dc := c.Degree()
		switch {
		case dc >= delta:
			m := dc - delta + 1
			if m > n {
				return nil, d.noSolution(step, theorem, "m = deg(c) - δ(t) + 1 = %d > n = %d", m, n), nil
			}
			p := NewPolyOverFieldMonomial(d.t, c.LeadingCoeff().Div(NewRationalFuncFromInt(m).Mul(lambda)).Simplify(), m)
			dp, err := d.D.DerivPolyOverField(p)
			if err != nil {
				return nil, rdeUndecided, err
			}
			q = q.Add(p)
			c = d.reduce(c.Sub(dp))
			n = m - 1
		case dc >= 1:
			return nil, d.noSolution(step, theorem,
				"deg(c) = %d lies between 1 and δ(t) - 1 = %d, so c has no antiderivative in k[t]", dc, delta-1), nil
		default:
			s, dec, reason, inner, err := d.k.solveRDE(rationalZero, c.LeadingCoeff())
			if err != nil {
				if errors.Is(err, errRischDEAlgebraicCoefficientField) {
					return nil, rdeUndecided, err
				}
				d.undecided("integration in k: %v", err)
				return nil, rdeUndecided, nil
			}
			switch dec {
			case rdeDecidedNoSolution:
				cert := newNoSolution(step, theorem, "the part of c in k: Dy = %s has no solution y in k", certValue(c.LeadingCoeff()))
				return nil, d.noSolutionWith(withInner(cert, inner)), nil
			case rdeUndecided:
				d.undecided("integration of %v in k: %s", c.LeadingCoeff(), reason)
				return nil, rdeUndecided, nil
			}
			q = q.Add(NewPolyOverFieldConst(s))
			c = NewPolyOverFieldZero()
		}
	}
	return normalizePolyOverFieldInput(q), rdeSolved, nil
}
