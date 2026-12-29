package polynomial

// tower_ring_root_sum.go (Ferratica-zm7jq): the terms sum_{s(z)=0} c(z)*log(v(z)) of an answer in
// the check of tower_ring_check.go, for s of degree 2.
//
// Let s = s2*z^2 + s1*z + s0 have constant coefficients and discriminant different from zero, so that its
// two roots alpha, beta are distinct constants, and let v be a polynomial in z over R. The derivative of
// the term is sum_alpha c(alpha)*D(v(alpha))/v(alpha), D acting on the coefficients of v. In R[z]/(s) write
// v' for v with z replaced by the other root -s1/s2 - z. Then v*v' = N lies in R, and
//
//	sum_alpha c(alpha)*D(v)(alpha)/v(alpha) = Tr(c*D(v)*v')/N,    Tr(p + q*z) = 2*p - q*s1/s2.
//
// N is PROVED a unit of R, so v(alpha) is one at both roots. This is the trace of Trager's Ch. 5 (p. 273),
// and what verification_quadratic.go computes over the whole coefficient field. The fraction Tr/N is kept as
// it is, and the comparison is multiplied out: no greatest common divisor over the parameters is
// taken, which is what made that computation swell (Ferratica-y1od) and why
// shouldSkipParametricHighDegreeLogPartTraceVerification skips it when the coefficients carry parameters.
// A correct answer then came back with no certificate: x*cos(x)/(a+b*sin(x))^2.
//
// CLAUDE.md section 7 (scope): a root sum over a polynomial of degree above 2 is refused, so such an
// answer keeps the status it had. The complete version needs the norm from R[z]/(s) for any degree.

// towerRingFraction is num/den in the ring R, den a proved unit.
type towerRingFraction struct{ num, den towerElem }

// rootSum returns the derivative of the root sum lp as a fraction in R. why names what stopped it.
func (c *towerRingCheck) rootSum(lp LogPart) (f towerRingFraction, why string) {
	s := lp.CoeffPoly
	if lp.IsArctan || lp.HasAlgebraicCoeff() || s == nil || s.Degree() != 2 || lp.ArgPoly == nil || !isZVariable(s.Var) {
		return f, "a logarithmic term is an arctangent or a root sum over a polynomial of degree other than 2, which this check does not cover"
	}
	for j := 0; j <= 2; j++ {
		if sj := coeffAtPolyOverField(s, j); !c.isConstant(sj) {
			return f, "the polynomial of a root sum does not have constant coefficients"
		}
	}
	s2, s1, s0 := coeffAtPolyOverField(s, 2), coeffAtPolyOverField(s, 1), coeffAtPolyOverField(s, 0)
	if s1.Mul(s1).Sub(s2.Mul(s0).Mul(NewRationalFuncFromInt(4))).IsZero() {
		return f, "the polynomial of a root sum has a double root"
	}
	ringZ, ok := c.ring.withRootOf(s)
	if !ok {
		return f, "the polynomial of a root sum could not be adjoined to the tower ring"
	}
	q := &quadraticRootRing{check: c, ring: ringZ, z: s.Var, sumOfRoots: s1.Div(s2).Neg()}
	coeff := NewRationalFunc(NewPolyVar(s.Var), polyOne)
	if lp.RootCoeffPoly != nil {
		rc, err := polyOverFieldToRationalFuncMultivariate(lp.RootCoeffPoly)
		if err != nil {
			return f, "the coefficient of a root sum is not a fraction of polynomials"
		}
		coeff = rc
	}
	if !c.isConstant(coeff, s.Var) {
		return f, "the coefficient of a root sum is not a constant"
	}
	cz, err := ringZ.fromRationalFunc(coeff)
	if err != nil {
		return f, "the coefficient of a root sum has a denominator in the root"
	}
	v, err := polyOverFieldToRationalFuncMultivariate(lp.ArgPoly)
	if err != nil || v.IsZero() {
		return f, "the argument of a root sum is not a nonzero fraction of polynomials"
	}
	// D(log(n/d)) = D(n)/n - D(d)/d.
	upper, why := q.logDerivative(cz, v.Num)
	if why != "" {
		return f, why
	}
	lower, why := q.logDerivative(cz, v.Den)
	if why != "" {
		return f, why
	}
	return c.ring.addFractions(upper, towerRingFraction{towerElemNeg(lower.num), lower.den}), ""
}

// isConstant reports whether q is a constant of the tower with a denominator that is a proved unit. The
// names in roots stand for constants too.
func (c *towerRingCheck) isConstant(q *RationalFunc, roots ...string) bool {
	return q != nil && c.ring.freeOfGens(q.Num) && c.ring.freeOfGens(q.Den) &&
		c.admitsBeside(q.Num, roots...) && c.admitsBeside(q.Den, roots...) && c.field.DerivOp.DerivRationalFunc(q).IsZero()
}

// admitsBeside is admits for a polynomial that may also name the given roots.
func (c *towerRingCheck) admitsBeside(p *PolyMV, roots ...string) bool {
	for _, z := range roots {
		if !polyMVDependsOnVar(p, z) {
			continue
		}
		for _, coeff := range polyCoeffsInVar(p, z) {
			if !c.admitsBeside(coeff, roots...) {
				return false
			}
		}
		return true
	}
	return c.admits(p)
}

// quadraticRootRing is R[z]/(s) for a polynomial s of degree 2 with constant coefficients.
type quadraticRootRing struct {
	check      *towerRingCheck
	ring       *nestedTowerRing
	z          string
	sumOfRoots *RationalFunc // -s1/s2
}

// parts writes a as p + q*z with p and q in R; z is the last generator of the ring.
func (q *quadraticRootRing) parts(a towerElem) (p, r towerElem) {
	n := q.check.ring.size()
	return a[:n], a[n:]
}

// conjugate replaces z by the other root.
func (q *quadraticRootRing) conjugate(a towerElem) towerElem {
	p, r := q.parts(a)
	return append(append(towerElem(nil), towerElemAdd(p, towerElemScale(r, q.sumOfRoots))...), towerElemNeg(r)...)
}

// logDerivative is the sum over the two roots of coeff*D(p)/p, as a fraction in R.
func (q *quadraticRootRing) logDerivative(coeff towerElem, p *PolyMV) (f towerRingFraction, why string) {
	c := q.check
	if !c.admitsBeside(p, q.z) {
		return f, "the argument of a root sum involves a symbol outside the tower"
	}
	// D(p) = dp.Num/dp.Den. The denominator is that of the derivation, D(s) = s'/(2*s) for a square root.
	dp := c.field.DerivOp.DerivRationalFunc(NewRationalFunc(p, polyOne))
	if polyMVDependsOnVar(dp.Den, q.z) || !c.isUnit(dp.Den) {
		return f, "the denominator of the derivative of a root sum's argument is not a proved unit of the tower ring"
	}
	v := q.ring.fromPolyMV(p)
	other := q.conjugate(v)
	norm, rest := q.parts(q.ring.mul(v, other))
	if !towerElemIsZero(rest) {
		return f, "the norm of a root sum's argument does not lie in the tower ring"
	}
	if !c.ring.provedUnit(norm) {
		return f, "the argument of a root sum is not a proved unit of the tower ring"
	}
	constant, linear := q.parts(q.ring.mul(coeff, q.ring.mul(q.ring.fromPolyMV(dp.Num), other)))
	trace := towerElemAdd(towerElemScale(constant, NewRationalFuncFromInt(2)), towerElemScale(linear, q.sumOfRoots))
	return towerRingFraction{num: trace, den: c.ring.mul(norm, c.ring.fromPolyMV(dp.Den))}, ""
}

// addFractions is a + b over the product of the denominators, which is a unit again.
func (r *nestedTowerRing) addFractions(a, b towerRingFraction) towerRingFraction {
	if towerElemIsZero(a.num) {
		return b
	}
	if towerElemIsZero(b.num) {
		return a
	}
	return towerRingFraction{
		num: towerElemAdd(r.mul(a.num, b.den), r.mul(b.num, a.den)),
		den: r.mul(a.den, b.den),
	}
}
