package polynomial

import (
	"ferratica/ast"
)

// The Beta integrals with real exponents, also in symbols (NIST Handbook 5.12.1 and 5.12.3):
//
//	int_0^1 t^(p-1)*(1-t)^(b-1) dt = B(p, b),       p > 0, b > 0,
//	int_0^oo t^(p-1)/(1+t)^(p+g) dt = B(p, g),      p > 0, g > 0.
//
// The integrand is k*x^m*(d + c*x^q)^E. With q > 0 and d > 0 the substitution t = (|c|/d)*x^q, which is
// increasing from 0, gives
//
//	int_0^X  k*x^m*(d - |c|*x^q)^E dx = k*d^(E+s)*|c|^(-s)/q * B(s, E + 1),   X = (d/|c|)^(1/q),
//	int_0^oo k*x^m*(d + c*x^q)^E dx   = k*d^(E+s)*c^(-s)/q * B(s, -E - s),    c > 0,
//
// where s = (m + 1)/q, under s > 0 and E + 1 > 0, respectively s > 0 and -E - s > 0. On a finite interval
// the upper bound must be the zero X of the base: any other bound gives an incomplete Beta function,
// which is not this family. (d + c*x^q)^E = d^E*(1 + (c/d)*x^q)^E because d is positive, and the base is
// positive inside the interval.

// binomial reads e = d + c*x^q with real d, c and q that do not hold the variable.
func (r *dtReader) binomial(e ast.Expr) (d, c, q *dfForm, ok bool) {
	v := r.v
	d, c = dfZeroForm, dfZeroForm
	var walk func(e ast.Expr, sign int64) bool
	walk = func(e ast.Expr, sign int64) bool {
		v.tick(1)
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd:
				return walk(n.Left, sign) && walk(n.Right, sign)
			case ast.BinarySub:
				return walk(n.Left, sign) && walk(n.Right, -sign)
			}
		case *ast.UnaryExpr:
			switch n.Op {
			case ast.UnaryMinus:
				return walk(n.Expr, -sign)
			case ast.UnaryPlus:
				return walk(n.Expr, sign)
			}
		}
		if !containsSymbolName(e, r.variable) {
			d = v.add(d, v.mul2(dfIntForm(sign), r.real(e)))
			return true
		}
		term := r.product(e)
		if len(term.rest) != 0 {
			return false
		}
		if q == nil {
			q = term.power
		} else if !r.same(q, term.power) {
			return false
		}
		c = v.add(c, v.mul2(dfIntForm(sign), term.coefficient))
		return true
	}
	if !walk(e, 1) || q == nil || q.isZero() || c.isZero() || d.isZero() {
		return nil, nil, nil, false
	}
	r.needReal(c)
	r.needReal(q)
	return d, c, q, true
}

func (r *dtReader) beta() *dtAnswer {
	v := r.v
	halfLine := r.halfLine()
	if !halfLine && !isZeroBound(r.lower) {
		return nil
	}
	p := r.product(r.parsed)
	if len(p.rest) != 1 {
		return nil
	}
	d, c, q, ok := r.binomial(p.rest[0].base)
	if !ok {
		return nil
	}
	exponent := p.rest[0].exp // E
	alpha := v.add(p.power, dfOneForm)
	numeric := func(u *dfForm) bool { _, ok := u.rat(); return ok }
	whole := func(u *dfForm) bool { n, ok := u.rat(); return ok && n.IsInt() }
	symbolic := !numeric(p.power) || !numeric(exponent) || !numeric(q)
	s := v.div(alpha, q)
	// With numbers for the exponents the other routes go first, as before: their answers stay as they
	// are. With an exponent in symbols they go first only when an argument of the Beta function is an
	// integer, where the integrand is a polynomial in x^q or in 1/(d + c*x^q) times a power.
	first := func(second *dfForm) bool { return symbolic && !whole(s) && !whole(second) }

	v.requirePositive(q)
	v.requirePositive(d)
	scale := v.div(v.mul2(p.coefficient, v.power(d, v.add(exponent, s))), q)
	if halfLine {
		v.requirePositive(c)
		v.requirePositive(alpha)
		tail := v.neg(v.add(exponent, s))
		v.requirePositive(tail)
		return &dtAnswer{
			value:    v.mul(scale, v.power(c, v.neg(s)), r.betaValue(s, tail)),
			improper: true, absolute: true,
			first:   first(tail),
			formula: "Beta integral on the half-line, int_0^oo t^(p-1)/(1+t)^(p+g) dt = B(p, g) for p > 0 and g > 0 (NIST Handbook 5.12.3), after t = (c/d)*x^q.",
		}
	}
	_, hi, ok := r.finite()
	if !ok {
		return nil
	}
	size := v.neg(c)
	v.requirePositive(size)
	v.requirePositive(hi)
	if !r.same(v.mul2(v.power(hi, q), size), d) {
		return nil // the upper bound is not the zero of the base
	}
	v.requirePositive(alpha)
	second := v.add(exponent, dfOneForm)
	v.requirePositive(second)
	// The integrand is not bounded when an exponent of an end is negative.
	improper := v.sign(p.power) < 0 || v.sign(exponent) < 0
	return &dtAnswer{
		value:    v.mul(scale, v.power(size, v.neg(s)), r.betaValue(s, second)),
		improper: improper, absolute: true,
		first:   first(second),
		formula: "Beta integral, int_0^1 t^(p-1)*(1-t)^(b-1) dt = Gamma(p)*Gamma(b)/Gamma(p+b) for p > 0 and b > 0 (NIST Handbook 5.12.1), after t = (|c|/d)*x^q.",
	}
}
