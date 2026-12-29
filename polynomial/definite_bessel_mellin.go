package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// Integrals over (0, oo) of k*x^(s-1)*E(x)*B(b*x), where B is a Bessel function of a real order nu and
// E is 1, exp(-a*x) or exp(-p2*x^2). The formulas are those of the NIST Handbook of Mathematical
// Functions, with t = b*x for b > 0 where the handbook has the argument t; each was compared with a
// quadrature before it was written here.
//
//	J, E = 1 (10.22.43):  int x^m*J_nu(b*x) dx = b^(-m-1)*2^m*Gamma((nu+m+1)/2)/Gamma((nu-m+1)/2),
//	    m + nu > -1 and m < 1/2. The integral converges conditionally at infinity for -1/2 <= m < 1/2.
//	K, E = 1 (10.43.19):  int x^(s-1)*K_nu(b*x) dx = b^(-s)*2^(s-2)*Gamma((s-nu)/2)*Gamma((s+nu)/2),
//	    |nu| < s.
//	J, exp(-a*x) (10.22.49):  (b/2)^nu/a^(s+nu)*Gamma(s+nu)/Gamma(nu+1)
//	    *F((s+nu)/2, (s+nu+1)/2; nu+1; -b^2/a^2),  s + nu > 0, a > 0.
//	J, exp(-p2*x^2) (10.22.54):  (b/2)^nu*p2^(-(nu+s)/2)*Gamma((nu+s)/2)/(2*Gamma(nu+1))
//	    *exp(-z)*M((nu-s)/2 + 1, nu+1, z) with z = b^2/(4*p2),  s + nu > 0, p2 > 0.
//	I, exp(-p2*x^2) (10.43.23):  int x^(nu+1)*I_nu(b*x)*exp(-p2*x^2) dx = b^nu/(2*p2)^(nu+1)*exp(b^2/(4*p2)),
//	    nu > -1, p2 > 0.
//
// The handbook writes the regularized functions F/Gamma(c) and M/Gamma(c). Here nu + 1 must not be 0, -1,
// -2, ...: a negative integer order has been folded to a positive one (dfEnv.bessel), any other rational
// order is checked, and for a symbolic order nu > -1 is proved or stated.
//
// Elementary values:
//
//   - F(a, b; b; z) = (1-z)^(-a) (15.4.6), for s = nu + 1 and s = nu + 2;
//   - F(a, a+1/2; 2a; z) = (1-z)^(-1/2)*(1/2 + sqrt(1-z)/2)^(1-2a) (15.4.18), for s = 1;
//   - F(a, a+1/2; 2a+1; z) = (1/2 + sqrt(1-z)/2)^(-2a) (15.4.17), for s = 0;
//   - M(-n, c, z) is its terminating series (13.2.2), for (s - nu)/2 - 1 = n = 0, 1, 2, ...; n = 0 is
//     Weber's integral (10.22.51).
//
// Not answered: I without a Gaussian factor decays for no exponent (it grows like exp(b*x)), I with
// exp(-a*x) or another power with the Gaussian, K with a decaying factor ((10.43.22) is written with
// Legendre functions, which the engine does not have), Y, products of two Bessel functions, and a factor
// exp(-a*x - p2*x^2) with both terms.

// dtBesselMaxSeriesTerms bounds the terminating series of M that is written out.
const dtBesselMaxSeriesTerms = 16

// dtExponentArgument is u for exp(u) or e^u.
func dtExponentArgument(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n != nil && n.Callee != nil && len(n.Args) == 1 && ast.FunctionKey(n.Callee.Name, 1) == "exp" {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryPow && (isSymbol(n.Left, "e") || isSymbol(n.Left, "E")) {
			return n.Right, true
		}
	}
	return nil, false
}

// dtBesselProblem is k*x^(s-1)*exp(-a*x - p2*x^2)*B_nu(b*x).
type dtBesselProblem struct {
	kind                           byte // 'J', 'I' or 'K'
	k, s, nu, b, linear, quadratic *dfForm
}

// besselProblem reads the integrand; nil for another shape.
func (r *dtReader) besselProblem() *dtBesselProblem {
	v := r.v
	p := r.product(r.parsed)
	out := &dtBesselProblem{k: p.coefficient, s: v.add(p.power, dfOneForm), linear: dfZeroForm, quadratic: dfZeroForm}
	constant := dfZeroForm
	for _, f := range p.rest {
		if u, ok := dtExponentArgument(f.base); ok {
			// exp(u)^E = exp(E*u) for a real u and a real E.
			argument := v.fromAST(u)
			if !v.isReal(argument) {
				return nil
			}
			c, ok := v.polynomialIn(v.mul2(argument, f.exp), r.variable)
			if !ok || len(c) > 3 {
				return nil
			}
			constant = v.add(constant, c[0])
			if len(c) > 1 {
				out.linear = v.sub(out.linear, c[1])
			}
			if len(c) > 2 {
				out.quadratic = v.sub(out.quadratic, c[2])
			}
			continue
		}
		call, ok := f.base.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 2 || out.kind != 0 || !f.exp.isOne() {
			return nil
		}
		if name, known := dfCallName(call.Callee.Name, 2); !known || dfBesselKind(name) == 0 {
			return nil
		}
		// The normal form folds a negative integer order and, for an entire function, a negative
		// argument ((10.4.1), (10.11.1), (10.27.1), (10.34.1)).
		form := v.fromAST(call)
		if len(form.terms) != 1 || len(form.terms[0].f) != 1 || form.terms[0].f[0].e.Cmp(dfOneRat) != 0 {
			return nil
		}
		atom := form.terms[0].f[0].a
		if atom.kind != dfCall || dfBesselKind(atom.name) == 0 || len(atom.args) != 2 {
			return nil
		}
		c, ok := v.polynomialIn(atom.args[1], r.variable)
		if !ok || len(c) != 2 || !c[0].isZero() || atom.args[0].hasSymbol(r.variable) {
			return nil
		}
		out.kind, out.nu, out.b = dfBesselKind(atom.name), atom.args[0], c[1]
		out.k = v.scale(out.k, form.terms[0].c)
	}
	if out.kind == 0 || out.kind == 'Y' {
		return nil
	}
	out.k = v.mul2(out.k, v.exp(constant))
	for _, u := range []*dfForm{out.s, out.nu, out.b, out.linear, out.quadratic} {
		r.needReal(u)
	}
	return out
}

// regularOrder makes sure that c is not 0, -1, -2, ..., where Gamma(c) has a pole and the series of
// F(a, b; c; z) and M(a, c, z) do not exist.
func (r *dtReader) regularOrder(c *dfForm) {
	if q, numeric := c.rat(); numeric {
		if q.IsInt() && q.Sign() <= 0 {
			r.v.fail("the lower parameter of the hypergeometric function is a nonpositive integer")
		}
		return
	}
	r.v.requirePositive(c)
}

func (r *dtReader) besselMellin() *dtAnswer {
	if !r.halfLine() {
		return nil
	}
	q := r.besselProblem()
	if q == nil {
		return nil
	}
	v := r.v
	v.requirePositive(q.b)
	switch {
	case !q.quadratic.isZero():
		if !q.linear.isZero() {
			return nil
		}
		v.requirePositive(q.quadratic)
		return r.besselGaussian(q)
	case !q.linear.isZero():
		v.requirePositive(q.linear)
		return r.besselLaplace(q)
	}
	return r.besselPower(q)
}

// besselPower is the case without an exponential factor.
func (r *dtReader) besselPower(q *dtBesselProblem) *dtAnswer {
	v := r.v
	half := func(u *dfForm) *dfForm { return v.scale(u, dfHalfRat) }
	two := dfIntForm(2)
	switch q.kind {
	case 'J':
		m := v.sub(q.s, dfOneForm)
		v.requirePositive(v.add(m, q.nu, dfOneForm))
		v.requirePositive(v.sub(dfRatForm(dfHalfRat), m))
		value := v.mul(q.k, v.power(q.b, v.neg(q.s)), v.power(two, m),
			r.gamma(half(v.add(q.nu, m, dfOneForm))), r.reciprocalGamma(half(v.add(v.sub(q.nu, m), dfOneForm))))
		return &dtAnswer{value: value, improper: true,
			formula: "int_0^oo t^m*J_nu(t) dt = 2^m*Gamma((nu+m+1)/2)/Gamma((nu-m+1)/2) for m + nu > -1 and m < 1/2 (NIST Handbook 10.22.43), with t = b*x."}
	case 'K':
		v.requirePositive(v.sub(q.s, q.nu))
		v.requirePositive(v.add(q.s, q.nu))
		value := v.mul(q.k, v.power(q.b, v.neg(q.s)), v.power(two, v.sub(q.s, two)),
			r.gamma(half(v.sub(q.s, q.nu))), r.gamma(half(v.add(q.s, q.nu))))
		return &dtAnswer{value: value, improper: true, absolute: true,
			formula: "int_0^oo t^(s-1)*K_nu(t) dt = 2^(s-2)*Gamma((s-nu)/2)*Gamma((s+nu)/2) for |nu| < s (NIST Handbook 10.43.19), with t = b*x."}
	}
	return nil
}

// besselLaplace is the case exp(-a*x), a > 0.
func (r *dtReader) besselLaplace(q *dtBesselProblem) *dtAnswer {
	if q.kind != 'J' {
		return nil
	}
	v := r.v
	a, b, s, nu := q.linear, q.b, q.s, q.nu
	total := v.add(s, nu)
	v.requirePositive(total)
	lower := v.add(nu, dfOneForm)
	r.regularOrder(lower)
	squares := v.add(v.mul2(a, a), v.mul2(b, b))
	root := v.pow(squares, dfHalfRat)
	halfB := v.power(v.scale(b, dfHalfRat), nu)
	var value *dfForm
	formula := "int_0^oo t^(s-1)*exp(-a*t)*J_nu(b*t) dt = (b/2)^nu/a^(s+nu)*Gamma(s+nu)/Gamma(nu+1)*F((s+nu)/2, (s+nu+1)/2; nu+1; -b^2/a^2) for s + nu > 0 and a > 0 (NIST Handbook 10.22.49)"
	switch {
	case s.isOne(): // (15.4.18): b^nu*(a + sqrt(a^2+b^2))^(-nu)/sqrt(a^2+b^2)
		value = v.mul(v.power(b, nu), v.power(v.add(a, root), v.neg(nu)), v.inv(root))
		formula += ", and F(c, c+1/2; 2c; z) = (1-z)^(-1/2)*(1/2 + sqrt(1-z)/2)^(1-2c) (15.4.18)."
	case s.isZero(): // (15.4.17): b^nu*(a + sqrt(a^2+b^2))^(-nu)/nu
		value = v.mul(v.power(b, nu), v.power(v.add(a, root), v.neg(nu)), v.inv(nu))
		formula += ", and F(c, c+1/2; 2c+1; z) = (1/2 + sqrt(1-z)/2)^(-2c) (15.4.17)."
	case r.same(s, lower): // (15.4.6) with the second parameter: (1-z)^(-(s+nu)/2)
		value = v.mul(halfB, r.gamma(total), v.inv(r.gamma(lower)), v.power(squares, v.neg(v.add(nu, dfRatForm(dfHalfRat)))))
		formula += ", and F(c, d; d; z) = (1-z)^(-c) (15.4.6)."
	case r.same(s, v.add(nu, dfIntForm(2))): // (15.4.6) with the first parameter: (1-z)^(-(s+nu+1)/2)
		value = v.mul(halfB, r.gamma(total), v.inv(r.gamma(lower)), a, v.power(squares, v.neg(v.add(nu, dfRatForm(big.NewRat(3, 2))))))
		formula += ", and F(c, d; d; z) = (1-z)^(-c) (15.4.6)."
	default:
		z := v.neg(v.div(v.mul2(b, b), v.mul2(a, a)))
		gauss := v.call("Hypergeometric2F1", []*dfForm{v.scale(total, dfHalfRat), v.scale(v.add(total, dfOneForm), dfHalfRat), lower, z})
		value = v.mul(halfB, v.power(a, v.neg(total)), r.gamma(total), v.inv(r.gamma(lower)), gauss)
		formula += "."
	}
	return &dtAnswer{value: v.mul2(q.k, value), improper: true, absolute: true, formula: formula}
}

// besselGaussian is the case exp(-p2*x^2), p2 > 0.
func (r *dtReader) besselGaussian(q *dtBesselProblem) *dtAnswer {
	v := r.v
	p2, b, s, nu := q.quadratic, q.b, q.s, q.nu
	lower := v.add(nu, dfOneForm)
	z := v.div(v.mul2(b, b), v.scale(p2, big.NewRat(4, 1)))
	switch q.kind {
	case 'I':
		if !r.same(s, v.add(nu, dfIntForm(2))) {
			return nil
		}
		v.requirePositive(lower)
		value := v.mul(q.k, v.power(b, nu), v.power(v.scale(p2, big.NewRat(2, 1)), v.neg(lower)), v.exp(z))
		return &dtAnswer{value: value, improper: true, absolute: true,
			formula: "int_0^oo t^(nu+1)*I_nu(b*t)*exp(-p^2*t^2) dt = b^nu/(2*p^2)^(nu+1)*exp(b^2/(4*p^2)) for nu > -1 (NIST Handbook 10.43.23)."}
	case 'J':
	default:
		return nil
	}
	total := v.add(nu, s)
	v.requirePositive(total)
	r.regularOrder(lower)
	first := v.add(v.scale(v.sub(nu, s), dfHalfRat), dfOneForm) // (nu - s)/2 + 1
	var kummer *dfForm
	if n, numeric := first.rat(); numeric && n.IsInt() && n.Sign() <= 0 && n.Cmp(big.NewRat(-dtBesselMaxSeriesTerms, 1)) >= 0 {
		// M(-n, c, z) = sum_{j=0}^{n} (-n)_j/((c)_j*j!)*z^j.
		count := -n.Num().Int64()
		kummer = dfOneForm
		term := dfOneForm
		for j := int64(0); j < count; j++ {
			ratio := big.NewRat(j-count, j+1) // (-n + j)/(j + 1)
			term = v.scale(v.mul2(v.div(term, v.add(lower, dfIntForm(j))), z), ratio)
			kummer = v.add(kummer, term)
		}
	} else {
		kummer = v.call("Hypergeometric1F1", []*dfForm{first, lower, z})
	}
	value := v.mul(q.k, v.power(v.scale(b, dfHalfRat), nu), v.power(p2, v.neg(v.scale(total, dfHalfRat))),
		r.gamma(v.scale(total, dfHalfRat)), v.inv(r.gamma(lower)), v.exp(v.neg(z)), kummer)
	return &dtAnswer{value: v.scale(value, dfHalfRat), improper: true, absolute: true,
		formula: "int_0^oo J_nu(b*t)*exp(-p^2*t^2)*t^(s-1) dt = (b/(2*p))^nu*Gamma((nu+s)/2)/(2*p^s*Gamma(nu+1))*exp(-b^2/(4*p^2))*M((nu-s)/2 + 1, nu+1, b^2/(4*p^2)) for s + nu > 0 (NIST Handbook 10.22.54)."}
}
