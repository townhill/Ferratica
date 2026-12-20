package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// A certificate that two expressions are the same function, used by SimplifyAutoString to decide
// whether a simplification may be shown without assumptions on the symbols.
//
// SimplifyString works in a differential field, where sqrt(x^2) and x, or sqrt(x)*sqrt(y) and
// sqrt(x*y), are the same element. As functions on principal branches they differ by a locally
// constant factor exp(2*pi*i*w*K) (Corless-Jeffrey 1996, Theorems 1-5, pp.30-31), so such a
// rewrite is right only where the unwinding number K vanishes. The certificate below never uses
// an identity that depends on K. Both expressions are written as rational functions of kernels,
// by rewrites that hold wherever the left side is defined:
//
//   - tan, cot, sec, csc through sin and cos; sin u, cos u through E = exp(i*u);
//     sinh, cosh, tanh, coth, sech, csch through exp(u);
//   - exp(a + b) = exp(a)*exp(b) and exp(p*m/q) = exp(m/q)^p for integers p, q (exp is
//     single-valued); exp(p*log(v)) = v^p;
//   - sqrt(u) = u^(1/2), and u^(p/q) = (u^(1/q))^p with the relation (u^(1/q))^q = u, both of
//     which follow from u^w = exp(w*log(u)) on the principal branch;
//   - i^2 = -1.
//
// Every other function call or power is an opaque kernel. The two expressions are certified
// equal when their difference vanishes as a rational function of the kernels modulo the
// relations above. Distinct kernels are treated as independent indeterminates, so the test is
// sound and incomplete: log(exp(x)) = x, sqrt(x^2) = x and log(x*y) = log(x) + log(y) are not
// certified, and are not identities.
//
// A certified rewrite may still extend the domain: (x^2 - 1)/(x - 1) = x + 1 holds wherever the
// left side is defined.
type simplifyCertifier struct {
	g        *spGens
	radicals map[int]simplifyRadical // generator K = u^(1/q): K^q = u
	logs     map[int]*spFraction     // generator log(v): v
	// expDen[m] is the least common denominator of the coefficients with which the monomial m
	// occurs in arguments of exp, over both expressions: exp(x/2) and exp(x) then share the
	// kernel exp(x/2). It is filled by a first pass over the expressions.
	expDen map[string]*big.Int
}

type simplifyRadical struct {
	q int
	u *spFraction
}

func simplifyOne() *spPoly { return spConst(big.NewRat(1, 1)) }

// fold moves a constant denominator into the numerator, which makes kernel names more canonical.
func (c *simplifyCertifier) fold(f *spFraction) *spFraction {
	if gi, ok := c.g.index["i"]; ok {
		f.num, f.den = f.num.reduceImaginaryUnit(gi), f.den.reduceImaginaryUnit(gi)
	}
	if len(f.den.terms) == 1 && f.den.terms[""] != nil {
		num := f.num.clone()
		num.scaleBy(new(big.Rat).SetFrac(f.den.den, f.den.terms[""]))
		return &spFraction{num, simplifyOne()}
	}
	return f
}

func (c *simplifyCertifier) text(f *spFraction) string {
	num, _ := f.num.format(c.g)
	if len(f.den.terms) == 1 && f.den.terms[""] != nil && f.den.terms[""].Cmp(f.den.den) == 0 {
		return num
	}
	den, _ := f.den.format(c.g)
	return "(" + num + ")/(" + den + ")"
}

func (c *simplifyCertifier) mul(a, b *spFraction) (*spFraction, error) {
	num, err := a.num.mul(b.num)
	if err != nil {
		return nil, err
	}
	den, err := a.den.mul(b.den)
	if err != nil {
		return nil, err
	}
	return c.fold(&spFraction{num, den}), nil
}

func (c *simplifyCertifier) add(a, b *spFraction, sign int) (*spFraction, error) {
	l, err := a.num.mul(b.den)
	if err != nil {
		return nil, err
	}
	r, err := b.num.mul(a.den)
	if err != nil {
		return nil, err
	}
	den, err := a.den.mul(b.den)
	if err != nil {
		return nil, err
	}
	return c.fold(&spFraction{l.add(r, sign), den}), nil
}

func (c *simplifyCertifier) pow(f *spFraction, n int) (*spFraction, error) {
	num, den := f.num, f.den
	if n < 0 {
		if num.isZero() {
			return nil, errSimplifyNoCertificate
		}
		num, den, n = den, num, -n
	}
	pn, err := num.pow(n)
	if err != nil {
		return nil, err
	}
	pd, err := den.pow(n)
	if err != nil {
		return nil, err
	}
	return c.fold(&spFraction{pn, pd}), nil
}

func (c *simplifyCertifier) generator(name string) (*spFraction, int, error) {
	gi, err := c.g.intern(name, false, false)
	if err != nil {
		return nil, 0, err
	}
	return &spFraction{spGen(gi), simplifyOne()}, gi, nil
}

func (c *simplifyCertifier) rational(r *big.Rat) *spFraction {
	return &spFraction{spConst(r), simplifyOne()}
}

// exp returns exp(arg) as a product of powers of kernels exp(m/q), one per monomial of arg.
func (c *simplifyCertifier) exp(arg *spFraction) (*spFraction, error) {
	arg = c.fold(arg)
	if !(len(arg.den.terms) == 1 && arg.den.terms[""] != nil) {
		f, _, err := c.generator("exp(" + c.text(arg) + ")")
		return f, err
	}
	out := c.rational(big.NewRat(1, 1))
	for key, numerator := range arg.num.terms {
		coeff := new(big.Rat).SetFrac(numerator, arg.num.den)
		p, q := coeff.Num(), coeff.Denom()
		if !p.IsInt64() || !q.IsInt64() || p.Int64() > 1<<12 || p.Int64() < -(1<<12) {
			return nil, errSimplifyNoCertificate
		}
		var factor *spFraction
		idx, exps := spKeyPairs(key)
		power := p.Int64()
		if v, isLog := c.logs[firstOr(idx, -1)]; isLog && len(idx) == 1 && exps[0] == 1 && q.Int64() == 1 {
			factor = v // exp(p*log(v)) = v^p
		} else {
			common := c.expDen[key]
			if common == nil {
				common = new(big.Int).Set(q)
			} else if new(big.Int).Rem(common, q).Sign() != 0 {
				common.Div(new(big.Int).Mul(common, q), new(big.Int).GCD(nil, nil, common, q))
			}
			c.expDen[key] = common
			if !common.IsInt64() || common.Int64() > 1<<12 {
				return nil, errSimplifyNoCertificate
			}
			// exp(p*m/q) = exp(m/common)^(p*common/q).
			power *= common.Int64() / q.Int64()
			unit := &spPoly{terms: map[string]*big.Int{key: big.NewInt(1)}, den: new(big.Int).Set(common)}
			name, _ := unit.format(c.g)
			kernel, kernelGen, err := c.generator("exp(" + name + ")")
			if err != nil {
				return nil, err
			}
			// exp(i*pi/common) is a root of unity (Ferratica-3cyz1).
			factor = c.unitRootKernel(key, common.Int64(), kernel, kernelGen)
		}
		powered, err := c.pow(factor, int(power))
		if err != nil {
			return nil, err
		}
		if out, err = c.mul(out, powered); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func firstOr(list []int, fallback int) int {
	if len(list) > 0 {
		return list[0]
	}
	return fallback
}

// circular returns sin(u) and cos(u) through E = exp(i*u).
func (c *simplifyCertifier) circular(u *spFraction) (sin, cos *spFraction, err error) {
	gi, err := c.g.intern("i", false, true)
	if err != nil {
		return nil, nil, err
	}
	i := &spFraction{spGen(gi), simplifyOne()}
	iu, err := c.mul(i, u)
	if err != nil {
		return nil, nil, err
	}
	return c.halves(iu, i)
}

// halves returns (E - 1/E)/(2*unit) and (E + 1/E)/2 for E = exp(arg): sin and cos with unit = i
// and arg = i*u, sinh and cosh with unit = 1 and arg = u.
func (c *simplifyCertifier) halves(arg, unit *spFraction) (odd, even *spFraction, err error) {
	e, err := c.exp(arg)
	if err != nil {
		return nil, nil, err
	}
	inv, err := c.pow(e, -1)
	if err != nil {
		return nil, nil, err
	}
	half := c.rational(big.NewRat(1, 2))
	if odd, err = c.add(e, inv, -1); err != nil {
		return nil, nil, err
	}
	if odd, err = c.mul(odd, half); err != nil {
		return nil, nil, err
	}
	unitInv, err := c.pow(unit, -1)
	if err != nil {
		return nil, nil, err
	}
	if odd, err = c.mul(odd, unitInv); err != nil {
		return nil, nil, err
	}
	if even, err = c.add(e, inv, 1); err != nil {
		return nil, nil, err
	}
	even, err = c.mul(even, half)
	return odd, even, err
}

func (c *simplifyCertifier) radical(u *spFraction, p, q int) (*spFraction, error) {
	kernel, gi, err := c.generator("(" + c.text(u) + ")^(1/" + big.NewInt(int64(q)).String() + ")")
	if err != nil {
		return nil, err
	}
	c.radicals[gi] = simplifyRadical{q: q, u: u}
	return c.pow(kernel, p)
}

func (c *simplifyCertifier) fraction(e ast.Expr) (*spFraction, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		p, err := spFromAST(e, c.g, true)
		if err != nil {
			return nil, err
		}
		return &spFraction{p, simplifyOne()}, nil
	case *ast.Symbol:
		gi, err := c.g.intern(n.Name, false, true)
		if err != nil {
			return nil, err
		}
		return &spFraction{spGen(gi), simplifyOne()}, nil
	case *ast.UnaryExpr:
		f, err := c.fraction(n.Expr)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			return &spFraction{f.num.neg(), f.den}, nil
		}
		return f, nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return c.power(n)
		}
		l, err := c.fraction(n.Left)
		if err != nil {
			return nil, err
		}
		r, err := c.fraction(n.Right)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return c.add(l, r, 1)
		case ast.BinarySub:
			return c.add(l, r, -1)
		case ast.BinaryMul:
			return c.mul(l, r)
		case ast.BinaryDiv:
			inv, err := c.pow(r, -1)
			if err != nil {
				return nil, err
			}
			return c.mul(l, inv)
		}
	case *ast.CallExpr:
		return c.call(n)
	}
	return nil, errSimplifyNoCertificate
}

func (c *simplifyCertifier) power(n *ast.BinaryExpr) (*spFraction, error) {
	if exp, ok := spSmallInteger(n.Right); ok {
		base, err := c.fraction(n.Left)
		if err != nil {
			return nil, err
		}
		return c.pow(base, exp)
	}
	if s, ok := n.Left.(*ast.Symbol); ok && s.Name == "e" {
		arg, err := c.fraction(n.Right)
		if err != nil {
			return nil, err
		}
		return c.exp(arg)
	}
	base, err := c.fraction(n.Left)
	if err != nil {
		return nil, err
	}
	exponent, err := c.fraction(n.Right)
	if err != nil {
		return nil, err
	}
	exponent = c.fold(exponent)
	if len(exponent.num.terms) == 1 && exponent.num.terms[""] != nil && len(exponent.den.terms) == 1 && exponent.den.terms[""] != nil {
		r := new(big.Rat).SetFrac(exponent.num.terms[""], exponent.num.den)
		if p, q := r.Num(), r.Denom(); p.IsInt64() && q.IsInt64() && q.Int64() <= 1<<12 && p.Int64() <= 1<<12 && p.Int64() >= -(1<<12) {
			return c.radical(base, int(p.Int64()), int(q.Int64()))
		}
	}
	f, _, err := c.generator("(" + c.text(base) + ")^(" + c.text(exponent) + ")")
	return f, err
}

func (c *simplifyCertifier) call(n *ast.CallExpr) (*spFraction, error) {
	args := make([]*spFraction, len(n.Args))
	texts := make([]string, len(n.Args))
	for j, a := range n.Args {
		f, err := c.fraction(a)
		if err != nil {
			return nil, err
		}
		args[j], texts[j] = f, c.text(f)
	}
	one := c.rational(big.NewRat(1, 1))
	if len(args) == 1 {
		u := args[0]
		switch n.Callee.Name {
		case "exp":
			return c.exp(u)
		case "sqrt":
			return c.radical(u, 1, 2)
		case "sin", "cos", "tan", "cot", "sec", "csc":
			sin, cos, err := c.circular(u)
			if err != nil {
				return nil, err
			}
			return simplifyRatio(c, n.Callee.Name[:3], sin, cos, one)
		case "sinh", "cosh", "tanh", "coth", "sech", "csch":
			sinh, cosh, err := c.halves(u, one)
			if err != nil {
				return nil, err
			}
			return simplifyRatio(c, n.Callee.Name[:3], sinh, cosh, one)
		case "log", "ln":
			f, gi, err := c.generator("log(" + texts[0] + ")")
			if err != nil {
				return nil, err
			}
			c.logs[gi] = u
			return f, nil
		}
	}
	f, _, err := c.generator(n.Callee.Name + "(" + strings.Join(texts, ", ") + ")")
	return f, err
}

// simplifyRatio picks the function named by the first three letters of sin, cos, tan, cot, sec,
// csc (or of their hyperbolic forms) from the odd and the even function.
func simplifyRatio(c *simplifyCertifier, name string, odd, even, one *spFraction) (*spFraction, error) {
	inverse := func(f *spFraction) (*spFraction, error) { return c.pow(f, -1) }
	switch name {
	case "sin":
		return odd, nil
	case "cos":
		return even, nil
	case "tan":
		inv, err := inverse(even)
		if err != nil {
			return nil, err
		}
		return c.mul(odd, inv)
	case "cot":
		inv, err := inverse(odd)
		if err != nil {
			return nil, err
		}
		return c.mul(even, inv)
	case "sec":
		return inverse(even)
	case "csc":
		return inverse(odd)
	}
	return nil, errSimplifyNoCertificate
}

type simplifyCertificateError struct{}

func (simplifyCertificateError) Error() string { return "simplify: no certificate" }

var errSimplifyNoCertificate error = simplifyCertificateError{}

// simplifyReductionPasses bounds the rewriting by K^q = u. Each pass lowers the degree in one
// radical; the bound only guards against a relation that feeds itself.
const simplifyReductionPasses = 64

// reduce rewrites d modulo i^2 = -1 and K^q = u for the radical kernels. A radical's u may have
// a denominator, so d is multiplied by powers of it, which does not change whether d is zero.
func (c *simplifyCertifier) reduce(d *spPoly) (*spPoly, bool) {
	for pass := 0; pass < simplifyReductionPasses; pass++ {
		if gi, ok := c.g.index["i"]; ok {
			d = d.reduceImaginaryUnit(gi)
		}
		changed := false
		for gi, rad := range c.radicals {
			coeffs, deg := spCoefficientsIn(d, gi)
			if deg < rad.q {
				continue
			}
			changed = true
			top := deg / rad.q
			next := spZero()
			for e, coeff := range coeffs {
				term, err := spGen(gi).pow(e % rad.q)
				if err == nil {
					term, err = term.mul(coeff)
				}
				var un, ud *spPoly
				if err == nil {
					un, err = rad.u.num.pow(e / rad.q)
				}
				if err == nil {
					ud, err = rad.u.den.pow(top - e/rad.q)
				}
				if err == nil {
					term, err = term.mul(un)
				}
				if err == nil {
					term, err = term.mul(ud)
				}
				if err != nil {
					return nil, false
				}
				next = next.add(term, 1)
			}
			d = next
		}
		if !changed {
			return d, true
		}
	}
	return nil, false
}

// simplifyCertified reports whether the two expressions are certified to be the same function,
// in the sense described on simplifyCertifier. false means "not certified", never "different".
func simplifyCertified(a, b ast.Expr) bool {
	c := &simplifyCertifier{g: newSpGens(), radicals: map[int]simplifyRadical{}, logs: map[int]*spFraction{},
		expDen: map[string]*big.Int{}}
	// First pass: only to collect the common denominators of the exp arguments (expDen). The
	// generators it interns keep their indices, so the keys of expDen stay valid.
	if _, err := c.fraction(a); err != nil {
		return false
	}
	if _, err := c.fraction(b); err != nil {
		return false
	}
	fa, err := c.fraction(a)
	if err != nil {
		return false
	}
	fb, err := c.fraction(b)
	if err != nil {
		return false
	}
	if !c.denominatorNotZero(fa) || !c.denominatorNotZero(fb) {
		return false // a 0/0 form certifies nothing (Ferratica-3cyz1)
	}
	l, err := fa.num.mul(fb.den)
	if err != nil {
		return false
	}
	r, err := fb.num.mul(fa.den)
	if err != nil {
		return false
	}
	d, ok := c.reduce(l.add(r, -1))
	return ok && d.isZero()
}
