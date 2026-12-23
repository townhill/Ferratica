package polynomial

// Partial derivatives with the like terms collected after every step.
//
// WHY. DiffExprString differentiates an expression as written, so the derivative of a derivative
// starts from an unreduced sum: d/dx d/dx d/dy of exp(x*y)*sin(y) came out with (y + y)*exp(x*y) and
// y*y*x in it, and the Hessian of sin(sqrt(x^2+y^2+1)) as quotients of quotients. Here the expression
// is kept as a sum of terms
//
//	c * b1^e1 * b2^e2 * ...,   c rational, every b an interned atom, every e a rational or a sum,
//
// in which equal products add up and equal bases add their exponents. It is what diff with several
// variables, gradient, hessian, jacobian and critical print.
//
// WHAT IS AN IDENTITY. An atom is a symbol, a number, a function call or a sum. Only these laws of
// powers are used. With u^a = exp(a*log(u)) on the principal branch (Corless-Jeffrey 1996, p.28, and
// eq. (5) with Theorems 1-5, pp.30-31) each holds for every nonzero u:
//   - u^a * u^b = u^(a+b), both sides being exp((a+b)*log(u));
//   - (u^a)^n = u^(a*n) and (u*v)^n = u^n * v^n for an INTEGER n only.
//
// A product or a power under a fractional or symbolic exponent stays one atom, so sqrt(x^2) and
// sqrt(x*y) are never split. As in any field arithmetic, x/x is 1: a result may be defined at points
// where the input is not.
//
// UNDEFINED FUNCTIONS. A call of a name that no function of this program has, f(u, v), is
// differentiated by the chain rule,
//
//	d f(u, v) = Derivative(1, 0)(f)(u, v)*du + Derivative(0, 1)(f)(u, v)*dv,
//
// in Mathematica's notation for the partial derivatives (ast.IsDerivativeCall), which the parser
// reads back. The partial derivatives are taken to commute, which is what one count of derivatives
// for each argument means.
//
// LIMITS (CLAUDE.md §7 override). The number of terms of an n-th derivative can grow exponentially
// with n. dcMaxTerms, dcMaxWork and dcMaxOrder bound it; past them the derivative is declined with
// errDiffTooLarge, never cut short. The correct version would have no bound but time.

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

const (
	dcMaxOrder = 200     // derivatives taken of one expression
	dcMaxTerms = 4000    // terms of one sum
	dcMaxWork  = 2000000 // products of terms formed for one result
)

var errDiffTooLarge = errors.New("the derivative is too large to write out")

// dcAbort carries an error out of the arithmetic below; dcGuard turns it back into one.
type dcAbort struct{ err error }

func dcGuard(err *error) {
	if r := recover(); r != nil {
		abort, ok := r.(dcAbort)
		if !ok {
			panic(r)
		}
		*err = abort.err
	}
}

func dcFail(format string, a ...any) { panic(dcAbort{fmt.Errorf(format, a...)}) }

type dcKind int

const (
	dcSymbol dcKind = iota
	dcUnit          // the imaginary unit
	dcNumber        // a rational number, under an exponent that is not an integer
	dcCall          // a function call, or the derivative of an undefined function
	dcParen         // a sum of several terms, or one term under an exponent that is not an integer
)

// dcAtom is an interned base: two atoms are equal when their pointers are.
type dcAtom struct {
	id     int
	kind   dcKind
	name   string // symbol or function
	num    *big.Rat
	orders []int // of the derivative of an undefined function, nil for a plain call
	args   []*dcSum
	inner  *dcSum
	deps   map[string]bool // the symbols in it
}

// dcExp is an exponent: the rational r, or the sum s when that is not nil.
type dcExp struct {
	r *big.Rat
	s *dcSum
}

type dcFactor struct {
	base *dcAtom
	exp  dcExp
}

type dcTerm struct {
	coef    *big.Rat
	factors []dcFactor // in the order of appearance; no two have the same base
}

// dcSum is a sum of terms with different products. The terms keep the order of appearance.
type dcSum struct {
	terms []*dcTerm
	index map[string]int
}

type dcCollector struct {
	atoms    map[string]*dcAtom
	work     int
	probe    string // a symbol that no expression of this collector has
	partials map[string]*dcSum
	derivs   map[string]*dcSum
}

var (
	dcOneRat  = big.NewRat(1, 1)
	dcHalfRat = big.NewRat(1, 2)
)

func newDCCollector() *dcCollector {
	return &dcCollector{atoms: map[string]*dcAtom{}, partials: map[string]*dcSum{}, derivs: map[string]*dcSum{}}
}

// ---- keys and interning ----

func (e dcExp) key() string {
	if e.s != nil {
		return "(" + e.s.key() + ")"
	}
	return e.r.RatString()
}

func (t *dcTerm) key() string {
	parts := make([]string, len(t.factors))
	for i, f := range t.factors {
		parts[i] = strconv.Itoa(f.base.id) + "^" + f.exp.key()
	}
	sort.Strings(parts)
	return strings.Join(parts, "*")
}

func (s *dcSum) key() string {
	parts := make([]string, 0, len(s.terms))
	for _, t := range s.live() {
		parts = append(parts, t.coef.RatString()+"|"+t.key())
	}
	sort.Strings(parts)
	return strings.Join(parts, "+")
}

func (c *dcCollector) intern(key string, a dcAtom, sums ...*dcSum) *dcAtom {
	if found, ok := c.atoms[key]; ok {
		return found
	}
	a.id = len(c.atoms)
	a.deps = map[string]bool{}
	if a.kind == dcSymbol {
		a.deps[a.name] = true
	}
	for _, s := range sums {
		s.addDeps(a.deps)
	}
	c.atoms[key] = &a
	return &a
}

func (s *dcSum) addDeps(into map[string]bool) {
	for _, t := range s.live() {
		for _, f := range t.factors {
			for d := range f.base.deps {
				into[d] = true
			}
			if f.exp.s != nil {
				f.exp.s.addDeps(into)
			}
		}
	}
}

func (s *dcSum) dependsOn(variable string) bool {
	deps := map[string]bool{}
	s.addDeps(deps)
	return deps[variable]
}

func (c *dcCollector) symbol(name string) *dcAtom {
	return c.intern("s"+name, dcAtom{kind: dcSymbol, name: name})
}

func (c *dcCollector) call(name string, orders []int, args []*dcSum) *dcAtom {
	keys := make([]string, len(args))
	for i, a := range args {
		keys[i] = a.key()
	}
	key := fmt.Sprintf("c%s%v[%s]", name, orders, strings.Join(keys, ";"))
	return c.intern(key, dcAtom{kind: dcCall, name: name, orders: orders, args: args}, args...)
}

func (c *dcCollector) paren(s *dcSum) *dcAtom {
	return c.intern("p"+s.key(), dcAtom{kind: dcParen, inner: s}, s)
}

// ---- sums ----

func (s *dcSum) live() []*dcTerm {
	out := make([]*dcTerm, 0, len(s.terms))
	for _, t := range s.terms {
		if t.coef.Sign() != 0 {
			out = append(out, t)
		}
	}
	return out
}

func (s *dcSum) isZero() bool { return len(s.live()) == 0 }

// constant is the value of a sum that is a rational number.
func (s *dcSum) constant() (*big.Rat, bool) {
	switch live := s.live(); {
	case len(live) == 0:
		return new(big.Rat), true
	case len(live) == 1 && len(live[0].factors) == 0:
		return live[0].coef, true
	}
	return nil, false
}

// single is the term of a sum of one term.
func (s *dcSum) single() (*dcTerm, bool) {
	if live := s.live(); len(live) == 1 {
		return live[0], true
	}
	return nil, false
}

func (s *dcSum) hasUnit() bool {
	for _, t := range s.live() {
		for _, f := range t.factors {
			if f.base.kind == dcUnit || f.base.inner != nil && f.base.inner.hasUnit() || f.exp.s != nil && f.exp.s.hasUnit() {
				return true
			}
			for _, a := range f.base.args {
				if a.hasUnit() {
					return true
				}
			}
		}
	}
	return false
}

func dcConst(r *big.Rat) *dcSum { return dcOf(&dcTerm{coef: r}) }

func dcOf(t *dcTerm) *dcSum {
	s := &dcSum{}
	s.add(t)
	return s
}

func dcAtomSum(a *dcAtom, e dcExp) *dcSum {
	return dcOf(&dcTerm{coef: dcOneRat, factors: []dcFactor{{a, e}}})
}

func dcRat(r *big.Rat) dcExp { return dcExp{r: r} }

// add adds one term. A sum in parentheses to the first power, times a number, joins the sum.
func (s *dcSum) add(t *dcTerm) {
	if t.coef.Sign() == 0 {
		return
	}
	if len(t.factors) == 1 {
		if f := t.factors[0]; f.base.kind == dcParen && f.exp.s == nil && f.exp.r.Cmp(dcOneRat) == 0 {
			s.addScaled(f.base.inner, t.coef)
			return
		}
	}
	key := t.key()
	if s.index == nil {
		s.index = map[string]int{}
	}
	if i, ok := s.index[key]; ok {
		old := s.terms[i]
		if old.coef.Sign() != 0 {
			s.terms[i] = &dcTerm{coef: new(big.Rat).Add(old.coef, t.coef), factors: old.factors}
			return
		}
		// The slot of a term that cancelled is not reused: the new one takes its place at the end.
	}
	if len(s.terms) >= dcMaxTerms {
		panic(dcAbort{errDiffTooLarge})
	}
	s.index[key] = len(s.terms)
	s.terms = append(s.terms, t)
}

func (s *dcSum) addScaled(o *dcSum, k *big.Rat) {
	for _, t := range o.live() {
		s.add(&dcTerm{coef: new(big.Rat).Mul(t.coef, k), factors: t.factors})
	}
}

func (c *dcCollector) plus(a, b *dcSum, k *big.Rat) *dcSum {
	out := &dcSum{}
	out.addScaled(a, dcOneRat)
	out.addScaled(b, k)
	return out
}

func (c *dcCollector) mul(a, b *dcSum) *dcSum {
	out := &dcSum{}
	for _, x := range a.live() {
		for _, y := range b.live() {
			out.add(c.mulTerms(x, y))
		}
	}
	return out
}

// ---- products and powers ----

func (c *dcCollector) mulTerms(a, b *dcTerm) *dcTerm {
	c.work++
	if c.work > dcMaxWork {
		panic(dcAbort{errDiffTooLarge})
	}
	out := &dcTerm{coef: new(big.Rat).Mul(a.coef, b.coef), factors: append([]dcFactor(nil), a.factors...)}
	for _, f := range b.factors {
		c.mulFactor(out, f)
	}
	return out
}

// mulFactor multiplies t by f in place, by u^a*u^b = u^(a+b), and reduces the factor it makes.
func (c *dcCollector) mulFactor(t *dcTerm, f dcFactor) {
	at := len(t.factors)
	for i, g := range t.factors {
		if g.base == f.base {
			f.exp = c.addExp(g.exp, f.exp)
			at = i
			break
		}
	}
	rest := append([]dcFactor(nil), t.factors[:at]...)
	var tail []dcFactor
	if at < len(t.factors) {
		tail = t.factors[at+1:]
	}
	reduced := c.reduce(f)
	t.coef = new(big.Rat).Mul(t.coef, reduced.coef)
	if len(reduced.factors) == 1 && reduced.factors[0].base == f.base {
		t.factors = append(append(rest, reduced.factors[0]), tail...)
		return
	}
	t.factors = append(rest, tail...)
	for _, g := range reduced.factors {
		c.mulFactor(t, g)
	}
}

func (c *dcCollector) addExp(a, b dcExp) dcExp {
	if a.s == nil && b.s == nil {
		return dcRat(new(big.Rat).Add(a.r, b.r))
	}
	return dcExpOf(c.plus(a.sum(), b.sum(), dcOneRat))
}

func (e dcExp) sum() *dcSum {
	if e.s != nil {
		return e.s
	}
	return dcConst(e.r)
}

func dcExpOf(s *dcSum) dcExp {
	if r, ok := s.constant(); ok {
		return dcRat(r)
	}
	return dcExp{s: s}
}

// reduce writes base^exp as a term: 1 for the exponent 0, the powers of the imaginary unit, the
// integer part of the exponent of a number, and an integer power of one term multiplied out.
func (c *dcCollector) reduce(f dcFactor) *dcTerm {
	one := &dcTerm{coef: dcOneRat}
	if f.exp.s != nil {
		return &dcTerm{coef: dcOneRat, factors: []dcFactor{f}}
	}
	r := f.exp.r
	if r.Sign() == 0 {
		return one
	}
	switch f.base.kind {
	case dcUnit:
		if r.IsInt() {
			switch new(big.Int).Mod(r.Num(), big.NewInt(4)).Int64() {
			case 0:
				return one
			case 1:
				return &dcTerm{coef: dcOneRat, factors: []dcFactor{{f.base, dcRat(dcOneRat)}}}
			case 2:
				return &dcTerm{coef: big.NewRat(-1, 1)}
			default:
				return &dcTerm{coef: big.NewRat(-1, 1), factors: []dcFactor{{f.base, dcRat(dcOneRat)}}}
			}
		}
	case dcNumber:
		floor := new(big.Rat).SetInt(new(big.Int).Div(r.Num(), r.Denom()))
		if floor.Sign() == 0 {
			break
		}
		if p, kind := tidyNumericPower(f.base.num, floor); kind == tidyNumericSmall {
			part := new(big.Rat).Sub(r, floor)
			if part.Sign() == 0 {
				return &dcTerm{coef: p}
			}
			return &dcTerm{coef: p, factors: []dcFactor{{f.base, dcRat(part)}}}
		}
	case dcCall:
		// exp(q)^n = exp(n*q) for a number q; exp(x)^2 stays as it reads.
		if q, ok := f.base.expOfNumber(); ok && r.IsInt() {
			call := c.call("exp", nil, []*dcSum{dcConst(new(big.Rat).Mul(q, r))})
			return &dcTerm{coef: dcOneRat, factors: []dcFactor{{call, dcRat(dcOneRat)}}}
		}
	case dcParen:
		if t, ok := f.base.inner.single(); ok && r.IsInt() {
			return c.termPower(t, r)
		}
	}
	return &dcTerm{coef: dcOneRat, factors: []dcFactor{f}}
}

// expOfNumber reads exp(q) for a nonzero rational q.
func (a *dcAtom) expOfNumber() (*big.Rat, bool) {
	if a.kind != dcCall || a.orders != nil || !strings.EqualFold(a.name, "exp") || len(a.args) != 1 {
		return nil, false
	}
	q, ok := a.args[0].constant()
	return q, ok && q.Sign() != 0
}

// termPower is t^n for an integer n: (u^a*v^b)^n = u^(a*n)*v^(b*n).
func (c *dcCollector) termPower(t *dcTerm, n *big.Rat) *dcTerm {
	coef, kind := tidyNumericPower(t.coef, n)
	if kind != tidyNumericSmall {
		dcFail("a power of a number in the expression is too large to write out")
	}
	out := &dcTerm{coef: coef}
	for _, f := range t.factors {
		e := f.exp
		if e.s != nil {
			e = dcExpOf(c.plus(&dcSum{}, e.s, n))
		} else {
			e = dcRat(new(big.Rat).Mul(e.r, n))
		}
		c.mulFactor(out, dcFactor{f.base, e})
	}
	return out
}

// power is base^exp.
func (c *dcCollector) power(base, exp *dcSum) *dcSum {
	e := dcExpOf(exp)
	if e.s == nil && e.r.Sign() == 0 {
		return dcConst(dcOneRat)
	}
	if e.s == nil && e.r.Cmp(dcOneRat) == 0 {
		return base
	}
	if base.isZero() {
		if e.s == nil && e.r.Sign() > 0 {
			return &dcSum{}
		}
		dcFail("the expression has a power of 0 whose exponent is not a positive number")
	}
	t, single := base.single()
	if single && e.s == nil && e.r.IsInt() {
		return dcOf(c.termPower(t, e.r))
	}
	if q, ok := base.constant(); ok {
		if q.Cmp(dcOneRat) == 0 {
			return dcConst(dcOneRat)
		}
		if e.s == nil && e.r.Denom().Cmp(big.NewInt(2)) == 0 {
			// q^(n/2) = sqrt(q)^n, both being exp((n/2)*log(q)).
			if root, exact := dcSquareRoot(q); exact {
				if p, kind := tidyNumericPower(root, new(big.Rat).SetInt(e.r.Num())); kind == tidyNumericSmall {
					return dcConst(p)
				}
			}
		}
		number := c.intern("n"+q.RatString(), dcAtom{kind: dcNumber, num: q})
		return dcOf(c.reduce(dcFactor{number, e}))
	}
	if single && t.coef.Cmp(dcOneRat) == 0 && len(t.factors) == 1 && t.factors[0].exp.s == nil && t.factors[0].exp.r.Cmp(dcOneRat) == 0 {
		return dcAtomSum(t.factors[0].base, e)
	}
	return dcAtomSum(c.paren(base), e)
}

// dcSquareRoot is the square root of a nonnegative rational that has a rational one.
func dcSquareRoot(q *big.Rat) (*big.Rat, bool) {
	if q.Sign() < 0 {
		return nil, false
	}
	n, d := new(big.Int).Sqrt(q.Num()), new(big.Int).Sqrt(q.Denom())
	root := new(big.Rat).SetFrac(n, d)
	return root, new(big.Rat).Mul(root, root).Cmp(q) == 0
}

// ---- reading ----

func (c *dcCollector) read(e ast.Expr) *dcSum {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil {
			return dcConst(n.Value)
		}
	case *ast.Symbol:
		if n.Name == "i" || n.Name == "I" {
			return c.unit()
		}
		if n.Name == "π" {
			return dcAtomSum(c.symbol("pi"), dcRat(dcOneRat))
		}
		return dcAtomSum(c.symbol(n.Name), dcRat(dcOneRat))
	case *ast.ComplexLiteral:
		if n != nil && n.Real != nil && n.Imag != nil && !n.Real.IsInf() && !n.Imag.IsInf() {
			// A binary float is a rational number, so this is its exact value.
			re, _ := n.Real.Rat(nil)
			im, _ := n.Imag.Rat(nil)
			return c.plus(dcConst(re), c.unit(), im)
		}
	case *ast.UnaryExpr:
		k := dcOneRat
		if n.Op == ast.UnaryMinus {
			k = big.NewRat(-1, 1)
		}
		return c.plus(&dcSum{}, c.read(n.Expr), k)
	case *ast.BinaryExpr:
		l, r := c.read(n.Left), c.read(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			return c.plus(l, r, dcOneRat)
		case ast.BinarySub:
			return c.plus(l, r, big.NewRat(-1, 1))
		case ast.BinaryMul:
			return c.mul(l, r)
		case ast.BinaryDiv:
			if r.isZero() {
				dcFail("the expression divides by zero")
			}
			return c.mul(l, c.power(r, dcConst(big.NewRat(-1, 1))))
		case ast.BinaryPow:
			return c.power(l, r)
		}
	case *ast.CallExpr:
		return c.readCall(n)
	}
	dcFail("the expression holds a part that cannot be differentiated")
	return nil
}

func (c *dcCollector) unit() *dcSum {
	return dcAtomSum(c.intern("i", dcAtom{kind: dcUnit}), dcRat(dcOneRat))
}

func (c *dcCollector) readCall(n *ast.CallExpr) *dcSum {
	if ast.IsListCall(n) {
		dcFail("a list inside an expression is not differentiated: only a list of expressions is")
	}
	if ast.IsDerivativeCall(n) {
		orders, f, at := ast.DerivativeParts(n)
		name, ok := f.(*ast.Symbol)
		counts := make([]int, len(orders))
		for i, o := range orders {
			k, small := sfbpSmallInteger(o)
			if !small || k < 0 {
				ok = false
			}
			counts[i] = int(k)
		}
		if !ok {
			dcFail("%s: the orders of a Derivative are nonnegative integers and its function is a name", ast.Format(n))
		}
		return dcAtomSum(c.call(name.Name, counts, c.readAll(at)), dcRat(dcOneRat))
	}
	args := c.readAll(n.Args)
	if strings.EqualFold(n.Callee.Name, "sqrt") && len(args) == 1 {
		return c.power(args[0], dcConst(dcHalfRat))
	}
	if name := strings.ToLower(n.Callee.Name); len(args) == 1 && args[0].isZero() {
		switch name {
		case "exp", "cos", "cosh", "sec", "sech":
			return dcConst(dcOneRat)
		case "sin", "tan", "sinh", "tanh", "asin", "arcsin", "atan", "arctan", "asinh", "arcsinh", "atanh", "arctanh", "erf":
			return &dcSum{}
		}
	} else if len(args) == 1 && (name == "log" || name == "ln") {
		if q, ok := args[0].constant(); ok && q.Cmp(dcOneRat) == 0 {
			return &dcSum{}
		}
		// log(exp(q)) = q for a real number q (Corless-Jeffrey eq. (5) with K(q) = 0).
		if t, ok := args[0].single(); ok && t.coef.Cmp(dcOneRat) == 0 && len(t.factors) == 1 && t.factors[0].exp.s == nil && t.factors[0].exp.r.Cmp(dcOneRat) == 0 {
			if q, ok := t.factors[0].base.expOfNumber(); ok {
				return dcConst(q)
			}
		}
	}
	return dcAtomSum(c.call(n.Callee.Name, nil, args), dcRat(dcOneRat))
}

func (c *dcCollector) readAll(args []ast.Expr) []*dcSum {
	out := make([]*dcSum, len(args))
	for i, a := range args {
		out[i] = c.read(a)
	}
	return out
}

// ---- differentiation ----

// diff is the derivative of s: the product rule over the factors of each term, with
// d(u^e) = e*u^(e-1)*du when e does not depend on the variable and u^e*(log(u)*de + e*du/u) when it
// does.
func (c *dcCollector) diff(s *dcSum, variable string) *dcSum {
	out := &dcSum{}
	for _, t := range s.live() {
		for i, f := range t.factors {
			d := c.diffFactor(f, variable)
			before := &dcTerm{coef: t.coef, factors: t.factors[:i:i]}
			after := &dcTerm{coef: dcOneRat, factors: t.factors[i+1:]}
			for _, dt := range d.live() {
				out.add(c.mulTerms(c.mulTerms(before, dt), after))
			}
		}
	}
	return out
}

func (c *dcCollector) diffFactor(f dcFactor, variable string) *dcSum {
	baseVaries := f.base.deps[variable]
	expVaries := f.exp.s != nil && f.exp.s.dependsOn(variable)
	out := &dcSum{}
	if expVaries {
		scale := dcAtomSum(f.base, f.exp)
		if !(f.base.kind == dcSymbol && f.base.name == "e") { // log(e) = 1
			scale = c.mul(scale, dcAtomSum(c.call("log", nil, []*dcSum{c.baseSum(f.base)}), dcRat(dcOneRat)))
		}
		out.addScaled(c.mul(scale, c.diff(f.exp.s, variable)), dcOneRat)
	}
	if baseVaries {
		lowered := &dcTerm{coef: dcOneRat}
		c.mulFactor(lowered, dcFactor{f.base, c.addExp(f.exp, dcRat(big.NewRat(-1, 1)))})
		out.addScaled(c.mul(c.mul(f.exp.sum(), dcOf(lowered)), c.diffAtom(f.base, variable)), dcOneRat)
	}
	return out
}

func (c *dcCollector) baseSum(a *dcAtom) *dcSum {
	switch a.kind {
	case dcParen:
		return a.inner
	case dcNumber:
		return dcConst(a.num)
	}
	return dcAtomSum(a, dcRat(dcOneRat))
}

func (c *dcCollector) diffAtom(a *dcAtom, variable string) *dcSum {
	key := strconv.Itoa(a.id) + " " + variable
	if d, ok := c.derivs[key]; ok {
		return d
	}
	var d *dcSum
	switch a.kind {
	case dcSymbol:
		d = dcConst(dcOneRat) // the caller has checked that a depends on the variable
	case dcParen:
		d = c.diff(a.inner, variable)
	case dcCall:
		if rule, ok := c.diffRealVariableCall(a, variable); ok {
			d = rule
			break
		}
		// The chain rule: the partial derivative in each argument, times the argument's own.
		d = &dcSum{}
		for i, arg := range a.args {
			if arg.dependsOn(variable) {
				d.addScaled(c.mul(c.partial(a, i), c.diff(arg, variable)), dcOneRat)
			}
		}
	default:
		d = &dcSum{}
	}
	c.derivs[key] = d
	return d
}

// diffRealVariableCall is the derivative of |u|, re(u), im(u) or conjugate(u) by a real variable, where u is
// not certified real (abs_derivative.go). None of them is a chain rule in u: abs(log(x)) has the derivative
// log(abs(x))/(x*abs(log(x))), not log(x)/(x*abs(log(x))), for x < 0.
func (c *dcCollector) diffRealVariableCall(a *dcAtom, variable string) (*dcSum, bool) {
	if a.orders != nil || len(a.args) != 1 {
		return nil, false
	}
	call, u := ast.NewCall(a.name, a.args[0].expr()), a.args[0].expr()
	complexPart := isComplexPartCall(call)
	if !complexPart && realOnRealLine(u, []string{variable}) {
		return nil, false
	}
	switch du := func() ast.Expr { return c.diff(a.args[0], variable).expr() }; {
	case complexPart:
		return c.read(complexPartDerivativeAST(strings.ToLower(a.name), du(), variable)), true
	case isAbsLikeName(strings.ToLower(a.name)):
		return c.read(absDerivativeAST(u, du(), variable)), true
	case isSignLikeName(a.name):
		dcFail("the derivative of %s is only supported for a real argument", a.name)
	}
	return nil, false
}

// partial is the derivative of a call in its i-th argument. For a function of the program it is the
// engine's own rule, applied to the call with a fresh symbol as that argument.
func (c *dcCollector) partial(a *dcAtom, i int) *dcSum {
	key := fmt.Sprintf("%d %d", a.id, i)
	if d, ok := c.partials[key]; ok {
		return d
	}
	var d *dcSum
	if diffUndefinedFunction(a.name) {
		orders := make([]int, len(a.args))
		copy(orders, a.orders)
		orders[i]++
		d = dcAtomSum(c.call(a.name, orders, a.args), dcRat(dcOneRat))
	} else {
		d = c.knownPartial(a, i)
	}
	c.partials[key] = d
	return d
}

func (c *dcCollector) knownPartial(a *dcAtom, i int) *dcSum {
	if a.orders != nil {
		dcFail("%s is a function of this program: Derivative is only for a function without a definition", a.name)
	}
	switch strings.ToLower(a.name) {
	case "abs", "modulus", "sgn", "sign", "heaviside":
		// Their rules, u/abs(u), 2*delta(u) and delta(u), are those of a real argument.
		if a.args[i].hasUnit() {
			dcFail("the derivative of %s is only supported for a real argument", a.name)
		}
	}
	args := make([]ast.Expr, len(a.args))
	for j, arg := range a.args {
		args[j] = arg.expr()
	}
	args[i] = ast.NewVariable(c.probe)
	rule, err := standaloneRealDiff{generalPower: true}.call(ast.NewCall(a.name, args...), c.probe)
	if err != nil {
		if len(a.args) == 1 {
			dcFail("no derivative rule for the function %s", a.name)
		}
		dcFail("no derivative rule for argument %d of the function %s", i+1, a.name)
	}
	at := a.args[i].expr()
	return c.read(mapExprAST(rule, func(e ast.Expr) ast.Expr {
		if s, ok := e.(*ast.Symbol); ok && s.Name == c.probe {
			return at
		}
		return e
	}))
}

// ---- writing ----

func (s *dcSum) expr() ast.Expr {
	live := s.live()
	if len(live) == 0 {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	out := live[0].expr()
	for _, t := range live[1:] {
		if t.coef.Sign() < 0 {
			out = ast.NewSub(out, (&dcTerm{coef: new(big.Rat).Neg(t.coef), factors: t.factors}).expr())
		} else {
			out = ast.NewAdd(out, t.expr())
		}
	}
	return out
}

// expr writes a term as a quotient, with the factors under a negative rational exponent below.
// Numbers and constants come first, then the symbols in the order of the alphabet, then the other
// factors as they appeared.
func (t *dcTerm) expr() ast.Expr {
	factors := append([]dcFactor(nil), t.factors...)
	rank := func(f dcFactor) int {
		switch {
		case f.base.kind == dcNumber:
			return 0
		case f.base.kind == dcUnit || f.base.kind == dcSymbol && f.base.name == "pi":
			return 1
		case f.base.kind == dcSymbol && f.exp.s == nil && f.exp.r.IsInt():
			return 2
		}
		return 3
	}
	sort.SliceStable(factors, func(i, j int) bool {
		ri, rj := rank(factors[i]), rank(factors[j])
		if ri != rj {
			return ri < rj
		}
		return ri == 2 && factors[i].base.name < factors[j].base.name
	})
	var num, den ast.Expr
	times := func(into *ast.Expr, e ast.Expr) {
		if *into == nil {
			*into = e
		} else {
			*into = ast.NewMul(*into, e)
		}
	}
	one := big.NewInt(1)
	mag := new(big.Rat).Abs(t.coef)
	if mag.Num().Cmp(one) != 0 {
		num = ast.NewNumberLiteral(new(big.Rat).SetInt(mag.Num()))
	}
	if mag.Denom().Cmp(one) != 0 {
		den = ast.NewNumberLiteral(new(big.Rat).SetInt(mag.Denom()))
	}
	for _, f := range factors {
		if f.exp.s == nil && f.exp.r.Sign() < 0 {
			times(&den, dcFactor{f.base, dcRat(new(big.Rat).Neg(f.exp.r))}.expr())
		} else {
			times(&num, f.expr())
		}
	}
	if num == nil {
		num = ast.NewNumberLiteral(dcOneRat)
	}
	if den != nil {
		num = ast.NewDiv(num, den)
	}
	if t.coef.Sign() < 0 {
		return negateExpr(num)
	}
	return num
}

func (f dcFactor) expr() ast.Expr {
	base := f.base.expr()
	if f.exp.s != nil {
		return ast.NewPower(base, f.exp.s.expr())
	}
	switch {
	case f.exp.r.Cmp(dcOneRat) == 0:
		return base
	case f.exp.r.Cmp(dcHalfRat) == 0:
		return ast.NewCall("sqrt", base)
	}
	return ast.NewPower(base, ast.NewNumberLiteral(f.exp.r))
}

func (a *dcAtom) expr() ast.Expr {
	switch a.kind {
	case dcUnit:
		return ast.NewVariable("i")
	case dcNumber:
		return ast.NewNumberLiteral(a.num)
	case dcParen:
		return a.inner.expr()
	case dcCall:
		args := make([]ast.Expr, len(a.args))
		for i, arg := range a.args {
			args[i] = arg.expr()
		}
		if a.orders == nil {
			return ast.NewCall(a.name, args...)
		}
		orders := make([]ast.Expr, len(a.orders))
		for i, o := range a.orders {
			orders[i] = ast.NewNumberLiteral(big.NewRat(int64(o), 1))
		}
		return ast.NewDerivativeCall(orders, ast.NewVariable(a.name), args)
	}
	return ast.NewVariable(a.name)
}

// text is the sum in display form: the shortest of the sum as collected, the sum with the positive
// integer powers of sums multiplied out, and that sum over a common denominator. All three are the
// same function; on a tie the first is taken.
func (c *dcCollector) text(s *dcSum) string {
	best := dcDisplay(s)
	if flat, ok := c.trying(func() *dcSum { return c.flatten(s) }); ok {
		if alt := dcDisplay(flat); len(alt) < len(best) {
			best = alt
		}
	}
	if joined, ok := c.trying(func() *dcSum { return c.overCommonDenominator(s) }); ok {
		if alt := dcDisplay(joined); len(alt) < len(best) {
			best = alt
		}
	}
	return best
}

// trying runs an optional rewrite; one that grows past the limits is left out.
func (c *dcCollector) trying(rewrite func() *dcSum) (out *dcSum, ok bool) {
	work := c.work
	var err error
	func() {
		defer dcGuard(&err)
		out = rewrite()
	}()
	c.work = work
	return out, err == nil && out != nil
}

func dcDisplay(s *dcSum) string {
	terms := s.live()
	// A sum that starts with a minus sign starts with its first positive term instead.
	if len(terms) > 0 && terms[0].coef.Sign() < 0 {
		for i, t := range terms {
			if t.coef.Sign() > 0 {
				terms = append(append([]*dcTerm{t}, terms[:i]...), terms[i+1:]...)
				break
			}
		}
	}
	return TidyDisplayString(ast.Format((&dcSum{terms: terms}).expr()))
}

// dcMaxFlatPower bounds the powers of a sum that flatten multiplies out.
const dcMaxFlatPower = 12

// flatten multiplies out the positive integer powers of sums.
func (c *dcCollector) flatten(s *dcSum) *dcSum {
	out := &dcSum{}
	for _, t := range s.live() {
		kept := &dcTerm{coef: t.coef}
		var sums []*dcSum
		for _, f := range t.factors {
			if f.base.kind != dcParen || f.exp.s != nil || !f.exp.r.IsInt() || f.exp.r.Sign() < 0 {
				kept.factors = append(kept.factors, f)
				continue
			}
			if f.exp.r.Cmp(big.NewRat(dcMaxFlatPower, 1)) > 0 {
				panic(dcAbort{errDiffTooLarge})
			}
			for k := f.exp.r.Num().Int64(); k > 0; k-- {
				sums = append(sums, f.base.inner)
			}
		}
		product := dcOf(kept)
		for _, factor := range sums {
			product = c.mul(product, factor)
		}
		out.addScaled(product, dcOneRat)
	}
	return out
}

// overCommonDenominator writes s as N/(B1^n1*B2^n2*...) for the sums B that s divides by, N
// multiplied out. It returns nil when there is none, or when an exponent of one of them is not an
// integer, where N would hold roots of B.
func (c *dcCollector) overCommonDenominator(s *dcSum) *dcSum {
	lowest := map[*dcAtom]*big.Rat{}
	var bases []*dcAtom
	live := s.live()
	for _, t := range live {
		for _, f := range t.factors {
			if f.base.kind != dcParen {
				continue
			}
			if f.exp.s != nil || !f.exp.r.IsInt() {
				return nil
			}
			if f.exp.r.Sign() >= 0 {
				continue
			}
			old, seen := lowest[f.base]
			if !seen {
				bases = append(bases, f.base)
			}
			if !seen || f.exp.r.Cmp(old) < 0 {
				lowest[f.base] = f.exp.r
			}
		}
	}
	if len(bases) == 0 || len(live) < 2 {
		return nil
	}
	up, down := &dcTerm{coef: dcOneRat}, &dcTerm{coef: dcOneRat}
	for _, b := range bases {
		up.factors = append(up.factors, dcFactor{b, dcRat(new(big.Rat).Neg(lowest[b]))})
		down.factors = append(down.factors, dcFactor{b, dcRat(lowest[b])})
	}
	n := c.flatten(c.mul(s, dcOf(up)))
	if t, ok := n.single(); ok {
		return dcOf(c.mulTerms(t, down))
	}
	if n.isZero() {
		return n
	}
	// Not dcSum.add of a product: the numerator stays in parentheses.
	return dcOf(&dcTerm{coef: dcOneRat, factors: append([]dcFactor{{c.paren(n), dcRat(dcOneRat)}}, down.factors...)})
}
