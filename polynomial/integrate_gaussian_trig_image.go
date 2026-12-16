package polynomial

// Gaussian times a trigonometric polynomial (Ferratica-xrcmo, RUBI 5.1 e^(arcsin(a+b*x)^2)*x^m).
//
// The integrand is a polynomial in t, sin(k*t), cos(k*t) (k rational) times exp(q(t)), q of degree 2 in t.
// Writing sin and cos in exponentials (NIST Handbook 4.14.1, 4.14.2) makes it a finite sum of MODES
//
//	c * K * t^n * exp(A*t^2 + B*t + C),   B = c1 + i*k,
//
// with c in Q(i) and K, A, c1, C free of t. Completing the square, A*t^2 + B*t + C = A*(t + B/(2A))^2 + C - B^2/(4A),
// and DLMF 7.2.1 (erf z = 2/sqrt(pi) * int_0^z exp(-s^2) ds, entire) with erfi z = -i*erf(i*z) gives
//
//	I_0 = int exp(A*t^2 + B*t + C) dt = exp(C - B^2/(4A)) * sqrt(pi)/(2*r) * F(r*(t + B/(2A))),
//
// F = erfi with r = sqrt(A), or F = erf with r = sqrt(-A) (chosen for a negative rational A; both are the same
// entire function of t, and F(r*u)/r is even in r, so the branch of the root is immaterial). Differentiating
// t^(n-1)*E, E = exp(A*t^2 + B*t + C), gives the reduction
//
//	2A*I_n = t^(n-1)*E - B*I_(n-1) - (n-1)*I_(n-2).
//
// The erf terms enter linearly, as Singer-Saunders-Caviness Theorem 1.1 says they must.
//
// SCOPE (a decline outside it, never a verdict): A must be nonzero; n >= 1 is done only for a rational A and
// c1 = 0, where every coefficient of the reduction lies in Q(i); trig arguments must be k*t without a phase.
// (The post-failure route of integrate_gaussian_mode_sum.go reads wider: gtReader's phase and quadraticTrig.)
// The caller verifies the answer against the original integrand; this file only builds the candidate.

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

const (
	gtMaxModes = 512
	gtMaxPower = 24
	// gtVariablePlaceholder stands for the variable while terms are built; it is renamed on output.
	gtVariablePlaceholder = "__gt_t"
)

// gtScalar is rat*expr (expr nil = 1), a constant free of the variable.
type gtScalar struct {
	rat  *big.Rat
	expr ast.Expr
}

func gtRat(r *big.Rat) gtScalar { return gtScalar{rat: new(big.Rat).Set(r)} }
func gtInt(n int64) gtScalar    { return gtScalar{rat: big.NewRat(n, 1)} }

func gtConst(e ast.Expr) gtScalar {
	if lit, ok := extractSimpleRationalLiteral(e); ok && lit != nil {
		return gtRat(lit)
	}
	return gtScalar{rat: big.NewRat(1, 1), expr: cloneExprAST(e)}
}

func (a gtScalar) zero() bool { return a.rat.Sign() == 0 }

func (a gtScalar) key() string {
	if a.zero() {
		return "0"
	}
	if a.expr == nil {
		return a.rat.RatString()
	}
	return a.rat.RatString() + "*" + strings.TrimSpace(formatExpr(a.expr))
}

func (a gtScalar) ast() ast.Expr {
	if a.expr == nil {
		return sfbpRat(a.rat)
	}
	if a.rat.Cmp(big.NewRat(1, 1)) == 0 {
		return cloneExprAST(a.expr)
	}
	return ast.NewMul(sfbpRat(a.rat), cloneExprAST(a.expr))
}

func (a gtScalar) add(b gtScalar) gtScalar {
	switch {
	case a.zero():
		return b
	case b.zero():
		return a
	}
	if (a.expr == nil && b.expr == nil) ||
		(a.expr != nil && b.expr != nil && formatExpr(a.expr) == formatExpr(b.expr)) {
		return gtScalar{rat: new(big.Rat).Add(a.rat, b.rat), expr: a.expr}
	}
	return gtScalar{rat: big.NewRat(1, 1), expr: ast.NewAdd(a.ast(), b.ast())}
}

func (a gtScalar) mul(b gtScalar) gtScalar {
	out := gtScalar{rat: new(big.Rat).Mul(a.rat, b.rat)}
	switch {
	case out.zero():
		return gtInt(0)
	case a.expr == nil:
		out.expr = b.expr
	case b.expr == nil:
		out.expr = a.expr
	default:
		out.expr = ast.NewMul(cloneExprAST(a.expr), cloneExprAST(b.expr))
	}
	return out
}

func (a gtScalar) scale(r *big.Rat) gtScalar { return a.mul(gtRat(r)) }

// gtCx is an element of Q(i).
type gtCx struct{ re, im *big.Rat }

func gtC(re, im *big.Rat) gtCx { return gtCx{new(big.Rat).Set(re), new(big.Rat).Set(im)} }
func gtCInt(re, im int64) gtCx { return gtCx{big.NewRat(re, 1), big.NewRat(im, 1)} }
func (a gtCx) zero() bool      { return a.re.Sign() == 0 && a.im.Sign() == 0 }
func (a gtCx) add(b gtCx) gtCx {
	return gtCx{new(big.Rat).Add(a.re, b.re), new(big.Rat).Add(a.im, b.im)}
}
func (a gtCx) mul(b gtCx) gtCx {
	re := new(big.Rat).Sub(new(big.Rat).Mul(a.re, b.re), new(big.Rat).Mul(a.im, b.im))
	im := new(big.Rat).Add(new(big.Rat).Mul(a.re, b.im), new(big.Rat).Mul(a.im, b.re))
	return gtCx{re, im}
}
func (a gtCx) ast() ast.Expr {
	switch {
	case a.im.Sign() == 0:
		return sfbpRat(a.re)
	case a.re.Sign() == 0:
		return ast.NewMul(sfbpRat(a.im), sfhImag())
	}
	return ast.NewAdd(sfbpRat(a.re), ast.NewMul(sfbpRat(a.im), sfhImag()))
}

// gtMode is c*K*t^n*exp(q[2]*t^2 + q[1]*t + q[0])*exp(i*k*t).
type gtMode struct {
	c gtCx
	K gtScalar // rat is always 1: rational factors live in c
	q [3]gtScalar
	k *big.Rat
	n int
}

func (m gtMode) key() string {
	return fmt.Sprintf("%s|%s|%s|%s|%s|%d", m.K.key(), m.q[0].key(), m.q[1].key(), m.q[2].key(), m.k.RatString(), m.n)
}

func (m gtMode) times(o gtMode) gtMode {
	out := gtMode{c: m.c.mul(o.c), K: m.K.mul(o.K), k: new(big.Rat).Add(m.k, o.k), n: m.n + o.n}
	for j := range out.q {
		out.q[j] = m.q[j].add(o.q[j])
	}
	return out
}

func gtUnitMode() gtMode {
	return gtMode{c: gtCInt(1, 0), K: gtInt(1), q: [3]gtScalar{gtInt(0), gtInt(0), gtInt(0)}, k: new(big.Rat)}
}

// gtSum is a sum of modes with like modes combined.
type gtSum struct {
	modes map[string]gtMode
	order []string
}

func newGtSum() *gtSum { return &gtSum{modes: map[string]gtMode{}} }

func gtSingle(m gtMode) *gtSum {
	out := newGtSum()
	out.add(m)
	return out
}

func (s *gtSum) add(m gtMode) {
	if m.c.zero() {
		return
	}
	key := m.key()
	if have, ok := s.modes[key]; ok {
		have.c = have.c.add(m.c)
		s.modes[key] = have
		return
	}
	s.modes[key] = m
	s.order = append(s.order, key)
}

func (s *gtSum) list() []gtMode {
	var out []gtMode
	for _, key := range s.order {
		if m := s.modes[key]; !m.c.zero() {
			out = append(out, m)
		}
	}
	return out
}

func gtProduct(a, b *gtSum) (*gtSum, bool) {
	out := newGtSum()
	for _, x := range a.list() {
		for _, y := range b.list() {
			out.add(x.times(y))
			if len(out.order) > gtMaxModes {
				return nil, false
			}
		}
	}
	return out, true
}

func gtZeroPoly() [3]gtScalar { return [3]gtScalar{gtInt(0), gtInt(0), gtInt(0)} }

// gtPolynomial reads e as c0 + c1*t + c2*t^2 with coefficients free of t.
func gtPolynomial(e ast.Expr, t string) ([3]gtScalar, bool) {
	zero := gtZeroPoly()
	if !containsVariable(e, t) {
		out := zero
		out[0] = gtConst(e)
		return out, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		out := zero
		out[1] = gtInt(1)
		return out, true
	case *ast.UnaryExpr:
		inner, ok := gtPolynomial(n.Expr, t)
		if !ok || (n.Op != ast.UnaryMinus && n.Op != ast.UnaryPlus) {
			return zero, false
		}
		if n.Op == ast.UnaryMinus {
			for j := range inner {
				inner[j] = inner[j].scale(big.NewRat(-1, 1))
			}
		}
		return inner, true
	case *ast.BinaryExpr:
		return gtPolynomialBinary(n, t)
	}
	return zero, false
}

func gtPolynomialBinary(n *ast.BinaryExpr, t string) ([3]gtScalar, bool) {
	zero := gtZeroPoly()
	if n.Op == ast.BinaryPow {
		lit, ok := extractSimpleRationalLiteral(n.Right)
		if !ok || lit == nil || !lit.IsInt() || lit.Sign() <= 0 || lit.Cmp(big.NewRat(2, 1)) > 0 {
			return zero, false
		}
		base, okB := gtPolynomial(n.Left, t)
		if !okB {
			return zero, false
		}
		if lit.Cmp(big.NewRat(1, 1)) == 0 {
			return base, true
		}
		return gtPolyMul(base, base)
	}
	l, okL := gtPolynomial(n.Left, t)
	if !okL {
		return zero, false
	}
	if n.Op == ast.BinaryDiv {
		if containsVariable(n.Right, t) {
			return zero, false
		}
		inv := gtConst(ast.NewDiv(sfbpRat(big.NewRat(1, 1)), cloneExprAST(n.Right)))
		for j := range l {
			l[j] = l[j].mul(inv)
		}
		return l, true
	}
	r, okR := gtPolynomial(n.Right, t)
	if !okR {
		return zero, false
	}
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		sign := big.NewRat(1, 1)
		if n.Op == ast.BinarySub {
			sign.Neg(sign)
		}
		for j := range l {
			l[j] = l[j].add(r[j].scale(sign))
		}
		return l, true
	case ast.BinaryMul:
		return gtPolyMul(l, r)
	}
	return zero, false
}

func gtPolyMul(l, r [3]gtScalar) ([3]gtScalar, bool) {
	out := gtZeroPoly()
	for i := range l {
		for j := range r {
			p := l[i].mul(r[j])
			if p.zero() {
				continue
			}
			if i+j > 2 {
				return out, false
			}
			out[i+j] = out[i+j].add(p)
		}
	}
	return out, true
}

// gtReader writes an expression as a sum of modes. By default sin and cos are read only as sin(k*t), cos(k*t)
// with k rational, k going into the mode's k. wide also reads sinh/cosh of a polynomial of degree <= 2, powers
// a^g with a free of the variable, and division by a monomial (integrate_gaussian_mode_sum.go).
type gtReader struct {
	t    string
	wide bool
	// phase also reads sin and cos of an affine argument with symbolic slope or phase, as exp(+-i*(k*t + phi))
	// (integrate_symbolic_power_exponential.go).
	phase bool
	// quadraticTrig reads sin(q) and cos(q) for EVERY polynomial q = p0 + p1*t + p2*t^2 of degree <= 2 in t, with
	// symbolic coefficients, as the modes exp(+i*q) and exp(-i*q) (NIST 4.14.1, 4.14.2); Ferratica-o8us8.1.
	// As with phase, every frequency goes into q (the mode's k stays 0), rational ones too, so that the opposite
	// terms i*p_j and -i*p_j of a product such as sin(q)^2 cancel in gtScalar.add and like modes combine.
	quadraticTrig bool
}

func (g gtReader) exp(arg ast.Expr) (*gtSum, bool) {
	q, ok := gtPolynomial(arg, g.t)
	if !ok {
		return nil, false
	}
	m := gtUnitMode()
	m.q = q
	return gtSingle(m), true
}

// trig is sin(q) or cos(q) in exponentials, sin z = (e^(iz) - e^(-iz))/(2i), cos z = (e^(iz) + e^(-iz))/2
// (NIST Handbook 4.14.1, 4.14.2, identities for every complex z). q = k*t with k rational by default, affine
// with phase, any polynomial of degree <= 2 with quadraticTrig.
func (g gtReader) trig(name string, arg ast.Expr) (*gtSum, bool) {
	p, ok := gtPolynomial(arg, g.t)
	if !ok {
		return nil, false
	}
	plus, minus := gtUnitMode(), gtUnitMode()
	switch {
	case g.quadraticTrig, g.phase && p[2].zero() && !p[1].zero():
		// exp(+-i*q): every frequency goes into q, rational ones too, so that opposite frequencies cancel in
		// gtScalar.add. Under phase p[2] is zero, so q[2] stays 0 as before.
		unit := gtScalar{rat: big.NewRat(1, 1), expr: sfhImag()}
		for j := range p {
			plus.q[j] = unit.mul(p[j])
			minus.q[j] = plus.q[j].scale(big.NewRat(-1, 1))
		}
	case p[0].zero() && p[2].zero() && p[1].expr == nil && !p[1].zero():
		plus.k, minus.k = new(big.Rat).Set(p[1].rat), new(big.Rat).Neg(p[1].rat)
	default:
		return nil, false
	}
	half, none := big.NewRat(1, 2), new(big.Rat)
	if name == "cos" {
		plus.c, minus.c = gtC(half, none), gtC(half, none)
	} else {
		plus.c, minus.c = gtC(none, big.NewRat(-1, 2)), gtC(none, half)
	}
	out := newGtSum()
	out.add(plus)
	out.add(minus)
	return out, true
}

func (g gtReader) modes(e ast.Expr) (*gtSum, bool) {
	if !containsVariable(e, g.t) {
		m := gtUnitMode()
		if lit, ok := extractSimpleRationalLiteral(e); ok && lit != nil {
			m.c = gtC(lit, new(big.Rat))
		} else {
			m.K = gtScalar{rat: big.NewRat(1, 1), expr: cloneExprAST(e)}
		}
		return gtSingle(m), true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		m := gtUnitMode()
		m.n = 1
		return gtSingle(m), true
	case *ast.UnaryExpr:
		inner, ok := g.modes(n.Expr)
		if !ok || n.Op == ast.UnaryPlus {
			return inner, ok
		}
		if n.Op != ast.UnaryMinus {
			return nil, false
		}
		neg := gtUnitMode()
		neg.c = gtCInt(-1, 0)
		return gtProduct(gtSingle(neg), inner)
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		switch name := strings.ToLower(n.Callee.Name); name {
		case "exp":
			return g.exp(n.Args[0])
		case "sin", "cos":
			return g.trig(name, n.Args[0])
		case "sinh", "cosh":
			if g.wide {
				return g.hyperbolic(name, n.Args[0])
			}
		}
		return nil, false
	case *ast.BinaryExpr:
		return g.binary(n)
	}
	return nil, false
}

func (g gtReader) binary(n *ast.BinaryExpr) (*gtSum, bool) {
	switch n.Op {
	case ast.BinaryPow:
		return g.power(n)
	case ast.BinaryDiv:
		if containsVariable(n.Right, g.t) {
			if g.wide {
				return g.overMonomial(n)
			}
			return nil, false
		}
		l, okL := g.modes(n.Left)
		r, okR := g.modes(ast.NewDiv(sfbpRat(big.NewRat(1, 1)), cloneExprAST(n.Right)))
		if !okL || !okR {
			return nil, false
		}
		return gtProduct(l, r)
	}
	l, okL := g.modes(n.Left)
	r, okR := g.modes(n.Right)
	if !okL || !okR {
		return nil, false
	}
	switch n.Op {
	case ast.BinaryMul:
		return gtProduct(l, r)
	case ast.BinaryAdd, ast.BinarySub:
		out := newGtSum()
		for _, m := range l.list() {
			out.add(m)
		}
		for _, m := range r.list() {
			if n.Op == ast.BinarySub {
				m.c = m.c.mul(gtCInt(-1, 0))
			}
			out.add(m)
		}
		return out, len(out.order) <= gtMaxModes
	}
	return nil, false
}

func (g gtReader) power(n *ast.BinaryExpr) (*gtSum, bool) {
	if !containsVariable(n.Left, g.t) {
		// e^f(t) is Euler's number even when e is a declared parameter: the convention of the request boundary
		// (symbolIsVariableExponentBase, Ferratica-uzrxh); the RUBI corpus declares e on these rows.
		if sym, isSym := n.Left.(*ast.Symbol); isSym && sym.Name == "e" {
			return g.exp(n.Right)
		}
		if g.wide {
			return g.constantBasePower(n)
		}
		return nil, false
	}
	if g.wide {
		if sum, handled, ok := g.negativeMonomialPower(n); handled {
			return sum, ok
		}
	}
	lit, ok := extractSimpleRationalLiteral(n.Right)
	if !ok || lit == nil || !lit.IsInt() || lit.Sign() < 0 || lit.Cmp(big.NewRat(gtMaxPower, 1)) > 0 {
		return nil, false
	}
	base, okB := g.modes(n.Left)
	if !okB {
		return nil, false
	}
	out := gtSingle(gtUnitMode())
	for j := int64(0); j < lit.Num().Int64(); j++ {
		var okP bool
		if out, okP = gtProduct(out, base); !okP {
			return nil, false
		}
	}
	return out, true
}

// gtElementary accumulates the terms c*K*t^j*exp(q)*cos(k*t) and c*K*t^j*exp(q)*sin(k*t), k >= 0.
type gtElementary struct {
	terms map[string]*gtElemTerm
	order []string
}

type gtElemTerm struct {
	c    gtCx
	body ast.Expr
}

func (el *gtElementary) add(c gtCx, m gtMode, j int, sine bool) {
	k := new(big.Rat).Set(m.k)
	if k.Sign() < 0 {
		k.Neg(k)
		if sine {
			c = c.mul(gtCInt(-1, 0))
		}
	}
	if k.Sign() == 0 && sine {
		return
	}
	key := fmt.Sprintf("%s|%s|%s|%s|%d|%v", m.K.key(), m.q[0].key(), m.q[2].key(), k.RatString(), j, sine)
	if have, ok := el.terms[key]; ok {
		have.c = have.c.add(c)
		return
	}
	t := func() ast.Expr { return ast.NewVar(gtVariablePlaceholder) }
	two := sfbpRat(big.NewRat(2, 1))
	body := ast.Expr(ast.NewCall("exp", ast.NewAdd(ast.NewMul(m.q[2].ast(), ast.NewPower(t(), two)), m.q[0].ast())))
	if m.K.expr != nil {
		body = ast.NewMul(m.K.ast(), body)
	}
	if j > 0 {
		body = ast.NewMul(body, ast.NewPower(t(), sfbpRat(big.NewRat(int64(j), 1))))
	}
	if k.Sign() != 0 {
		name := "cos"
		if sine {
			name = "sin"
		}
		body = ast.NewMul(body, ast.NewCall(name, ast.NewMul(sfbpRat(k), t())))
	}
	el.terms[key] = &gtElemTerm{c: c, body: body}
	el.order = append(el.order, key)
}

// gtGaussian is K * exp(C - B^2/(4A)) * sqrt(pi)/(2r) * F(r*(t + B/(2A))) for the mode's A, B, C.
func gtGaussian(m gtMode) (ast.Expr, bool) {
	A, c1 := m.q[2], m.q[1]
	if A.zero() {
		return nil, false
	}
	two, four := big.NewRat(2, 1), big.NewRat(4, 1)
	fn := "erfi"
	var r ast.Expr
	if A.expr == nil {
		abs := new(big.Rat).Abs(A.rat)
		if A.rat.Sign() < 0 {
			fn = "erf"
		}
		if root, exact := exactRationalSqrt(abs); exact {
			r = sfbpRat(root)
		} else {
			r = ast.NewCall("sqrt", sfbpRat(abs))
		}
	} else {
		r = ast.NewCall("sqrt", A.ast())
	}
	twoA := func() ast.Expr { return ast.NewMul(sfbpRat(two), A.ast()) }
	// B/(2A) = c1/(2A) + i*k/(2A); C - B^2/(4A) = C - (c1^2 - k^2)/(4A) - i*c1*k/(2A).
	shift := ast.Expr(ast.NewVar(gtVariablePlaceholder))
	if !c1.zero() {
		shift = ast.NewAdd(shift, ast.NewDiv(c1.ast(), twoA()))
	}
	k2 := new(big.Rat).Mul(m.k, m.k)
	realPart := m.q[0].ast()
	if A.expr == nil {
		// Rational A: the constants are folded exactly.
		if m.k.Sign() != 0 {
			half := new(big.Rat).Quo(m.k, new(big.Rat).Mul(two, A.rat))
			shift = ast.NewAdd(shift, ast.NewMul(sfbpRat(half), sfhImag()))
		}
		fold := gtRat(new(big.Rat).Quo(k2, new(big.Rat).Mul(four, A.rat)))
		if !c1.zero() {
			quarter := new(big.Rat).Inv(new(big.Rat).Mul(four, A.rat))
			fold = fold.add(c1.mul(c1).scale(quarter.Neg(quarter)))
		}
		realPart = m.q[0].add(fold).ast()
	} else {
		if m.k.Sign() != 0 {
			shift = ast.NewAdd(shift, ast.NewMul(ast.NewDiv(sfbpRat(m.k), twoA()), sfhImag()))
		}
		if !c1.zero() || k2.Sign() != 0 {
			num := ast.Expr(sfbpRat(new(big.Rat).Neg(k2)))
			if !c1.zero() {
				num = ast.NewAdd(ast.NewPower(c1.ast(), sfbpRat(two)), num)
			}
			realPart = ast.NewSub(realPart, ast.NewDiv(num, ast.NewMul(sfbpRat(four), A.ast())))
		}
	}
	arg := shift
	if lit, isLit := extractSimpleRationalLiteral(r); !isLit || lit == nil || lit.Cmp(big.NewRat(1, 1)) != 0 {
		arg = ast.NewMul(cloneExprAST(r), shift)
	}
	out := ast.Expr(ast.NewCall(fn, arg))
	out = ast.NewMul(ast.NewDiv(ast.NewCall("sqrt", ast.NewVar("pi")), ast.NewMul(sfbpRat(two), r)), out)
	out = ast.NewMul(ast.NewCall("exp", realPart), out)
	if !c1.zero() && m.k.Sign() != 0 {
		// exp(-i*phi) = cos(phi) - i*sin(phi), phi = c1*k/(2A).
		phi := ast.NewDiv(ast.NewMul(c1.ast(), sfbpRat(m.k)), twoA())
		out = ast.NewMul(ast.NewSub(ast.NewCall("cos", phi), ast.NewMul(sfhImag(), ast.NewCall("sin", cloneExprAST(phi)))), out)
	}
	if m.K.expr != nil {
		out = ast.NewMul(m.K.ast(), out)
	}
	return out, true
}

// gtReduce adds c*I_n of the mode to the Gaussian and elementary parts: I_n = sum_j p_j*t^j*E + lam*I_0 with
// alpha = 1/(2A), beta = i*k/(2A) and I_n = alpha*t^(n-1)*E - beta*I_(n-1) - (n-1)*alpha*I_(n-2).
func gtReduce(m gtMode, gauss *gtSum, el *gtElementary) {
	alpha := new(big.Rat).Inv(new(big.Rat).Mul(big.NewRat(2, 1), m.q[2].rat))
	negBeta := gtC(new(big.Rat), new(big.Rat).Neg(new(big.Rat).Mul(m.k, alpha)))
	p := make([][]gtCx, m.n+1)
	lam := make([]gtCx, m.n+1)
	lam[0] = gtCInt(1, 0)
	for n := 1; n <= m.n; n++ {
		row := make([]gtCx, n)
		for j := range row {
			row[j] = gtCInt(0, 0)
		}
		row[n-1] = gtC(alpha, new(big.Rat))
		for j, v := range p[n-1] {
			row[j] = row[j].add(negBeta.mul(v))
		}
		lam[n] = negBeta.mul(lam[n-1])
		if n >= 2 {
			w := gtC(new(big.Rat).Mul(big.NewRat(int64(1-n), 1), alpha), new(big.Rat))
			for j, v := range p[n-2] {
				row[j] = row[j].add(w.mul(v))
			}
			lam[n] = lam[n].add(w.mul(lam[n-2]))
		}
		p[n] = row
	}
	for j, v := range p[m.n] {
		z := m.c.mul(v)
		// E = exp(q)*(cos(k*t) + i*sin(k*t)).
		el.add(z, m, j, false)
		el.add(z.mul(gtCInt(0, 1)), m, j, true)
	}
	base := m
	base.n = 0
	base.c = m.c.mul(lam[m.n])
	gauss.add(base)
}

// gaussianTrigPolynomialAnswer integrates expr in t when it is a sum of modes (file comment); the answer is a
// candidate for the caller to verify.
func gaussianTrigPolynomialAnswer(expr ast.Expr, t string) (string, bool) {
	sum, ok := gtReader{t: t}.modes(expr)
	if !ok {
		return "", false
	}
	modes := sum.list()
	if len(modes) == 0 {
		return "", false
	}
	el := &gtElementary{terms: map[string]*gtElemTerm{}}
	gauss := newGtSum()
	for _, m := range modes {
		A := m.q[2]
		switch {
		case A.zero():
			return "", false
		case m.n == 0:
			gauss.add(m)
		case A.expr != nil || !m.q[1].zero():
			return "", false
		default:
			gtReduce(m, gauss, el)
		}
	}
	var terms []ast.Expr
	for _, m := range gauss.list() {
		g, okG := gtGaussian(m)
		if !okG {
			return "", false
		}
		terms = append(terms, ast.NewMul(m.c.ast(), g))
	}
	keys := append([]string(nil), el.order...)
	sort.Strings(keys)
	for _, key := range keys {
		if term := el.terms[key]; !term.c.zero() {
			terms = append(terms, ast.NewMul(term.c.ast(), term.body))
		}
	}
	if len(terms) == 0 {
		return "", false
	}
	out := terms[0]
	for _, term := range terms[1:] {
		out = ast.NewAdd(out, term)
	}
	return strings.ReplaceAll(strings.TrimSpace(formatExpr(out)), gtVariablePlaceholder, t), true
}

// integrateImageGaussian is the substitution image exp(q(theta)) times a polynomial in theta, sin and cos.
func (s *invTrigSubstitution) integrateImageGaussian(img ast.Expr) (string, bool) {
	if s.family.hyperbolic || !imageHasThetaExponential(img, s.theta) {
		return "", false
	}
	return gaussianTrigPolynomialAnswer(itsPythagorean(img), s.theta)
}
