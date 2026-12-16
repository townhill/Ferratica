package polynomial

// A nested square root whose tower is BIQUADRATIC (RUBI 1.3.2, batch 09, Ferratica-nc177):
//
//	R(x, s, r) dx,   s = sqrt(P(x)),   r = sqrt(p(x) + q(x)*s),
//
// when the norm of the outer radicand is a constant times a square,
//
//	N = p^2 - q^2*P = nu*m(x)^2,   nu free of x.
//
// The degree-4 tower K(x)(s)(r) is then K(z)(x)(u, v) with z^2 = nu and two SINGLE square roots. Write t = q*s,
// n = z*m, so that t^2 = p^2 - n^2 and r^2 = p + t, and put
//
//	u = (r + n/r)/2,   v = (r - n/r)/2.
//
// These are elements of K(z)(x)(s)(r), not new radicals, and
//
//	r = u + v,   t = 2*u*v,   u^2 = (p + n)/2,   v^2 = (p - n)/2,
//
// because (n/r)^2 = (p^2 - t^2)/(p + t) = p - t, hence 4*u^2 = (p + t) + (p - t) + 2*n, 4*v^2 = 2*p - 2*n and
// 4*u*v = (p + t) - (p - t) = 2*t. Every element of K(x)(s)(r) is a0 + a1*t + (b0 + b1*t)*r, and its odd part is
//
//	(b0 + b1*t)*r = u*(b0 + b1*(p - n)) + v*(b0 + b1*(p + n)),
//
// the sum over n and -n of ONE expression: v is u with n replaced by -n. So
//
//	int R = int (a0 + a1*t) dx + G(z) + G(-z),   G(z) = int (b0 + b1*(p - z*m))*u dx,
//
// and G is an integral over the single quadratic radical sqrt(2*(p + z*m)) = r + n/r. For p and m of degree <= 2 that
// curve has genus 0, whatever the genus of s^2 = P.
//
// G is integrated term by term when its curve has genus 0 (integrate_nested_radical_odd_part.go).
//
// NO BRANCH IS CHOSEN. K(z)(x)(s)(r) carries one derivation extending d/dx, and z is a constant of it (Bronstein,
// Symbolic Integration I, Theorem 3.2.3, p.82, and Example 3.2.3, p.83). An antiderivative found with w^2 = 2*(p + z*m)
// differentiates to the integrand by that relation alone, so w may be written back as the element r + n/r of the
// integrand's own radical. z is an undetermined constant while G is computed, and +-sqrt(nu) is written at the end;
// the norm is kept as z^2*m^2 in the arithmetic, so that factors of P cancel against p +- n without a gcd over K(z).
//
// The answer is accepted ONLY by the branch-aware complex-AD check against the original integrand; a decline is "not
// handled", never a verdict.
//
// TWO INNER RADICALS sqrt(l1), sqrt(l2) of linear polynomials (sqrt(-x+sqrt(x)*sqrt(1+x))/sqrt(1+x)) are brought to
// the shape by y = sqrt(l1), after which sqrt(l2) is the square root of a quadratic in y
// (integrate_linear_radical_reparametrization.go).
//
// RELATED. tryIntegrateNestedQuadraticRadicalPullback (Ferratica-l8fi) changes the variable to r for
// s = sqrt(c+d*x^4) with rational numbers c, d and declines a further factor 1/(1+x)^k;
// integrate_nested_euler_radical.go covers a quadratic P. Both run earlier and keep their answers: this route is a
// post-failure route of the outermost request, placed just before the binomial images (integrate_quadrad_elliptic_binomial.go),
// which keep the nested root and hand it to the core (Ferratica-qxosg).

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const nestedBiquadraticMethod = "nested-radical-biquadratic-split"

func nrbTrace(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, nestedBiquadraticMethod+": "+format+"\n", args...)
	}
}

// nrbInner is a + b*t, nrbElem is A + B*r.
type nrbInner struct{ a, b *RationalFunc }
type nrbElem struct{ a, b nrbInner }

// nrbTower is the tower of the file comment. w stands for z^2 = nu in the arithmetic.
type nrbTower struct {
	variable     string
	inner, outer ast.Expr // the radicands of s and r, as the integrand writes them
	p, q, m, nu  *RationalFunc
	p2, t2       *RationalFunc // P, and t^2 = p^2 - w*m^2
	z, w         string
}

func nrbConst(c *RationalFunc) nrbInner { return nrbInner{c, NewRationalZero()} }

func (x nrbInner) isZero() bool { return x.a.IsZero() && x.b.IsZero() }

func (x nrbInner) add(y nrbInner) nrbInner {
	return nrbInner{x.a.Add(y.a).Simplify(), x.b.Add(y.b).Simplify()}
}

func (x nrbInner) neg() nrbInner { return nrbInner{x.a.Neg(), x.b.Neg()} }

func (n *nrbTower) mulInner(x, y nrbInner) nrbInner {
	return nrbInner{
		x.a.Mul(y.a).Add(x.b.Mul(y.b).Mul(n.t2)).Simplify(),
		x.a.Mul(y.b).Add(x.b.Mul(y.a)).Simplify(),
	}
}

// invInner inverts by the conjugate; ok = false for a zero divisor. A single component is inverted alone: the norm of a
// rational D is D^2, and D/D^2 is left unreduced when the gcd over many parameters reaches its budget.
func (n *nrbTower) invInner(x nrbInner) (nrbInner, bool) {
	if x.b.IsZero() {
		if x.a.IsZero() {
			return nrbInner{}, false
		}
		return nrbConst(x.a.Inv()), true
	}
	if x.a.IsZero() { // 1/(b*t) = t/(b*t^2)
		return nrbInner{NewRationalZero(), x.b.Inv().Div(n.t2).Simplify()}, true
	}
	norm := x.a.Mul(x.a).Sub(x.b.Mul(x.b).Mul(n.t2)).Simplify()
	if norm.IsZero() {
		return nrbInner{}, false
	}
	return nrbInner{x.a.Div(norm).Simplify(), x.b.Neg().Div(norm).Simplify()}, true
}

// radicandOfR is r^2 = p + t.
func (n *nrbTower) radicandOfR() nrbInner { return nrbInner{n.p, NewRationalOne()} }

func (n *nrbTower) mul(x, y nrbElem) nrbElem {
	return nrbElem{
		n.mulInner(x.a, y.a).add(n.mulInner(n.mulInner(x.b, y.b), n.radicandOfR())),
		n.mulInner(x.a, y.b).add(n.mulInner(x.b, y.a)),
	}
}

// inv inverts by the conjugate over r, and a single component alone (invInner).
func (n *nrbTower) inv(x nrbElem) (nrbElem, bool) {
	zero := nrbConst(NewRationalZero())
	if x.b.isZero() {
		in, ok := n.invInner(x.a)
		return nrbElem{in, zero}, ok
	}
	if x.a.isZero() { // 1/(b*r) = r/(b*(p+t))
		in, ok := n.invInner(x.b)
		inR, okR := n.invInner(n.radicandOfR())
		if !ok || !okR {
			return nrbElem{}, false
		}
		return nrbElem{zero, n.mulInner(in, inR)}, true
	}
	norm := n.mulInner(x.a, x.a).add(n.mulInner(n.mulInner(x.b, x.b), n.radicandOfR()).neg())
	in, ok := n.invInner(norm)
	if !ok {
		return nrbElem{}, false
	}
	return nrbElem{n.mulInner(x.a, in), n.mulInner(x.b, in).neg()}, true
}

// nrbMaxPower bounds the exponent of a power of an element with a radical.
const nrbMaxPower = 12

func (n *nrbTower) pow(x nrbElem, k int64) (nrbElem, bool) {
	if k < 0 {
		in, ok := n.inv(x)
		if !ok {
			return nrbElem{}, false
		}
		x, k = in, -k
	}
	if k > nrbMaxPower {
		return nrbElem{}, false
	}
	out := nrbElem{nrbConst(NewRationalOne()), nrbConst(NewRationalZero())}
	for ; k > 0; k-- {
		out = n.mul(out, x)
	}
	return out, true
}

// throughNorm writes the powers of P in c as powers of t^2/q^2 = (p^2 - w*m^2)/q^2, which they are for w = nu: a factor
// 1/P of the integrand then cancels against p +- z*m exactly as 1/s^2 does.
func (n *nrbTower) throughNorm(c *RationalFunc) *RationalFunc {
	if !rationalFuncDependsOnVar(c, n.variable) || rationalFuncDependsOnVar(NewRationalFunc(n.p2.Den, polyOne), n.variable) {
		return c
	}
	strip := func(f *PolyMV) (rest *PolyMV, k int) {
		for rest = f; k < nrbMaxPower; k++ {
			next, err := PolyMVExactDiv(rest, n.p2.Num)
			if err != nil || next == nil || next.IsZero() {
				break
			}
			rest = next
		}
		return rest, k
	}
	num, up := strip(c.Num)
	den, down := strip(c.Den)
	if up == down {
		return c
	}
	// Num = P.Num^up*num, Den = P.Num^down*den, and P.Num = P*P.Den.
	norm := n.t2.Div(n.q.Mul(n.q)).Mul(NewRationalFunc(n.p2.Den, polyOne)).Simplify()
	out := NewRationalFunc(num, den)
	for ; up > 0; up-- {
		out = out.Mul(norm).Simplify()
	}
	for ; down > 0; down-- {
		out = out.Div(norm).Simplify()
	}
	return out
}

// read expresses e in the basis 1, t, r, t*r. ok = false is a decline: a function, another radical, a symbolic power.
func (n *nrbTower) read(e ast.Expr) (nrbElem, bool) {
	if !containsRadicalOfVariable(e, n.variable) {
		c, ok := pwcRationalFunc(e)
		if !ok {
			return nrbElem{}, false
		}
		return nrbElem{nrbConst(n.throughNorm(c.Simplify())), nrbConst(NewRationalZero())}, true
	}
	if rad, num, _, _, ok := radicalOfVariable(e, n.variable); ok {
		// The radicals were matched by nrbMatch: arg^(k/2) is the k-th power of the principal root exactly
		// (Corless-Jeffrey 1996, Theorem 5(c), p.31: an integer outer exponent).
		if containsRadicalOfVariable(rad, n.variable) {
			return n.pow(nrbElem{nrbConst(NewRationalZero()), nrbConst(NewRationalOne())}, num)
		}
		s := nrbInner{NewRationalZero(), NewRationalOne().Div(n.q).Simplify()}
		return n.pow(nrbElem{s, nrbConst(NewRationalZero())}, num)
	}
	switch t := e.(type) {
	case *ast.UnaryExpr:
		v, ok := n.read(t.Expr)
		if !ok {
			return nrbElem{}, false
		}
		if t.Op == ast.UnaryMinus {
			return nrbElem{v.a.neg(), v.b.neg()}, true
		}
		return v, t.Op == ast.UnaryPlus
	case *ast.BinaryExpr:
		l, ok := n.read(t.Left)
		if !ok {
			return nrbElem{}, false
		}
		if t.Op == ast.BinaryPow {
			k, isInt := sfbpSmallInteger(t.Right)
			if !isInt {
				return nrbElem{}, false
			}
			return n.pow(l, k)
		}
		r, ok := n.read(t.Right)
		if !ok {
			return nrbElem{}, false
		}
		switch t.Op {
		case ast.BinaryAdd:
			return nrbElem{l.a.add(r.a), l.b.add(r.b)}, true
		case ast.BinarySub:
			return nrbElem{l.a.add(r.a.neg()), l.b.add(r.b.neg())}, true
		case ast.BinaryMul:
			return n.mul(l, r), true
		case ast.BinaryDiv:
			in, okIn := n.inv(r)
			if !okIn {
				return nrbElem{}, false
			}
			return n.mul(l, in), true
		}
	}
	return nrbElem{}, false
}

// nrbRadicals returns the radicands of the innermost square roots of the variable and of the square roots around them.
// ok = false when a root has another index or the nesting is deeper than two.
func nrbRadicals(e ast.Expr, variable string) (inner, outer []ast.Expr, ok bool) {
	ok = true
	var walk func(n ast.Expr, depth int)
	walk = func(n ast.Expr, depth int) {
		if n == nil || !ok {
			return
		}
		if rad, _, den, _, isRad := radicalOfVariable(n, variable); isRad {
			if den != 2 || depth > 1 {
				ok = false
				return
			}
			if containsRadicalOfVariable(rad, variable) {
				outer = append(outer, rad)
				walk(rad, depth+1)
			} else {
				inner = append(inner, rad)
			}
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			if containsVariable(t, variable) {
				ok = false // a function of x is not in the tower
			}
		case *ast.BinaryExpr:
			walk(t.Left, depth)
			walk(t.Right, depth)
		case *ast.UnaryExpr:
			walk(t.Expr, depth)
		}
	}
	walk(e, 0)
	return inner, outer, ok && len(inner) > 0 && len(outer) > 0
}

// nrbSameRadicand reports that every radicand is the same element of Q(params)(x).
func nrbSameRadicand(radicands []ast.Expr) (*RationalFunc, bool) {
	first, ok := pwcRationalFunc(radicands[0])
	if !ok {
		return nil, false
	}
	for _, e := range radicands[1:] {
		v, okV := pwcRationalFunc(e)
		if !okV || !v.Sub(first).Simplify().IsZero() {
			return nil, false
		}
	}
	return first.Simplify(), true
}

// nrbConstantTimesSquare writes N = nu*m^2 with nu free of the variable: nu is the leading coefficient, and 1 or -1
// instead when that is a square up to sign.
func nrbConstantTimesSquare(N *RationalFunc, variable string) (nu, m *RationalFunc, ok bool) {
	N = N.Simplify()
	if N.IsZero() {
		return nil, nil, false // a double radicand: the tower is not of degree 4
	}
	lead := func(p *PolyMV) (*RationalFunc, bool) {
		q, err := rationalToPolyOverFieldExact(NewRationalFunc(p, polyOne), variable)
		if err != nil || q == nil || q.IsZero() {
			return nil, false
		}
		return q.LeadingCoeff(), true
	}
	num, okN := lead(N.Num)
	den, okD := lead(N.Den)
	if !okN || !okD {
		return nil, nil, false
	}
	nu = num.Div(den).Simplify()
	m, isSquare, _ := exactSquareRootRFDecided(N.Div(nu).Simplify())
	if !isSquare {
		return nil, nil, false
	}
	for _, unit := range []*RationalFunc{NewRationalOne(), NewRationalOne().Neg()} {
		if root, square, _ := exactSquareRootRFDecided(nu.Mul(unit).Simplify()); square {
			return unit, m.Mul(root).Simplify(), true
		}
	}
	return nu, m, true
}

// nrbMatch reads the tower of e; ok = false is "not this shape".
func nrbMatch(e ast.Expr, variable string) (*nrbTower, bool) {
	inner, outer, ok := nrbRadicals(e, variable)
	if !ok {
		return nil, false
	}
	P, ok := nrbSameRadicand(inner)
	if !ok {
		return nil, false
	}
	n := &nrbTower{variable: variable, inner: inner[0], outer: outer[0], p2: P, t2: P,
		q: NewRationalOne(), p: NewRationalZero(), m: NewRationalZero(),
		z: freshVariableName("z1", e), w: freshVariableName("w1", e)}
	// With q = 1 the basis element t is s itself, so this reads p + q*s.
	var radicand nrbElem
	for i, o := range outer {
		v, okV := n.read(o)
		if !okV || !v.b.isZero() || v.a.b.IsZero() {
			return nil, false
		}
		if i == 0 {
			radicand = v
		} else if !v.a.add(radicand.a.neg()).isZero() {
			return nil, false
		}
	}
	p, q := radicand.a.a, radicand.a.b
	nu, m, ok := nrbConstantTimesSquare(p.Mul(p).Sub(q.Mul(q).Mul(P)), variable)
	if !ok {
		return nil, false
	}
	w := NewRationalFunc(NewPolyVar(n.w), polyOne)
	n.p, n.q, n.nu, n.m = p, q, nu, m
	n.t2 = p.Mul(p).Sub(w.Mul(m).Mul(m)).Simplify()
	return n, !n.t2.IsZero()
}

// nrbText prints an element of Q(params, z)(x).
func nrbText(r *RationalFunc) (ast.Expr, bool) { return rationalFuncToAST(r) }

// nrbRoots are the two square roots of nu in the answer: +-i*sqrt(-nu) for a negative number, +-sqrt(nu) otherwise.
func nrbRoots(nu *RationalFunc) (roots [2]ast.Expr, ok bool) {
	minus := func(e ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e} }
	if c, isRat := rationalFuncAsRat(nu); isRat && c.Sign() < 0 {
		i := ast.NewVariable("i")
		roots = [2]ast.Expr{i, minus(i)}
		if abs := new(big.Rat).Neg(c); abs.Cmp(big.NewRat(1, 1)) != 0 {
			for j, root := range roots {
				roots[j] = ast.NewMul(root, ast.NewCall("sqrt", ast.NewNumberLiteral(abs)))
			}
		}
		return roots, true
	}
	if nu.IsOne() {
		return [2]ast.Expr{ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewNumberLiteral(big.NewRat(-1, 1))}, true
	}
	e, ok := nrbText(nu)
	if !ok {
		return roots, false
	}
	root := ast.NewCall("sqrt", e)
	return [2]ast.Expr{root, minus(root)}, true
}

// nrbRootSumRoots lists the roots of a*z^2 + l*z + b, or the four roots of a*z^4 + l*z^2 + b: two logarithms with conjugate
// residues over a quadratic pole F of the odd part, int x^i/(F*w).
func nrbRootSumRoots(block numericRootSumBlock) ([]ast.Expr, bool) {
	rf, ok := pwcRationalFunc(block.rootPoly)
	if !ok { // a coefficient outside Q(params), such as sqrt(2) or i
		return quadraticRootSumRoots(block)
	}
	p, err := rationalToPolyOverFieldExact(rf, block.zVar)
	if err != nil {
		return nil, false
	}
	coefficient := func(i int) ast.Expr {
		e, okC := nrbText(getCoeffAtDegree(p, i))
		ok = ok && okC
		return e
	}
	switch {
	case p.Degree() == 2:
		roots := quadraticRootExprs(coefficient(2), coefficient(1), coefficient(0))
		return roots, ok
	case p.Degree() == 4 && getCoeffAtDegree(p, 1).IsZero() && getCoeffAtDegree(p, 3).IsZero():
		var roots []ast.Expr
		for _, square := range quadraticRootExprs(coefficient(4), coefficient(2), coefficient(0)) {
			root := ast.NewCall("sqrt", square)
			roots = append(roots, root, sfbpNegate(cloneExprAST(root)))
		}
		return roots, ok
	}
	return nil, false
}

// integrateText integrates one piece with the options of the parent request.
func (n *nrbTower) integrateText(e ast.Expr, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	text := sfbpKey(e)
	inner, err := integrateInnerSplitOutcomeWith(text, n.variable, params, shareCoreMemoWithinDeadline(opts))
	if err != nil || inner == nil || outcomeHasNoAntiderivative(inner) || len(inner.Residuals) > 0 {
		nrbTrace("no antiderivative of the piece %s", text)
		return nil, false
	}
	formatted := inner.Formatted
	if answerHasRootSum(formatted) { // sums over the roots of quadratics and biquadratics have explicit forms the parser reads
		if expanded, ok := expandRootSums(formatted, nrbRootSumRoots); ok {
			formatted = expanded
		}
	}
	answer, errs := parser.Parse(formatted)
	if len(errs) > 0 || answer == nil {
		nrbTrace("the answer of the piece %s does not parse: %s", text, inner.Formatted)
		return nil, false
	}
	return answer, true
}

// writeBack replaces every square root of kappa*radicand, kappa free of x, by sqrt(kappa)*(r + z*m/r).
func (n *nrbTower) writeBack(e ast.Expr, radicand *RationalFunc, element ast.Expr) ast.Expr {
	if rad, num, den, _, ok := radicalOfVariable(e, n.variable); ok && den == 2 {
		if v, okV := nrbModuloConstantRoots(rad, n.variable); okV && !v.IsZero() {
			kappa := v.Div(radicand).Simplify()
			if kappaAST, okK := nrbText(kappa); okK && !rationalFuncDependsOnVar(kappa, n.variable) {
				out := cloneExprAST(element)
				if !kappa.IsOne() {
					out = ast.NewMul(ast.NewCall("sqrt", kappaAST), out)
				}
				return egPowInt(out, num)
			}
		}
	}
	switch t := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = n.writeBack(a, radicand, element)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: n.writeBack(t.Left, radicand, element), Right: n.writeBack(t.Right, radicand, element)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: n.writeBack(t.Expr, radicand, element)}
	}
	return e
}

// nrbModuloConstantRoots reads e as a rational function. Square roots of elements of Q(params) are allowed when e depends on
// their squares only: a pole at y = sqrt(-c) gives answers in y - sqrt(-c), whose radicand is the one of the piece only by
// sqrt(-c)^2 = -c.
func nrbModuloConstantRoots(e ast.Expr, variable string) (*RationalFunc, bool) {
	if v, ok := pwcRationalFunc(e); ok {
		return v, true
	}
	squares := map[string]*RationalFunc{}
	names := map[string]string{}
	var order []string
	var replace func(e ast.Expr) ast.Expr
	replace = func(t ast.Expr) ast.Expr {
		switch t := t.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && t.Callee.Name == "sqrt" && len(t.Args) == 1 && !containsVariable(t, variable) {
				if square, ok := pwcRationalFunc(t.Args[0]); ok {
					key := sfbpKey(t)
					if names[key] == "" {
						names[key] = freshVariableName(fmt.Sprintf("root%d", len(order)+1), e)
						squares[names[key]] = square
						order = append(order, names[key])
					}
					return ast.NewVariable(names[key])
				}
			}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: replace(t.Left), Right: replace(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: replace(t.Expr)}
		}
		return t
	}
	v, ok := pwcRationalFunc(replace(e))
	if !ok {
		return nil, false
	}
	for _, name := range order {
		p, err := rationalToPolyOverFieldExact(v, name)
		if err != nil {
			return nil, false
		}
		v = NewRationalZero()
		power := NewRationalOne()
		for j := 0; j <= p.Degree(); j++ {
			c := getCoeffAtDegree(p, j)
			if j%2 == 1 {
				if !c.IsZero() {
					return nil, false
				}
				power = power.Mul(squares[name])
				continue
			}
			v = v.Add(c.Mul(power)).Simplify()
		}
	}
	return v, true
}

// reduceZ prints every maximal subexpression in z and the parameters modulo z^2 = nu, when that is shorter.
func (n *nrbTower) reduceZ(e ast.Expr) ast.Expr {
	if v, ok := pwcRationalFunc(e); ok && !rationalFuncDependsOnVar(v, n.variable) {
		if reduced, okR := n.moduloNu(v); okR && len(sfbpKey(reduced)) < len(sfbpKey(e)) {
			return reduced
		}
		return e
	}
	switch t := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = n.reduceZ(a)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: n.reduceZ(t.Left), Right: n.reduceZ(t.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: n.reduceZ(t.Expr)}
	}
	return e
}

// moduloNu returns v = (A + B*z)/C with A, B, C free of z, by z^2 = nu. ok = false when the denominator vanishes there.
func (n *nrbTower) moduloNu(v *RationalFunc) (ast.Expr, bool) {
	pair := func(p *PolyMV) (even, odd *RationalFunc, ok bool) {
		q, err := rationalToPolyOverFieldExact(NewRationalFunc(p, polyOne), n.z)
		if err != nil || q == nil {
			return nil, nil, false
		}
		even, odd = NewRationalZero(), NewRationalZero()
		power := NewRationalOne() // nu^(j/2)
		for j := 0; j <= q.Degree(); j++ {
			term := getCoeffAtDegree(q, j).Mul(power)
			if j%2 == 0 {
				even = even.Add(term).Simplify()
			} else {
				odd = odd.Add(term).Simplify()
				power = power.Mul(n.nu)
			}
		}
		return even, odd, true
	}
	a, b, ok1 := pair(v.Num)
	c, d, ok2 := pair(v.Den)
	if !ok1 || !ok2 {
		return nil, false
	}
	norm := c.Mul(c).Sub(d.Mul(d).Mul(n.nu)).Simplify()
	if norm.IsZero() {
		return nil, false
	}
	z := NewRationalFunc(NewPolyVar(n.z), polyOne)
	even := a.Mul(c).Sub(b.Mul(d).Mul(n.nu))
	odd := b.Mul(c).Sub(a.Mul(d))
	return nrbText(even.Add(odd.Mul(z)).Div(norm).Simplify())
}

// evenPart integrates a0 + a1*t with the integrand's own s.
func (n *nrbTower) evenPart(a nrbInner, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	toNu := map[string]*RationalFunc{n.w: n.nu}
	a0, err0 := substituteInRational(a.a, toNu)
	a1, err1 := substituteInRational(a.b, toNu)
	if err0 != nil || err1 != nil {
		return nil, false
	}
	e0, ok0 := nrbText(a0.Simplify())
	e1, ok1 := nrbText(a1.Mul(n.q).Simplify())
	if !ok0 || !ok1 {
		return nil, false
	}
	return n.integrateText(ast.NewAdd(e0, ast.NewMul(e1, ast.NewCall("sqrt", cloneExprAST(n.inner)))), params, opts)
}

// answer integrates e = a0 + a1*t + (b0 + b1*t)*r; ok = false declines.
func (n *nrbTower) answer(e ast.Expr, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	elem, ok := n.read(e)
	if !ok || elem.b.isZero() {
		return nil, false
	}
	odd, ok := n.oddPart(elem.b)
	if !ok {
		return nil, false
	}
	radicand := odd.radicand
	piece, ok := n.integrateOddPart(odd, nrbDisplayedFactors(e, n.variable), append(append([]string(nil), params...), n.z), opts)
	if !ok {
		return nil, false
	}
	roots, okRoot := nrbRoots(n.nu)
	m, okM := nrbText(n.m)
	if !okRoot || !okM {
		return nil, false
	}
	r := ast.NewCall("sqrt", cloneExprAST(n.outer))
	element := ast.NewAdd(r, ast.NewDiv(ast.NewMul(ast.NewVariable(n.z), m), r))
	piece = n.reduceZ(n.writeBack(piece, radicand, element))
	total := ast.NewAdd(substituteSymbolAST(piece, n.z, roots[0]), substituteSymbolAST(piece, n.z, roots[1]))
	if elem.a.isZero() {
		return total, true
	}
	if opts.integrationDeadlineExpired() {
		return nil, false
	}
	even, ok := n.evenPart(elem.a, params, opts)
	if !ok {
		return nil, false
	}
	return ast.NewAdd(even, total), true
}

// nrbAnswer integrates an integrand of the shape, directly or after y = sqrt(l1).
func nrbAnswer(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (ast.Expr, bool) {
	if n, ok := nrbMatch(parsed, variable); ok {
		return n.answer(parsed, params, opts)
	}
	inner, _, ok := nrbRadicals(parsed, variable)
	if !ok {
		return nil, false
	}
	tried := map[string]bool{}
	for _, l := range inner {
		if tried[sfbpKey(l)] {
			continue
		}
		tried[sfbpKey(l)] = true
		info, okL := newLinearRadicandRadicals(l, variable, []int64{2}, map[string]bool{"sqrt": true})
		if !okL {
			return nil, false
		}
		y := freshVariableName("y1", parsed)
		xOfY, dxdy := linearRadicalSubstitution(info, y)
		image := ast.NewMul(pullBackToRadicalVariable(parsed, variable, info, y, xOfY), dxdy)
		n, okN := nrbMatch(image, y)
		if !okN {
			continue
		}
		answer, okA := n.answer(image, params, opts)
		if !okA {
			return nil, false
		}
		return pushForwardRadicalVariable(answer, y, info), true
	}
	return nil, false
}

// nestedBiquadraticOutcome is the post-failure route of integrateExprPipeline, for the outermost request only; request is
// bppfLastResortRequest of the pipeline's frame.
func nestedBiquadraticOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProvesNonElementary(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answerAST, ok := nrbAnswer(parsed, variable, params, opts)
	if !ok {
		return nil, false
	}
	answer := strings.TrimSpace(formatExpr(simplifyOutputAST(answerAST, variable)))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		nrbTrace("not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	if bppfRefutedOnRealAxis(nestedBiquadraticMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	reason := "The norm p^2-q^2*P of the outer radicand p+q*sqrt(P) is a constant nu times a square m^2, so the nested root r splits as " +
		"u+v with u, v = (r +- sqrt(nu)*m/r)/2, u^2, v^2 = (p +- sqrt(nu)*m)/2. The part odd in r is the sum over both signs of one integral " +
		"over the single radical sqrt(2*(p+sqrt(nu)*m)), written back as r+sqrt(nu)*m/r (Bronstein, Symbolic Integration I, Theorem 3.2.3, p.82: " +
		"the derivation extends uniquely). The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, nestedBiquadraticMethod, "Nested Radical Split into Two Square Roots", reason), true
}
