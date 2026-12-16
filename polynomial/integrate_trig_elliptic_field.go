package polynomial

// Exact arithmetic for integrate_trig_elliptic.go: the field K = Q(parameters) (RationalFunc over the
// parameter names only, never over w), dense polynomials in w over K, and the field K(w) as reduced
// quotients of them. Keeping w out of the PolyMV variable order avoids the main-variable pitfalls of
// the multivariate code; all zero tests are exact.

import (
	"errors"
	"math/big"
	"strings"

	"ferratica/ast"
)

var errEllipticDecline = errors.New("trig-elliptic: decline")

// ekCtx is the per-call work meter of one run of the route (no package-level state: concurrent
// integrations each carry their own). It counts MONOMIAL OPERATIONS: an addition or subtraction of two
// elements of K = Q(parameters) is charged terms(a) + terms(b), a product terms(a)*terms(b), an inverse
// terms(a), where terms counts the monomials of numerator plus denominator (nested coefficients
// included); the reduction (gcd) of the unsimplified result is charged numerator terms times denominator
// terms (ekSimplified). When the total passes limit the run panics with errEllipticDecline, which the mode runner
// recovers: exhaustion is a DECLINE ("not handled"), never a verdict. This is a CLAUDE.md section 7
// override: the exact arithmetic over Q(parameters) can swell on a denominator the route will end up
// declining (an irreducible quadratic in w), and the route must return quickly on rows it cannot do.
// The correct version has no bound; the bound is deterministic (operand sizes, not a clock), so a
// result never depends on machine load. The headroom over the largest run that is answered is small
// (see ellipticWorkLimit); TestTrigEllipticWorkIsDeterministicWithHeadroom pins the determinism, and 4x
// headroom for its sample families only.
type ekCtx struct {
	work  int64
	limit int64
	// quadOdd lets an unsplit quadratic pole coexist with the component odd in S C (the odd part is then
	// integrated by quadOddElementary, integrate_trig_elliptic_cosroot.go).
	quadOdd bool
	e1      bool // an E1 mode (radical linear in sin u or cos u): sin u or cos u is 2 S C
	// tower, when set, is the tower of algebraic constants K lives in (integrate_quartic_elliptic_b21_tower.go):
	// ekSimplified and ekInv then bring every element to its normal form modulo the relations of the generators.
	tower *ekTower
}

// ellipticWorkLimit: measured on 2026-12-13 through the full pipeline over the 568 RUBI rows with a trig
// function and a radical that take 10 s or more (a run that exhausts the limit costs over a minute, so no
// faster row can exhaust it). The largest runs that need an answer are, in the shifted mode,
//
//	2230378  (g*cos(e+f*x))^(5/2)/((d*sin(e+f*x))^(11/2)*(a+b*sin(e+f*x)))   Sine 4.1.2.2 line 1428
//	2196198  (g*cos(e+f*x))^(5/2)/((d*sin(e+f*x))^(9/2)*(a+b*sin(e+f*x)))    Sine 4.1.2.2 line 1427
//	1852426  sqrt(g*cos(e+f*x))/((d*sin(e+f*x))^(9/2)*(a+b*sin(e+f*x)))      Sine 4.1.2.2 line 1414
//
// and in the cosine mode 1428168 (cos(e+f*x)^(5/2)/(a+b*tan(e+f*x))^3, Tangent 4.3.1 line 622). The limit
// was 2000000, which the first two exhausted (four times each, about a minute apiece, before another route
// answered them); no other scanned row exhausted it. 3000000 leaves 1.34x over the largest answered run,
// NOT the 4x this comment once claimed from an older, smaller measurement (428994). A run that exhausts
// it costs about a minute and a half.
const ellipticWorkLimit = 3000000

func newEkCtx() *ekCtx { return &ekCtx{limit: ellipticWorkLimit, quadOdd: true} }

func polyTerms(p *PolyMV) int64 {
	if p == nil {
		return 0
	}
	if p.Var == "" {
		return 1
	}
	var n int64
	for t := p.Head; t != nil; t = t.Next {
		n += polyTerms(t.Coeff)
	}
	return n
}

func rfTerms(r *RationalFunc) int64 { return polyTerms(r.Num) + polyTerms(r.Den) }

func (cx *ekCtx) charge(n int64) {
	cx.work += n
	if cx.limit > 0 && cx.work > cx.limit {
		panic(errEllipticDecline)
	}
}

func ekConst(n int64) *RationalFunc { return NewRationalConst(big.NewRat(n, 1)) }

// ekSimplified charges the cost of the reduction of raw (the unsimplified result of an operation): the
// reduction is a multivariate gcd of its numerator and denominator, whose size is the product of their
// term counts, then returns the reduced element.
func ekSimplified(cx *ekCtx, raw *RationalFunc) *RationalFunc {
	cx.charge(polyTerms(raw.Num) * polyTerms(raw.Den))
	if cx.tower != nil {
		return cx.twReduce(cx.tower.top(), raw)
	}
	return raw.Simplify()
}

func ekAdd(cx *ekCtx, a, b *RationalFunc) *RationalFunc {
	cx.charge(rfTerms(a) + rfTerms(b))
	return ekSimplified(cx, a.Add(b))
}

func ekSub(cx *ekCtx, a, b *RationalFunc) *RationalFunc {
	cx.charge(rfTerms(a) + rfTerms(b))
	return ekSimplified(cx, a.Sub(b))
}

func ekMul(cx *ekCtx, a, b *RationalFunc) *RationalFunc {
	cx.charge(rfTerms(a) * rfTerms(b))
	return ekSimplified(cx, a.Mul(b))
}
func ekNeg(a *RationalFunc) *RationalFunc     { return a.Neg() }
func ekEq(cx *ekCtx, a, b *RationalFunc) bool { return ekSub(cx, a, b).IsZero() }

// ekInv returns 1/a, declining on zero.
func ekInv(cx *ekCtx, a *RationalFunc) (*RationalFunc, error) {
	if a.IsZero() {
		return nil, errEllipticDecline
	}
	cx.charge(rfTerms(a))
	if cx.tower != nil {
		return cx.twReduce(cx.tower.top(), a.Inv()), nil
	}
	return a.Inv().Simplify(), nil
}

// ekPoly is a polynomial in w over K, coefficients in ascending order, no zero leading coefficient.
type ekPoly []*RationalFunc

func (p ekPoly) trim() ekPoly {
	n := len(p)
	for n > 0 && p[n-1].IsZero() {
		n--
	}
	return p[:n]
}

func (p ekPoly) deg() int { return len(p.trim()) - 1 }

func ekpConst(c *RationalFunc) ekPoly { return ekPoly{c}.trim() }
func ekpW() ekPoly                    { return ekPoly{ekConst(0), ekConst(1)} }

func ekpAdd(cx *ekCtx, a, b ekPoly) ekPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(ekPoly, n)
	for i := range out {
		c := ekConst(0)
		if i < len(a) {
			c = ekAdd(cx, c, a[i])
		}
		if i < len(b) {
			c = ekAdd(cx, c, b[i])
		}
		out[i] = c
	}
	return out.trim()
}

func ekpScale(cx *ekCtx, a ekPoly, c *RationalFunc) ekPoly {
	out := make(ekPoly, len(a))
	for i, x := range a {
		out[i] = ekMul(cx, x, c)
	}
	return out.trim()
}

func ekpNeg(a ekPoly) ekPoly {
	out := make(ekPoly, len(a))
	for i, c := range a {
		out[i] = c.Neg()
	}
	return out
}

func ekpSub(cx *ekCtx, a, b ekPoly) ekPoly { return ekpAdd(cx, a, ekpNeg(b)) }

func ekpMul(cx *ekCtx, a, b ekPoly) ekPoly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(ekPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = ekConst(0)
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j] = ekAdd(cx, out[i+j], ekMul(cx, x, y))
		}
	}
	return out.trim()
}

func ekpDeriv(cx *ekCtx, a ekPoly) ekPoly {
	if len(a) <= 1 {
		return nil
	}
	out := make(ekPoly, len(a)-1)
	for i := 1; i < len(a); i++ {
		out[i-1] = ekMul(cx, a[i], ekConst(int64(i)))
	}
	return out.trim()
}

// ekpEval evaluates at a point of K.
func ekpEval(cx *ekCtx, a ekPoly, x *RationalFunc) *RationalFunc {
	acc := ekConst(0)
	for i := len(a) - 1; i >= 0; i-- {
		acc = ekAdd(cx, ekMul(cx, acc, x), a[i])
	}
	return acc
}

// ekpDivMod divides a by b over K: a = q b + r.
func ekpDivMod(cx *ekCtx, a, b ekPoly) (q, r ekPoly, err error) {
	b = b.trim()
	if len(b) == 0 {
		return nil, nil, errEllipticDecline
	}
	lead, err := ekInv(cx, b[len(b)-1])
	if err != nil {
		return nil, nil, err
	}
	r = append(ekPoly(nil), a.trim()...)
	if len(r) < len(b) {
		return nil, r, nil
	}
	q = make(ekPoly, len(r)-len(b)+1)
	for i := range q {
		q[i] = ekConst(0)
	}
	for len(r) >= len(b) {
		shift := len(r) - len(b)
		c := ekMul(cx, r[len(r)-1], lead)
		q[shift] = c
		for j, bc := range b {
			r[shift+j] = ekSub(cx, r[shift+j], ekMul(cx, c, bc))
		}
		r = r.trim()
		if len(r) > 0 && len(r) == shift+len(b) { // leading term must have cancelled
			return nil, nil, errEllipticDecline
		}
	}
	return q.trim(), r, nil
}

func ekpMonic(cx *ekCtx, a ekPoly) (ekPoly, *RationalFunc, error) {
	a = a.trim()
	if len(a) == 0 {
		return nil, nil, errEllipticDecline
	}
	inv, err := ekInv(cx, a[len(a)-1])
	if err != nil {
		return nil, nil, err
	}
	return ekpScale(cx, a, inv), a[len(a)-1], nil
}

func ekpGCD(cx *ekCtx, a, b ekPoly) (ekPoly, error) {
	a, b = a.trim(), b.trim()
	for len(b) > 0 {
		_, r, err := ekpDivMod(cx, a, b)
		if err != nil {
			return nil, err
		}
		a, b = b, r
	}
	g, _, err := ekpMonic(cx, a)
	return g, err
}

// ekw is an element of K(w): Num/Den with Den monic and gcd(Num, Den) = 1.
type ekw struct{ num, den ekPoly }

func ekwNew(cx *ekCtx, num, den ekPoly) (ekw, error) {
	num, den = num.trim(), den.trim()
	if len(den) == 0 {
		return ekw{}, errEllipticDecline
	}
	if len(num) == 0 {
		return ekw{nil, ekPoly{ekConst(1)}}, nil
	}
	g, err := ekpGCD(cx, num, den)
	if err != nil {
		return ekw{}, err
	}
	if g.deg() > 0 {
		if num, _, err = ekpDivMod(cx, num, g); err != nil {
			return ekw{}, err
		}
		if den, _, err = ekpDivMod(cx, den, g); err != nil {
			return ekw{}, err
		}
	}
	monic, lead, err := ekpMonic(cx, den)
	if err != nil {
		return ekw{}, err
	}
	inv, err := ekInv(cx, lead)
	if err != nil {
		return ekw{}, err
	}
	return ekw{ekpScale(cx, num, inv), monic}, nil
}

func ekwFromK(c *RationalFunc) ekw { return ekw{ekpConst(c), ekPoly{ekConst(1)}} }
func ekwZero() ekw                 { return ekw{nil, ekPoly{ekConst(1)}} }
func ekwOne() ekw                  { return ekwFromK(ekConst(1)) }
func (a ekw) isZero() bool         { return len(a.num.trim()) == 0 }
func ekwPoly(p ekPoly) ekw         { return ekw{p.trim(), ekPoly{ekConst(1)}} }
func ekwAdd(cx *ekCtx, a, b ekw) (ekw, error) {
	return ekwNew(cx, ekpAdd(cx, ekpMul(cx, a.num, b.den), ekpMul(cx, b.num, a.den)), ekpMul(cx, a.den, b.den))
}
func ekwMul(cx *ekCtx, a, b ekw) (ekw, error) {
	return ekwNew(cx, ekpMul(cx, a.num, b.num), ekpMul(cx, a.den, b.den))
}
func ekwNeg(a ekw) ekw                        { return ekw{ekpNeg(a.num), a.den} }
func ekwSub(cx *ekCtx, a, b ekw) (ekw, error) { return ekwAdd(cx, a, ekwNeg(b)) }
func ekwInv(cx *ekCtx, a ekw) (ekw, error) {
	if a.isZero() {
		return ekw{}, errEllipticDecline
	}
	return ekwNew(cx, a.den, a.num)
}

// kwConstant returns the element of K when a does not involve w.
func (a ekw) constant(cx *ekCtx) (*RationalFunc, bool) {
	if a.isZero() {
		return ekConst(0), true
	}
	if a.num.deg() == 0 && a.den.deg() == 0 {
		return ekMul(cx, a.num[0], ekMustInv(cx, a.den[0])), true
	}
	return nil, false
}

func ekMustInv(cx *ekCtx, c *RationalFunc) *RationalFunc {
	inv, err := ekInv(cx, c)
	if err != nil {
		panic(errEllipticDecline)
	}
	return inv
}

func ekwEq(cx *ekCtx, a, b ekw) bool {
	d, err := ekwSub(cx, a, b)
	return err == nil && d.isZero()
}

// ---- K <-> AST ----

// ekFromAST reads a variable-free rational expression of the parameters.
func ekFromAST(cx *ekCtx, e ast.Expr, variable string) (*RationalFunc, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return NewRationalConst(new(big.Rat).Set(n.Value)), nil
	case *ast.Symbol:
		if n.Name == variable {
			return nil, errEllipticDecline
		}
		return NewRationalFunc(NewPolyVar(n.Name), newPolyOneDetached()), nil
	case *ast.UnaryExpr:
		v, err := ekFromAST(cx, n.Expr, variable)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			return ekNeg(v), nil
		}
		return v, nil
	case *ast.BinaryExpr:
		l, err := ekFromAST(cx, n.Left, variable)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.BinaryPow {
			k, ok := sfbpSmallInteger(n.Right)
			if !ok || k > 24 || k < -24 {
				return nil, errEllipticDecline
			}
			return ekPowInt(cx, l, int(k))
		}
		r, err := ekFromAST(cx, n.Right, variable)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return ekAdd(cx, l, r), nil
		case ast.BinarySub:
			return ekSub(cx, l, r), nil
		case ast.BinaryMul:
			return ekMul(cx, l, r), nil
		case ast.BinaryDiv:
			inv, err := ekInv(cx, r)
			if err != nil {
				return nil, err
			}
			return ekMul(cx, l, inv), nil
		}
	}
	return nil, errEllipticDecline
}

func ekPowInt(cx *ekCtx, a *RationalFunc, n int) (*RationalFunc, error) {
	if n < 0 {
		inv, err := ekInv(cx, a)
		if err != nil {
			return nil, err
		}
		a, n = inv, -n
	}
	out := ekConst(1)
	for i := 0; i < n; i++ {
		out = ekMul(cx, out, a)
	}
	return out, nil
}

// ekSigmaName is the K-variable standing for 1/sqrt(2) in the shifted mode; "!" sorts before every
// identifier, so it is always the main variable of a PolyMV and CollectByVar sees its powers. Its
// relation, sigma^2 = 1/2, is the one generator of ekSigmaTower, which the shifted mode installs in its
// ekCtx: every element is then kept in the normal form a + b sigma with a, b in Q(parameters)
// (Ferratica-5mr76). ekSplitSigma applies the same relation when an element is written out,
// and also serves elements that are not in normal form.
const ekSigmaName = "!s"

func ekSigma() *RationalFunc { return NewRationalFunc(NewPolyVar(ekSigmaName), newPolyOneDetached()) }

// ekSigmaTower is the tower Q(parameters)[sigma]/(sigma^2 - 1/2) of the shifted mode. It is a field: 2 is
// not a square in Q(parameters), so sigma^2 - 1/2 is irreducible (Lang, Algebra, V Sect. 1). Before this
// tower sigma was a free indeterminate, a constant algebraic over Q modelled as transcendental: elements
// that are a + b sigma were carried as fractions of sigma-degree up to 32, and one evaluation of a
// radicand quadratic in tan^2 cost 19.5 s in the multivariate gcd before declining
// (HANG_INVESTIGATION_20261126.md).
func ekSigmaTower() *ekTower {
	half := NewRationalConst(big.NewRat(-1, 2))
	return &ekTower{gens: []ekTowerGen{{name: ekSigmaName, m: []*RationalFunc{half, ekConst(0), ekConst(1)}}}}
}

// ekSplitPoly writes p as A + B sigma with A, B free of sigma.
func ekSplitPoly(p *PolyMV) (*PolyMV, *PolyMV) {
	a, b := NewPolyZero(), NewPolyZero()
	for _, t := range p.CollectByVar(ekSigmaName) {
		scale := new(big.Rat).SetInt64(1)
		for i := 0; i < t.Power/2; i++ {
			scale.Mul(scale, big.NewRat(1, 2))
		}
		c := t.Coeff.Mul(NewPolyConst(scale))
		if t.Power%2 == 0 {
			a = a.Add(c)
		} else {
			b = b.Add(c)
		}
	}
	return a, b
}

// ekSplitSigma writes c = a + b sigma with a, b free of sigma (sigma^2 = 1/2).
func ekSplitSigma(c *RationalFunc) (*RationalFunc, *RationalFunc) {
	if c.IsZero() || !strings.Contains(c.String(), ekSigmaName) {
		return c, ekConst(0)
	}
	an, bn := ekSplitPoly(c.Num)
	ad, bd := ekSplitPoly(c.Den)
	half := NewPolyConst(big.NewRat(1, 2))
	norm := ad.Mul(ad).Sub(bd.Mul(bd).Mul(half))
	if norm.IsZero() {
		panic(errEllipticDecline)
	}
	numA := an.Mul(ad).Sub(bn.Mul(bd).Mul(half))
	numB := bn.Mul(ad).Sub(an.Mul(bd))
	return NewRationalFunc(numA, norm).Simplify(), NewRationalFunc(numB, norm).Simplify()
}

// reduceSigma applies sigma^2 = 1/2 when the result is free of sigma, otherwise keeps c.
func (ev *ellipticEval) reduceSigma(c *RationalFunc) *RationalFunc {
	a, b := ekSplitSigma(c)
	if b.IsZero() {
		return a
	}
	return c
}

// ekToAST writes an element of K as an expression (sigma = sqrt(2)/2).
func ekToAST(c *RationalFunc) (ast.Expr, error) {
	if c.IsZero() {
		return sfbpZero(), nil
	}
	a, b := ekSplitSigma(c)
	parse := func(r *RationalFunc) (ast.Expr, error) {
		e, ok := sfbpParse(r.String())
		if !ok {
			return nil, errEllipticDecline
		}
		return e, nil
	}
	ea, err := parse(a)
	if err != nil || b.IsZero() {
		return ea, err
	}
	eb, err := parse(b)
	if err != nil {
		return nil, err
	}
	sq := ast.NewDiv(ast.NewCall("sqrt", ast.NewInteger(big.NewInt(2))), ast.NewInteger(big.NewInt(2)))
	if a.IsZero() {
		return ast.NewMul(eb, sq), nil
	}
	return ast.NewAdd(ea, ast.NewMul(eb, sq)), nil
}

// ekpToAST writes a polynomial in w, with w replaced by wExpr.
func ekpToAST(p ekPoly, wExpr ast.Expr) (ast.Expr, error) {
	var out ast.Expr = sfbpZero()
	started := false
	for i := len(p) - 1; i >= 0; i-- {
		if !started {
			if p[i].IsZero() {
				continue
			}
			started = true
			c, err := ekToAST(p[i])
			if err != nil {
				return nil, err
			}
			out = c
			continue
		}
		c, err := ekToAST(p[i])
		if err != nil {
			return nil, err
		}
		out = ast.NewAdd(ast.NewMul(cloneExprAST(out), cloneExprAST(wExpr)), c)
	}
	return out, nil
}

func ekwToAST(cx *ekCtx, a ekw, wExpr ast.Expr) (ast.Expr, error) {
	n, err := ekpToAST(a.num, wExpr)
	if err != nil {
		return nil, err
	}
	if len(a.den) == 1 && ekEq(cx, a.den[0], ekConst(1)) {
		return n, nil
	}
	d, err := ekpToAST(a.den, wExpr)
	if err != nil {
		return nil, err
	}
	return ast.NewDiv(n, d), nil
}

// ---- linear algebra over K ----

// ekSolve solves A x = b over K by Gauss-Jordan elimination. Free unknowns are set to 0. ok is false
// when the system is inconsistent.
func ekSolve(cx *ekCtx, A [][]*RationalFunc, b []*RationalFunc) ([]*RationalFunc, bool, error) {
	rows, cols := len(A), 0
	if rows > 0 {
		cols = len(A[0])
	}
	M := make([][]*RationalFunc, rows)
	for i := range M {
		M[i] = append(append([]*RationalFunc(nil), A[i]...), b[i])
	}
	pivotCol := make([]int, 0, cols)
	r := 0
	for c := 0; c < cols && r < rows; c++ {
		p := -1
		for i := r; i < rows; i++ {
			if !M[i][c].IsZero() {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		M[r], M[p] = M[p], M[r]
		inv, err := ekInv(cx, M[r][c])
		if err != nil {
			return nil, false, err
		}
		for j := c; j <= cols; j++ {
			M[r][j] = ekMul(cx, M[r][j], inv)
		}
		for i := r + 1; i < rows; i++ {
			if M[i][c].IsZero() {
				continue
			}
			f := M[i][c]
			for j := c; j <= cols; j++ {
				M[i][j] = ekSub(cx, M[i][j], ekMul(cx, f, M[r][j]))
			}
		}
		pivotCol = append(pivotCol, c)
		r++
	}
	for i := r; i < rows; i++ {
		if !M[i][cols].IsZero() {
			return nil, false, nil
		}
	}
	// Back-substitution (forward elimination only: half the field operations of Gauss-Jordan); free
	// unknowns are 0, the pivot rows are normalised to a leading 1.
	x := make([]*RationalFunc, cols)
	for i := range x {
		x[i] = ekConst(0)
	}
	for k := len(pivotCol) - 1; k >= 0; k-- {
		c := pivotCol[k]
		v := M[k][cols]
		for _, c2 := range pivotCol[k+1:] {
			if !M[k][c2].IsZero() && !x[c2].IsZero() {
				v = ekSub(cx, v, ekMul(cx, M[k][c2], x[c2]))
			}
		}
		x[c] = v
	}
	return x, true, nil
}
