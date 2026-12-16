package polynomial

// Trigonometric integrands with TWO square roots of linear forms in sin u, reduced to Legendre's incomplete
// elliptic integrals F, E, Pi (RUBI 4.1.2 / 4.1.3, round 3 family H). Post-failure route, outermost request only.
//
// CLASS. f = R(t) * sqrt(x1(t)) * sqrt(x2(t)), t = sin u, u = p*x + q, R rational in t with parameters in its
// coefficients, x1, x2 linear in t with four distinct branch points (the roots e1, e2 of x1, x2, and +-1).
// Even powers of cos, sec, tan, cot, csc are rewritten into sin first; an odd power of cos u is not in the
// class. The degenerate second radical sqrt(g*sin u) is x2 = g*t, root 0.
//
// MATHEMATICS (NIST Handbook chapter 19: Legendre forms 19.2.4, 19.2.5, 19.2.7 and the reduction 19.29 of an
// integral on the quartic y^2 = (1-t^2) x1(t) x2(t); the Mobius map below is derived here and checked by
// the tests against numerical quadrature).
//  1. du = dt/cos u and I du = G(t) dt/yloc with G = R x1 x2 and yloc = sqrt(x1) sqrt(x2) cos u: the cos u of
//     du cancels exactly, yloc has the square Q(t) = (1-t^2) x1 x2.
//  2. The Mobius map w = (t-e0)(1-einf)/((t-einf)(1-e0)) sends e0 -> 0, 1 -> 1, -1 -> 1/m, einf -> infinity:
//        m = (1+einf)(1-e0)/((1+e0)(1-einf)),  t = (alpha einf w - beta e0)/(alpha w - beta),
//        alpha = 1-e0, beta = 1-einf,  dt = alpha beta (e0-einf)/(alpha w - beta)^2 dw.
//     With the four branch points e0, 1, -1, einf and lc = lc(x1) lc(x2):
//        Q(t) (the quartic, lc times prod (t-e_i)) = Yw^2 (t-einf)^4/kappa with Yw^2 := w (1-w)(1-m w), kappa in K.
//  3. Put rho(t) = (t-einf)^2 and E = Yw rho/yloc. Then Q = Yw^2 rho^2/kappa, E^2 = kappa is constant, so E is
//     locally constant, and with g(w) = G(T(w)) T'(w)/rho(T(w)) = -alpha G(T(w))/(beta (einf-e0)):
//        I = (1/p) G t'/yloc = (E/p) g(w) w'/Yw,    w'/Yw = 2 dphi/Delta,
//     sin phi = sqrt(w), Delta = sqrt(1 - m w), dphi = dw/(2 sqrt(w) sqrt(1-w)).
//     So int I dx = (2E/p) int g(w)/Delta dphi: the SAME reduction as integrate_trig_elliptic_reduce.go
//     (Hermite-type reduction h, F 19.2.4, E 19.2.5, Pi 19.2.7, poles of g at other places).
//  4. The answer is (2/p) (Yw rho/yloc) [ sqrt(w) sqrt(1-w) Delta h(w) + cF F(phi|m) + cE E(phi|m) + sum Pi ].
//     Its derivative equals the integrand POINTWISE: E is the ratio of the user's principal radicals to
//     principal radicals of w and is never rewritten, so no further branch bookkeeping is needed beyond the
//     evaluators' derivative rules. The VALUE of the answer can jump at the turning points sin u = +-1 of t
//     (phi = arcsin(sqrt(w)) folds there while E changes sign), the same piecewise validity as RUBI's answers.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides. A decline is
// "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tworadData is the decomposition of the integrand: f(t) sqrt(x1) sqrt(x2) with x_i linear in t.
type tworadData struct {
	cx       *ekCtx
	f        ekw // R(t) including the integer powers of x1, x2
	x1, x2   ekPoly
	base1    ast.Expr
	base2    ast.Expr
	arg      ast.Expr
	pAST     ast.Expr
	variable string
	e0, einf *RationalFunc // the branch points sent to w = 0 and w = infinity
	e1, e2   *RationalFunc // the branch points sent to w = 1 and w = 1/m
	kept     string        // "sin" (t = sin u) or "cos" (t = cos u)
}

// tworadRewriteEven rewrites even powers of cos, sec, tan, cot, csc into sin.
func tworadRewriteEven(e ast.Expr) ast.Expr { return tworadRewriteEvenInto(e, "sin") }

// tworadRewriteEvenInto rewrites even powers of the trig functions other than kept ("sin" or "cos") and its
// reciprocal into kept: cos^2 = 1 - sin^2, and for kept = cos the mirror sin^2 = 1 - cos^2.
func tworadRewriteEvenInto(e ast.Expr, kept string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if call, ok := n.Left.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 {
				if k, okK := sfbpSmallInteger(n.Right); okK && k%2 == 0 && k != 0 {
					if repl, okR := tworadEvenPower(call, int(k), kept); okR {
						return repl
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: tworadRewriteEvenInto(n.Left, kept), Right: tworadRewriteEvenInto(n.Right, kept)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: tworadRewriteEvenInto(n.Expr, kept)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = tworadRewriteEvenInto(a, kept)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// tworadEvenPower is name(u)^k, k even, as a rational function of kept(u) ("sin" or "cos"). For kept = cos
// the roles of sin/cos, csc/sec and tan/cot are exchanged (sin^2 = 1 - cos^2, tan^2 = (1-cos^2)/cos^2).
func tworadEvenPower(call *ast.CallExpr, k int, kept string) (ast.Expr, bool) {
	name := strings.ToLower(call.Callee.Name)
	if kept == "cos" {
		name = map[string]string{"sin": "cos", "cos": "sin", "csc": "sec", "sec": "csc", "tan": "cot", "cot": "tan"}[name]
	}
	s := ast.NewCall(kept, cloneExprAST(call.Args[0]))
	two := ast.NewInteger(big.NewInt(2))
	half := func(n int) ast.Expr { return ast.NewInteger(big.NewInt(int64(n / 2))) }
	c2 := ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(s), cloneExprAST(two)))
	s2 := ast.NewPower(cloneExprAST(s), cloneExprAST(two))
	switch name {
	case "cos":
		return ast.NewPower(c2, half(k)), true
	case "sec":
		return ast.NewPower(c2, half(-k)), true
	case "tan":
		return ast.NewPower(ast.NewDiv(s2, c2), half(k)), true
	case "cot":
		return ast.NewPower(ast.NewDiv(c2, s2), half(k)), true
	case "csc":
		return ast.NewPower(s2, half(-k)), true
	}
	return nil, false
}

// tworadDecompose evaluates the integrand in K(t), t = kept(u), with exactly two odd radical atoms linear in t.
func tworadDecompose(cx *ekCtx, expr ast.Expr, variable, kept string) (*tworadData, error) {
	ev := &ellipticEval{cx: cx, variable: variable, mode: ellipticModeT, tCos: kept == "cos"}
	val, err := ev.eval(expr)
	if err != nil {
		return nil, err
	}
	if ev.arg == nil || len(ev.atoms) < 2 || !val.a[1].isZero() || !val.a[2].isZero() || !val.a[3].isZero() {
		return nil, errEllipticDecline
	}
	// The odd atoms decide (exactly two, each linear in t) before the integer powers are formed
	// (ellipticEval.radical).
	var odd []ellipticAtom
	for i, at := range ev.atoms {
		if m := val.rad[i]; ((m%2)+2)%2 == 1 {
			odd = append(odd, at)
		}
	}
	if len(odd) != 2 {
		return nil, errEllipticDecline
	}
	x1, ok1 := odd[0].x.linearOf(cx)
	x2, ok2 := odd[1].x.linearOf(cx)
	if !ok1 || !ok2 {
		return nil, errEllipticDecline
	}
	f := val.a[0]
	for i, at := range ev.atoms {
		m := val.rad[i]
		par := ((m % 2) + 2) % 2
		if m == par {
			continue
		}
		pw, err := algPow(cx, at.x, (m-par)/2)
		if err != nil {
			return nil, err
		}
		if f, err = ekwMul(cx, f, pw[0]); err != nil {
			return nil, err
		}
	}
	pAST, ok := sfbpParse(computeDerivative(ev.arg, variable))
	if !ok || containsVariable(pAST, variable) {
		return nil, errEllipticDecline
	}
	return &tworadData{cx: cx, f: f, x1: x1, x2: x2, base1: odd[0].base, base2: odd[1].base, arg: ev.arg, pAST: pAST, variable: variable, kept: kept}, nil
}

// tworadRoot returns the root -x[0]/x[1] of a linear polynomial.
func tworadRoot(cx *ekCtx, x ekPoly) (*RationalFunc, error) {
	inv, err := ekInv(cx, x[1])
	if err != nil {
		return nil, err
	}
	return ekNeg(ekMul(cx, x[0], inv)), nil
}

// tworadCompose evaluates f(P/Q) for linear P, Q: the numerator and denominator homogenised to the same
// degree in (P, Q), so that the common power of Q cancels.
func tworadCompose(cx *ekCtx, f ekw, P, Q ekPoly) (ekw, error) {
	nd := f.num.deg()
	if d := f.den.deg(); d > nd {
		nd = d
	}
	if nd < 0 {
		nd = 0
	}
	pw := []ekPoly{{ekConst(1)}}
	qw := []ekPoly{{ekConst(1)}}
	for i := 1; i <= nd; i++ {
		pw = append(pw, ekpMul(cx, pw[i-1], P))
		qw = append(qw, ekpMul(cx, qw[i-1], Q))
	}
	hom := func(c ekPoly) ekPoly {
		var acc ekPoly
		for k, ck := range c {
			acc = ekpAdd(cx, acc, ekpScale(cx, ekpMul(cx, pw[k], qw[nd-k]), ck))
		}
		return acc
	}
	return ekwNew(cx, hom(f.num), hom(f.den))
}

// mobius returns m, alpha, beta of step 2 for the branch points e0, e1, e2, einf sent to 0, 1, 1/m, infinity:
// alpha = e1 - e0, beta = e1 - einf, m = (e2 - einf) alpha / ((e2 - e0) beta).
func (d *tworadData) mobius() (m, alpha, beta *RationalFunc, err error) {
	cx := d.cx
	alpha, beta = ekSub(cx, d.e1, d.e0), ekSub(cx, d.e1, d.einf)
	num := ekMul(cx, ekSub(cx, d.e2, d.einf), alpha)
	den := ekMul(cx, ekSub(cx, d.e2, d.e0), beta)
	denInv, err := ekInv(cx, den)
	if err != nil {
		return nil, nil, nil, err
	}
	return ekMul(cx, num, denInv), alpha, beta, nil
}

// gOfW is g(w) = G(T(w)) T'(w)/rho(T(w)) of step 3: T = P/Q, rho(T) = beta^2 (einf-e0)^2/Q^2 and
// T' = alpha beta (e0-einf)/Q^2, so T'/rho is the constant -alpha/(beta (einf-e0)).
func (d *tworadData) gOfW(alpha, beta *RationalFunc) (ekw, error) {
	cx := d.cx
	G, err := ekwMul(cx, d.f, ekwPoly(ekpMul(cx, d.x1, d.x2)))
	if err != nil {
		return ekw{}, err
	}
	P := ekPoly{ekNeg(ekMul(cx, beta, d.e0)), ekMul(cx, alpha, d.einf)}
	Q := ekPoly{ekNeg(beta), alpha}
	comp, err := tworadCompose(cx, G, P, Q)
	if err != nil {
		return ekw{}, err
	}
	diff := ekSub(cx, d.einf, d.e0)
	den := ekMul(cx, beta, diff)
	denInv, err := ekInv(cx, den)
	if err != nil {
		return ekw{}, err
	}
	c0 := ekNeg(ekMul(cx, alpha, denInv))
	return ekwNew(cx, ekpScale(cx, comp.num, c0), comp.den)
}

// parts assembles the ellipticParts of the answer (step 4); answer() of integrate_trig_elliptic_answer.go
// does the reduction and the write-back.
func (d *tworadData) parts(m, alpha, beta *RationalFunc) (*ellipticParts, error) {
	cx := d.cx
	g, err := d.gOfW(alpha, beta)
	if err != nil {
		return nil, err
	}
	invDen, err := ekwInv(cx, ekwPoly(ekPoly{ekConst(1), ekNeg(m)}))
	if err != nil {
		return nil, err
	}
	c0, err := ekwMul(cx, g, invDen)
	if err != nil {
		return nil, err
	}
	F := algZero()
	F[0] = c0
	k := make([]ast.Expr, 5)
	for i, c := range []*RationalFunc{d.e0, d.einf, alpha, beta, m} {
		if k[i], err = ekToAST(c); err != nil {
			return nil, err
		}
	}
	e0A, einfA, alphaA, betaA, mA := k[0], k[1], k[2], k[3], k[4]
	companion := "cos"
	if d.kept == "cos" {
		companion = "sin"
	}
	t := ast.NewCall(d.kept, cloneExprAST(d.arg))
	wA := ast.NewDiv(
		ast.NewMul(cloneExprAST(betaA), ast.NewSub(cloneExprAST(t), cloneExprAST(e0A))),
		ast.NewMul(cloneExprAST(alphaA), ast.NewSub(cloneExprAST(t), cloneExprAST(einfA))))
	oneMinusW := ast.NewSub(sfbpOne(), cloneExprAST(wA))
	oneMinusMW := ast.NewSub(sfbpOne(), ast.NewMul(cloneExprAST(mA), cloneExprAST(wA)))
	sqrtW := ast.NewCall("sqrt", cloneExprAST(wA))
	sqrtOneMinusW := ast.NewCall("sqrt", cloneExprAST(oneMinusW))
	yw := ast.NewMul(ast.NewMul(cloneExprAST(sqrtW), cloneExprAST(sqrtOneMinusW)), ast.NewCall("sqrt", cloneExprAST(oneMinusMW)))
	yloc := ast.NewMul(ast.NewMul(ast.NewCall("sqrt", cloneExprAST(d.base1)), ast.NewCall("sqrt", cloneExprAST(d.base2))),
		ast.NewCall(companion, cloneExprAST(d.arg)))
	two := ast.NewInteger(big.NewInt(2))
	// t = sin u: du = dt/cos u. t = cos u: du = -dt/sin u, the same reduction with yloc carrying sin u and
	// the opposite sign.
	jac := ast.Expr(ast.NewDiv(cloneExprAST(two), cloneExprAST(d.pAST)))
	if d.kept == "cos" {
		jac = negateExprAST(jac)
	}
	rho := ast.NewPower(ast.NewSub(cloneExprAST(t), cloneExprAST(einfA)), cloneExprAST(two))
	return &ellipticParts{
		cx: cx, mode: ellipticModeT, F: F, t0: ekConst(1), m: m,
		TAST:     cloneExprAST(oneMinusMW),
		lc:       ast.NewDiv(ast.NewMul(yw, rho), yloc),
		arg:      d.arg,
		wExpr:    wA,
		phi:      ast.NewCall("arcsin", cloneExprAST(sqrtW)),
		jac:      jac,
		basis:    [4]ast.Expr{nil, nil, nil, ast.NewMul(cloneExprAST(sqrtW), cloneExprAST(sqrtOneMinusW))},
		variable: d.variable,
	}, nil
}

// tworadStandIn is the K element and AST standing for the root r of a radical's base: a rational constant
// stays as it is, any other root becomes a fresh symbol (substituted back in the finished answer), so that the
// exact reduction runs over Q(r1, r2, other parameters) instead of Q(all parameters).
func tworadStandIn(r *RationalFunc, name string) (*RationalFunc, ast.Expr, error) {
	if r.IsConstant() {
		a, err := ekToAST(r)
		return r, a, err
	}
	return NewRationalFunc(NewPolyVar(name), newPolyOneDetached()), ast.NewVar(name), nil
}

// tworadExponents returns the rational exponent of each base (by sfbpKey) in a product of powers; ok=false
// when a base occurs in any other way (inside a sum or a function).
func tworadExponents(e ast.Expr, keys [2]string) (exps [2]*big.Rat, ok bool) {
	zero := func() [2]*big.Rat { return [2]*big.Rat{new(big.Rat), new(big.Rat)} }
	k := sfbpKey(e)
	for i := range keys {
		if k == keys[i] {
			out := zero()
			out[i].SetInt64(1)
			return out, true
		}
	}
	if !sfbpContainsKey(e, keys[0]) && !sfbpContainsKey(e, keys[1]) {
		return zero(), true
	}
	scale := func(v [2]*big.Rat, r *big.Rat) [2]*big.Rat {
		return [2]*big.Rat{new(big.Rat).Mul(v[0], r), new(big.Rat).Mul(v[1], r)}
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return tworadExponents(n.Expr, keys)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			v, ok := tworadExponents(n.Args[0], keys)
			return scale(v, big.NewRat(1, 2)), ok
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			r, okR := ratOfExpr(n.Right)
			v, okV := tworadExponents(n.Left, keys)
			if !okR || !okV {
				return zero(), false
			}
			return scale(v, r), true
		}
		l, okL := tworadExponents(n.Left, keys)
		r, okR := tworadExponents(n.Right, keys)
		if !okL || !okR {
			return zero(), false
		}
		switch n.Op {
		case ast.BinaryMul:
			return [2]*big.Rat{new(big.Rat).Add(l[0], r[0]), new(big.Rat).Add(l[1], r[1])}, true
		case ast.BinaryDiv:
			return [2]*big.Rat{new(big.Rat).Sub(l[0], r[0]), new(big.Rat).Sub(l[1], r[1])}, true
		}
	}
	return zero(), false
}

// tworadReplaceBases replaces every subtree with key keys[i] by (kept(u) - root_i).
func tworadReplaceBases(e ast.Expr, keys [2]string, arg ast.Expr, roots [2]ast.Expr, kept string) ast.Expr {
	k := sfbpKey(e)
	for i := range keys {
		if k == keys[i] {
			return ast.NewSub(ast.NewCall(kept, cloneExprAST(arg)), cloneExprAST(roots[i]))
		}
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: tworadReplaceBases(n.Left, keys, arg, roots, kept), Right: tworadReplaceBases(n.Right, keys, arg, roots, kept)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: tworadReplaceBases(n.Expr, keys, arg, roots, kept)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = tworadReplaceBases(a, keys, arg, roots, kept)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// tworadAssignments is the number of assignments of the four branch points to (0, 1, 1/m, infinity) tried, in
// order of preference.
const tworadAssignments = 4

// tworadAssignment returns the branch points (e0, e1, e2, einf) of assignment i for the roots r1, r2: those
// mapping (-1, 1) to (0, 1) first (w in (0, 1) on the whole stretch -1 < t < 1 when both roots are outside),
// then the roots in the places of the original derivation.
func tworadAssignment(i int, r1, r2 *RationalFunc) [4]*RationalFunc {
	one, minusOne := ekConst(1), ekConst(-1)
	switch i {
	case 0:
		return [4]*RationalFunc{minusOne, one, r1, r2}
	case 1:
		return [4]*RationalFunc{minusOne, one, r2, r1}
	case 2:
		return [4]*RationalFunc{r1, one, minusOne, r2}
	}
	return [4]*RationalFunc{r2, one, minusOne, r1}
}

// tworadAnswer returns the answer text for assignment `assignment` (see tworadAssignment).
//
// The reduction runs on the integrand with each radical base x_i = lambda_i (t - r_i) replaced by the monic
// t - r_i, the r_i being stand-in symbols: G = C G0 with C = prod lambda_i^(E_i + 1/2), E_i the total
// exponent of x_i in the integrand (the integer power of x_i in f is E_i - 1/2, and G = f x1 x2).
func tworadAnswer(expr ast.Expr, variable string, params []string, opts *IntegrateOptions, assignment int) (answer string, ok bool) {
	answer, ok, _ = tworadAnswerMetered(expr, variable, params, opts, assignment, "sin")
	return answer, ok
}

// tworadAnswerMetered is tworadAnswer that also reports whether the work limit of ekCtx ended the run: the
// other assignments cost about the same, so the caller stops there instead of paying the limit again.
func tworadAnswerMetered(expr ast.Expr, variable string, params []string, opts *IntegrateOptions, assignment int, kept string) (answer string, ok, exhausted bool) {
	var cx *ekCtx
	defer func() {
		if r := recover(); r != nil {
			exhausted = cx != nil && cx.limit > 0 && cx.work > cx.limit
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic-tworad panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	cx0 := newEkCtx()
	cx0.e1 = false
	orig, err := tworadDecompose(cx0, expr, variable, kept)
	if err != nil {
		return "", false, false
	}
	keys := [2]string{sfbpKey(orig.base1), sfbpKey(orig.base2)}
	if keys[0] == keys[1] {
		return "", false, false
	}
	var roots [2]*RationalFunc
	var lam [2]*RationalFunc
	for i, x := range []ekPoly{orig.x1, orig.x2} {
		r, err := tworadRoot(cx0, x)
		if err != nil {
			return "", false, false
		}
		roots[i], lam[i] = r, x[1]
	}
	for _, bad := range []*RationalFunc{ekConst(1), ekConst(-1)} {
		if ekEq(cx0, roots[0], bad) || ekEq(cx0, roots[1], bad) {
			return "", false, false
		}
	}
	if ekEq(cx0, roots[0], roots[1]) {
		return "", false, false
	}
	// The scale lambda_i^(E_i + 1/2) needs the exponent E_i only for a base that is not monic: a monic base
	// (cos u itself, the split of a + b*sec u) may also occur outside its radicals (1 - cos u^2), where
	// tworadExponents cannot read it, and its factor is 1 whatever E_i is.
	var scale ast.Expr = sfbpOne()
	for i := range keys {
		if ekEq(cx0, lam[i], ekConst(1)) {
			continue
		}
		only := [2]string{keys[i], "\x00tworad-no-base"}
		exps, okE := tworadExponents(expr, only)
		if !okE {
			return "", false, false
		}
		lamPow := new(big.Rat).Add(exps[0], big.NewRat(1, 2))
		if !lamPow.IsInt() || !lamPow.Num().IsInt64() {
			return "", false, false
		}
		la, err := ekToAST(lam[i])
		if err != nil {
			return "", false, false
		}
		scale = ast.NewMul(scale, ast.NewPower(la, ast.NewInteger(new(big.Int).Set(lamPow.Num()))))
	}
	// the stand-in roots; the swap exchanges which radical's root is e0 (w = 0)
	names := [2]string{"tworadR1", "tworadR2"}
	var kr [2]*RationalFunc
	var ar [2]ast.Expr
	rename := map[string]ast.Expr{}
	for i := range roots {
		var err error
		if kr[i], ar[i], err = tworadStandIn(roots[i], names[i]); err != nil {
			return "", false, false
		}
		if _, isSym := ar[i].(*ast.Symbol); isSym {
			ra, err := ekToAST(roots[i])
			if err != nil {
				return "", false, false
			}
			rename[names[i]] = ra
		}
	}
	cx = newEkCtx()
	cx.e1 = false
	d, err := tworadDecompose(cx, tworadReplaceBases(expr, keys, orig.arg, ar, kept), variable, kept)
	if err != nil {
		return "", false, false
	}
	d.base1, d.base2 = orig.base1, orig.base2
	pts := tworadAssignment(assignment, kr[0], kr[1])
	d.e0, d.e1, d.e2, d.einf = pts[0], pts[1], pts[2], pts[3]
	m, alpha, beta, err := d.mobius()
	if err != nil || m.IsZero() || ekEq(cx, m, ekConst(1)) {
		return "", false, false
	}
	parts, err := d.parts(m, alpha, beta)
	if err != nil {
		return "", false, false
	}
	parts.rename = rename
	parts.jac = ast.NewMul(parts.jac, scale)
	answer, err = parts.answer(params, opts)
	if err != nil {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-elliptic-tworad decline: %v\n", err)
		}
		return "", false, false
	}
	return answer, true, false
}

// tworadShape is a cheap necessary test: sin only (after the even rewrite) and at least two square roots.
func tworadShape(e ast.Expr, variable string) bool { return tworadShapeKept(e, variable, "sin") }

// tworadShapeKept is tworadShape for t = kept(u): kept and its reciprocal only, and at least two square roots.
func tworadShapeKept(e ast.Expr, variable, kept string) bool {
	recip := "csc"
	if kept == "cos" {
		recip = "sec"
	}
	radicals, trigOK, hasSin := 0, true, false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() && containsVariable(v.Left, variable) {
					radicals++
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil {
				name := strings.ToLower(v.Callee.Name)
				switch {
				case name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], variable):
					radicals++
				case name == kept:
					hasSin = true
				case name == recip:
				case isTrigName(name):
					trigOK = false
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return trigOK && hasSin && radicals >= 2
}

// trigEllipticTwoRadicalFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigEllipticTwoRadicalFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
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
	// A + B sec u + C sec(u)^2 beside the radicals: one reduction per term, fewer parameters each
	// (integrateByLinearTerms, integrate_trig_elliptic_radical_split.go); first when the coefficients are
	// symbols, whose extra parameters make the plain reduction run into its work limit.
	linearSplit := func() (*IntegrationOutcome, bool) {
		total, ok := integrateByLinearTerms(parsed, variable, func(term string) (string, bool) {
			out, okT := trigEllipticTwoRadicalFallbackOutcome(term, variable, nil, opts, nil)
			if !okT {
				return "", false
			}
			return out.Formatted, true
		})
		if !ok {
			return nil, false
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, total, variable)
		if !ver.Certifies() {
			return nil, false
		}
		return tworadOutcome(expr, variable, opts, user, total, ver, failed), true
	}
	linearFirst := linearTermsHaveSymbolicCoefficients(parsed, variable)
	if linearFirst {
		if out, ok := linearSplit(); ok {
			return out, true
		}
	}
	var fallback *tworadCandidate
	for _, kept := range []string{"sin", "cos"} {
		working := tworadRewriteEvenInto(cloneExprAST(parsed), kept)
		// (a + b sec u)^r is (a cos u + b)^r cos(u)^(-r) up to a locally constant unit (and csc for sin):
		// the split form has radicals linear in t; unit = original/split multiplies the answer.
		split, splitUnit, changed := tworadSplitReciprocalRadicals(working, variable, kept)
		var unit ast.Expr
		if changed {
			unit, working = splitUnit, split
			// A + B sec u + C sec(u)^2 = (A cos^2 + B cos + C) cos^-2 exactly (integer power): no rational function
			// of t left for the reducer's gcds (integrate_trig_elliptic_radical_split.go)
			if normalized, okN := normalizeTrigLaurentIntegerFactors(working, variable); okN {
				working = normalized
			}
			// cos(u)^(-1/2) twice (two split radicals) is cos(u)^(-1): one power per monomial
			if merged, mUnit := mergeTrigMonomialPowers(working, variable); mUnit != nil {
				unit, working = ast.NewMul(unit, mUnit), merged
			}
		}
		if !tworadShapeKept(working, variable, kept) {
			continue
		}
		for assignment := 0; assignment < tworadAssignments; assignment++ {
			answer, ok, exhausted := tworadAnswerMetered(working, variable, params, opts, assignment, kept)
			if exhausted {
				break
			}
			if !ok {
				continue
			}
			if unit != nil {
				ans, err := parseStandaloneExpr(answer)
				if err != nil || ans == nil {
					continue
				}
				answer = formatExpr(ast.NewMul(cloneExprAST(unit), ans))
			}
			ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
			if !ver.Certifies() {
				if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
					fmt.Fprintf(os.Stderr, "trig-elliptic-tworad not certified on %q (%s, assignment %d): %s (%s)\n", expr, kept, assignment, answer, ver.Details)
				}
				continue
			}
			// The derivative is exact pointwise by construction; the real-axis check can only be undecidable
			// (the evaluator declines the amplitude line Re phi = pi/2) or refute. A candidate that is real-axis
			// evaluable and agrees wins at once; one that disagrees is dropped; an undecidable one is kept as the
			// fallback while the next assignment is tried.
			okReal, why := lpRealAxisAccept(expr, answer, variable)
			if okReal {
				return tworadOutcome(expr, variable, opts, user, answer, ver, failed), true
			}
			if why == lpNoRealSample && fallback == nil {
				fallback = &tworadCandidate{answer, ver}
			}
		}
	}
	if fallback != nil {
		return tworadOutcome(expr, variable, opts, user, fallback.answer, fallback.ver, failed), true
	}
	if !linearFirst {
		if out, ok := linearSplit(); ok {
			return out, true
		}
	}
	return nil, false
}

type tworadCandidate struct {
	answer string
	ver    *VerificationResult
}

func tworadOutcome(expr, variable string, opts *IntegrateOptions, user Tracer, answer string, ver *VerificationResult, failed *IntegrationOutcome) *IntegrationOutcome {
	reason := "Mobius map of the quartic y^2 = (1-t^2) x1(t) x2(t), t = sin u, to Legendre form (NIST Handbook 19.2.4, 19.2.5, 19.2.7, 19.29), " +
		"reduced to F, E, Pi by the exact Legendre reduction over the parameter field; the locally constant ratio of the user's radicals to the " +
		"principal radicals of w is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-elliptic-two-radicals", "Trigonometric Elliptic Reduction, Two Radicals", reason)
}
