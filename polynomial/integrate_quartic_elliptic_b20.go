package polynomial

// A rational function times a square root of a QUARTIC polynomial of x, reduced to Legendre's incomplete
// elliptic integrals F, E, Pi (RUBI batch 20, Hearn line 280). Post-failure route, outermost request only.
//
// CLASS. integrand = sum of terms c * A(x) * B(x)^(k/2) (k odd, c free of x, A rational in x with coefficients in
// Q(params)) plus terms elementary by the pipeline, where B is a rational quartic with four distinct roots, each
// root of an irreducible factor of degree <= 3 (radicals: the quadratic formula, Cardano; integrate_quartic_
// elliptic_b20_roots.go). B^(k/2) = B^n / sqrt(B), n = (k+1)/2, so the term is G(x)/sqrt(B) with G = A B^n.
//
// MATHEMATICS. The Mobius reduction of integrate_trig_elliptic_tworad.go steps 2-4 (NIST Handbook 19.2.4, 19.2.5,
// 19.2.7, 19.29), here with x itself as the variable and four free roots e0, e1, e2, einf of B = lc prod (x - e_i):
//   w = beta (x - e0)/(alpha (x - einf)),  alpha = e1 - e0, beta = e1 - einf,  m = (e2-einf) alpha/((e2-e0) beta),
//   1 - w = (einf-e0)(x-e1)/(alpha (x-einf)),  1 - m w = (einf-e0)(x-e2)/((e2-e0)(x-einf)),
//   Yw^2 := w (1-w)(1-m w) = kappa (x-e0)(x-e1)(x-e2)/(x-einf)^3,  kappa = beta (einf-e0)^2/(alpha^2 (e2-e0)),
// so (x-einf)^4 Yw^2 = kappa prod(x-e_i) and, with rho = (x-einf)^2 and yloc = sqrt(B) the USER's radical,
// E = Yw rho/yloc has E^2 = kappa/lc: a constant, hence locally constant. G dx/yloc = E g(w) dw/Yw with
// g = G(T) T'/rho(T) = -alpha G(T)/(beta (einf - e0)), T = (alpha einf w - beta e0)/(alpha w - beta), and
// dw/Yw = 2 dphi/Delta (sin phi = sqrt(w), Delta = sqrt(1 - m w)): int G/yloc dx = 2 E int g(w)/Delta dphi, reduced
// by `ellipticReduce` / `ellipticParts.answer` of the one-radical engine (Hermite part, F, E, Pi at the other
// poles). The roots enter the exact arithmetic as stand-in symbols (rational roots stay rational), substituted back
// by `ellipticParts.rename` in the finished answer.
//
// ACCEPTANCE. verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides, then the real-axis
// check; a decline is "not handled", never a verdict. CLAUDE.md section 7: the stand-ins for the roots of one
// irreducible factor are treated as independent indeterminates (their algebraic relations are not used); the
// formulas are rational in them and specialise to the actual roots wherever no denominator vanishes, and the
// certificate refutes any failure. Batch 21 (integrate_quartic_elliptic_b21_*.go) tries FIRST the roots in a tower of
// algebraic constants (exact relations instead of independent stand-ins), which also covers irreducible quartic
// factors of D4 type, binomials and parametric biquadratics; cubics (root at infinity) and S4/A4 quartics (Cardano
// resolvent) are not handled.

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// qeWorkLimit is the monomial-operation limit of one assignment (ekCtx units; the one-radical engine allows 3000000). The slowest certified run measured, the Hearn quartic
// (x+1)(x^3-x^2+3x+1) alone, uses 8.4M (about 16 s on a loaded machine); 20M leaves 2.4x headroom and bounds a
// declining run to about 40 s loaded. CLAUDE.md
// section 7: a deterministic work guard, never a verdict: exhaustion declines the route.
const qeWorkLimit = 20000000

// qeTerm is one term c * A(x) * B^n / sqrt(B).
type qeTerm struct {
	c     ast.Expr // factor free of x, never nil
	a     ekw      // A(x)
	n     int
	bAST  ast.Expr
	bCoef []*big.Rat // nil when a coefficient involves a parameter
	bK    []*RationalFunc
}

func qeToEkw(cx *ekCtx, e ast.Expr, variable string) (ekw, error) {
	if !containsVariable(e, variable) {
		k, err := ekFromAST(cx, e, variable)
		if err != nil {
			return ekw{}, err
		}
		return ekwFromK(k), nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return ekwPoly(ekpW()), nil
	case *ast.UnaryExpr:
		v, err := qeToEkw(cx, n.Expr, variable)
		if err != nil {
			return ekw{}, err
		}
		if n.Op == ast.UnaryMinus {
			return ekwNeg(v), nil
		}
		return v, nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			k, ok := sfbpSmallInteger(n.Right)
			if !ok || k > 24 || k < -24 {
				return ekw{}, errEllipticDecline
			}
			return qeEkwPow(cx, n.Left, variable, int(k))
		}
		l, err := qeToEkw(cx, n.Left, variable)
		if err != nil {
			return ekw{}, err
		}
		r, err := qeToEkw(cx, n.Right, variable)
		if err != nil {
			return ekw{}, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return ekwAdd(cx, l, r)
		case ast.BinarySub:
			return ekwSub(cx, l, r)
		case ast.BinaryMul:
			return ekwMul(cx, l, r)
		case ast.BinaryDiv:
			inv, err := ekwInv(cx, r)
			if err != nil {
				return ekw{}, err
			}
			return ekwMul(cx, l, inv)
		}
	}
	return ekw{}, errEllipticDecline
}

func qeEkwPow(cx *ekCtx, base ast.Expr, variable string, k int) (ekw, error) {
	b, err := qeToEkw(cx, base, variable)
	if err != nil {
		return ekw{}, err
	}
	if k < 0 {
		if b, err = ekwInv(cx, b); err != nil {
			return ekw{}, err
		}
		k = -k
	}
	acc := ekwOne()
	for i := 0; i < k; i++ {
		if acc, err = ekwMul(cx, acc, b); err != nil {
			return ekw{}, err
		}
	}
	return acc, nil
}

// qeSplitPower reads base^r for a sqrt, a power with a rational exponent, or any other factor (exponent 1).
func qeSplitPower(f ast.Expr) (ast.Expr, *big.Rat) {
	switch n := f.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return n.Args[0], big.NewRat(1, 2)
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := ratOfExpr(n.Right); ok {
				return n.Left, r
			}
		}
	}
	return f, big.NewRat(1, 1)
}

// qeDecomposeTerm reads one additive term; radical=false when it has no half-integer power of a polynomial.
func qeDecomposeTerm(cx *ekCtx, term ast.Expr, variable string) (t *qeTerm, radical bool, err error) {
	nums, dens, sign := collectMulFactors(term)
	c := ast.Expr(ast.NewInteger(big.NewInt(int64(sign))))
	a := ekwOne()
	var bAST ast.Expr
	bKey := ""
	exp := new(big.Rat)
	handle := func(f ast.Expr, inverse bool) error {
		if !containsVariable(f, variable) {
			if inverse {
				c = ast.NewDiv(c, cloneExprAST(f))
			} else {
				c = ast.NewMul(c, cloneExprAST(f))
			}
			return nil
		}
		base, r := qeSplitPower(f)
		if inverse {
			r = new(big.Rat).Neg(r)
		}
		if r.IsInt() {
			if !r.Num().IsInt64() {
				return errEllipticDecline
			}
			p, err := qeEkwPow(cx, base, variable, int(r.Num().Int64()))
			if err != nil {
				return err
			}
			a, err = ekwMul(cx, a, p)
			return err
		}
		if r.Denom().Cmp(big.NewInt(2)) != 0 {
			return errEllipticDecline
		}
		k := sfbpKey(base)
		if bKey != "" && k != bKey {
			return errEllipticDecline
		}
		bKey, bAST = k, base
		exp.Add(exp, r)
		return nil
	}
	for _, f := range nums {
		if err := handle(f, false); err != nil {
			return nil, false, err
		}
	}
	for _, f := range dens {
		if err := handle(f, true); err != nil {
			return nil, false, err
		}
	}
	if bKey == "" || exp.Denom().Cmp(big.NewInt(2)) != 0 {
		return nil, false, nil
	}
	b, err := qeToEkw(cx, bAST, variable)
	if err != nil {
		return nil, true, err
	}
	if len(b.den.trim()) != 1 {
		return nil, true, errEllipticDecline
	}
	invDen, err := ekInv(cx, b.den[0])
	if err != nil {
		return nil, true, err
	}
	var coef []*big.Rat
	var coefK []*RationalFunc
	allRat := true
	for _, ck := range b.num.trim() {
		kk := ekMul(cx, ck, invDen)
		coefK = append(coefK, kk)
		r, ok := ratValueIfConstant(kk)
		if !ok {
			allRat = false
		}
		coef = append(coef, r)
	}
	if !allRat {
		coef = nil
	}
	if len(coefK) != 5 {
		return nil, true, errEllipticDecline
	}
	n := new(big.Rat).Add(exp, big.NewRat(1, 2))
	if !n.IsInt() || !n.Num().IsInt64() || n.Num().Int64() > 12 || n.Num().Int64() < -12 {
		return nil, true, errEllipticDecline
	}
	return &qeTerm{c: c, a: a, n: int(n.Num().Int64()), bAST: bAST, bCoef: coef, bK: coefK}, true, nil
}

// qeAssignment lists the assignments (e0, e1, e2, einf) of root indices tried, the rational roots first for einf.
func qeAssignments(roots []*RationalFunc) [][4]int {
	var out [][4]int
	order := []int{}
	rational := func(r *RationalFunc) bool { _, ok := ratValueIfConstant(r); return ok }
	for i, r := range roots {
		if rational(r) {
			order = append(order, i)
		}
	}
	for i, r := range roots {
		if !rational(r) {
			order = append(order, i)
		}
	}
	for _, inf := range order {
		var rest []int
		for i := range roots {
			if i != inf {
				rest = append(rest, i)
			}
		}
		for rot := 0; rot < 3; rot++ {
			out = append(out, [4]int{rest[rot%3], rest[(rot+1)%3], rest[(rot+2)%3], inf})
		}
	}
	return out
}

// qeStandIns returns the K elements and ASTs of the roots: a rational root stays, any other becomes the symbol
// qeR<i>, renamed to its radical expression in the finished answer.
func qeStandIns(roots []qeRoot) (k []*RationalFunc, rename map[string]ast.Expr, err error) {
	rename = map[string]ast.Expr{}
	for i, r := range roots {
		if r.rat != nil {
			k = append(k, NewRationalConst(new(big.Rat).Set(r.rat)))
			continue
		}
		name := fmt.Sprintf("qeR%d", i+1)
		k = append(k, NewRationalFunc(NewPolyVar(name), newPolyOneDetached()))
		e, perr := parseStandaloneExpr(r.text)
		if perr != nil || e == nil {
			return nil, nil, errEllipticDecline
		}
		rename[name] = e
	}
	return k, rename, nil
}

// qeGOfW is g(w) = -alpha G(T(w))/(beta (einf - e0)) for G = A lc^n Qm^n, Qm = prod (x - e_i). With T = x(w):
//
//	T - einf = beta (einf-e0)/(alpha w - beta),   T - e0 = alpha (einf-e0) w/(alpha w - beta),
//	T - e1 = alpha beta (1-w)/(alpha w - beta),    T - e2 = beta (e2-e0)(1-m w)/(alpha w - beta)
//
// (read off 1-w and 1-m w above), so Qm(T) = Cq w (1-w)(1-m w)/(alpha w - beta)^4 with
// Cq = alpha^2 beta^3 (einf-e0)^2 (e2-e0): the composition of the power Qm^n is closed-form and only A is composed
// with T by substitution (the quotient of two big products of root symbols would not reduce within the work limit).
func qeGOfW(cx *ekCtx, t *qeTerm, lc *RationalFunc, e [4]*RationalFunc, alpha, beta, m *RationalFunc) (ekw, error) {
	e0, e2, einf := e[0], e[2], e[3]
	diff := ekSub(cx, einf, e0)
	cq := ekMul(cx, ekMul(cx, ekMul(cx, alpha, alpha), ekMul(cx, beta, ekMul(cx, beta, beta))), ekMul(cx, ekMul(cx, diff, diff), ekSub(cx, e2, e0)))
	wPoly := ekPoly{ekConst(0), ekConst(1)}
	core := ekpMul(cx, ekpMul(cx, wPoly, ekPoly{ekConst(1), ekConst(-1)}), ekPoly{ekConst(1), ekNeg(m)})
	core = ekpScale(cx, core, cq)
	lin := ekPoly{ekNeg(beta), alpha}
	lin4 := ekpMul(cx, ekpMul(cx, lin, lin), ekpMul(cx, lin, lin))
	// core and lin4 are coprime by construction (alpha w - beta vanishes at none of w = 0, 1, 1/m: its values
	// there are -beta, einf - e0 and beta (einf-e0)/(e2-einf), all nonzero for distinct roots), so no gcd runs.
	n := t.n
	num, den := core, lin4
	if n < 0 {
		num, den = lin4, core
		n = -n
	}
	numN, denN := ekPoly{ekConst(1)}, ekPoly{ekConst(1)}
	for i := 0; i < n; i++ {
		numN, denN = ekpMul(cx, numN, num), ekpMul(cx, denN, den)
	}
	monic, lead, err := ekpMonic(cx, denN)
	if err != nil {
		return ekw{}, err
	}
	leadInv, err := ekInv(cx, lead)
	if err != nil {
		return ekw{}, err
	}
	pw := ekw{ekpScale(cx, numN, leadInv), monic}
	lcPow := ekConst(1)
	for i := 0; i < n; i++ {
		lcPow = ekMul(cx, lcPow, lc)
	}
	if t.n < 0 {
		if lcPow, err = ekInv(cx, lcPow); err != nil {
			return ekw{}, err
		}
	}
	P := ekPoly{ekNeg(ekMul(cx, beta, e0)), ekMul(cx, alpha, einf)}
	Q := ekPoly{ekNeg(beta), alpha}
	comp, err := tworadCompose(cx, t.a, P, Q)
	if err != nil {
		return ekw{}, err
	}
	G := pw
	if k, isConst := comp.constant(cx); isConst {
		// A is a constant: a scalar multiple keeps the (already coprime, monic) denominator.
		G = ekw{ekpScale(cx, pw.num, k), pw.den}
	} else if G, err = ekwMul(cx, comp, pw); err != nil {
		return ekw{}, err
	}
	bdInv, err := ekInv(cx, ekMul(cx, beta, diff))
	if err != nil {
		return ekw{}, err
	}
	scale := ekMul(cx, lcPow, ekNeg(ekMul(cx, alpha, bdInv)))
	return ekw{ekpScale(cx, G.num, scale), G.den}, nil
}

// qeParts builds the ellipticParts of the answer of one term for one assignment of the roots.
func qeParts(cx *ekCtx, t *qeTerm, variable string, k []*RationalFunc, idx [4]int, lc *RationalFunc, rename map[string]ast.Expr) (*ellipticParts, error) {
	e := [4]*RationalFunc{k[idx[0]], k[idx[1]], k[idx[2]], k[idx[3]]}
	alpha, beta := ekSub(cx, e[1], e[0]), ekSub(cx, e[1], e[3])
	num := ekMul(cx, ekSub(cx, e[2], e[3]), alpha)
	den := ekMul(cx, ekSub(cx, e[2], e[0]), beta)
	denInv, err := ekInv(cx, den)
	if err != nil {
		return nil, err
	}
	m := ekMul(cx, num, denInv)
	if m.IsZero() || ekEq(cx, m, ekConst(1)) {
		return nil, errEllipticDecline
	}
	g, err := qeGOfW(cx, t, lc, e, alpha, beta, m)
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
	var asts [5]ast.Expr
	for i, c := range []*RationalFunc{e[0], e[3], alpha, beta, m} {
		if asts[i], err = ekToAST(c); err != nil {
			return nil, err
		}
	}
	return qePartsAST(cx, t, variable, F, m, asts, rename), nil
}

func qePartsAST(cx *ekCtx, t *qeTerm, variable string, F talg, m *RationalFunc, a [5]ast.Expr, rename map[string]ast.Expr) *ellipticParts {
	e0A, einfA, alphaA, betaA, mA := a[0], a[1], a[2], a[3], a[4]
	x := ast.NewVar(variable)
	wA := ast.NewDiv(
		ast.NewMul(cloneExprAST(betaA), ast.NewSub(cloneExprAST(x), cloneExprAST(e0A))),
		ast.NewMul(cloneExprAST(alphaA), ast.NewSub(cloneExprAST(x), cloneExprAST(einfA))))
	oneMinusMW := ast.NewSub(sfbpOne(), ast.NewMul(cloneExprAST(mA), cloneExprAST(wA)))
	sqrtW := ast.NewCall("sqrt", cloneExprAST(wA))
	sqrtOneMinusW := ast.NewCall("sqrt", ast.NewSub(sfbpOne(), cloneExprAST(wA)))
	yw := ast.NewMul(ast.NewMul(cloneExprAST(sqrtW), cloneExprAST(sqrtOneMinusW)), ast.NewCall("sqrt", cloneExprAST(oneMinusMW)))
	yloc := ast.NewCall("sqrt", cloneExprAST(t.bAST))
	two := ast.NewInteger(big.NewInt(2))
	rho := ast.NewPower(ast.NewSub(cloneExprAST(x), cloneExprAST(einfA)), cloneExprAST(two))
	return &ellipticParts{
		cx: cx, mode: ellipticModeT, F: F, t0: ekConst(1), m: m,
		TAST:     cloneExprAST(oneMinusMW),
		lc:       ast.NewDiv(ast.NewMul(yw, rho), yloc),
		arg:      x,
		wExpr:    wA,
		phi:      ast.NewCall("arcsin", cloneExprAST(sqrtW)),
		jac:      ast.NewMul(cloneExprAST(two), cloneExprAST(t.c)),
		basis:    [4]ast.Expr{nil, nil, nil, ast.NewMul(cloneExprAST(sqrtW), cloneExprAST(sqrtOneMinusW))},
		variable: variable,
		rename:   rename,
	}
}

// qeAnswerTerm returns the answer text of one radical term, or ok=false. exhausted reports the work limit.
func qeAnswerTerm(term ast.Expr, variable string, params []string, opts *IntegrateOptions, paramQuartic bool) (answer string, ok bool) {
	var cx *ekCtx
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "quartic-elliptic panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	cx = newEkCtx()
	cx.e1 = false
	t, radical, err := qeDecomposeTerm(cx, term, variable)
	if err != nil || !radical {
		return "", false
	}
	if paramQuartic != (t.bCoef == nil) {
		return "", false // numeric quartics at the early hook, quartics with parameters at the late one
	}
	return qeAnswerWithRoots(term, t, variable, params, opts)
}

// qeAnswerWithRoots tries the quartic's roots in the tower of algebraic constants (integrate_quartic_elliptic_b21_*.go)
// when every irreducible factor has degree <= 2 or the quartic is irreducible with a D4-type resolvent, and otherwise
// the batch-20 radical roots as independent stand-ins; the first that certifies wins.
func qeAnswerWithRoots(term ast.Expr, t *qeTerm, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	if ans, ok := qeAnswerTower(term, t, variable, params, opts); ok {
		return ans, true
	}
	if t.bCoef == nil {
		return "", false
	}
	lc, roots, okR := qeFactorRoots(t.bCoef)
	if !okR || len(roots) != 4 {
		return "", false
	}
	k, rename, err := qeStandIns(roots)
	if err != nil {
		return "", false
	}
	return qeTryAssignments(term, t, variable, params, opts, k, NewRationalConst(lc), rename, nil)
}

// qeTryAssignments runs the assignments of the roots (the engines panic with errEllipticDecline on the work limit,
// which declines this assignment only) and returns the first certified answer.
func qeTryAssignments(term ast.Expr, t *qeTerm, variable string, params []string, opts *IntegrateOptions, k []*RationalFunc, lc *RationalFunc, rename map[string]ast.Expr, tower *ekTower) (string, bool) {
	for _, idx := range qeAssignments(k) {
		ans, ok, stop := qeTryOne(term, t, variable, params, opts, k, idx, lc, rename, tower)
		if ok {
			return ans, true
		}
		if stop {
			break
		}
	}
	return "", false
}

func qeTryOne(term ast.Expr, t *qeTerm, variable string, params []string, opts *IntegrateOptions, k []*RationalFunc, idx [4]int, lc *RationalFunc, rename map[string]ast.Expr, tower *ekTower) (answer string, ok, stop bool) {
	cxi := newEkCtx()
	cxi.e1 = false
	cxi.limit = qeWorkLimit
	cxi.tower = tower
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "quartic-elliptic assignment %v: %v (work %d)\n", idx, r, cxi.work)
			}
			answer, ok, stop = "", false, cxi.limit > 0 && cxi.work > cxi.limit
		}
	}()
	tm0 := time.Now()
	qeDbg := func(what string) {
		if os.Getenv("BL_QE_TIMING") != "" {
			fmt.Fprintf(os.Stderr, "quartic-elliptic %s: %.1fs work %d\n", what, time.Since(tm0).Seconds(), cxi.work)
		}
	}
	parts, err := qeParts(cxi, t, variable, k, idx, lc, rename)
	qeDbg("parts")
	if err != nil {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "quartic-elliptic assignment %v: setup declined: %v\n", idx, err)
		}
		return "", false, cxi.limit > 0 && cxi.work > cxi.limit
	}
	ans, err := parts.answer(params, opts)
	qeDbg("answer")
	if err != nil {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "quartic-elliptic decline: %v\n", err)
		}
		return "", false, cxi.limit > 0 && cxi.work > cxi.limit
	}
	ver := verifyHypergeometricAnswerByComplexAD(formatExpr(term), ans, variable)
	qeDbg("verify")
	if ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "quartic-elliptic work %d\n", cxi.work)
		}
		return ans, true, false
	}
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "quartic-elliptic assignment %v: answer not certified (%v)\n", idx, ver)
		if os.Getenv("BL_QE_DEBUG_ANSWER") != "" {
			fmt.Fprintf(os.Stderr, "ANSWER: %s\n", ans)
		}
	}
	return "", false, false
}

// qeShape is a cheap necessary test: no function call but sqrt, and a half-integer power of a polynomial of
// degree 4 in the variable.
func qeShape(e ast.Expr, variable string) bool {
	calls, quartic := true, false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() && qeDegreeFour(v.Left, variable) {
					quartic = true
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee == nil || !strings.EqualFold(v.Callee.Name, "sqrt") || len(v.Args) != 1 {
				calls = false
				return
			}
			if containsVariable(v.Args[0], variable) && qeDegreeFour(v.Args[0], variable) {
				quartic = true
			}
			walk(v.Args[0])
		}
	}
	walk(e)
	return calls && quartic
}

func qeDegreeFour(b ast.Expr, variable string) bool {
	cx := newEkCtx()
	w, err := qeToEkw(cx, b, variable)
	return err == nil && len(w.den.trim()) == 1 && w.num.deg() == 4
}

// quarticEllipticFallbackOutcome is the post-failure route of integrateExprPipeline.
func quarticEllipticFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return quarticEllipticRoute(expr, variable, failed, opts, user, false)
}

// quarticEllipticParamFallbackOutcome is the same route for quartics with parameters in their coefficients, hooked
// after the Appell routes (integration_service.go).
func quarticEllipticParamFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return quarticEllipticRoute(expr, variable, failed, opts, user, true)
}

func quarticEllipticRoute(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, paramQuartic bool) (out *IntegrationOutcome, ok bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	// A proved verdict stays the outcome (user decision 2026-11-25, Ferratica-d3ix8). From RUBI batch 21
	// (#345, user decision 2026-11-21) this route could follow the core's proof that no elementary antiderivative
	// exists with its Legendre answer, which then became the public one: x/((x+2)*sqrt(1+x^4)), proved by Trager's
	// finite-place certificate, printed elliptic_pi instead of "Non-elementary integral" (TestPostFailureRewrites-
	// KeepVerdictsB01, which the shard gate never ran). The user chose to restore the batch-01 rule "an Ei, 2F1 or F1
	// sum is no reason to give up a proof" for the batch-20/21 routes that broke that pin: this route, the
	// quadratic-power route (integrate_quadratic_power_b21.go) and the even-quartic reparametrization
	// (integrate_quartic_elliptic_b21d_reparam.go), which answered x/((x+2)*sqrt(1+x^4)) once this route declined. The
	// older special-function routes are left as they are. Every answer of this route names an elliptic integral, so
	// after a proof it declines before any work; where the core decides nothing it still answers.
	if outcomeProvesNonElementary(failed) {
		return nil, false
	}
	// The one-radical engine signals its work limit by a panic ("trig-elliptic: decline"); the term decomposition
	// can raise it outside the per-assignment recovery (RUBI 1.1.3.4 line 527 crashed the process): a decline.
	defer func() {
		if r := recover(); r != nil {
			out, ok = nil, false
		}
	}()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !qeShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	total, ok := qeIntegrateByTerms(parsed, variable, params, opts, paramQuartic)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, total, variable)
	if !ver.Certifies() {
		return nil, false
	}
	if okReal, why := lpRealAxisAccept(expr, total, variable); !okReal && why != lpNoRealSample {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "quartic-elliptic: real-axis check rejected: %v\n", why)
			if f := os.Getenv("BL_QE_DUMP"); f != "" {
				_ = os.WriteFile(f, []byte(total), 0o644)
			}
		}
		return nil, false
	}
	if _, bad := radicalRelationDefect(total, variable, params); bad {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "quartic-elliptic: radical relation defect\n")
		}
		return nil, false
	}
	reason := "Mobius map of the quartic y^2 = B(x) to Legendre form (NIST Handbook 19.2.4, 19.2.5, 19.2.7, 19.29) with the roots of B in " +
		"radicals, reduced to F, E, Pi by the exact Legendre reduction; the locally constant ratio of the user's radical to the principal " +
		"radicals of w is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, total, ver, "quartic-elliptic-b20", "Quartic Elliptic Reduction", reason), true
}

// qeIntegrateByTerms integrates each additive term: radical terms by the quartic reduction, the others together
// by a nested request. At least one radical term must be reduced.
func qeIntegrateByTerms(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions, paramQuartic bool) (string, bool) {
	var parts []string
	var rest []ast.Expr
	elliptic := 0
	for _, term := range additiveTermsWithSigns(parsed) {
		cx := newEkCtx()
		_, radical, err := qeDecomposeTerm(cx, term, variable)
		if err != nil {
			return "", false
		}
		if !radical {
			rest = append(rest, term)
			continue
		}
		ans, ok := qeAnswerTerm(term, variable, params, opts, paramQuartic)
		if !ok {
			return "", false
		}
		parts = append(parts, "("+ans+")")
		elliptic++
	}
	if elliptic == 0 {
		return "", false
	}
	if len(rest) > 0 {
		sum := rest[0]
		for _, r := range rest[1:] {
			sum = ast.NewAdd(sum, r)
		}
		inherit := func(inner *IntegrateOptions) {
			if opts != nil {
				inheritRequestLimits(opts)(inner)
			}
			inner.nestedWork = true
		}
		el, ok := postFailureFormula(integrateInnerOutcomeWith(sfbpKey(sum), variable, params, inherit))
		if !ok {
			return "", false
		}
		parts = append(parts, "("+el+")")
	}
	return strings.Join(parts, " + "), true
}
