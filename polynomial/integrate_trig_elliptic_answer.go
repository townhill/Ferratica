// Write-back of the answer in the original sin u, cos u (elementary parts by nested requests).

package polynomial

import (
	"crypto/sha256"
	"fmt"
	"math/big"
	"os"

	"ferratica/ast"
)

// ---- assembly ----

func ellipticAnswer(expr ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	answer, ok, _ := ellipticAnswerStats(expr, variable, params, opts)
	return answer, ok
}

// ellipticAnswerStats is ellipticAnswer that also reports the work (monomial operations, see ekCtx) of
// the mode that answered, or the largest work of any mode when none did.
func ellipticAnswerStats(expr ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool, int64) {
	var maxWork int64
	for _, mode := range []ellipticMode{ellipticModeCos, ellipticModeSin, ellipticModeSq, ellipticModeShift} {
		answer, ok, work := ellipticAnswerInMode(expr, variable, params, opts, mode)
		if ok {
			return answer, true, work
		}
		if work > maxWork {
			maxWork = work
		}
	}
	return "", false, maxWork
}

// ellipticAnswerInMode runs one mode with its own work meter; a panic of the exact arithmetic (a zero
// pivot, or the work limit of ekCtx) declines the mode only, not the later ones.
func ellipticAnswerInMode(expr ast.Expr, variable string, params []string, opts *IntegrateOptions, mode ellipticMode) (answer string, ok bool, work int64) {
	return ellipticAnswerInModeWithLimit(expr, variable, params, opts, mode, ellipticWorkLimit)
}

// ellipticAnswerInModeWithLimit is ellipticAnswerInMode under a given work limit (the tests exhaust a small one).
func ellipticAnswerInModeWithLimit(expr ast.Expr, variable string, params []string, opts *IntegrateOptions, mode ellipticMode, limit int64) (answer string, ok bool, work int64) {
	cx := newEkCtx()
	cx.limit = limit
	// The request's memo of exhausted decompositions (integrate_trig_elliptic_exhaust_memo.go).
	memo := ellipticExhaustMemoOf(opts)
	var key [sha256.Size]byte
	remaining := int64(-1) // the budget left at the end of the decomposition; -1 before that
	defer func() {
		work = cx.work
		if r := recover(); r != nil {
			exhausted := cx.limit > 0 && cx.work > cx.limit
			if exhausted && remaining >= 0 {
				memo.record(key, remaining)
			}
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic mode %d panic: %v (work %d of %d, limit exhausted: %v)\n", mode, r, cx.work, cx.limit, exhausted)
			}
			answer, ok = "", false
		}
	}()
	parts, err := ellipticDecompose(cx, expr, variable, mode)
	if err != nil {
		return "", false, 0
	}
	if memo != nil && cx.limit > 0 {
		key, remaining = parts.exhaustKey(params), cx.limit-cx.work
		if memo.knownInsufficient(key, remaining) {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic mode %d decline: this decomposition already exhausted a budget of at least %d in this request\n", mode, remaining)
			}
			return "", false, cx.work
		}
	}
	answer, err = parts.answer(params, opts)
	if err != nil {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-elliptic mode %d decline: %v\n", mode, err)
		}
		return "", false, 0
	}
	return answer, true, 0
}

func (p *ellipticParts) answer(params []string, opts *IntegrateOptions) (string, error) {
	cx := p.cx
	_ = cx
	c0 := p.F[0]
	if c0.isZero() {
		return "", errEllipticDecline // nothing elliptic: never re-enter on an elementary remainder
	}
	oneMinusMw := ekwPoly(ekPoly{ekConst(1), ekNeg(p.m)})
	g, err := ekwMul(cx, c0, oneMinusMw)
	if err != nil {
		return "", err
	}
	red, err := ellipticReduce(cx, g, p.m)
	if err != nil {
		return "", err
	}
	if len(red.quads) > 0 && (!p.F[1].isZero() || !p.F[2].isZero()) && p.mode != ellipticModeShift {
		// An unsplit quadratic pole next to an odd component: the elementary part is the integral of a
		// rational function with a quartic denominator over Q(parameters) times sqrt(1 - m w), which the
		// pipeline can only write as a root sum (unusable here) and may take minutes to say so.
		return "", errEllipticDecline
	}
	mAST, err := ekToAST(p.m)
	if err != nil {
		return "", err
	}
	t0AST, err := ekToAST(p.t0)
	if err != nil {
		return "", err
	}
	delta := ast.NewCall("sqrt", ast.NewDiv(cloneExprAST(p.TAST), t0AST))
	var bracket ast.Expr = sfbpZero()
	add := func(c *RationalFunc, f ast.Expr) error {
		if c.IsZero() {
			return nil
		}
		ca, err := ekToAST(c)
		if err != nil {
			return err
		}
		bracket = ast.NewAdd(bracket, ast.NewMul(ca, f))
		return nil
	}
	if err := add(red.cF, ast.NewCall("elliptic_f", cloneExprAST(p.phi), cloneExprAST(mAST))); err != nil {
		return "", err
	}
	if err := add(red.cE, ast.NewCall("elliptic_e", cloneExprAST(p.phi), cloneExprAST(mAST))); err != nil {
		return "", err
	}
	for _, pt := range red.pis {
		nuAST, err := ekToAST(pt.nu)
		if err != nil {
			return "", err
		}
		if err := add(pt.coeff, ast.NewCall("elliptic_pi", nuAST, cloneExprAST(p.phi), cloneExprAST(mAST))); err != nil {
			return "", err
		}
	}
	for _, qt := range red.quads {
		disc, nus, cs, err := quadPiTerms(cx, qt)
		if err != nil {
			return "", err
		}
		discAST, err := ekToAST(disc)
		if err != nil {
			return "", err
		}
		toAST := func(q qext) (ast.Expr, error) {
			u, err := ekToAST(q.u)
			if err != nil || q.v.IsZero() {
				return u, err
			}
			v, err := ekToAST(q.v)
			if err != nil {
				return nil, err
			}
			return ast.NewAdd(u, ast.NewMul(v, ast.NewCall("sqrt", cloneExprAST(discAST)))), nil
		}
		for i := range nus {
			nuAST, err := toAST(nus[i])
			if err != nil {
				return "", err
			}
			cAST, err := toAST(cs[i])
			if err != nil {
				return "", err
			}
			bracket = ast.NewAdd(bracket, ast.NewMul(cAST, ast.NewCall("elliptic_pi", nuAST, cloneExprAST(p.phi), cloneExprAST(mAST))))
		}
	}
	if len(red.N) > 0 {
		nA, err := ekpToAST(red.N, p.wExpr)
		if err != nil {
			return "", err
		}
		hA, err := ekpToAST(red.H, p.wExpr)
		if err != nil {
			return "", err
		}
		// S C = basis[3] in E1 (sin v / 2) and in E2 (sin u cos u).
		bracket = ast.NewAdd(bracket, ast.NewMul(ast.NewMul(cloneExprAST(p.basis[3]), cloneExprAST(delta)), ast.NewDiv(nA, hA)))
	}
	// The elementary remainder: the components odd in S or C, each reduced to an algebraic integral by
	// its own substitution and integrated by the ordinary pipeline (a nested request, so this route can
	// never re-enter itself), then put back in phi:
	//   S C c3(w) Delta dphi = (1/2) c3(w) sqrt(1 - m w) dw,                     w = sin(phi)^2
	//   S c1(w) Delta dphi   = -c1(1 - t^2) sqrt(1 - m (1 - t^2)) dt,            t = cos(phi)
	//   C c2(w) Delta dphi   = c2(t^2) sqrt(1 - m t^2) dt,                       t = sin(phi).
	const yName = "zphi"
	yVar := ast.NewVar(yName)
	one := sfbpOne()
	sqrtOf := func(wExpr ast.Expr) ast.Expr {
		return ast.NewCall("sqrt", ast.NewSub(cloneExprAST(one), ast.NewMul(cloneExprAST(mAST), cloneExprAST(wExpr))))
	}
	two := ast.NewInteger(big.NewInt(2))
	inheritFn := func(inner *IntegrateOptions) {
		if opts != nil {
			inheritRequestLimits(opts)(inner)
		}
		inner.nestedWork = true
	}
	type piece struct {
		comp  int
		wExpr ast.Expr // w as a function of the integration variable
		scale ast.Expr
		back  ast.Expr // the value of the integration variable in phi
	}
	sinPhi, cosPhi := ast.NewCall("sin", cloneExprAST(p.phi)), ast.NewCall("cos", cloneExprAST(p.phi))
	pieces := []piece{
		{3, cloneExprAST(yVar), ast.NewDiv(cloneExprAST(one), cloneExprAST(two)), ast.NewPower(cloneExprAST(sinPhi), cloneExprAST(two))},
		{1, ast.NewSub(cloneExprAST(one), ast.NewPower(cloneExprAST(yVar), cloneExprAST(two))), ast.NewInteger(big.NewInt(-1)), cosPhi},
		{2, ast.NewPower(cloneExprAST(yVar), cloneExprAST(two)), cloneExprAST(one), cloneExprAST(sinPhi)},
	}
	for _, pc := range pieces {
		if p.F[pc.comp].isZero() {
			continue
		}
		if len(red.quads) > 0 {
			// Outside the shift mode the S*C component keeps its first route (integrate_trig_elliptic_cosroot.go);
			// the closed-form route (integrate_trig_elliptic_oddquad.go) takes what that one declines. On
			// (e*cos)^(13/2)/(a+b*sin)^3 the closed form alone produced an answer the certificate rejected.
			var elem ast.Expr
			var err error
			if pc.comp == 3 && p.mode != ellipticModeShift {
				elem, err = p.quadOddElementary(params, inheritFn)
			}
			if elem == nil || err != nil {
				elem, err = p.quadOddComponent(pc.comp, params, inheritFn)
			}
			if err != nil {
				return "", err
			}
			bracket = ast.NewAdd(bracket, elem)
			continue
		}
		ci, err := ekwToAST(cx, p.F[pc.comp], pc.wExpr)
		if err != nil {
			return "", err
		}
		text := sfbpKey(ast.NewMul(ast.NewMul(cloneExprAST(pc.scale), ci), sqrtOf(pc.wExpr)))
		elem, ok := postFailureFormula(integrateInnerOutcomeWith(text, yName, params, inheritFn))
		if !ok {
			return "", errEllipticDecline
		}
		parsed, okP := sfbpParse(elem)
		if !okP {
			return "", errEllipticDecline
		}
		bracket = ast.NewAdd(bracket, substituteSymbolAST(parsed, yName, pc.back))
	}
	lc := ast.Expr(sfbpOne())
	if p.lc != nil {
		lc = cloneExprAST(p.lc)
	}
	radRatio := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(p.TAST)), cloneExprAST(delta))
	total := ast.Expr(ast.NewMul(ast.NewMul(lc, p.jac), ast.NewMul(radRatio, bracket)))
	total = p.renameSymbols(total)
	eng := &sfbpEngine{variable: p.variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return eng.display(total), nil
}
