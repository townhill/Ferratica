package polynomial

// P*(A + B*w(a + c*x^k)) for w = arctan, arccot, arctanh or arccoth and any exponent k free of x, by parts
// into two Gauss 2F1: post-failure route (casbench bench H, OpenSymbolicRules rubi_5_3_7_r1, arctan(a+b*x^n)).
// It extends inverse_trig_power_by_parts.go, which needs a = 0 and a positive integer k, and runs after it.
//
// CLASS. f = P * (A + B*w(g)), g = a + c*x^k with a, c, k free of x and c, k nonzero; P a product of powers
// (e*x)^q of the variable with total exponent Q free of x; A, B free of x.
//
// MATHEMATICS. Each w has a rational derivative w'(g) = sigma*g'/(1 + eps*g^2): (sigma, eps) = (1, 1) for
// arctan, (-1, 1) for arccot, (1, -1) for arctanh and arccoth. With rho1, rho2 the roots of 1 + eps*rho^2 = 0
// (+-i for eps = 1, +-1 for eps = -1), 1 + eps*g^2 = eps*(g - rho1)(g - rho2), so
//
//	1/(1 + eps*g^2) = (1/(eps*(rho1 - rho2))) * (1/(g - rho1) - 1/(g - rho2)).
//
// P differs from kappa*x^Q by a locally constant unit (Corless-Jeffrey, The Unwinding Number, Thm 1, p.30),
// so D(P*x) = (Q+1)*P exactly. By parts (Bronstein, Symbolic Integration I, 5.1)
//
//	int P*w(g) = P*x*w(g)/(Q+1) - 1/(Q+1) * int P*x*g'*w'(g),   x*g' = c*k*x^k.
//
// With N = Q + k, s = (N+1)/k and b = a - rho, the Gauss series F(1,s;s+1;z) = sum_j s/(s+j) z^j (DLMF
// 15.2.1) at z = -c*x^k/b satisfies d/dx[x^(N+1) F/(N+1)] = sum_j z^j x^(N+jk) = x^N/(1 + c*x^k/b), termwise,
// because s/(s+j) * (N+1+jk)/(N+1) = 1. Hence
//
//	int P*x^k/(b + c*x^k) = P*x^(k+1)*F(1, s; s+1; -c*x^k/b) / ((N+1)*b).
//
// For arctan the two terms are complex conjugates on the real line, so the answer is real there; the 2F1 are
// on their principal branch (cut [1, inf) of z, DLMF 15.2.3), which z = -c*x^k/(a -+ i) never meets for real
// a, c, x. Exponents with Q+1 = 0 or N+1 = 0, a root rho = a (b = 0), and a rational s that is a nonpositive
// integer (F undefined) are declined.
//
// ACCEPTANCE. As in inverse_trig_power_by_parts.go: the complex-AD certificate against the ORIGINAL integrand,
// and lpRealAxisAccept on the real axis. A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// itapKind gives sigma, eps for the inverse functions of the class.
func itapKind(name string) (sigma, eps int64, ok bool) {
	switch strings.ToLower(name) {
	case "arctan", "atan":
		return 1, 1, true
	case "arccot", "acot":
		return -1, 1, true
	case "arctanh", "atanh", "arccoth", "acoth":
		return 1, -1, true
	}
	return 0, 0, false
}

// itapAffinePower reads g = a + c*x^k: a the sum of the x-free terms, c*x^k the one other term, with x^k the
// bare variable or a power of it with an x-free exponent k.
func itapAffinePower(g ast.Expr, variable string) (a, c ast.Expr, k expForm, ok bool) {
	var consts []ast.Expr
	var term ast.Expr
	for _, t := range sfbpDistribute(g) {
		if !exprDependsOnVariable(t, variable) {
			consts = append(consts, t)
			continue
		}
		if term != nil {
			return nil, nil, expForm{}, false
		}
		term = t
	}
	if term == nil {
		return nil, nil, expForm{}, false
	}
	nums, dens, sign := collectMulFactors(term)
	var cn []ast.Expr
	found := false
	for _, f := range nums {
		if !exprDependsOnVariable(f, variable) {
			cn = append(cn, f)
			continue
		}
		if found {
			return nil, nil, expForm{}, false
		}
		if s, isSym := f.(*ast.Symbol); isSym && s.Name == variable {
			k, found = newExpForm(big.NewRat(1, 1)), true
			continue
		}
		pow, isPow := f.(*ast.BinaryExpr)
		if !isPow || pow.Op != ast.BinaryPow || exprDependsOnVariable(pow.Right, variable) {
			return nil, nil, expForm{}, false
		}
		if s, isSym := pow.Left.(*ast.Symbol); !isSym || s.Name != variable {
			return nil, nil, expForm{}, false
		}
		kk, okK := parseExpForm(pow.Right)
		if !okK {
			return nil, nil, expForm{}, false
		}
		k, found = kk, true
	}
	for _, f := range dens {
		if exprDependsOnVariable(f, variable) {
			return nil, nil, expForm{}, false
		}
	}
	if !found || k.isZero() {
		return nil, nil, expForm{}, false
	}
	c = ast.NewInteger(big.NewInt(1))
	if len(cn) > 0 {
		c = multiplyExprs(cn)
	}
	if len(dens) > 0 {
		c = ast.NewDiv(c, multiplyExprs(dens))
	}
	if sign < 0 {
		c = negateExprAST(c)
	}
	a = ast.NewInteger(big.NewInt(0))
	if len(consts) > 0 {
		a = consts[0]
		for _, t := range consts[1:] {
			a = ast.NewAdd(a, t)
		}
	}
	return a, c, k, true
}

// itapAnswer builds the antiderivative text, or ok=false.
func itapAnswer(parsed ast.Expr, variable string) (string, bool) {
	// The roots +-i of the arctan class are written with the symbol i: an integrand that uses i as a name is
	// out of scope.
	if containsVariable(parsed, "i") {
		return "", false
	}
	nums, dens, sign := collectMulFactors(parsed)
	q := newExpForm(nil)
	var pre, preDen, rest, restDen []ast.Expr
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			if exprDependsOnVariable(f, variable) {
				if e, ok := spsPrefactorExp(f, variable); ok {
					if side == 0 {
						q, pre = q.plus(e), append(pre, f)
					} else {
						q, preDen = q.plus(e.neg()), append(preDen, f)
					}
					continue
				}
			}
			if side == 0 {
				rest = append(rest, f)
			} else {
				restDen = append(restDen, f)
			}
		}
	}
	if len(rest) == 0 {
		return "", false
	}
	for _, f := range restDen {
		if exprDependsOnVariable(f, variable) {
			return "", false
		}
	}
	s := multiplyExprs(rest)
	if len(restDen) > 0 {
		s = ast.NewDiv(s, multiplyExprs(restDen))
	}
	if sign < 0 {
		s = negateExprAST(s)
	}
	// S = sum of constants and constant multiples of ONE w(g).
	var consts []ast.Expr
	var coef ast.Expr
	var call *ast.CallExpr
	for _, t := range sfbpDistribute(s) {
		if !exprDependsOnVariable(t, variable) {
			consts = append(consts, t)
			continue
		}
		tn, td, ts := collectMulFactors(t)
		var others []ast.Expr
		var here *ast.CallExpr
		for _, f := range tn {
			if c, isCall := f.(*ast.CallExpr); isCall && c.Callee != nil && len(c.Args) == 1 && exprDependsOnVariable(c, variable) {
				if _, _, okKind := itapKind(c.Callee.Name); okKind && here == nil {
					here = c
					continue
				}
			}
			if exprDependsOnVariable(f, variable) {
				return "", false
			}
			others = append(others, f)
		}
		for _, f := range td {
			if exprDependsOnVariable(f, variable) {
				return "", false
			}
		}
		if here == nil || (call != nil && sfbpKey(call) != sfbpKey(here)) {
			return "", false
		}
		c := ast.Expr(ast.NewInteger(big.NewInt(1)))
		if len(others) > 0 {
			c = multiplyExprs(others)
		}
		if len(td) > 0 {
			c = ast.NewDiv(c, multiplyExprs(td))
		}
		if ts < 0 {
			c = negateExprAST(c)
		}
		if coef == nil {
			coef = c
		} else {
			coef = ast.NewAdd(coef, c)
		}
		call = here
	}
	if call == nil {
		return "", false
	}
	sigma, eps, _ := itapKind(call.Callee.Name)
	a, c, k, ok := itapAffinePower(call.Args[0], variable)
	if !ok {
		return "", false
	}
	qp1 := q.plusConst(big.NewRat(1, 1))
	if qp1.isZero() {
		return "", false
	}
	np1 := q.plus(k).plusConst(big.NewRat(1, 1)) // N + 1 = Q + k + 1
	if np1.isZero() {
		return "", false
	}
	// s = (N+1)/k, and s+1. A rational s that is a nonpositive integer leaves F undefined (DLMF 15.2.1).
	var sExpr, s1Expr ast.Expr
	if kc, okC := k.constant(); okC {
		sf := np1.scaled(new(big.Rat).Inv(kc))
		if sf.isNonpositiveInteger() {
			return "", false
		}
		sExpr, s1Expr = sf.expr(), sf.plusConst(big.NewRat(1, 1)).expr()
	} else {
		sExpr = ast.NewDiv(np1.expr(), k.expr())
		s1Expr = ast.NewAdd(cloneExprAST(sExpr), ast.NewInteger(big.NewInt(1)))
	}
	// rho1 = unit, rho2 = -unit, so rho1 - rho2 = 2*unit, a - rho1 = a - unit and a - rho2 = a + unit.
	unit := func() ast.Expr { return ast.NewInteger(big.NewInt(1)) }
	if eps == 1 {
		unit = func() ast.Expr { return ast.NewVar("i") }
	}
	x := ast.NewVar(variable)
	p := ast.Expr(ast.NewInteger(big.NewInt(1)))
	if len(pre) > 0 {
		p = multiplyExprs(pre)
	}
	if len(preDen) > 0 {
		p = ast.NewDiv(p, multiplyExprs(preDen))
	}
	px := ast.NewMul(p, cloneExprAST(x))
	xk := ast.NewPower(cloneExprAST(x), k.expr())
	// term(b) = F(1, s; s+1; -c*x^k/b) / b, b = a - rho
	term := func(b ast.Expr) (ast.Expr, bool) {
		if radicalStringIsZero(strings.TrimSpace(formatExpr(b))) {
			return nil, false
		}
		z := negateExprAST(ast.NewDiv(ast.NewMul(cloneExprAST(c), cloneExprAST(xk)), cloneExprAST(b)))
		f := ast.NewCall("Hypergeometric2F1", ast.NewInteger(big.NewInt(1)), cloneExprAST(sExpr), cloneExprAST(s1Expr), z)
		return ast.NewDiv(f, cloneExprAST(b)), true
	}
	t1, ok1 := term(ast.NewSub(cloneExprAST(a), unit()))
	t2, ok2 := term(ast.NewAdd(cloneExprAST(a), unit()))
	if !ok1 || !ok2 {
		return "", false
	}
	// R = sigma*c*k/(eps*(rho1 - rho2)) * P*x^(k+1)/(N+1) * (t1 - t2); the answer is (P*x*w(g) - R)/(Q+1).
	scale := ast.NewDiv(
		ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(sigma)), cloneExprAST(c)), k.expr()),
		ast.NewMul(ast.NewInteger(big.NewInt(2*eps)), unit()))
	remainder := ast.NewMul(scale, ast.NewDiv(
		ast.NewMul(ast.NewMul(cloneExprAST(px), cloneExprAST(xk)), ast.NewSub(t1, t2)), np1.expr()))
	arcPart := ast.NewDiv(ast.NewSub(ast.NewMul(cloneExprAST(px), cloneExprAST(call)), remainder), qp1.expr())
	total := ast.Expr(ast.NewMul(coef, arcPart))
	for _, cst := range consts {
		total = ast.NewAdd(total, ast.NewMul(cloneExprAST(cst), ast.NewDiv(cloneExprAST(px), qp1.expr())))
	}
	return strings.TrimSpace(formatExpr(rewriteNeutralElements(total))), true
}

// inverseTrigAffinePowerByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseTrigAffinePowerByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := itapAnswer(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		itaDebug("affine power by parts not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	if real, why := lpRealAxisAccept(expr, answer, variable); !real && why != lpNoRealSample {
		itaDebug("affine power by parts refuted on the real axis for %q: %s", expr, why)
		return nil, false
	}
	reason := "By parts with P*x differentiated exactly (Corless-Jeffrey Thm 1); w'(g) = sigma/(1 + eps*g^2) split over the two " +
		"roots of 1 + eps*rho^2, and each x^N/((a - rho) + c*x^k) integrated as the Gauss series F(1,s;s+1;-c*x^k/(a - rho)) " +
		"(DLMF 15.2.1); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-tangent-affine-power-by-parts", "Inverse Tangent of an Affine Power by Parts", reason), true
}
