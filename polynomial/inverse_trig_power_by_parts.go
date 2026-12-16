package polynomial

// (d*x)^m*(a+b*arctan(c*x^k)) for a symbolic exponent, by parts into a Gauss 2F1: post-failure route
// (RUBI batch 24, 5.3 "Special" tables, k = 1, 2, 3).
//
// CLASS. f = P * (A + B*arctan(c*x^k)), P a product of powers (e*x)^q of the variable with total exponent
// Q (free of x; at least one q symbolic or the integer case is left to the core), A, B, c free of x, k a
// positive integer.
//
// MATHEMATICS. P differs from kappa*x^Q by a locally constant unit (Corless-Jeffrey, The Unwinding Number,
// Thm 1, p.30), so D(P*x^j) = (Q+j)*P*x^(j-1) exactly. By parts (Bronstein, Symbolic Integration I, 5.1)
//
//	int P*arctan(g) = P*x*arctan(g)/(Q+1) - 1/(Q+1) * int P*x*g'/(1+g^2),   g = c*x^k.
//
// The remainder is kappa*k*c * int x^(Q+k)/(1+c^2 x^(2k)). With s = (Q+k+1)/(2k) the Gauss series
// F(1,s;s+1;z) = sum_n s/(s+n) z^n (DLMF 15.2.1; (1)_n (s)_n/((s+1)_n n!) = s/(s+n)) at z = -c^2 x^(2k)
// satisfies d/dx[x^(Q+k+1) F/(Q+k+1)] = x^(Q+k)/(1+c^2 x^(2k)), termwise. Hence
//
//	int P*arctan(c x^k) = P*x*arctan(c x^k)/(Q+1) - k*c*P*x^(k+1)*F(1,s;s+1;-c^2 x^(2k))/((Q+1)(Q+k+1)),
//
// the RUBI form for k = 1 ((d x)^(2+m) = d^2 x^2 (d x)^m). And int P*A = A*P*x/(Q+1). F has the principal
// branch with cut [1,inf) of its argument (DLMF 15.2.3); the identity holds on |z| < 1 and continues
// analytically off the cut.
//
// ACCEPTANCE. The assembled answer is certified against the ORIGINAL integrand by the complex-AD
// certificate and accepted on the real axis by lpRealAxisAccept. A decline is "not handled", never a
// verdict. Exponents with Q+1 = 0, Q+k+1 = 0 or s a nonpositive integer (F undefined) are declined.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// itpMonomial reads g = c*x^k (k a positive integer): c free of x.
func itpMonomial(g ast.Expr, variable string) (c ast.Expr, k int64, ok bool) {
	nums, dens, sign := collectMulFactors(g)
	var cn, cd []ast.Expr
	found := false
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			if !exprDependsOnVariable(f, variable) {
				if side == 0 {
					cn = append(cn, f)
				} else {
					cd = append(cd, f)
				}
				continue
			}
			if side == 1 || found {
				return nil, 0, false
			}
			kk, okk := itpPowerOfVariable(f, variable)
			if !okk {
				return nil, 0, false
			}
			k, found = kk, true
		}
	}
	if !found {
		return nil, 0, false
	}
	c = multiplyExprs(cn)
	if len(cd) > 0 {
		c = ast.NewDiv(c, multiplyExprs(cd))
	}
	if sign < 0 {
		c = negateExprAST(c)
	}
	return c, k, true
}

func itpPowerOfVariable(f ast.Expr, variable string) (int64, bool) {
	if s, ok := f.(*ast.Symbol); ok && s.Name == variable {
		return 1, true
	}
	b, ok := f.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryPow {
		return 0, false
	}
	if s, ok := b.Left.(*ast.Symbol); !ok || s.Name != variable {
		return 0, false
	}
	n, ok := b.Right.(*ast.NumberLiteral)
	if !ok || n.Value == nil || !n.Value.IsInt() || n.Value.Sign() <= 0 || n.Value.Num().Int64() > 6 {
		return 0, false
	}
	return n.Value.Num().Int64(), true
}

// itpTerm is one additive term of the second factor: constant (call nil) or coef*arctan(c*x^k).
type itpTerm struct {
	coef ast.Expr
	g    ast.Expr
}

// itpTerms reads S as a sum of constants and constant multiples of ONE arctan(c*x^k).
func itpTerms(s ast.Expr, variable string) (consts []ast.Expr, arcs []itpTerm, ok bool) {
	for _, t := range sfbpDistribute(s) {
		if !exprDependsOnVariable(t, variable) {
			consts = append(consts, t)
			continue
		}
		nums, dens, sign := collectMulFactors(t)
		var rest []ast.Expr
		var call *ast.CallExpr
		for _, f := range nums {
			if c, isCall := f.(*ast.CallExpr); isCall && itaIsArctanCall(c) && exprDependsOnVariable(c, variable) {
				if call != nil {
					return nil, nil, false
				}
				call = c
				continue
			}
			if exprDependsOnVariable(f, variable) {
				return nil, nil, false
			}
			rest = append(rest, f)
		}
		for _, f := range dens {
			if exprDependsOnVariable(f, variable) {
				return nil, nil, false
			}
		}
		if call == nil {
			return nil, nil, false
		}
		coef := multiplyExprs(rest)
		if len(dens) > 0 {
			coef = ast.NewDiv(coef, multiplyExprs(dens))
		}
		if sign < 0 {
			coef = negateExprAST(coef)
		}
		arcs = append(arcs, itpTerm{coef: coef, g: call.Args[0]})
	}
	return consts, arcs, len(arcs) > 0
}

// itpAnswer builds the antiderivative text, or ok=false.
func itpAnswer(parsed ast.Expr, variable string) (string, bool) {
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
	consts, arcs, ok := itpTerms(s, variable)
	if !ok || len(arcs) != 1 {
		return "", false
	}
	// Q must be a nonzero-offset exponent: Q+1 = 0 is the logarithmic case.
	qp1 := q.plusConst(big.NewRat(1, 1))
	if qp1.isZero() {
		return "", false
	}
	c, k, ok := itpMonomial(arcs[0].g, variable)
	if !ok {
		return "", false
	}
	kr := big.NewRat(k, 1)
	qpk1 := q.plusConst(new(big.Rat).Add(kr, big.NewRat(1, 1)))
	if qpk1.isZero() {
		return "", false
	}
	sForm := q.scaled(big.NewRat(1, 2*k)).plusConst(big.NewRat(k+1, 2*k))
	if sForm.isNonpositiveInteger() {
		return "", false
	}
	x := ast.NewVar(variable)
	p := multiplyExprs(pre)
	if len(preDen) > 0 {
		p = ast.NewDiv(p, multiplyExprs(preDen))
	}
	px := ast.NewMul(p, cloneExprAST(x))
	one := ast.NewInteger(big.NewInt(1))
	// F = 2F1(1, s; s+1; -c^2 x^(2k))
	z := negateExprAST(ast.NewMul(ast.NewPower(cloneExprAST(c), ast.NewInteger(big.NewInt(2))),
		ast.NewPower(cloneExprAST(x), ast.NewInteger(big.NewInt(2*k)))))
	f := ast.NewCall("Hypergeometric2F1", one, sForm.expr(), sForm.plusConst(big.NewRat(1, 1)).expr(), z)
	arcPart := ast.NewSub(
		ast.NewDiv(ast.NewMul(cloneExprAST(px), ast.NewCall("arctan", cloneExprAST(arcs[0].g))), qp1.expr()),
		ast.NewDiv(ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(k)), cloneExprAST(c)),
			ast.NewMul(ast.NewMul(cloneExprAST(p), ast.NewPower(cloneExprAST(x), ast.NewInteger(big.NewInt(k+1)))), f)),
			ast.NewMul(qp1.expr(), qpk1.expr())))
	total := ast.Expr(ast.NewMul(cloneExprAST(arcs[0].coef), arcPart))
	for _, a := range consts {
		total = ast.NewAdd(total, ast.NewMul(cloneExprAST(a), ast.NewDiv(cloneExprAST(px), qp1.expr())))
	}
	return strings.TrimSpace(formatExpr(rewriteNeutralElements(total))), true
}

// inverseTrigPowerByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseTrigPowerByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := itpAnswer(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		itaDebug("power by parts not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	if real, why := lpRealAxisAccept(expr, answer, variable); !real && why != lpNoRealSample {
		itaDebug("power by parts refuted on the real axis for %q: %s", expr, why)
		return nil, false
	}
	reason := "By parts with P*x^j differentiated exactly (the powers (e*x)^q differ from x^q by a locally constant unit, " +
		"Corless-Jeffrey Thm 1), the remainder x^(Q+k)/(1+c^2 x^(2k)) as the Gauss series F(1,s;s+1;-c^2 x^(2k)) (DLMF 15.2.1); " +
		"the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "arctan-power-by-parts", "Inverse Tangent Power by Parts", reason), true
}
