package polynomial

// The substitution w = W(u) for the Lambert W function (RUBI 8.9, batch 18):
//
//	x^3*ProductLog(a*x),  1/ProductLog(a+b*x)^2,  (c*ProductLog(a*x))^p/x^2,  x/(1+ProductLog(a/x^2)),
//	x^m*ProductLog(a*x)^k,  x^(-1-2*n)*(c*ProductLog(a*x^n))^(5/2),  x^(-1+n*(2-p))*(c*ProductLog(a*x^n))^p.
//
// By NIST Handbook 4.13.1, u = w*exp(w), and by 4.13.4, dW/du = exp(-W)/(1+W) = W/(u*(1+W)).
//
//   - The power chart, u = c*x^n for any n free of x (n = 1 included), the integrand a sum of terms
//     x^mu*F(w): D(w) = w/(u*(1+w))*n*u/x = n*w/(x*(1+w)), so dx/x = (1+w)/(n*w) dw, and with
//     k = (mu+1)/n,
//
//     int x^mu*F(w) dx = kappa * int (1/n)*w^(k-1)*exp(k*w)*(1+w)*F(w) dw,  kappa = x^(mu+1)*w^(-k)*exp(-k*w).
//
//     kappa is locally constant: D log kappa = (mu+1)/x - k*(1/w + 1)*D(w) = (mu+1)/x - k*n/x = 0. The
//     identity therefore holds on every branch for any k, n, mu, symbolic ones included: the derivative of
//     kappa*H(w) is kappa*H'(w)*D(w) = kappa*w^k*exp(k*w)*F(w)/x = x^mu*F(w). Splitting x^(mu+1) into
//     w^k*exp(k*w)*c^(-k) would be exact only up to such a unit (Corless-Jeffrey, The Unwinding Number,
//     SIGSAM Bulletin 30(2) 1996, Thm 1 p.30), so kappa is kept as written. For an integer k it is
//     c^(-k) outright: x^(n*k) = (x^n)^k = (u/c)^k = (w*exp(w)/c)^k, integer powers being exact.
//     A factor (g*x)^q is x^q times the locally constant (g*x)^q*x^(-q) (Thm 5 there), also kept.
//   - The affine chart, u = a + b*x: x = (w*exp(w) - a)/b and dx = (1+w)*exp(w)/b dw (the chain rule).
//
// The power chart comes first: with mu or n symbolic, the affine chart's x^mu = ((w*exp(w) - a)/b)^mu is a
// power of a sum that no closed rule integrates, and the pipeline runs for seconds to decline it. The
// image is integrated in w (integrate_special_function_by_parts.go), where w^s*exp(beta*w) with a
// non-integer s is s Gamma (NIST 8.2.2, 8.8.13), and an integer s elementary. exp(k*w) of an integer k is
// written back as (u/w)^k, an identity because exp(w) = u/w, and exp(A)*exp(B) as exp(A+B), exp being
// entire. Only the check of the assembled answer against the ORIGINAL integrand decides; each chart is
// checked in turn, and a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lambertWCall reads a call of the Lambert W function of the variable.
func lambertWCall(e ast.Expr, variable string) (*ast.CallExpr, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || c.Callee == nil || len(c.Args) != 1 || !containsVariable(c.Args[0], variable) {
		return nil, false
	}
	switch strings.ToLower(strings.TrimSpace(c.Callee.Name)) {
	case "productlog", "lambertw", "lambert_w":
		return c, true
	}
	return nil, false
}

// lambertWCalls lists the distinct calls of e.
func lambertWCalls(e ast.Expr, variable string) []*ast.CallExpr {
	seen := map[string]bool{}
	var out []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if c, ok := lambertWCall(v, variable); ok {
				key := sfbpKey(c)
				if !seen[key] {
					seen[key] = true
					out = append(out, c)
				}
				return
			}
			for _, arg := range v.Args {
				walk(arg)
			}
		}
	}
	walk(e)
	return out
}

// lambertExpBack writes exp(k*w) of an integer k as (u/w)^k.
func lambertExpBack(e ast.Expr, w string, u ast.Expr, s *sfbpEngine) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: lambertExpBack(n.Left, w, u, s), Right: lambertExpBack(n.Right, w, u, s)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lambertExpBack(n.Expr, w, u, s)}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
			ratio := s.tidy(ast.NewDiv(cloneExprAST(n.Args[0]), ast.NewVar(w)))
			if k, ok := sfbpSmallInteger(ratio); ok && k != 0 {
				return ast.NewPower(ast.NewDiv(cloneExprAST(u), ast.NewVar(w)), ast.NewInteger(big.NewInt(k)))
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lambertExpBack(a, w, u, s)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// lambertExpInDenominatorSum reports exp of w inside a sum in a denominator.
func lambertExpInDenominatorSum(e ast.Expr, w string) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return lambertExpInDenominatorSum(n.Expr, w)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryDiv && len(sfbpDistribute(n.Right)) >= 2 && sfbpHasExpOfVariable(n.Right, w) {
			return true
		}
		return lambertExpInDenominatorSum(n.Left, w) || lambertExpInDenominatorSum(n.Right, w)
	}
	return false
}

// lambertSetup is one request read for both charts: the call W(u), the image with w for it, and the
// engines in x and in w.
type lambertSetup struct {
	variable string
	call     *ast.CallExpr
	u        ast.Expr
	w        string
	image    ast.Expr
	inX, inW *sfbpEngine
}

func newLambertSetup(expr ast.Expr, variable string, params []string) (*lambertSetup, bool) {
	normal := sfbpNormalForm(cloneExprAST(expr), variable)
	calls := lambertWCalls(normal, variable)
	if len(calls) != 1 {
		return nil, false
	}
	call := calls[0]
	w := freshVariableName("w", normal)
	image := sfbpReplaceSubexpr(normal, sfbpKey(call), ast.NewVar(w))
	if len(lambertWCalls(image, variable)) != 0 {
		return nil, false
	}
	return &lambertSetup{
		variable: variable,
		call:     call,
		u:        call.Args[0],
		w:        w,
		image:    image,
		inX:      &sfbpEngine{variable: variable, params: append(append([]string(nil), params...), w), inner: sfbpMaxInner, memo: map[string]ast.Expr{}},
		inW:      &sfbpEngine{variable: w, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}},
	}, true
}

// back writes an answer in w over the variable: powers of one base merged, exp(k*w) of an integer k as
// (u/w)^k, then w = W(u).
func (ls *lambertSetup) back(answer ast.Expr) string {
	merged := lambertMergePowers(answer)
	return ls.inX.display(substituteSymbolAST(lambertExpBack(merged, ls.w, ls.u, ls.inW), ls.w, cloneExprAST(ls.call)))
}

// lambertPowerOf reads a factor as base^exponent: B^E, sqrt(B) = B^(1/2), or B^1. The square root is the
// principal one, exp(ln(B)/2), like every power here.
func lambertPowerOf(f ast.Expr) (base, exponent ast.Expr) {
	switch n := f.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return n.Left, n.Right
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return n.Args[0], sfbpRat(big.NewRat(1, 2))
		}
	}
	return f, sfbpOne()
}

// lambertMergePowers writes z^A*z^B as z^(A+B) in every product of e, for factors of one base z, the
// exponent sum canonical (an identity of rational functions in the parameters). It is exact on every
// branch: z^A means exp(A*ln z) (Corless-Jeffrey, The Unwinding Number, p.28, the convention for z^(a*b)),
// so z^A*z^B = exp(A*ln z + B*ln z) = z^(A+B) by exp(z1 + z2) = exp(z1)*exp(z2) (p.28, identity 2), and
// z^0 = 1. Integer powers are such powers too, z^n = exp(n*ln z). By the same identity the exp factors of
// a product are written as one, exp(A)*exp(B) = exp(A+B), and exp(0) = 1 is dropped.
func lambertMergePowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lambertMergePowers(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lambertMergePowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryPow:
			return &ast.BinaryExpr{Op: n.Op, Left: lambertMergePowers(n.Left), Right: lambertMergePowers(n.Right)}
		case ast.BinaryMul, ast.BinaryDiv:
			return lambertMergeProduct(n)
		}
	}
	return e
}

// lambertMergeProduct is lambertMergePowers on one product.
func lambertMergeProduct(e ast.Expr) ast.Expr {
	nums, dens, sign := collectMulFactors(e)
	type power struct {
		base     ast.Expr
		exponent ast.Expr
		count    int
	}
	var order []string
	byBase := map[string]*power{}
	coefficient := big.NewRat(1, 1)
	var expArg ast.Expr // the sum of the arguments of the exp factors
	add := func(f ast.Expr, scale int64) {
		if r, ok := evalNumericRationalConstant(f); ok && r.Sign() != 0 {
			if scale < 0 {
				r = new(big.Rat).Inv(r)
			}
			coefficient.Mul(coefficient, r)
			return
		}
		merged := lambertMergePowers(f)
		if c, ok := merged.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "exp") && len(c.Args) == 1 {
			arg := cloneExprAST(c.Args[0])
			if scale < 0 {
				arg = sfbpNegate(arg)
			}
			expArg = sfbpAdd(expArg, arg)
			return
		}
		base, exponent := lambertPowerOf(merged)
		if scale < 0 {
			exponent = sfbpNegate(cloneExprAST(exponent))
		}
		key := sfbpKey(base)
		if p, seen := byBase[key]; seen {
			p.exponent = ast.NewAdd(p.exponent, exponent)
			p.count++
			return
		}
		byBase[key] = &power{base: base, exponent: exponent, count: 1}
		order = append(order, key)
	}
	for _, f := range nums {
		add(f, 1)
	}
	for _, f := range dens {
		add(f, -1)
	}
	if coefficient.Sign() < 0 {
		sign, coefficient = -sign, coefficient.Neg(coefficient)
	}
	var top, bottom []ast.Expr
	if num := new(big.Rat).SetInt(coefficient.Num()); num.Cmp(big.NewRat(1, 1)) != 0 {
		top = append(top, sfbpRat(num))
	}
	if den := new(big.Rat).SetInt(coefficient.Denom()); den.Cmp(big.NewRat(1, 1)) != 0 {
		bottom = append(bottom, sfbpRat(den))
	}
	for _, key := range order {
		p := byBase[key]
		exponent := sfbpCanonicalOrder(p.exponent)
		if sfbpIsZero(exponent) {
			continue
		}
		negative := false
		if r, ok := evalNumericRationalConstant(exponent); ok && r.Sign() < 0 {
			negative, exponent = true, sfbpRat(new(big.Rat).Neg(r))
		} else if neg, okN := exponent.(*ast.UnaryExpr); okN && neg.Op == ast.UnaryMinus {
			negative, exponent = true, neg.Expr
		}
		factor := cloneExprAST(p.base)
		if r, ok := evalNumericRationalConstant(exponent); !ok || r.Cmp(big.NewRat(1, 1)) != 0 {
			factor = ast.NewPower(factor, exponent)
		}
		if negative {
			bottom = append(bottom, factor)
		} else {
			top = append(top, factor)
		}
	}
	if expArg != nil {
		if arg := sfbpCanonicalOrder(expArg); !sfbpIsZero(arg) {
			top = append(top, ast.NewCall("exp", arg))
		}
	}
	out := multiplyExprs(top)
	if len(bottom) > 0 {
		out = ast.NewDiv(out, multiplyExprs(bottom))
	}
	if sign < 0 {
		out = sfbpNegate(out)
	}
	return out
}

// affineAnswer is the chart u = a + b*x. See the file comment.
func (ls *lambertSetup) affineAnswer() (string, bool) {
	dU, ok := sfbpParse(computeDerivative(ls.u, ls.variable))
	if !ok {
		return "", false
	}
	slope := ls.inX.tidy(dU)
	if containsVariable(slope, ls.variable) {
		return "", false
	}
	w := ast.NewVar(ls.w)
	a := ls.inX.tidy(substituteSymbolAST(cloneExprAST(ls.u), ls.variable, sfbpZero()))
	xOfW := ast.NewDiv(ast.NewSub(ast.NewMul(w, ast.NewCall("exp", ast.NewVar(ls.w))), a), slope)
	jacobian := ast.NewDiv(ast.NewMul(ast.NewAdd(sfbpOne(), ast.NewVar(ls.w)), ast.NewCall("exp", ast.NewVar(ls.w))), cloneExprAST(slope))
	integrand := ast.NewMul(substituteSymbolAST(cloneExprAST(ls.image), ls.variable, xOfW), jacobian)
	tidied := ls.inW.tidy(integrand)
	// A pole of x in w: w*exp(w) - a in a denominator, a transcendental denominator of no closed form,
	// and the pipeline runs for minutes to say so (RUBI leaves these unintegrated).
	if lambertExpInDenominatorSum(tidied, ls.w) {
		return "", false
	}
	answer, okA := ls.inW.elementary(tidied)
	if !okA {
		return "", false
	}
	return ls.back(answer), true
}

// lambertPowerTerm is one addend unit*x^mu*f of the image, f free of the variable (a function of w) and
// unit the locally constant (g*x)^q*x^(-q) of a scaled factor, or nil.
type lambertPowerTerm struct {
	mu, f, unit ast.Expr
}

// lambertAddends splits the top-level sums and differences of e, leaving products as they are.
func lambertAddends(e ast.Expr) []ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner := lambertAddends(n.Expr)
		if n.Op != ast.UnaryMinus {
			return inner
		}
		out := make([]ast.Expr, len(inner))
		for i, t := range inner {
			out[i] = sfbpNegate(t)
		}
		return out
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return append(lambertAddends(n.Left), lambertAddends(n.Right)...)
		case ast.BinarySub:
			out := lambertAddends(n.Left)
			for _, t := range lambertAddends(n.Right) {
				out = append(out, sfbpNegate(t))
			}
			return out
		}
	}
	return []ast.Expr{e}
}

// readPowerTerm reads one addend as x^mu*f. First as a product of powers of the (scaled) variable and
// variable-free factors, which keeps symbolic exponents apart (x^(-1-2*n)*x^(1+2*n) is two opaque atoms to
// tidy); then through the logarithmic derivative mu = x*D(term)/term, which sees powers that are not
// written as factors.
func (ls *lambertSetup) readPowerTerm(term ast.Expr) (lambertPowerTerm, bool) {
	x := ast.NewVar(ls.variable)
	if m, ok := sfbpReadMonomial(term, ls.variable); ok && m.expArg == nil && m.logDen == nil && m.trigArg == nil {
		mu := ast.Expr(m.power)
		var unit ast.Expr
		if m.gamma != nil {
			mu = ast.NewAdd(mu, cloneExprAST(m.q))
			unit = ast.NewMul(ast.NewPower(ast.NewMul(cloneExprAST(m.gamma), x), cloneExprAST(m.q)),
				ast.NewPower(x, sfbpNegate(cloneExprAST(m.q))))
		}
		return lambertPowerTerm{mu: sfbpCanonicalOrder(mu), f: m.constant, unit: unit}, true
	}
	dTerm, ok := sfbpParse(computeDerivative(term, ls.variable))
	if !ok {
		return lambertPowerTerm{}, false
	}
	mu := ls.inX.tidy(ast.NewDiv(ast.NewMul(x, dTerm), cloneExprAST(term)))
	if containsVariable(mu, ls.variable) || containsVariable(mu, ls.w) {
		return lambertPowerTerm{}, false
	}
	f := ls.inX.tidy(ast.NewMul(cloneExprAST(term), ast.NewPower(x, sfbpCanonicalOrder(sfbpNegate(cloneExprAST(mu))))))
	if containsVariable(f, ls.variable) {
		return lambertPowerTerm{}, false
	}
	return lambertPowerTerm{mu: sfbpCanonicalOrder(mu), f: f}, true
}

// powerTerms reads the image as a sum of x^mu*f, over its written addends or, failing that, over the
// distributed ones.
func (ls *lambertSetup) powerTerms() ([]lambertPowerTerm, bool) {
	read := func(addends []ast.Expr) ([]lambertPowerTerm, bool) {
		if len(addends) == 0 || len(addends) > sfbpMaxTerms {
			return nil, false
		}
		out := make([]lambertPowerTerm, 0, len(addends))
		for _, a := range addends {
			t, ok := ls.readPowerTerm(a)
			if !ok {
				return nil, false
			}
			out = append(out, t)
		}
		return out, true
	}
	if terms, ok := read(lambertAddends(ls.image)); ok {
		return terms, true
	}
	return read(sfbpDistribute(ls.image))
}

// lambertPowerGroup is the terms of one k and one unit: they share kappa and are integrated together, so
// that the image in w is one sum where its parts may cancel.
type lambertPowerGroup struct {
	k, unit, f ast.Expr
}

// powerGroups gathers the terms by k = (mu+1)/n and unit.
func powerGroups(terms []lambertPowerTerm, n ast.Expr) []*lambertPowerGroup {
	var groups []*lambertPowerGroup
	byKey := map[string]*lambertPowerGroup{}
	for _, t := range terms {
		k := sfbpCanonicalOrder(ast.NewDiv(ast.NewAdd(cloneExprAST(t.mu), sfbpOne()), cloneExprAST(n)))
		key := sfbpKey(k) + "|"
		if t.unit != nil {
			key += sfbpKey(t.unit)
		}
		if g, seen := byKey[key]; seen {
			g.f = ast.NewAdd(g.f, cloneExprAST(t.f))
			continue
		}
		g := &lambertPowerGroup{k: k, unit: t.unit, f: cloneExprAST(t.f)}
		byKey[key] = g
		groups = append(groups, g)
	}
	return groups
}

// lambertPowerPlan is the image read in the chart u = c*x^n.
type lambertPowerPlan struct {
	n, c  ast.Expr
	terms []lambertPowerTerm
}

// powerPlan reads u as c*x^n and the image as a sum of x^mu*f; ok=false when either is something else.
func (ls *lambertSetup) powerPlan() (*lambertPowerPlan, bool) {
	monomial, ok := sfbpReadMonomial(ls.inX.tidy(cloneExprAST(ls.u)), ls.variable)
	if !ok || monomial.expArg != nil || monomial.logDen != nil || monomial.gamma != nil || monomial.trigArg != nil {
		return nil, false
	}
	n := sfbpCanonicalOrder(monomial.power)
	if sfbpIsZero(n) {
		return nil, false
	}
	terms, ok := ls.powerTerms()
	if !ok {
		return nil, false
	}
	return &lambertPowerPlan{n: n, c: monomial.constant, terms: terms}, true
}

// symbolicExponent reports n or some mu that is not a rational number: a parameter in an exponent of x.
func (p *lambertPowerPlan) symbolicExponent() bool {
	if _, ok := evalNumericRationalConstant(p.n); !ok {
		return true
	}
	for _, t := range p.terms {
		if _, ok := evalNumericRationalConstant(t.mu); !ok {
			return true
		}
	}
	return false
}

// powerAnswer is the chart u = c*x^n. See the file comment.
func (ls *lambertSetup) powerAnswer() (string, bool) {
	plan, ok := ls.powerPlan()
	if !ok {
		return "", false
	}
	return ls.powerPlanAnswer(plan)
}

// powerPlanAnswer integrates a plan group by group.
func (ls *lambertSetup) powerPlanAnswer(plan *lambertPowerPlan) (string, bool) {
	n := plan.n
	var answer ast.Expr
	for _, g := range powerGroups(plan.terms, n) {
		piece, okP := ls.powerPiece(g.k, g.f, n, plan.c)
		if !okP {
			return "", false
		}
		if g.unit != nil {
			piece = ast.NewMul(cloneExprAST(g.unit), piece)
		}
		answer = sfbpAdd(answer, piece)
	}
	if answer == nil {
		return "", false
	}
	return ls.back(answer), true
}

// powerPiece is kappa * int (1/n)*w^(k-1)*exp(k*w)*(1+w)*f dw for one k (the file comment), c the
// coefficient of u = c*x^n.
func (ls *lambertSetup) powerPiece(k, f, n, c ast.Expr) (ast.Expr, bool) {
	integrand := ast.Expr(ast.NewMul(ast.NewDiv(ast.NewAdd(sfbpOne(), ast.NewVar(ls.w)), cloneExprAST(n)), cloneExprAST(f)))
	if sfbpIsZero(k) {
		integrand = ast.NewDiv(integrand, ast.NewVar(ls.w))
	} else {
		integrand = ast.NewMul(integrand, ast.NewMul(
			ast.NewPower(ast.NewVar(ls.w), sfbpCanonicalOrder(ast.NewSub(cloneExprAST(k), sfbpOne()))),
			ast.NewCall("exp", ast.NewMul(cloneExprAST(k), ast.NewVar(ls.w)))))
	}
	inner, ok := ls.inW.elementary(ls.inW.tidy(integrand))
	if !ok {
		return nil, false
	}
	if kInt, isInt := sfbpSmallInteger(k); isInt {
		// kappa = c^(-k): x^(n*k) = (x^n)^k = (w*exp(w)/c)^k for an integer k.
		return ast.NewMul(ast.NewPower(cloneExprAST(c), ast.NewInteger(big.NewInt(-kInt))), inner), true
	}
	x := ast.NewVar(ls.variable)
	kappaPower := ast.NewMul(ast.NewPower(x, sfbpCanonicalOrder(ast.NewMul(cloneExprAST(n), cloneExprAST(k)))),
		ast.NewPower(ast.NewVar(ls.w), sfbpCanonicalOrder(sfbpNegate(cloneExprAST(k)))))
	kappa := ast.NewMul(kappaPower, ast.NewCall("exp", sfbpNegate(ast.NewMul(cloneExprAST(k), ast.NewVar(ls.w)))))
	// kappa goes into every term, where back() writes its exp and the term's as one.
	terms := sfbpDistribute(inner)
	if len(terms) > sfbpMaxTerms {
		terms = lambertAddends(inner)
	}
	var out ast.Expr
	for _, t := range terms {
		out = sfbpAdd(out, ast.NewMul(cloneExprAST(kappa), t))
	}
	return out, out != nil
}

// lambertWSubstitutionAnswers tries the power chart, then the affine chart, and returns the first answer
// that accept (the certificate against the original integrand) takes.
func lambertWSubstitutionAnswers(expr ast.Expr, variable string, params []string, accept func(string) bool) (string, bool) {
	ls, ok := newLambertSetup(expr, variable, params)
	if !ok {
		return "", false
	}
	for _, chart := range []func() (string, bool){ls.powerAnswer, ls.affineAnswer} {
		if answer, okC := lambertWRun(chart); okC && accept(answer) {
			return answer, true
		}
	}
	return "", false
}

// lambertWRequest parses a request with one call of W of the variable, and its parameters.
func lambertWRequest(expr, variable string, opts *IntegrateOptions) (ast.Expr, []string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(lambertWCalls(parsed, variable)) != 1 {
		return nil, nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	return parsed, params, true
}

// lambertWPowerChartPreCoreOutcome runs the power chart BEFORE the exact core, on a narrow shape: one call
// W(c*x^n), the integrand a sum of x^mu*F(W), and n or some mu holding a parameter. The core cannot read a
// symbolic power of x beside W(c*x^n): it builds exp(t*n) over its own logarithm and stops on "LambertW
// argument: power with non-integer exponent: ... algebraically dependent", an error, or grinds for a minute
// and declines (x^(-1-n)*(c*W(a*x^n))^(5/2), x^(-1+n)*(c*W(a*x^n))^(3/2): 90 s each, then the post-failure
// chart or the U = x^n substitution answered them). The w-image is the same as the post-failure chart's, so
// an elementary image gives an elementary answer. With every exponent of x numeric the core and the
// post-failure chain keep their order. A decline is "not handled"; an answer is checked against the original
// integrand.
func lambertWPowerChartPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork {
		return nil, false
	}
	lower := strings.ToLower(expr)
	if !strings.Contains(lower, "productlog") && !strings.Contains(lower, "lambert") {
		return nil, false
	}
	parsed, params, ok := lambertWRequest(expr, variable, opts)
	if !ok {
		return nil, false
	}
	ls, ok := newLambertSetup(parsed, variable, params)
	if !ok {
		return nil, false
	}
	plan, ok := ls.powerPlan()
	if !ok || !plan.symbolicExponent() {
		return nil, false
	}
	answer, ok := lambertWRun(func() (string, bool) { return ls.powerPlanAnswer(plan) })
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "lambert-w-power-chart pre-core not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "The substitution w = W(c*x^n), u = w*exp(w) (NIST Handbook 4.13.1, 4.13.4), dx/x = (1+w)/(n*w) dw, " +
		"run before the exact core because an exponent of x holds a parameter; the answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "lambert-w-substitution", "Lambert W Substitution", reason), true
}

// lambertWSubstitutionFallbackOutcome is the post-failure route of integrateExprPipeline.
func lambertWSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, params, ok := lambertWRequest(expr, variable, opts)
	if !ok {
		return nil, false
	}
	var ver *VerificationResult
	answer, ok := lambertWSubstitutionAnswers(parsed, variable, params, func(candidate string) bool {
		ver = verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !ver.Certifies() && os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "lambert-w-substitution not certified on %q: %s (%s)\n", expr, candidate, ver.Details)
		}
		return ver.Certifies()
	})
	if !ok {
		return nil, false
	}
	reason := "The substitution w = W(u), u = w*exp(w) (NIST Handbook 4.13.1, 4.13.4), integrated in w; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "lambert-w-substitution", "Lambert W Substitution", reason), true
}

// lambertWRun turns a panic in the exact arithmetic into a decline of that chart.
func lambertWRun(chart func() (string, bool)) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "lambert-w-substitution panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return chart()
}
