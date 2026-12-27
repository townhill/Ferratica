package polynomial

// A polynomial in x times a half-integer power of b*tanh(u), u = alpha*x + beta (RUBI 6.3 (c+d*x)*(b*tanh(e+f*x))^(n/2),
// batch 25). Post-failure route, outermost request only.
//
// MATHEMATICS. Put w = sqrt(T), T = b*tanh(u), so T^q = w^(2q) (both exp(q log T)), tanh(u) = w^2/b and
// u = atanh(w^2/b), x = (u - beta)/alpha, dx = du/alpha with du/dw = (2 w/b)/(1 - w^4/b^2) (derivative of atanh(w^2/b)). The
// image P((atanh(w^2/b) - beta)/alpha) w^(2q) (2 w/(b alpha))/(1 - w^4/b^2) is a polynomial in the logarithm-like symbol
// atanh(w^2/b) times a rational function of w, integrated by the full pipeline (the log-polylog reduction with atanh as a
// symbol, integrate inverse_hyperbolic_log_polylog.go); w is replaced by sqrt(b*tanh(u)) in its answer, where
// atanh(w^2/b) = atanh(tanh(u)) equals u up to a locally constant multiple of i*pi (a branch constant, so the derivative is
// unaffected). The answer is accepted only by verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand. A decline
// is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func hyperbolicTanhPowerFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !strings.Contains(expr, "tanh") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var nums, dens []ast.Expr
	spsTopFactors(parsed, false, &nums, &dens)
	radical, q := ast.Expr(nil), (*big.Rat)(nil)
	var rest []ast.Expr
	take := func(f ast.Expr, inv bool) bool {
		base, r := f, big.NewRat(1, 1)
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			if rr, okR := ratOfExpr(p.Right); okR {
				base, r = p.Left, rr
			}
		} else if c, ok := f.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "sqrt") && len(c.Args) == 1 {
			base, r = c.Args[0], big.NewRat(1, 2)
		}
		if !strings.Contains(formatExpr(base), "tanh") {
			rest = append(rest, f)
			return true
		}
		if inv {
			r = new(big.Rat).Neg(r)
		}
		if radical != nil || !hcpIsHalfOdd(r) {
			return false
		}
		radical, q = base, r
		return true
	}
	for _, f := range nums {
		if !take(f, false) {
			return nil, false
		}
	}
	var restDen []ast.Expr
	for _, f := range dens {
		if strings.Contains(formatExpr(f), "tanh") {
			if !take(f, true) {
				return nil, false
			}
			continue
		}
		restDen = append(restDen, f)
	}
	if radical == nil {
		return nil, false
	}
	// T = [b *] tanh(u).
	var coef ast.Expr
	var th *ast.CallExpr
	switch t := radical.(type) {
	case *ast.CallExpr:
		th = t
	case *ast.BinaryExpr:
		if t.Op != ast.BinaryMul {
			return nil, false
		}
		if c, ok := t.Right.(*ast.CallExpr); ok && !containsVariable(t.Left, variable) {
			th, coef = c, t.Left
		} else if c, ok := t.Left.(*ast.CallExpr); ok && !containsVariable(t.Right, variable) {
			th, coef = c, t.Right
		}
	}
	if th == nil || th.Callee == nil || !strings.EqualFold(th.Callee.Name, "tanh") || len(th.Args) != 1 {
		return nil, false
	}
	alpha, beta, ok := hepAffine(th.Args[0], variable)
	if !ok {
		return nil, false
	}
	wVar := freshVariableName("w", parsed)
	var b ast.Expr = itsNum(1)
	if coef != nil {
		b = coef
	}
	// x = (atanh(w^2/b) - beta)/alpha.
	theta := ast.NewCall("atanh", ast.NewDiv(ast.NewPower(ast.NewVar(wVar), itsNum(2)), cloneExprAST(b)))
	var xExpr ast.Expr = cloneExprAST(theta)
	if beta != nil {
		xExpr = ast.NewSub(xExpr, cloneExprAST(beta))
	}
	xExpr = ast.NewDiv(xExpr, cloneExprAST(alpha))
	var img ast.Expr = itsNum(1)
	for _, f := range rest {
		if containsVariable(f, wVar) {
			return nil, false
		}
		img = ast.NewMul(img, substituteSymbolAST(cloneExprAST(f), variable, xExpr))
	}
	for _, f := range restDen {
		img = ast.NewDiv(img, substituteSymbolAST(cloneExprAST(f), variable, xExpr))
	}
	if containsVariable(img, variable) {
		return nil, false
	}
	w2q := ast.NewPower(ast.NewVar(wVar), ast.NewNumberLiteral(new(big.Rat).Mul(q, big.NewRat(2, 1))))
	jac := ast.NewDiv(ast.NewMul(itsNum(2), ast.NewVar(wVar)),
		ast.NewMul(ast.NewMul(cloneExprAST(b), cloneExprAST(alpha)), ast.NewSub(itsNum(1), ast.NewPower(ast.NewDiv(ast.NewPower(ast.NewVar(wVar), itsNum(2)), cloneExprAST(b)), itsNum(2)))))
	img = ast.NewMul(ast.NewMul(img, w2q), jac)
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	inner, err := integrateInnerOutcome(strings.TrimSpace(formatExpr(img)), wVar, params)
	if err != nil || inner == nil {
		return nil, false
	}
	text := strings.TrimSpace(inner.Formatted)
	if text == "" || isNonElementaryOutputString(text) || strings.Contains(strings.ToLower(text), "non-elementary") {
		return nil, false
	}
	// The symbol theta = atanh(w^2/b) of the image becomes u itself (not atanh(tanh(u)), which differs from u by a branch constant that
	// would shift the polynomial factor): with F(w, theta) the nested answer and d theta/dx = alpha on both sides, the chain rule gives
	// d/dx F(w(x), u(x)) = g(w, u) w'(x), the original integrand, on every branch.
	arg := ast.NewDiv(ast.NewPower(ast.NewVar(wVar), itsNum(2)), cloneExprAST(b))
	root := ast.NewCall("sqrt", cloneExprAST(radical))
	answer, ok := hthSubstituteAnswer(text, wVar, func(e ast.Expr) ast.Expr {
		return substituteSymbolAST(hthReplaceTheta(e, arg, th.Args[0]), wVar, root)
	}, parsed)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, false
	}
	reason := "w = sqrt(b*tanh(u)): x = (atanh(w^2/b) - beta)/alpha, the image a polynomial in atanh(w^2/b) times a rational function of w, " +
		"integrated by the full pipeline; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-tanh-power-substitution", "Hyperbolic Tangent Power Substitution", reason), true
}

// hthSubstituteAnswer applies the back-substitution subst to the text of an answer in w. A root sum
// Σ_{z: P(z) = 0} c(z)*log(v(z, w)) is not parser syntax, so its coefficient and argument are rewritten apart from the rest and
// the sum is printed again over the same roots. The roots of P must be constants: P may not mention w. The bound variable is
// renamed when the original integrand uses its name, since x or a parameter z would otherwise be captured by the sum.
func hthSubstituteAnswer(text, wVar string, subst func(ast.Expr) ast.Expr, integrand ast.Expr) (string, bool) {
	if !answerHasRootSum(text) {
		ans := mustParseOrNil(text)
		if ans == nil {
			return "", false
		}
		return strings.TrimSpace(formatExpr(subst(ans))), true
	}
	template, blocks, err := rsBuildEnvExpr(text)
	if err != nil || template == nil || len(blocks) == 0 {
		return "", false
	}
	coeffs, args := make([]ast.Expr, len(blocks)), make([]ast.Expr, len(blocks))
	for i, b := range blocks {
		if b.zVar == "" || b.zVar == wVar || exprMentionsSymbol(b.rootPoly, wVar) {
			return "", false
		}
		coeff, arg := b.coeff, b.arg
		if exprMentionsSymbol(integrand, b.zVar) {
			// Free of the names of the integrand, of w and of everything in this block.
			every := ast.NewAdd(ast.NewAdd(integrand, ast.NewVar(wVar)), ast.NewAdd(b.rootPoly, ast.NewAdd(coeff, arg)))
			fresh := freshVariableName(b.zVar, every)
			rename := func(e ast.Expr) ast.Expr { return substituteSymbolAST(cloneExprAST(e), b.zVar, ast.NewVar(fresh)) }
			poly := rename(b.rootPoly)
			coeff, arg = rename(coeff), rename(arg)
			blocks[i] = numericRootSumBlock{zVar: fresh, rootPoly: poly, coeff: coeff, arg: arg,
				condSrc: formatExpr(poly) + " = 0", coeffSrc: "(" + formatExpr(coeff) + ")", argSrc: formatExpr(arg)}
		}
		coeffs[i], args[i] = subst(coeff), subst(arg)
	}
	tmpl, _, err := extractNumericRootSums(text)
	if err != nil {
		return "", false
	}
	return renderTransportedRootSum(tmpl, template, subst(template), blocks, coeffs, args)
}

// hthIsAtanh reports a spelling of the inverse hyperbolic tangent the parser and the builder read.
func hthIsAtanh(name string) bool {
	switch strings.ToLower(name) {
	case "atanh", "arctanh", "artanh":
		return true
	}
	return false
}

// hthReplaceTheta replaces every inverse hyperbolic tangent of arg, in any spelling, by u.
func hthReplaceTheta(e ast.Expr, arg ast.Expr, u ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: hthReplaceTheta(n.Expr, arg, u)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: hthReplaceTheta(n.Left, arg, u), Right: hthReplaceTheta(n.Right, arg, u)}
	case *ast.CallExpr:
		if n.Callee != nil && hthIsAtanh(n.Callee.Name) && len(n.Args) == 1 && sfbpKey(n.Args[0]) == sfbpKey(arg) {
			return cloneExprAST(u)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = hthReplaceTheta(a, arg, u)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// spsTopFactors splits e into the multiplicative factors with a reciprocal flag.
func spsTopFactors(e ast.Expr, inv bool, nums, dens *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			spsTopFactors(n.Left, inv, nums, dens)
			spsTopFactors(n.Right, inv, nums, dens)
			return
		}
		if n.Op == ast.BinaryDiv {
			spsTopFactors(n.Left, inv, nums, dens)
			spsTopFactors(n.Right, !inv, nums, dens)
			return
		}
	}
	if inv {
		*dens = append(*dens, e)
	} else {
		*nums = append(*nums, e)
	}
}
