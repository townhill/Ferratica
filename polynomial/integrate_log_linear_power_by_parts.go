package polynomial

// Integration by parts for  W(x) * (A + B*log(arg))  with W = lin^m a power of one linear form
// lin = alpha + beta*x (m symbolic or rational, m != -1) and arg = c * base^p with c free of x
// (RUBI 2.x: (f*x)^m*log(c*(d+e*x^3)^p) and (f+g*x)^m*(a+b*log(c*(d+e*x)^n))).
//
// With P = lin^(m+1)/(beta*(m+1)) (D P = lin^m exactly, principal powers) and L = log(arg), the user's log
// call being kept AS WRITTEN (log(c*base^p) = log(c)+p*log(base) only up to a locally constant term,
// so the log symbol is treated as an opaque u with D u = p*base'/base, the logarithmic derivative of arg:
// the same value for every branch, Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2), Thm 1):
//
//	int W (A + B L) dx = A*P + B*( P*L - int P * (D arg/arg) dx ).
//
// The remainder P*p*base'/base is a binomial product (a 2F1, NIST 15.2.1 via
// integrate_binomial_hypergeometric.go) in x when lin = beta*x and base = d+e*x^k, and, when base = d+e*x is
// linear, a binomial in U = lin: base = (d - e*alpha/beta) + (e/beta) U, int R(lin) dx = (1/beta) int R(U) dU.
// The answer is certified against the original integrand by the caller.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func logPartsAnswer(expr ast.Expr, variable string) (string, bool) {
	nums, dens, _ := collectMulFactors(expr)
	if len(dens) > 0 {
		return "", false
	}
	// One factor A + B*log(arg) (or a bare c*log(arg)), the others a single power of a linear form.
	var linExpr, linPower ast.Expr
	var A, B ast.Expr
	var logCall *ast.CallExpr
	for _, f := range nums {
		if !exprDependsOnVariable(f, variable) {
			return "", false // constants are folded into B and A below
		}
		if a, b, l, ok := logPartsSplit(f, variable); ok && logCall == nil {
			A, B, logCall = a, b, l
			continue
		}
		if linPower != nil {
			return "", false
		}
		linPower = f
	}
	if logCall == nil || linPower == nil {
		return "", false
	}
	base, rat, sym, ok := peelRadicalFactor(linPower, variable)
	if !ok {
		return "", false
	}
	m, ok := peeledExpForm(rat, sym)
	if !ok {
		return "", false
	}
	poly, ok := parseXPolynomial(base, variable)
	if !ok || poly.deg != 1 {
		return "", false
	}
	linExpr = base
	alpha, beta := orLiteralZero(poly.coef[0]), poly.coef[1]
	s := m.plusConst(big.NewRat(1, 1))
	if s.isZero() {
		return "", false
	}
	one := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	P := ast.NewDiv(ast.NewPower(cloneExprAST(linExpr), s.expr()), ast.NewMul(cloneExprAST(beta), s.expr()))
	// log-derivative of arg = c * base^p.
	argBase, p, ok := logPartsArg(logCall.Args[0], variable)
	if !ok {
		return "", false
	}
	two := func(v float64) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).SetFloat64(v)) }
	_ = two
	lit := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	var remainder ast.Expr
	ap, okLin := parseXPolynomial(argBase, variable)
	if okLin && ap.deg == 1 {
		// base = d + e*x: Rem = p*e/(beta^2*s) * (1/a0) * U^(s+1)/(s+1) * 2F1(s+1, 1; s+2; -(b0/a0) U), U = lin,
		// a0 = d - e*alpha/beta, b0 = e/beta (Lemma A with n = 1 and t = -1, NIST 15.2.1 / 15.4.6 termwise).
		d0, e1 := orLiteralZero(ap.coef[0]), ap.coef[1]
		a0 := ast.NewSub(cloneExprAST(d0), ast.NewDiv(ast.NewMul(cloneExprAST(e1), cloneExprAST(alpha)), cloneExprAST(beta)))
		b0 := ast.NewDiv(cloneExprAST(e1), cloneExprAST(beta))
		s1 := s.plusConst(big.NewRat(1, 1))
		if s1.isNonpositiveInteger() {
			return "", false
		}
		U := cloneExprAST(linExpr)
		f2 := ast.NewCall("Hypergeometric2F1", s1.expr(), lit(1), s1.plusConst(big.NewRat(1, 1)).expr(),
			negateExprAST(ast.NewMul(ast.NewDiv(b0, cloneExprAST(a0)), cloneExprAST(U))))
		coef := ast.NewDiv(ast.NewMul(cloneExprAST(p), cloneExprAST(e1)), ast.NewMul(ast.NewMul(cloneExprAST(beta), cloneExprAST(beta)), ast.NewMul(s.expr(), a0)))
		remainder = ast.NewMul(coef, ast.NewMul(ast.NewDiv(ast.NewPower(U, s1.expr()), s1.expr()), f2))
	} else {
		// lin = beta*x (alpha = 0) and base = d + e*x^k: with (beta x)^s = x^s * unit, unit = (beta x)^s/x^s,
		// Rem = p*k*e/(beta*s) * unit * (1/d) * x^(s+k)/(s+k) * 2F1(sigma, 1; sigma+1; -(e/d) x^k), sigma = (s+k)/k.
		if !isZeroASTLit(alpha) {
			return "", false
		}
		groups := map[int64]*binomialGroup{}
		if !collectBinomialTerms(argBase, 1, variable, groups) || len(groups) != 2 {
			return "", false
		}
		var k int64
		var d0, e1 ast.Expr
		for key, g := range groups {
			ex, _ := binomialGroupExpr(g)
			if ex == nil {
				return "", false
			}
			if key == 0 {
				d0 = ex
			} else {
				k, e1 = key, ex
			}
		}
		if d0 == nil || e1 == nil || k == 0 {
			return "", false
		}
		sk := s.plusConst(big.NewRat(k, 1))
		sigma, ok := parseExpForm(ast.NewDiv(sk.expr(), lit(k)))
		if !ok || sigma.isNonpositiveInteger() || sk.isZero() {
			return "", false
		}
		x := ast.NewVar(variable)
		unit := ast.NewDiv(ast.NewPower(cloneExprAST(linExpr), s.expr()), ast.NewPower(cloneExprAST(x), s.expr()))
		f2 := ast.NewCall("Hypergeometric2F1", sigma.expr(), lit(1), sigma.plusConst(big.NewRat(1, 1)).expr(),
			negateExprAST(ast.NewMul(ast.NewDiv(cloneExprAST(e1), cloneExprAST(d0)), ast.NewPower(cloneExprAST(x), lit(k)))))
		coef := ast.NewDiv(ast.NewMul(ast.NewMul(cloneExprAST(p), lit(k)), cloneExprAST(e1)), ast.NewMul(ast.NewMul(cloneExprAST(beta), s.expr()), cloneExprAST(d0)))
		remainder = ast.NewMul(coef, ast.NewMul(unit, ast.NewMul(ast.NewDiv(ast.NewPower(cloneExprAST(x), sk.expr()), sk.expr()), f2)))
	}
	_ = one
	boundary := ast.NewAdd(ast.NewMul(cloneExprAST(A), cloneExprAST(P)), ast.NewMul(cloneExprAST(B), ast.NewMul(cloneExprAST(P), cloneExprAST(logCall))))
	out := ast.NewSub(boundary, ast.NewMul(cloneExprAST(B), remainder))
	return formatExpr(rewriteNeutralElements(out)), true
}

func isZeroASTLit(e ast.Expr) bool {
	r, ok := evalNumericRationalConstant(e)
	return ok && r.Sign() == 0
}

func computeDerivativeAST(e ast.Expr, variable string) ast.Expr {
	text := computeDerivative(e, variable)
	out, err := parseStandaloneExpr(text)
	if err != nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	return out
}

// logPartsSplit reads f as A + B*log(arg) (A, B free of x, A may be absent) or c*log(arg).
func logPartsSplit(f ast.Expr, variable string) (A, B ast.Expr, l *ast.CallExpr, ok bool) {
	terms := trigChartFlattenSum(f)
	zero := ast.Expr(ast.NewNumberLiteral(big.NewRat(0, 1)))
	A = zero
	for _, t := range terms {
		if !exprDependsOnVariable(t, variable) {
			A = ast.NewAdd(A, t)
			continue
		}
		if l != nil {
			return nil, nil, nil, false
		}
		coef := []ast.Expr{}
		for _, g := range flattenMulFactors(t) {
			if c, isCall := g.(*ast.CallExpr); isCall && c.Callee != nil && strings.ToLower(c.Callee.Name) == "log" && len(c.Args) == 1 && l == nil {
				l = c
				continue
			}
			if exprDependsOnVariable(g, variable) {
				return nil, nil, nil, false
			}
			coef = append(coef, g)
		}
		if l == nil {
			return nil, nil, nil, false
		}
		B = multiplyExprs(coef)
	}
	return A, B, l, l != nil
}

// logPartsArg reads arg = c * base^p (c, p free of x; p = 1 for a bare base).
func logPartsArg(arg ast.Expr, variable string) (base, p ast.Expr, ok bool) {
	for _, g := range flattenMulFactors(arg) {
		if !exprDependsOnVariable(g, variable) {
			continue
		}
		if base != nil {
			return nil, nil, false
		}
		if b, isPow := g.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow && !exprDependsOnVariable(b.Right, variable) {
			base, p = b.Left, b.Right
		} else {
			base, p = g, ast.NewNumberLiteral(big.NewRat(1, 1))
		}
	}
	return base, p, base != nil
}

// logPartsFallbackOutcome is the post-failure route.
func logPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !strings.Contains(strings.ToLower(expr), "log(") {
		return nil, false
	}
	answer, ok := logPartsRun(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "log-power-by-parts not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Integration by parts int W (A+B*log(arg)) = A*P + B*(P*log(arg) - int P*(D arg/arg)), P = antiderivative of the power W of a linear form, " +
		"the user's log call kept as written; the remainder is a binomial product, a Gauss 2F1 (NIST Handbook 15.2.1, 15.4.6) by integrate_binomial_hypergeometric.go. " +
		"The answer was checked against the original integrand by branch-aware complex-AD differentiation at two parameter sets."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "log-power-by-parts", "Logarithm Times Power by Parts", reason), true
}

func logPartsRun(parsed ast.Expr, variable string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return logPartsAnswer(parsed, variable)
}
