package polynomial

// F(W)*dW with W = c*x^p, p symbolic, when the integrand carries log(W) and powers of x whose exponents are
// integer shifts of integer multiples of p (RUBI batch 21, Maxima 3.1: log(a*x^(1-n))/(a*x-x^n)).
//
// With W = c*x^p (the argument of the user's logarithm, kept as written) and E = x^p = exp(p*Log x), the
// chain rule gives dW/dx = p*W/x (Bronstein, Symbolic Integration I, Lemma 3.2.2). A power x^q with
// q = alpha*p + beta, alpha and beta integers, is x^beta * E^alpha EXACTLY (E^alpha = exp(alpha*p*Log x) for
// an integer alpha), and E = W/c. Write the integrand f as F(x, W) with every power of x replaced so; then
//
//	f dx = G(W) dW,   G(W) = f*x/(p*W),
//
// provided G is free of x after cancellation (otherwise decline). G is integrated in W (the pipeline as a
// nested request, else the logarithm-polylogarithm engine: d/dW Li_2(1-W) = log(W)/(1-W), NIST Handbook
// 25.12.1 with z = 1-W), and the user's W is written back. The answer is certified against the ORIGINAL
// integrand by complex AD and on the real axis. A POST-FAILURE fallback for the outermost request only.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const lpcMaxAlpha = 4

// lpcShift writes q = alpha*p + beta; ok=false unless alpha is a nonzero integer and beta an integer.
func lpcShift(q, p ast.Expr, s *sfbpEngine) (alpha int, beta int64, ok bool) {
	for a := -lpcMaxAlpha; a <= lpcMaxAlpha; a++ {
		if a == 0 {
			continue
		}
		diff := s.tidy(ast.NewSub(cloneExprAST(q), ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(a), 1)), cloneExprAST(p))))
		if r, okR := evalNumericRationalConstant(diff); okR && r.IsInt() && r.Num().IsInt64() {
			return a, r.Num().Int64(), true
		}
	}
	return 0, 0, false
}

// lpcRewrite replaces x^q by x^beta*(W/c)^alpha for every symbolic power of x.
func lpcRewrite(e ast.Expr, variable string, p, c ast.Expr, w string, s *sfbpEngine) (ast.Expr, bool) {
	good := true
	var rec func(ast.Expr) ast.Expr
	rec = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if sy, isSym := v.Left.(*ast.Symbol); isSym && sy.Name == variable {
					if _, numeric := evalNumericRationalConstant(v.Right); numeric {
						return n
					}
					alpha, beta, ok := lpcShift(v.Right, p, s)
					if !ok {
						good = false
						return n
					}
					ratio := ast.NewPower(ast.NewDiv(ast.NewVar(w), cloneExprAST(c)), ast.NewNumberLiteral(big.NewRat(int64(alpha), 1)))
					return ast.NewMul(ast.NewPower(ast.NewVar(variable), ast.NewNumberLiteral(big.NewRat(beta, 1))), ratio)
				}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: rec(v.Left), Right: rec(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: rec(v.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = rec(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		}
		return n
	}
	out := rec(e)
	return out, good
}

// lpcFindLog returns the single log(c*x^p) call with p free of x and not numeric.
func lpcFindLog(e ast.Expr, variable string) (call *ast.CallExpr, c, p ast.Expr, ok bool) {
	var found []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if name, cc := epCallName(v); name == "log" && len(cc.Args) == 1 && containsVariable(v, variable) {
				found = append(found, cc)
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(e)
	if len(found) == 0 {
		return nil, nil, nil, false
	}
	key := sfbpKey(found[0])
	for _, f := range found {
		if sfbpKey(f) != key {
			return nil, nil, nil, false
		}
	}
	var num, den []ast.Expr
	epFlattenMul(found[0].Args[0], &num, &den)
	c = ebOne()
	for _, f := range num {
		if !containsVariable(f, variable) {
			c = ast.NewMul(c, cloneExprAST(f))
			continue
		}
		pw, okP := lcwXPower(f, variable)
		if !okP || p != nil {
			return nil, nil, nil, false
		}
		p = pw
	}
	for _, f := range den {
		if containsVariable(f, variable) {
			return nil, nil, nil, false
		}
		c = ast.NewDiv(c, cloneExprAST(f))
	}
	if p == nil {
		return nil, nil, nil, false
	}
	if _, numeric := evalNumericRationalConstant(p); numeric {
		return nil, nil, nil, false
	}
	return found[0], c, p, true
}

func lpcAnswer(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	call, c, p, ok := lpcFindLog(parsed, variable)
	if !ok {
		return "", false
	}
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	w := freshVariableName("Wlpc", parsed)
	wv := ast.NewVar(w)
	withW := sfbpReplaceSubexpr(cloneExprAST(parsed), sfbpKey(call), ast.NewCall("log", wv))
	rewritten, ok := lpcRewrite(withW, variable, p, c, w, s)
	if !ok {
		return "", false
	}
	g := s.tidy(ast.NewDiv(ast.NewMul(rewritten, ast.NewVar(variable)), ast.NewMul(cloneExprAST(p), cloneExprAST(wv))))
	if containsVariable(g, variable) {
		lpDebug("log-power-chart: G still depends on x: %s", formatExpr(g))
		return "", false
	}
	// log(W) is a log of the new variable: the sub-integral is a request in W.
	gAST, errs := parser.Parse(strings.TrimSpace(formatExpr(g)))
	if len(errs) > 0 || gAST == nil {
		return "", false
	}
	inW, ok := lbptTerm(gAST, w, params, opts)
	if !ok {
		return "", false
	}
	userW := ast.NewMul(cloneExprAST(c), ast.NewPower(ast.NewVar(variable), cloneExprAST(p)))
	total := substituteSymbolAST(inW, w, userW)
	return strings.TrimSpace(formatExpr(total)), true
}

// logPowerChartFallbackOutcome is the post-failure route; see the file comment.
func logPowerChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !strings.Contains(strings.ToLower(expr), "log(") {
		return nil, false
	}
	reason := "Substitution W = c*x^p, the argument of the user's logarithm (dW/dx = p*W/x), integrated in W by the logarithm-polylogarithm engine (NIST Handbook 25.12.1); " +
		"the answer was checked against the original integrand by complex AD and on the real axis."
	run := func(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
		defer func() {
			if r := recover(); r != nil {
				answer, ok = "", false
			}
		}()
		return lpcAnswer(parsed, variable, params, opts)
	}
	out, ok := lpRouteOutcome(expr, variable, failed, opts, user, "log-power-chart", run, "log-power-chart", "Logarithm Power Chart", reason)
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" && !ok {
		fmt.Fprintf(os.Stderr, "log-power-chart: no answer for %q\n", expr)
	}
	return out, ok
}
