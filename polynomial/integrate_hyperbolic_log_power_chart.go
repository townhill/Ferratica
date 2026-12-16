package polynomial

// x^M times integer powers of hyperbolic calls of d*(a + b*log(c*x^n)), by the logarithmic chart into the
// exponential-carrier binomial image (RUBI 6.3, 6.4, 6.5, 6.6 families (e*x)^m*tanh(d*(a+b*log(c*x^n))),
// x^3*tanh(d*(a+b*log(c*x^n))), tanh(a+2*log(x))^p ...). Post-failure route, outermost request only.
//
// MATHEMATICS. Let g(x) = C x^k with C, k free of x (k = x g'/g), and w = log g(x). On every interval
// where g is nonzero, dw = (k/x) dx and log g = log C + k log x + 2 pi i j with j locally constant, so
// x^(M+1) = exp((M+1) log x) = exp(lam w) C^(-lam) with lam = (M+1)/k, again up to a factor locally
// constant in x. Hence for f = x^M * H(w),
//
//	int f dx = (C^(-lam)/k) int exp(lam w) H(w) dw,
//
// the exponential-carrier integral of integrate_hyperbolic_exp_carrier_binomial.go in the variable w
// with the (symbolic) exponent lam. The answer is written back by w -> log g(x) and accepted only by the
// check against the ORIGINAL integrand; a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func init() {
	rotationRouteFuncNames = append(rotationRouteFuncNames, runtime.FuncForPC(reflect.ValueOf(hyperbolicLogPowerChartFallbackOutcome).Pointer()).Name())
}

// logPowerExponent collects the exponent of x in the product f: x, x^g and (c*x)^g with x-free g add to
// the symbolic exponent; the constant c^g of (c*x)^g goes to the constant factor.
func logPowerFactors(e ast.Expr, variable string, negate bool, exps *[]ast.Expr, consts, rest *[]ast.Expr, restDen *[]ast.Expr, xNum, xDen *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			logPowerFactors(n.Left, variable, negate, exps, consts, rest, restDen, xNum, xDen)
			logPowerFactors(n.Right, variable, negate, exps, consts, rest, restDen, xNum, xDen)
			return
		case ast.BinaryDiv:
			logPowerFactors(n.Left, variable, negate, exps, consts, rest, restDen, xNum, xDen)
			logPowerFactors(n.Right, variable, !negate, exps, consts, rest, restDen, xNum, xDen)
			return
		case ast.BinaryPow:
			if !containsVariable(n.Right, variable) {
				if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == variable {
					add := cloneExprAST(n.Right)
					if negate {
						add = ast.NewMul(ast.NewInteger(big.NewInt(-1)), add)
					}
					*exps = append(*exps, add)
					recordXFactor(e, negate, xNum, xDen)
					return
				}
				if m, ok := n.Left.(*ast.BinaryExpr); ok && m.Op == ast.BinaryMul {
					var c ast.Expr
					if sym, okS := m.Right.(*ast.Symbol); okS && sym.Name == variable && !containsVariable(m.Left, variable) {
						c = m.Left
					} else if sym, okS := m.Left.(*ast.Symbol); okS && sym.Name == variable && !containsVariable(m.Right, variable) {
						c = m.Right
					}
					if c != nil {
						add := cloneExprAST(n.Right)
						cp := ast.Expr(ast.NewPower(cloneExprAST(c), cloneExprAST(n.Right)))
						if negate {
							add = ast.NewMul(ast.NewInteger(big.NewInt(-1)), add)
							cp = ast.NewDiv(ast.NewInteger(big.NewInt(1)), cp)
						}
						_ = cp
						*exps = append(*exps, add)
						recordXFactor(e, negate, xNum, xDen)
						return
					}
				}
			}
		}
	case *ast.Symbol:
		if n.Name == variable {
			one := ast.Expr(ast.NewInteger(big.NewInt(1)))
			if negate {
				one = ast.NewInteger(big.NewInt(-1))
			}
			*exps = append(*exps, one)
			recordXFactor(e, negate, xNum, xDen)
			return
		}
	}
	if negate {
		*restDen = append(*restDen, e)
	} else {
		*rest = append(*rest, e)
	}
}

func recordXFactor(e ast.Expr, negate bool, xNum, xDen *[]ast.Expr) {
	if negate {
		*xDen = append(*xDen, e)
	} else {
		*xNum = append(*xNum, e)
	}
}

// hyperbolicLogPowerImage returns the image exp(lam*w)*C^(-lam)/k*rest(w), the variable w and log g.
func hyperbolicLogPowerImage(parsed ast.Expr, variable string) (ast.Expr, ast.Expr, string, ast.Expr, bool) {
	var logs []*ast.CallExpr
	seen := map[string]bool{}
	var collect func(ast.Expr)
	collect = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				if key := sfbpKey(n); !seen[key] {
					seen[key] = true
					logs = append(logs, n)
				}
				return
			}
			for _, a := range n.Args {
				collect(a)
			}
		case *ast.BinaryExpr:
			collect(n.Left)
			collect(n.Right)
		case *ast.UnaryExpr:
			collect(n.Expr)
		}
	}
	collect(parsed)
	if len(logs) != 1 {
		return nil, nil, "", nil, false
	}
	logCall := logs[0]
	g := logCall.Args[0]
	k, ok := logArgumentExponent(g, variable)
	if !ok {
		return nil, nil, "", nil, false
	}
	var exps, consts, rest, restDen, xNum, xDen []ast.Expr
	logPowerFactors(parsed, variable, false, &exps, &consts, &rest, &restDen, &xNum, &xDen)
	var M ast.Expr = ast.NewInteger(big.NewInt(0))
	if len(exps) > 0 {
		M = nil
	}
	for _, e := range exps {
		if M == nil {
			M = e
		} else {
			M = ast.NewAdd(M, e)
		}
	}
	w := freshVariableName("w", parsed)
	join := func(fs []ast.Expr) ast.Expr {
		var p ast.Expr
		for _, f := range fs {
			if p == nil {
				p = cloneExprAST(f)
			} else {
				p = ast.NewMul(p, cloneExprAST(f))
			}
		}
		return p
	}
	num, den := join(rest), join(restDen)
	var restExpr ast.Expr = ast.NewInteger(big.NewInt(1))
	if num != nil {
		restExpr = num
	}
	if den != nil {
		restExpr = ast.NewDiv(restExpr, den)
	}
	restExpr = replaceSubtreeByKey(restExpr, sfbpKey(logCall), ast.NewVar(w))
	if containsVariable(restExpr, variable) {
		return nil, nil, "", nil, false
	}
	// lam = (M+1)/k.
	lam := ast.NewDiv(ast.NewAdd(M, ast.NewInteger(big.NewInt(1))), cloneExprAST(k))
	carrier := ast.NewCall("exp", ast.NewMul(cloneExprAST(lam), ast.NewVar(w)))
	image := ast.NewDiv(ast.NewMul(carrier, restExpr), cloneExprAST(k))
	// R = (x-power factors as written) * x / exp(lam*log g): the value of x^(M+1) / exp(lam*w) is locally
	// constant in x but its constant depends on the branch of log g, so it is carried as this explicit ratio.
	xp := join(xNum)
	if xp == nil {
		xp = ast.NewInteger(big.NewInt(1))
	}
	xp = ast.NewMul(xp, ast.NewVar(variable))
	if d := join(xDen); d != nil {
		xp = ast.NewDiv(xp, d)
	}
	ratio := ast.NewDiv(xp, ast.NewCall("exp", ast.NewMul(cloneExprAST(lam), cloneExprAST(logCall))))
	return image, ratio, w, cloneExprAST(logCall), true
}

func hyperbolicLogPowerChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !hasHyperbolicOf(parsed, variable) {
		return nil, false
	}
	image, ratio, w, logCall, ok := hyperbolicLogPowerImage(parsed, variable)
	if !ok {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	text, ok := expCarrierAnswer(image, w, params, opts)
	if !ok {
		return nil, false
	}
	ans := mustParseOrNil(text)
	if ans == nil {
		return nil, false
	}
	answer := strings.TrimSpace(formatExpr(ast.NewMul(ratio, substituteSymbolAST(ans, w, logCall))))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "hyperbolic-log-power-chart not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "w = log(c*x^n), x^(M+1) = exp(lam*w) C^(-lam) with lam = (M+1)/k: the integrand becomes exp(lam*w) times hyperbolic powers of an affine " +
		"function of w, integrated through t = exp(u) in the Gauss hypergeometric function; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-log-power-chart", "Hyperbolic Logarithmic Power Chart", reason), true
}
