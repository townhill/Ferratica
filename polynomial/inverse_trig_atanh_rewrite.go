package polynomial

// arctan through atanh: post-failure route (RUBI batch 24, 5.3 "Special" tables):
//
//	x*(a+b*arctan(c*x^2))^2,  (a+b*arctan(c*x^3))^3/x^4,  (a+b*arctan(c*x))^2/(d+e*x)^2,  arctan(x)*log(1+x^2)/x^3.
//
// MATHEMATICS. On the principal branches, NIST Handbook 4.23.26 gives arctan z = (i/2) ln((i+z)/(i-z)) =
// (i/2) ln((1-iz)/(1+iz)) for z/i outside (-inf,-1] and [1,inf), and 4.37.24 gives
// arctanh w = (1/2) ln((1+w)/(1-w)) for w outside the same two rays; with w = i z the domains coincide and
//
//	arctan(z) = -i * atanh(i*z),
//
// both sides having the derivative 1/(1+z^2). The integrand is rewritten
// with this identity and handed to the pipeline as an ordinary request, where the atanh machinery
// (inverse_hyperbolic_log_polylog.go: Li_2 pair function and polylogarithm ladder, NIST 25.12.1-25.12.2,
// roots of 1 - (i*g)^2 over the algebraic closure) answers it. The imaginary unit is the constant i of the
// parser. An atanh polylogarithm answer for the rewritten integrand is an antiderivative of the original
// one because the integrands are equal as functions.
//
// ACCEPTANCE. The inner answer is never trusted: it is certified against the ORIGINAL integrand by the
// branch-aware complex-AD certificate and by the real-axis check lpRealAxisAccept. A decline is "not
// handled", never a verdict.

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

var arctanAtanhRewriteFuncName string

func init() {
	arctanAtanhRewriteFuncName = runtime.FuncForPC(reflect.ValueOf(arctanAtanhRewriteFallbackOutcome).Pointer()).Name()
}

func itaIsArctanCall(c *ast.CallExpr) bool {
	if c == nil || c.Callee == nil || len(c.Args) != 1 {
		return false
	}
	switch strings.ToLower(c.Callee.Name) {
	case "arctan", "atan":
		return true
	}
	return false
}

// itaRewrite replaces every arctan(g) of the variable by (-i)*atanh(i*g); count is the number replaced.
func itaRewrite(e ast.Expr, variable string) (out ast.Expr, count int) {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			var c int
			args[i], c = itaRewrite(a, variable)
			count += c
		}
		if itaIsArctanCall(n) && containsVariable(n, variable) {
			inner := ast.NewMul(ast.NewVar("i"), args[0])
			return ast.NewMul(sfbpNegate(ast.NewVar("i")), ast.NewCall("atanh", inner)), count + 1
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, count
	case *ast.BinaryExpr:
		l, cl := itaRewrite(n.Left, variable)
		r, cr := itaRewrite(n.Right, variable)
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, cl + cr
	case *ast.UnaryExpr:
		x, c := itaRewrite(n.Expr, variable)
		return &ast.UnaryExpr{Op: n.Op, Expr: x}, c
	}
	return e, 0
}

func itaDebug(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "arctan-atanh-rewrite: "+format+"\n", args...)
	}
}

// arctanAtanhRewriteFallbackOutcome is the post-failure route of integrateExprPipeline.
func arctanAtanhRewriteFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	// Not again inside its own image.
	if routeFramesOnStack(arctanAtanhRewriteFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	// The batch-15 Appell by-parts route owns its exact case (m+1) + n*(p+1) = 0 (integrate_appell_by_parts.go):
	// the rewritten request would answer it through the atanh by-parts route first (RUBI batch 25 merge).
	if _, _, ver, ok := appellByPartsAnswer(parsed, variable); ok && ver != nil && ver.Certifies() {
		return nil, false
	}
	// The imaginary unit is already in the integrand: the rewrite would mix two uses of the symbol.
	if exprMentionsSymbol(parsed, "i") {
		return nil, false
	}
	rewritten, count := itaRewrite(parsed, variable)
	if count == 0 {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	text := strings.TrimSpace(formatExpr(rewritten))
	var ver *VerificationResult
	accept := func(answer string) bool {
		v := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !v.Certifies() {
			itaDebug("not certified on %q: %s (%s)", expr, answer, v.Details)
			return false
		}
		if real, why := lpRealAxisAccept(expr, answer, variable); !real && why != lpNoRealSample {
			itaDebug("refuted on the real axis for %q: %s", expr, why)
			return false
		}
		ver = v
		return true
	}
	// The logarithm/polylogarithm reduction runs on the rewritten integrand directly (a pipeline frame
	// is already on the stack, so an ordinary inner request would be refused by the re-entry guards).
	answer, ok := lpExpandedRetry(rewritten, variable, params, accept)
	if !ok {
		// log(p + q x^2) = log(sqrt(p) - i sqrt(q) x) + log(sqrt(p) + i sqrt(q) x) for rational p, q > 0
		// (itaSplitLogSquares): linear factors the reduction can pair with atanh(i x).
		if split, changed := itaSplitLogSquares(rewritten, variable); changed {
			answer, ok = lpExpandedRetry(split, variable, params, accept)
			if !ok {
				// The letter split of the log routes (integrate_log_letter_split.go), called directly for the
				// same reason: its letters 1 -+ i x are those of atanh(i x) (RUBI batch 24, 5.3.2:
				// arctan(x)*log(1+x^2)/x needs polylog(3, 1 +- i x)). The radical-relation veto of the log
				// routes (lpRouteOutcome) applies as there. The split text is parsed again, so that i is the
				// parser's imaginary unit (lpHasImaginary), as in the request the route stands in for.
				if reparsed, errs := parser.Parse(strings.TrimSpace(formatExpr(split))); len(errs) == 0 && reparsed != nil {
					if cand, okL := lsRun(reparsed, variable, params); okL {
						if _, bad := radicalRelationDefect(cand, variable, params); !bad && accept(cand) {
							answer, ok = cand, true
						}
					}
				}
			}
		}
	}
	if !ok {
		// An ordinary request for the rewritten integrand: the remaining atanh routes.
		inner, err := integrateInnerOutcomeWith(text, variable, params, carryObstruction(failed, text, variable))
		if err != nil || inner == nil {
			itaDebug("inner request failed on %q: %v", text, err)
			return nil, false
		}
		answer = strings.TrimSpace(inner.Formatted)
		if answer == "" || isNonElementaryOutputString(answer) || strings.Contains(strings.ToLower(answer), "non-elementary") ||
			strings.Contains(answer, UndecidedIntegralText) {
			itaDebug("inner request declined on %q: %s", text, answer)
			return nil, false
		}
		if !accept(answer) {
			return nil, false
		}
	}
	reason := fmt.Sprintf("arctan(z) = -i*atanh(i*z) on the principal branches (NIST Handbook 4.23.26, 4.37.24); the rewritten integrand %s was "+
		"integrated by an ordinary request and the answer was checked against the original integrand (complex AD and the real axis).", text)
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "arctan-atanh-rewrite", "Inverse Tangent through Inverse Hyperbolic Tangent", reason), true
}

// itaSplitLogSquares rewrites log(p + q*x^2), p and q positive rationals, as
// log(sqrt(p) - i*sqrt(q)*x) + log(sqrt(p) + i*sqrt(q)*x). The identity is exact on the principal branches:
// both sides are analytic on the plane cut along x = +-i*y, y >= sqrt(p/q) (the cut set of either side), which
// is connected, and they agree at x = 0 (both log p), so they agree everywhere by the identity theorem
// (NIST Handbook 4.2.1, principal logarithm; the unwinding number of the sum vanishes there).
func itaSplitLogSquares(e ast.Expr, variable string) (ast.Expr, bool) {
	changed := false
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.CallExpr:
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = rewrite(a)
			}
			if v.Callee != nil && len(args) == 1 && strings.EqualFold(v.Callee.Name, "log") {
				if poly, ok := sicfPoly(args[0], variable, 2); ok && len(poly) == 3 && !sicfNonzero(poly[1]) {
					p, q := poly[0].r, poly[2].r
					if poly[0].isNum() && poly[2].isNum() && p.Sign() > 0 && q.Sign() > 0 {
						sp, sq := ratSqrtExpr(p), ratSqrtExpr(q)
						lin := func(sign int64) ast.Expr {
							return ast.NewAdd(sp, ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(sign)), ast.NewVar("i")),
								ast.NewMul(cloneExprAST(sq), ast.NewVar(variable))))
						}
						changed = true
						return ast.NewAdd(ast.NewCall("log", lin(-1)), ast.NewCall("log", lin(1)))
					}
				}
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: rewrite(v.Left), Right: rewrite(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: rewrite(v.Expr)}
		}
		return n
	}
	out := rewrite(e)
	return out, changed
}

// ratSqrtExpr is sqrt(r) for a positive rational r: the exact root when r is a square, else sqrt(r).
func ratSqrtExpr(r *big.Rat) ast.Expr {
	num, den := new(big.Int).Sqrt(r.Num()), new(big.Int).Sqrt(r.Denom())
	if new(big.Int).Mul(num, num).Cmp(r.Num()) == 0 && new(big.Int).Mul(den, den).Cmp(r.Denom()) == 0 {
		return ast.NewNumberLiteral(new(big.Rat).SetFrac(num, den))
	}
	return ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).Set(r)))
}
