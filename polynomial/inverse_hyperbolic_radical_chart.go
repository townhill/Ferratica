package polynomial

// The circular / hyperbolic chart of one even quadratic radical, for integrands that carry a logarithm or
// an inverse hyperbolic call beside it (RUBI 7.3.5 and 7.4.1, batch 26 family C, second pass):
//
//	acoth(x)/(a-a*x^2)^(1/2),   log(x)/sqrt(d+e*x^2),   atanh(c*x)/sqrt(1-x^2).
//
// SETTING. Every radical of the integrand is a half-integer power of ONE radicand q = A + B*x^2 (A, B free
// of x). Take ANY alpha, beta with alpha^2 = A and beta^2 = B (hyperbolic chart) or beta^2 = -B (circular
// chart), and put
//
//	u = x*beta/alpha,        w = sqrt(q)/alpha        (the USER's radical, as written).
//
// Then w^2 - u^2 = 1 (hyperbolic) or w^2 + u^2 = 1 (circular) identically, so with
//
//	hyperbolic:  E = u + w,      theta = log(E):       sinh(theta) = (E - 1/E)/2 = u,   cosh(theta) = w,
//	circular:    E = w + i*u,    theta = -i*log(E):    sin(theta) = (E - 1/E)/(2i) = u,  cos(theta) = w
//
// EXACTLY, as identities of values at every x, real or complex, for every sign of A and B (1/E = w - u,
// resp. w - i*u; NIST Handbook 4.28.1-4.28.2, 4.14.1-4.14.2). So x = (alpha/beta)*S(theta),
// sqrt(q) = alpha*C(theta) with no sign left to choose: the chart follows the user's own radical, on its
// cut as well. (theta is asinh(u) or arcsin(u) only up to the locally constant choice of the root; those
// calls are NOT used: on the real axis with A < 0 they sit on their cuts beside sqrt(q) on its own.)
// E never vanishes and D theta = D u/w, so for the image I(theta) d theta of f dx and any antiderivative H
// of I, int f dx = H(theta(x)) (chain rule; Bronstein, Symbolic Integration I, Lemma 3.2.2).
//
// The images are a logarithm or an atanh/acoth call times a rational function of exp(theta) or
// exp(i*theta), which the polylogarithm ladders of integrate_exp_polylog.go and
// inverse_hyperbolic_exp_polylog.go integrate (NIST 25.12.1-25.12.2). Their answer is written back with
// exp(k*theta) -> E^k, S(theta) -> u, C(theta) -> w, theta -> log(E) or -i*log(E), and the arguments of the
// carried calls are normalized as rational expressions (log((alpha/beta)*(x*beta/alpha)) -> log(x)).
// A radicand coefficient that is a bare parameter p is presented to the ladders as z^2 with sqrt(p) = z,
// the same field in an isomorphic presentation, so that sqrt(p)^2 = p is arithmetic there; z is written
// back as sqrt(p). The answer is certified against the ORIGINAL integrand by complex AD and accepted on
// the real axis for parameters of both signs (inverse_hyperbolic_realaxis_gate.go); a decline is "not
// handled".

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ihrcRadical reads a node sqrt(q) or q^(k/2), k odd, of the variable: the radicand and k.
func ihrcRadical(e ast.Expr, variable string) (q ast.Expr, k int64, ok bool) {
	if name, c := epCallName(e); name == "sqrt" && c != nil && len(c.Args) == 1 && containsVariable(c.Args[0], variable) {
		return c.Args[0], 1, true
	}
	if b, isB := e.(*ast.BinaryExpr); isB && b.Op == ast.BinaryPow && containsVariable(b.Left, variable) {
		if r, isR := evalNumericRationalConstant(b.Right); isR && r.Denom().Cmp(big.NewInt(2)) == 0 && r.Num().IsInt64() {
			return b.Left, r.Num().Int64(), true
		}
	}
	return nil, 0, false
}

// ihrcMap rebuilds e with f applied to every node for which f returns a replacement (outermost first).
func ihrcMap(e ast.Expr, f func(ast.Expr) (ast.Expr, bool)) ast.Expr {
	if r, ok := f(e); ok {
		return r
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: ihrcMap(n.Left, f), Right: ihrcMap(n.Right, f)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ihrcMap(n.Expr, f)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = ihrcMap(a, f)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

type ihrcShape struct {
	q, a, b ast.Expr // the radicand as written, and q = a + b*x^2
	alpha   ast.Expr // a square root of a (ihrcRootOf)
	other   bool     // a call of the variable that is no radical (a logarithm, atanh, ...)
}

// ihrcRead finds the single even quadratic radicand of e.
func ihrcRead(e ast.Expr, variable string, s *sfbpEngine) (*ihrcShape, bool) {
	sh := &ihrcShape{}
	fail := false
	x := ast.NewVar(variable)
	ihrcMap(e, func(n ast.Expr) (ast.Expr, bool) {
		q, _, isRad := ihrcRadical(n, variable)
		if !isRad {
			if _, c := epCallName(n); c != nil && containsVariable(n, variable) {
				sh.other = true
			}
			return nil, false
		}
		if sh.q != nil {
			if !sfbpIsZero(s.tidy(ast.NewSub(cloneExprAST(q), cloneExprAST(sh.q)))) {
				fail = true
			}
			return n, true
		}
		if !lpRationalInX(q, variable) {
			fail = true
			return n, true
		}
		d1, ok1 := sfbpParse(computeDerivative(q, variable))
		if !ok1 {
			fail = true
			return n, true
		}
		d2, ok2 := sfbpParse(computeDerivative(d1, variable))
		if !ok2 {
			fail = true
			return n, true
		}
		a := s.tidy(substituteSymbolAST(cloneExprAST(q), variable, sfbpZero()))
		b := s.tidy(ast.NewDiv(d2, lpInt(2)))
		rest := s.tidy(ast.NewSub(cloneExprAST(q), ast.NewAdd(cloneExprAST(a), ast.NewMul(cloneExprAST(b), ast.NewPower(x, lpInt(2))))))
		if containsVariable(a, variable) || containsVariable(b, variable) || sfbpIsZero(a) || sfbpIsZero(b) || !sfbpIsZero(rest) {
			fail = true
			return n, true
		}
		sh.q, sh.a, sh.b = q, a, b
		return n, true
	})
	return sh, !fail && sh.q != nil && sh.other
}

type ihrcChart struct {
	sin, cos string
	bAbs     ast.Expr // B (hyperbolic) or -B (circular)
}

// ihrcRootOf returns SOME square root of the x-free c: the base of a literal square, the rational root of
// a rational square, else sqrt(c). Any choice serves: the chart needs alpha^2 = A and beta^2 = +-B only.
func ihrcRootOf(c ast.Expr) ast.Expr {
	if b, isB := c.(*ast.BinaryExpr); isB && b.Op == ast.BinaryPow {
		if k, isK := sfbpSmallInteger(b.Right); isK && k == 2 {
			return cloneExprAST(b.Left)
		}
	}
	if r, isR := evalNumericRationalConstant(c); isR && r.Sign() > 0 {
		if root, exact := exactRationalSqrt(r); exact {
			return ast.NewNumberLiteral(root)
		}
	}
	return ast.NewCall("sqrt", cloneExprAST(c))
}

// ihrcImage is the image of e*dx in theta with sqrt(q) = alpha*C(theta).
func (sh *ihrcShape) ihrcImage(e ast.Expr, variable, theta string, ch *ihrcChart, scale ast.Expr) ast.Expr {
	th := ast.NewVar(theta)
	root := ast.Expr(ast.NewMul(cloneExprAST(sh.alpha), ast.NewCall(ch.cos, th)))
	xOf := ast.Expr(ast.NewCall(ch.sin, th))
	jac := ast.Expr(ast.NewCall(ch.cos, th))
	if scale != nil {
		xOf, jac = ast.NewMul(cloneExprAST(scale), xOf), ast.NewMul(cloneExprAST(scale), jac)
	}
	out := ihrcMap(e, func(n ast.Expr) (ast.Expr, bool) {
		if _, k, isRad := ihrcRadical(n, variable); isRad {
			return ast.NewPower(cloneExprAST(root), lpInt(k)), true
		}
		if sym, isS := n.(*ast.Symbol); isS && sym.Name == variable {
			return cloneExprAST(xOf), true
		}
		return nil, false
	})
	return ast.NewMul(out, jac)
}

// ihrcPresentRoots presents sqrt(p) of a bare parameter p as a fresh symbol z and p as z^2.
func ihrcPresentRoots(e ast.Expr, coefficients []ast.Expr) (ast.Expr, map[string]ast.Expr) {
	back := map[string]ast.Expr{}
	for _, c := range coefficients {
		p, isSym := c.(*ast.Symbol)
		if !isSym || lpReserved[p.Name] {
			continue
		}
		z := freshVariableName("ihrcz"+p.Name, e)
		if _, seen := back[z]; seen {
			continue
		}
		e = ihrcMap(e, func(n ast.Expr) (ast.Expr, bool) {
			if q, k, isRad := ihrcRadical(n, p.Name); isRad {
				if s, isS := q.(*ast.Symbol); isS && s.Name == p.Name {
					return ast.NewPower(ast.NewVar(z), lpInt(k)), true
				}
			}
			return nil, false
		})
		e = substituteSymbolAST(e, p.Name, ast.NewPower(ast.NewVar(z), lpInt(2)))
		back[z] = ast.NewCall("sqrt", ast.NewVar(p.Name))
	}
	return e, back
}

// ihrcLadders integrates an image in theta with the two polylogarithm ladders.
func ihrcLadders(image ast.Expr, theta string) (ast.Expr, bool) {
	for _, run := range []func(ast.Expr, string) (string, bool){expPolylogAnswer, ihepAnswer} {
		if text, ok := run(cloneExprAST(image), theta); ok {
			if parsed, okP := sfbpParse(text); okP {
				return parsed, true
			}
		}
	}
	return nil, false
}

// ihrcBack writes an answer in theta back in x; see the file comment. ok=false when theta survives in a
// place the chart has no reading for.
func (sh *ihrcShape) ihrcBack(h ast.Expr, variable, theta string, ch *ihrcChart, u, w ast.Expr, s *sfbpEngine) (ast.Expr, bool) {
	circular := ch.sin == "sin"
	carrier := ast.Expr(ast.NewAdd(cloneExprAST(u), cloneExprAST(w)))
	if circular {
		carrier = ast.NewAdd(cloneExprAST(w), ast.NewMul(ast.NewVar("i"), cloneExprAST(u)))
	}
	thetaOfX := ast.Expr(ast.NewCall("log", cloneExprAST(carrier)))
	if circular {
		thetaOfX = ast.NewMul(sfbpNegate(ast.NewVar("i")), thetaOfX)
	}
	ok := true
	out := ihrcMap(h, func(n ast.Expr) (ast.Expr, bool) {
		name, c := epCallName(n)
		if c == nil || len(c.Args) != 1 || !containsVariable(c.Args[0], theta) {
			if sym, isS := n.(*ast.Symbol); isS && sym.Name == theta {
				return cloneExprAST(thetaOfX), true
			}
			return nil, false
		}
		bare := false
		if sym, isS := c.Args[0].(*ast.Symbol); isS && sym.Name == theta {
			bare = true
		}
		switch {
		case name == "exp":
			// The argument is k*theta with a numeric k (1, 2, i, 2*i): read at theta = 1.
			if kv, err := cdEval(c.Args[0], theta, map[string]complex128{theta: 1}); err == nil {
				k := kv.v
				if circular {
					k /= complex(0, 1)
				}
				if m := math.Round(real(k)); m != 0 && math.Abs(m) <= 8 && cmplx.Abs(k-complex(m, 0)) < 1e-12 {
					return ast.NewPower(cloneExprAST(carrier), lpInt(int64(m))), true
				}
			}
			ok = false
			return n, true
		case bare && name == ch.sin:
			return cloneExprAST(u), true
		case bare && name == ch.cos:
			return cloneExprAST(w), true
		}
		return nil, false
	})
	if !ok || containsVariable(out, theta) {
		return nil, false
	}
	// The arguments of the carried calls as rational expressions of x, the radical and the constants.
	radical := freshVariableName("ihrcR", out)
	rootKey := sfbpKey(ast.NewCall("sqrt", cloneExprAST(sh.q)))
	var tidyArgs func(ast.Expr) ast.Expr
	tidyArgs = func(e ast.Expr) ast.Expr {
		return ihrcMap(e, func(n ast.Expr) (ast.Expr, bool) {
			name, c := epCallName(n)
			if c == nil || name == "sqrt" || !containsVariable(n, variable) {
				return nil, false
			}
			args := make([]ast.Expr, len(c.Args))
			for i, arg := range c.Args {
				arg = tidyArgs(arg)
				if lpHasCallOtherThanSqrt(arg) {
					args[i] = arg
					continue
				}
				abstract := sfbpReplaceSubexpr(arg, rootKey, ast.NewVar(radical))
				args[i] = substituteSymbolAST(s.tidy(abstract), radical, ast.NewCall("sqrt", cloneExprAST(sh.q)))
			}
			return &ast.CallExpr{Callee: c.Callee, Args: args}, true
		})
	}
	return tidyArgs(out), true
}

// lpHasCallOtherThanSqrt reports a call that is not a square root.
func lpHasCallOtherThanSqrt(e ast.Expr) bool {
	found := false
	ihrcMap(e, func(n ast.Expr) (ast.Expr, bool) {
		if name, c := epCallName(n); c != nil && name != "sqrt" {
			found = true
		}
		return nil, false
	})
	return found
}

// ihrcAnswer is the chart; see the file comment.
func ihrcAnswer(expr ast.Expr, variable string, params []string) (ast.Expr, bool) {
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	sh, ok := ihrcRead(expr, variable, s)
	if !ok {
		return nil, false
	}
	hyp := &ihrcChart{sin: "sinh", cos: "cosh", bAbs: sh.b}
	circ := &ihrcChart{sin: "sin", cos: "cos", bAbs: s.tidy(sfbpNegate(cloneExprAST(sh.b)))}
	charts := []*ihrcChart{hyp, circ}
	if strings.HasPrefix(strings.TrimLeft(sfbpKey(sh.b), "("), "-") {
		charts = []*ihrcChart{circ, hyp}
	}
	sh.alpha = ihrcRootOf(sh.a)
	theta := freshVariableName("ihrcT", expr)
	x := ast.NewVar(variable)
	w := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(sh.q)), cloneExprAST(sh.alpha))
	for _, ch := range charts {
		var scale ast.Expr // x = scale*S(theta)
		u := ast.Expr(x)
		if sfbpKey(s.tidy(ast.NewDiv(cloneExprAST(ch.bAbs), cloneExprAST(sh.a)))) != "1" {
			beta := ihrcRootOf(ch.bAbs)
			scale, u = ast.NewDiv(cloneExprAST(sh.alpha), beta), ast.NewDiv(ast.NewMul(x, cloneExprAST(beta)), cloneExprAST(sh.alpha))
		}
		image, back := ihrcPresentRoots(sh.ihrcImage(expr, variable, theta, ch, scale), []ast.Expr{sh.a, ch.bAbs})
		h, okH := ihrcLadders(image, theta)
		if !okH {
			continue
		}
		for z, root := range back {
			h = substituteSymbolAST(h, z, cloneExprAST(root))
		}
		if answer, okB := sh.ihrcBack(h, variable, theta, ch, u, w, s); okB {
			return answer, true
		}
	}
	return nil, false
}

// ihrcQuickShape: a radical of the variable and another call of it.
func ihrcQuickShape(e ast.Expr, variable string) bool {
	radical, other := false, false
	ihrcMap(e, func(n ast.Expr) (ast.Expr, bool) {
		if _, _, isRad := ihrcRadical(n, variable); isRad {
			radical = true
			return n, true
		}
		if _, c := epCallName(n); c != nil && containsVariable(n, variable) {
			other = true
		}
		return nil, false
	})
	return radical && other
}

// inverseHyperbolicRadicalChartFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseHyperbolicRadicalChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !ihbpOutermostRequest() {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !ihrcQuickShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	ans, ok := epRun(func() (ast.Expr, bool) { return ihrcAnswer(parsed, variable, params) })
	if !ok || ans == nil {
		return nil, false
	}
	answer := strings.TrimSpace(formatExpr(ans))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-hyperbolic-radical-chart not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if real, why := ihRealAxisAccept(expr, answer, variable, ihRouteParams(opts, parsed, variable)); !real {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s declined on the real axis for %q: %s\n", "inverse-hyperbolic-radical-chart", expr, why)
		}
		return nil, false
	}
	reason := "The radical sqrt(A+B*x^2) uniformized by x = sqrt(A/B)*sinh(theta) or x = sqrt(-A/B)*sin(theta) through the integrand's own radical (exp(theta) = u + sqrt(q)/alpha), the image integrated by the polylogarithm ladders (NIST Handbook 25.12.1-25.12.2); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-radical-chart", "Radical Chart into Polylogarithm Ladders", reason), true
}
