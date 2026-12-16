package polynomial

// Logarithms of rational functions over ONE square root of a quadratic: the Euler chart into the
// logarithm-polylogarithm engine (RUBI 3.3 "Logarithms", batch 22 round 4, family K1).
//
// THE CLASS. R(x, sqrt(Q(x))) where Q is a quadratic (a2*x^2 + a1*x + a0, a2 != 0) written as one call sqrt(Q) or as
// the product sqrt(L1)*sqrt(L2) of two linear radicals (Q = L1*L2), and after the substitution below the integrand is
// handled by lpCore: a rational cofactor times a polynomial in logarithms log(g(x)) of rational g, as the user wrote
// them, e.g. (a+b*log(c*(d+e*x)^n))/sqrt(f+g*x^2).
//
// THE CHART (Euler's first substitution, completed square). With x0 = -a1/(2*a2), B = Q(x0), a fresh constant r
// with r^2 = a2 and u = x - x0, the quantity  t = r*u + y,  y = sqrt(Q),  satisfies (t - r*u)^2 = y^2 = a2*u^2 + B, i.e.
//
//	u = (t^2 - B)/(2*r*t),      y = (t^2 + B)/(2*t),      dx = (t^2 + B)/(2*r*t^2) dt,      dx/y = dt/(r*t).
//
// These three are rational in t over Q(params, r), and they hold for EVERY choice of the two square roots r, y (they
// follow from y^2 = a2*u^2 + B and r^2 = a2 only), so x(t(x)) = x and y(t(x)) = sqrt(Q) on every branch: the chart
// carries no unwinding term. The image  f(x(t), y(t))*dx/dt  is integrated by lpCore (NIST Handbook 25.12.1-25.12.2:
// d/dz Li_2(z) = -log(1-z)/z), every image call log(g(x(t))) is read as an opaque symbol whose derivative is a
// rational function with simple poles, and the answer is carried back with every image call replaced by the user's call,
// t = r*(x - x0) + y (the user's radical), and r replaced by a square root of a2. For the product of two radicals
// r = sqrt(c1)*sqrt(c2) with c_j the leading coefficient of L_j (so that r^2 = c1*c2 = a2 exactly), and the user's
// product stays in the answer (it is not merged into sqrt(Q): Corless-Jeffrey, The Unwinding Number, Thm 1).
//
// Every derivative identity is exact, and the caller certifies the answer against the ORIGINAL integrand by complex
// AD and on the real axis. A decline is "not handled", never a verdict. A POST-FAILURE fallback, outermost request only.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lqrRadical is the one radical of the integrand.
type lqrRadical struct {
	key      string
	user     ast.Expr // the radical exactly as written (a sqrt call, or the product of two)
	radicand ast.Expr // Q
	r        ast.Expr // an expression with r^2 = leading coefficient of Q
}

func lqrIsSqrtCall(e ast.Expr) (*ast.CallExpr, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || c.Callee == nil || !strings.EqualFold(c.Callee.Name, "sqrt") || len(c.Args) != 1 {
		return nil, false
	}
	return c, true
}

// lqrFindRadical returns the first radical of e in preorder: a product of two linear radicals, or a sqrt of a polynomial.
func lqrFindRadical(e ast.Expr, variable string, s *sfbpEngine) (*lqrRadical, bool) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			if rad, ok := lqrProductRadical(n, variable, s); ok {
				return rad, true
			}
		}
		if rad, ok := lqrFindRadical(n.Left, variable, s); ok {
			return rad, true
		}
		return lqrFindRadical(n.Right, variable, s)
	case *ast.UnaryExpr:
		return lqrFindRadical(n.Expr, variable, s)
	case *ast.CallExpr:
		if c, ok := lqrIsSqrtCall(n); ok && containsVariable(c, variable) && sfbpIsPolynomial(c.Args[0], variable) {
			return &lqrRadical{key: sfbpKey(c), user: c, radicand: c.Args[0]}, true
		}
		for _, a := range n.Args {
			if rad, ok := lqrFindRadical(a, variable, s); ok {
				return rad, true
			}
		}
	}
	return nil, false
}

func lqrProductRadical(n *ast.BinaryExpr, variable string, s *sfbpEngine) (*lqrRadical, bool) {
	c1, ok1 := lqrIsSqrtCall(n.Left)
	c2, ok2 := lqrIsSqrtCall(n.Right)
	if !ok1 || !ok2 {
		return nil, false
	}
	k1, ok1 := lqrLinearLead(c1.Args[0], variable, s)
	k2, ok2 := lqrLinearLead(c2.Args[0], variable, s)
	if !ok1 || !ok2 {
		return nil, false
	}
	return &lqrRadical{
		key:      sfbpKey(n),
		user:     n,
		radicand: ast.NewMul(cloneExprAST(c1.Args[0]), cloneExprAST(c2.Args[0])),
		r:        ast.NewMul(ast.NewCall("sqrt", k1), ast.NewCall("sqrt", k2)),
	}, true
}

// lqrLinearLead is the leading coefficient of a polynomial of degree exactly one in the variable.
func lqrLinearLead(p ast.Expr, variable string, s *sfbpEngine) (ast.Expr, bool) {
	if !sfbpIsPolynomial(p, variable) {
		return nil, false
	}
	d1 := s.tidy(computeDerivativeAST(p, variable))
	if containsVariable(d1, variable) || sfbpIsZero(d1) {
		return nil, false
	}
	return d1, true
}

// lqrCoefficients reads Q = a2*x^2 + a1*x + a0 and returns (a2, x0, B).
func lqrCoefficients(q ast.Expr, variable string, s *sfbpEngine) (a2, x0, b ast.Expr, ok bool) {
	d1 := s.tidy(computeDerivativeAST(q, variable))
	d2 := s.tidy(computeDerivativeAST(d1, variable))
	if containsVariable(d2, variable) || sfbpIsZero(d2) {
		return nil, nil, nil, false
	}
	at := func(e ast.Expr, v ast.Expr) ast.Expr {
		return s.tidy(substituteSymbolAST(cloneExprAST(e), variable, v))
	}
	a2 = s.tidy(ast.NewDiv(cloneExprAST(d2), lpInt(2)))
	a1 := at(d1, sfbpZero())
	x0 = s.tidy(sfbpNegate(ast.NewDiv(cloneExprAST(a1), ast.NewMul(lpInt(2), cloneExprAST(a2)))))
	b = at(q, x0)
	return a2, x0, b, true
}

// lqrReplaceRadical replaces the radical (by key) with y.
func lqrReplaceRadical(e ast.Expr, key string, y ast.Expr) ast.Expr {
	if sfbpKey(e) == key {
		return cloneExprAST(y)
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: lqrReplaceRadical(n.Left, key, y), Right: lqrReplaceRadical(n.Right, key, y)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lqrReplaceRadical(n.Expr, key, y)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lqrReplaceRadical(a, key, y)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// lqrAnswer integrates work (already renamed) by the chart and returns the answer in x with the user's calls.
func lqrAnswer(work ast.Expr, variable string, safe []string) (ast.Expr, bool) {
	s := &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	rad, ok := lqrFindRadical(work, variable, s)
	if !ok || !lpMentionsLog(work, variable) {
		lpDebug("radical chart: no radical read")
		return nil, false
	}
	a2, x0, b, ok := lqrCoefficients(rad.radicand, variable, s)
	if !ok {
		lpDebug("radical chart: radicand %s is not a quadratic", formatExpr(rad.radicand))
		return nil, false
	}
	// A bare parameter B (Q = d + e*x^2, B = d): the chart's denominators t^2 +- B split over Q(params) only when B is a
	// square. Reparametrize B = q^2 (every identity here is a derivative identity over Q(params, q), valid for each
	// choice of q with q^2 = B; the answer is written back with q = sqrt(B) and the certificate decides it).
	if bs, isSym := b.(*ast.Symbol); isSym && lqrIsParam(bs.Name, safe) {
		// B = q^2 first (t^2 - B splits), then B = -q^2 (t^2 + B splits; q = sqrt(-B)).
		for _, sign := range []int64{1, -1} {
			q := freshVariableName("qB"+bs.Name, work)
			var image ast.Expr = ast.NewPower(ast.NewVar(q), lpInt(2))
			var qBack ast.Expr = ast.NewCall("sqrt", ast.NewVar(bs.Name))
			if sign < 0 {
				image = ast.NewMul(lpInt(-1), image)
				qBack = ast.NewCall("sqrt", ast.NewMul(lpInt(-1), ast.NewVar(bs.Name)))
			}
			inner, okI := lqrAnswer(substituteSymbolAST(cloneExprAST(work), bs.Name, image), variable, append(append([]string{}, safe...), q))
			if okI {
				return substituteSymbolAST(inner, q, qBack), true
			}
		}
	}
	if rad.r == nil {
		rad.r = ast.NewCall("sqrt", cloneExprAST(a2))
	}
	tName := freshVariableName("tqr", work)
	rName := freshVariableName("rqr", work)
	tv, rv := ast.NewVar(tName), ast.NewVar(rName)
	two := lpInt(2)
	t2 := ast.NewPower(cloneExprAST(tv), lpInt(2))
	// u = (t^2 - B)/(2 r t), y = (t^2 + B)/(2 t), dx/dt = (t^2 + B)/(2 r t^2).
	u := ast.NewDiv(ast.NewSub(cloneExprAST(t2), cloneExprAST(b)), ast.NewMul(cloneExprAST(two), ast.NewMul(cloneExprAST(rv), cloneExprAST(tv))))
	xOfT := s.tidy(ast.NewAdd(cloneExprAST(x0), u))
	y := ast.NewDiv(ast.NewAdd(cloneExprAST(t2), cloneExprAST(b)), ast.NewMul(cloneExprAST(two), cloneExprAST(tv)))
	jac := ast.NewDiv(ast.NewAdd(cloneExprAST(t2), cloneExprAST(b)), ast.NewMul(cloneExprAST(two), ast.NewMul(cloneExprAST(rv), cloneExprAST(t2))))
	withY := lqrReplaceRadical(work, rad.key, y)
	if lqrHasRadical(withY, variable) {
		return nil, false
	}
	calls := map[string]ast.Expr{}
	lpMobiusCalls(withY, variable, xOfT, calls)
	image := ast.NewMul(substituteSymbolAST(cloneExprAST(withY), variable, xOfT), jac)
	inT, ok := lpCore(image, tName, append(append([]string{}, safe...), rName))
	if !ok {
		lpDebug("radical chart: lpCore declined the image")
		return nil, false
	}
	for key, call := range calls {
		inT = sfbpReplaceSubexpr(inT, key, cloneExprAST(call))
	}
	back := ast.NewAdd(
		ast.NewMul(cloneExprAST(rv), ast.NewSub(ast.NewVar(variable), cloneExprAST(x0))),
		cloneExprAST(rad.user))
	total := substituteSymbolAST(inT, tName, back)
	return substituteSymbolAST(total, rName, rad.r), true
}

func lqrHasRadical(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if _, ok := lqrIsSqrtCall(n); ok && containsVariable(n, variable) {
			return true
		}
		for _, a := range n.Args {
			if lqrHasRadical(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return lqrHasRadical(n.Left, variable) || lqrHasRadical(n.Right, variable)
	case *ast.UnaryExpr:
		return lqrHasRadical(n.Expr, variable)
	}
	return false
}

// lqrRun is the chart run through the shared request preparation.
func lqrRun(parsed ast.Expr, variable string, params []string) (string, bool) {
	return lpAnswerVia(lqrPairLinearRadicals(lqrHalfPowersToSqrt(parsed, variable), variable), variable, params, lqrAnswer)
}

// lpAnswerVia reproduces the request preparation of integrateLogPolylogAnswer (reserved names, the imaginary unit,
// scaled powers) around core and prints the answer; core returns the answer in the variable with the user's calls.
func lpAnswerVia(parsed ast.Expr, variable string, params []string, core func(work ast.Expr, variable string, safe []string) (ast.Expr, bool)) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	renames := map[string]string{}
	work := cloneExprAST(parsed)
	var safe []string
	for _, p := range params {
		if lpReserved[p] {
			fresh := freshVariableName("qlp"+p, work)
			renames[fresh] = p
			work = substituteSymbolAST(work, p, ast.NewVar(fresh))
			safe = append(safe, fresh)
			continue
		}
		safe = append(safe, p)
	}
	imagName := ""
	if lpHasImaginary(work) {
		imagName = freshVariableName("qlpi", work)
		work = lpReplaceImaginary(work, imagName)
		safe = append(safe, imagName)
	}
	work, kappas, kappaNames := lpSplitScaledPowers(work, variable)
	safe = append(safe, kappaNames...)
	total, ok := core(work, variable, safe)
	if !ok || total == nil {
		return "", false
	}
	for name, ratio := range kappas {
		total = substituteSymbolAST(total, name, ratio)
	}
	for fresh, orig := range renames {
		total = substituteSymbolAST(total, fresh, ast.NewVar(orig))
	}
	if imagName != "" {
		total = substituteSymbolAST(total, imagName, lpImaginaryUnit())
	}
	disp := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return lpDisplay(disp, total), true
}

// lpRouteOutcome is the shared post-failure wrapper of the round-4 logarithm routes: outermost request only, the
// pipeline's radical-relation veto, the complex-AD certificate and the real-axis acceptance.
func lpRouteOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, tag string,
	run func(parsed ast.Expr, variable string, params []string) (string, bool), method, title, reason string) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !lpMentionsLog(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := run(parsed, variable, params)
	if !ok {
		return nil, false
	}
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	if defect, bad := radicalRelationDefect(answer, variable, params); bad {
		if debug {
			fmt.Fprintf(os.Stderr, "%s: answer withheld: %s\n", tag, defect)
		}
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if debug {
			fmt.Fprintf(os.Stderr, "%s not certified on %q: %s (%s)\n", tag, expr, answer, ver.Details)
		}
		return nil, false
	}
	if real, why := lpRealAxisAccept(expr, answer, variable); !real {
		if debug {
			fmt.Fprintf(os.Stderr, "%s declined on the real axis for %q: %s\n", tag, expr, why)
		}
		return nil, false
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, method, title, reason), true
}

// logRadicalChartFallbackOutcome is the post-failure route of integrateExprPipeline for this class.
func logRadicalChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !strings.Contains(expr, "sqrt") && !strings.Contains(expr, "/2)") {
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): Euler's substitution t = r*(x-x0) + sqrt(Q), r^2 = a2, " +
		"makes x, sqrt(Q) and dx rational in t on every branch; the image, a rational cofactor times logarithms with simple-pole derivatives, " +
		"was reduced to logarithms and dilogarithms (NIST Handbook 25.12.1-25.12.2) and carried back with the user's calls and radicals. " +
		"The answer was checked against the original integrand by complex AD and on the real axis."
	return lpRouteOutcome(expr, variable, failed, opts, user, "log-radical-chart", lqrRun, "log-radical-chart", "Logarithm Euler-Chart Reduction", reason)
}

func lqrIsParam(name string, safe []string) bool {
	for _, p := range safe {
		if p == name {
			return true
		}
	}
	return false
}
