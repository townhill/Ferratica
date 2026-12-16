package polynomial

// The substitution theta = asech(u), theta = acsch(u) (RUBI 7.5, 7.6, batch 26 family D):
//
//	(a+b*asech(c*x))^2/x,  (a+b*asech(c*x))/(d+e*x),  x^3*(a+b*acsch(c*x))/(d+e*x^2)^2,
//	asech(a+b*x)^2/x^2,    asech(a*x^n)/x,            acsch(c*e^(a+b*x)),  (e+f*x)^3*(a+b*acsch(c+d*x))^2.
//
// The principal values satisfy sech(asech u) = u and csch(acsch u) = u on the whole plane (NIST Handbook
// 4.37.7, 4.37.8: right inverses), so with theta the user's call, u = sech(theta) or csch(theta), and
//
//	du = -sech(theta)*tanh(theta) dtheta,    du = -csch(theta)*coth(theta) dtheta      (NIST 4.34.5, 4.34.6).
//
// Two shapes make the integrand a function of theta alone:
//
//   - f*u/u' free of x once the call is named theta (u = a*x^n with f = F(theta)/x, u = c*exp(a+b*x), or
//     f = F(theta)/u): f dx = (f*u/u') * du/u, and du/u = -tanh(theta) dtheta, resp. -coth(theta) dtheta;
//   - u = alpha + beta*x: x = (u - alpha)/beta, dx = du/beta.
//
// The image is a polynomial in theta times a rational function of E = exp(theta) (4.28.5, 4.28.6), the class
// of integrate_exp_polylog.go, whose ladder (NIST 25.12.1, 25.12.2) integrates it in theta. A denominator
// d + e*x^2 is first written -e*(r - x)*(r + x) with r^2 = -d/e, an identity of polynomials for either root
// r: the two factors are quadratics in E with ONE discriminant, which is what that engine's field holds.
// The answer is written back with theta = the user's call and r = sqrt(-d/e).
//
// If G is the antiderivative in theta, d/dx G(theta(x)) = G'(theta)/x'(theta), exact because x(theta(x)) = x.
// The polylogarithms of the answer have their own cuts, so only the check of the assembled answer against
// the ORIGINAL integrand decides; a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// bppfThetaCall reads asech(u) or acsch(u) of the variable; csch reports the second.
func bppfThetaCall(e ast.Expr, variable string) (call *ast.CallExpr, csch bool, ok bool) {
	c, isCall := e.(*ast.CallExpr)
	if !isCall || c.Callee == nil || len(c.Args) != 1 || !containsVariable(c.Args[0], variable) {
		return nil, false, false
	}
	switch strings.ToLower(strings.TrimSpace(c.Callee.Name)) {
	case "asech", "arcsech", "arsech":
		return c, false, true
	case "acsch", "arccsch", "arcsch":
		return c, true, true
	}
	return nil, false, false
}

// bppfCircularCall reads asec(u) or acsc(u) of the variable (RUBI 5.5, 5.6, batch 25); csc reports the second.
// The principal values satisfy sec(asec u) = u and csc(acsc u) = u on the whole plane (asec u = acos(1/u),
// acsc u = asin(1/u), NIST Handbook 4.23: right inverses), and
//
//	du = sec(theta)*tan(theta) dtheta,    du = -csc(theta)*cot(theta) dtheta      (NIST 4.23.5, 4.23.6),
//
// the circular counterparts of the formulas above, so the whole substitution carries over with the
// reader of integrate_exp_polylog.go in its trigonometric mode (E = exp(i*theta)).
func bppfCircularCall(e ast.Expr, variable string) (call *ast.CallExpr, csc bool, ok bool) {
	c, isCall := e.(*ast.CallExpr)
	if !isCall || c.Callee == nil || len(c.Args) != 1 || !containsVariable(c.Args[0], variable) {
		return nil, false, false
	}
	switch strings.ToLower(strings.TrimSpace(c.Callee.Name)) {
	case "asec", "arcsec":
		return c, false, true
	case "acsc", "arccsc":
		return c, true, true
	}
	return nil, false, false
}

// bppfThetaCallsAny lists the distinct asech/acsch/asec/acsc calls of e.
func bppfThetaCallsAny(e ast.Expr, variable string) []*ast.CallExpr {
	return bppfCollectThetaCalls(e, variable, true)
}

// bppfThetaCalls lists the distinct calls of e.
func bppfThetaCalls(e ast.Expr, variable string) []*ast.CallExpr {
	return bppfCollectThetaCalls(e, variable, false)
}

func bppfCollectThetaCalls(e ast.Expr, variable string, circular bool) []*ast.CallExpr {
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
			_, _, isHyp := bppfThetaCall(v, variable)
			_, _, isCirc := bppfCircularCall(v, variable)
			if c := v; isHyp || (circular && isCirc) {
				if key := sfbpKey(c); !seen[key] {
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

// bppfEvenQuadratic reads base = d + e*x^2 with d, e free of x and nonzero.
func bppfEvenQuadratic(base ast.Expr, s *sfbpEngine) (d, e ast.Expr, ok bool) {
	if len(sfbpDistribute(base)) < 2 || !sfbpIsRationalIn(base, s.variable) {
		return nil, nil, false
	}
	d1, ok1 := sfbpParse(computeDerivative(base, s.variable))
	if !ok1 {
		return nil, nil, false
	}
	d2, ok2 := sfbpParse(computeDerivative(d1, s.variable))
	if !ok2 {
		return nil, nil, false
	}
	e = s.tidy(ast.NewDiv(d2, ast.NewInteger(big.NewInt(2))))
	d = s.tidy(substituteSymbolAST(cloneExprAST(base), s.variable, sfbpZero()))
	slope := s.tidy(substituteSymbolAST(cloneExprAST(d1), s.variable, sfbpZero()))
	if containsVariable(e, s.variable) || sfbpIsZero(e) || sfbpIsZero(d) || !sfbpIsZero(slope) {
		return nil, nil, false
	}
	return d, e, true
}

// bppfSplitEvenQuadratics writes every integer power of ONE d + e*x^2 as (-e*(r - x)*(r + x))^k.
// root is sqrt(-d/e), nil when there is none; ok=false when two different quadratics occur.
func bppfSplitEvenQuadratics(e ast.Expr, r string, s *sfbpEngine) (out ast.Expr, root ast.Expr, ok bool) {
	ok = true
	var seenKey string
	x := ast.NewVar(s.variable)
	split := func(base ast.Expr) (ast.Expr, bool) {
		d, c2, isQ := bppfEvenQuadratic(base, s)
		if !isQ {
			return nil, false
		}
		ratio := s.tidy(sfbpNegate(ast.NewDiv(cloneExprAST(d), cloneExprAST(c2))))
		if key := sfbpKey(ratio); seenKey == "" {
			seenKey, root = key, ast.NewCall("sqrt", ratio)
		} else if key != seenKey {
			ok = false
		}
		return ast.NewMul(sfbpNegate(cloneExprAST(c2)), ast.NewMul(ast.NewSub(ast.NewVar(r), x), ast.NewAdd(ast.NewVar(r), x))), true
	}
	// Only a quadratic in a DENOMINATOR is split: a polynomial factor needs no roots.
	var walk func(n ast.Expr, factor, den bool) ast.Expr
	walk = func(n ast.Expr, factor, den bool) ast.Expr {
		switch v := n.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr, factor, den)}
		case *ast.BinaryExpr:
			switch v.Op {
			case ast.BinaryMul:
				return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left, true, den), Right: walk(v.Right, true, den)}
			case ast.BinaryDiv:
				return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left, true, den), Right: walk(v.Right, true, !den)}
			case ast.BinaryPow:
				if k, isInt := sfbpSmallInteger(v.Right); isInt && (k < 0) != den {
					if repl, did := split(v.Left); did {
						return ast.NewPower(repl, cloneExprAST(v.Right))
					}
				}
				return n
			case ast.BinaryAdd, ast.BinarySub:
				if factor && den {
					if repl, did := split(n); did {
						return repl
					}
				}
				if factor {
					return n
				}
				return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left, false, den), Right: walk(v.Right, false, den)}
			}
		}
		return n
	}
	out = walk(e, false, false)
	return out, root, ok
}

// bppfThetaKind names the substitution of a call: u = inverse(theta), du = -/+ inverse*companion dtheta
// (negative reports the minus sign: sech, csch and csc; sec has the plus sign).
func bppfThetaKind(c *ast.CallExpr, variable string) (call *ast.CallExpr, inverse, companion string, negative bool) {
	if _, csch, ok := bppfThetaCall(c, variable); ok {
		if csch {
			return c, "csch", "coth", true
		}
		return c, "sech", "tanh", true
	}
	if _, csc, ok := bppfCircularCall(c, variable); ok && csc {
		return c, "csc", "cot", true
	}
	return c, "sec", "tan", false
}

// bppfThetaImage builds the integrand in theta; see the file comment. root is the value of the symbol r.
func bppfThetaImage(normal ast.Expr, variable, theta, r string, params []string) (image, root ast.Expr, ok bool) {
	calls := bppfThetaCallsAny(normal, variable)
	if len(calls) != 1 {
		return nil, nil, false
	}
	call, inverse, companion, negative := bppfThetaKind(calls[0], variable)
	u := call.Args[0]
	named := sfbpReplaceSubexpr(normal, sfbpKey(call), ast.NewVar(theta))
	if len(bppfThetaCallsAny(named, variable)) != 0 {
		return nil, nil, false
	}
	s := &sfbpEngine{variable: variable, params: append(append([]string(nil), params...), theta, r), inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	dU, okD := sfbpParse(computeDerivative(u, variable))
	if !okD {
		return nil, nil, false
	}
	T := ast.NewVar(theta)
	signed := func(e ast.Expr) ast.Expr {
		if negative {
			return sfbpNegate(e)
		}
		return e
	}
	// f*u/u' free of x: f dx = (f*u/u') * (du/u) = (f*u/u') * (-/+ companion(theta)) dtheta.
	if g := s.tidy(ast.NewDiv(ast.NewMul(cloneExprAST(named), cloneExprAST(u)), cloneExprAST(dU))); !containsVariable(g, variable) {
		return ast.NewMul(g, signed(ast.NewCall(companion, T))), nil, true
	}
	beta := s.tidy(dU)
	if containsVariable(beta, variable) || sfbpIsZero(beta) {
		return nil, nil, false
	}
	alpha := s.tidy(substituteSymbolAST(cloneExprAST(u), variable, sfbpZero()))
	split, root, okS := bppfSplitEvenQuadratics(named, r, s)
	if !okS || (root != nil && !sfbpIsZero(alpha)) {
		return nil, nil, false // two discriminants in E: outside the field of the ladder
	}
	xOfT := ast.NewDiv(ast.NewSub(ast.NewCall(inverse, T), alpha), cloneExprAST(beta))
	jacobian := signed(ast.NewDiv(ast.NewMul(ast.NewCall(inverse, T), ast.NewCall(companion, T)), cloneExprAST(beta)))
	if !sfbpIsRationalIn(substituteSymbolAST(cloneExprAST(split), theta, sfbpOne()), variable) {
		return nil, nil, false
	}
	return ast.NewMul(substituteSymbolAST(split, variable, xOfT), jacobian), root, true
}

// bppfThetaAnswer is the route. See the file comment.
func bppfThetaAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	calls := bppfThetaCallsAny(normal, variable)
	if len(calls) != 1 {
		return "", false
	}
	theta := freshVariableName("theta", normal)
	r := freshVariableName("rho", normal)
	image, root, ok := bppfThetaImage(normal, variable, theta, r, params)
	if !ok {
		return "", false
	}
	answer, okA := epRun(func() (ast.Expr, bool) { return expPolylogCore(image, theta) })
	if !okA || answer == nil {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "theta-substitution inner decline on %q\n", sfbpKey(image))
		}
		return "", false
	}
	answer = epTidyAST(answer)
	if root != nil {
		answer = substituteSymbolAST(answer, r, root)
	}
	return sfbpKey(substituteSymbolAST(answer, theta, cloneExprAST(calls[0]))), true
}

func bppfThetaRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if rec := recover(); rec != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "theta-substitution panic: %v\n", rec)
			}
			answer, ok = "", false
		}
	}()
	return bppfThetaAnswer(parsed, variable, params)
}

// bppfThetaSubstitutionFallbackOutcome is the post-failure route of integrateExprPipeline.
func bppfThetaSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !strings.Contains(expr, "sech") && !strings.Contains(expr, "csch") && !bppfMentionsCircular(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(bppfThetaCallsAny(parsed, variable)) != 1 {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := bppfThetaRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "theta-substitution not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if bppfRefutedOnRealAxis("theta-substitution", expr, answer, variable, opts, parsed) {
		return nil, false
	}
	reason := "The substitution theta = asech(u), acsch(u), asec(u) or acsc(u), u = sech, csch, sec or csc of theta (NIST Handbook 4.37.7, 4.37.8, 4.34.5, 4.34.6, 4.23.5, 4.23.6): " +
		"a polynomial in theta times a rational function of exp(theta), integrated by the polylogarithm ladder (25.12.1, 25.12.2); " +
		"the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-theta-substitution", "Substitution theta = asech(u), acsch(u), asec(u), acsc(u)", reason), true
}

// BY PARTS, for a cofactor that is not rational in x (asec and acsc too, post-failure only: D asec(u) =
// u'/(u^2*sqrt(1-1/u^2)), D acsc(u) = -D asec(u), NIST Handbook 4.23.7, 4.23.8 with 4.24.7, 4.24.8; their elliptic
// remainders go through integrate_bppf_circular_chart.go):
//
//	(d*x)^m*(a+b*asech(c*x)),  (f*x)^m*(d+e*x^2)^2*(a+b*acsch(c*x)),  (a+b*asech(c*x))/(d+e*x)^(3/2).
//
// For f = A + B*theta with A, B free of theta and G an antiderivative of B,
//
//	int f dx = int A dx + theta*G - int G*D(theta) dx,
//	D asech(u) = -u'/(u^2*sqrt(1/u-1)*sqrt(1/u+1)),   D acsch(u) = -u'/(u^2*sqrt(1+1/u^2)),
//
// the principal-branch derivatives for every u (NIST Handbook 4.37.7, 4.37.8 with w = 1/u, and the
// derivatives of arccosh w and arcsinh w from 4.37.19, 4.37.16). G*D(theta) is algebraic: a binomial power product
// (integrate_bppf_power_product.go) or a request for the pipeline. Since theta is transcendental over the
// algebraic functions and G is algebraic, int f is elementary exactly when int G*D(theta) is (the
// coefficient of theta in an elementary antiderivative must be G + constant). The remainder is tried, in
// order, by a nested request (an elementary remainder keeps its elementary answer), as binomial power
// products, and by the charts of bppfThetaEllipticRemainder. When a chart REDUCED the remainder to Legendre
// integrals that the evaluator cannot certify (a complex parameter m, as for acsch beside sqrt(d+e*x)), the
// later routes of the chain, which all reach the same remainder through one image after another, are not
// tried: the request keeps the status it had. That is a decline, never a verdict.
func bppfThetaByPartsAnswer(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions, preCore bool) (answer string, ok bool, elliptic bool) {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	calls := bppfThetaCallsAny(normal, variable)
	if len(calls) != 1 {
		return "", false, false
	}
	call, csch, _ := bppfThetaCall(calls[0], variable)
	_, cscCall, isCircular := bppfCircularCall(calls[0], variable)
	if isCircular {
		call, csch = calls[0], false
	}
	coefficients, okC := sfbpCollect(normal, sfbpKey(call))
	if !okC || coefficients[1] == nil {
		return "", false, false
	}
	for degree := range coefficients {
		if degree != 0 && degree != 1 {
			return "", false, false
		}
	}
	b := coefficients[1]
	if sfbpIsRationalIn(b, variable) || len(bppfThetaCallsAny(b, variable)) != 0 {
		return "", false, false // the substitution route owns rational cofactors
	}
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	g, okG := s.innerIntegral(b)
	if !okG || sfbpHasAtom(g, variable) || len(bppfThetaCallsAny(g, variable)) != 0 {
		return "", false, false
	}
	var head ast.Expr = ast.NewMul(cloneExprAST(call), cloneExprAST(g))
	if a := coefficients[0]; a != nil && !sfbpIsZero(a) {
		intA, okA := s.innerIntegral(a)
		if !okA {
			return "", false, false
		}
		head = ast.NewAdd(intA, head)
	}
	u := call.Args[0]
	dU, okD := sfbpParse(computeDerivative(u, variable))
	if !okD {
		return "", false, false
	}
	w := ast.NewDiv(sfbpOne(), cloneExprAST(u))
	radical := ast.Expr(ast.NewMul(ast.NewCall("sqrt", ast.NewSub(w, sfbpOne())), ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(w), sfbpOne()))))
	if csch {
		radical = ast.NewCall("sqrt", ast.NewAdd(sfbpOne(), ast.NewPower(cloneExprAST(w), ast.NewInteger(big.NewInt(2)))))
	}
	dTheta := sfbpNegate(ast.NewDiv(dU, ast.NewMul(ast.NewPower(cloneExprAST(u), ast.NewInteger(big.NewInt(2))), radical)))
	if isCircular {
		// D asec(u) = u'/(u^2*sqrt(1-1/u^2)), D acsc(u) = -u'/(u^2*sqrt(1-1/u^2)): principal-branch
		// derivatives for every u (NIST Handbook 4.23.7, 4.23.8 with 4.24.7, 4.24.8).
		radical = ast.NewCall("sqrt", ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(w), ast.NewInteger(big.NewInt(2)))))
		dTheta = ast.NewDiv(cloneExprAST(dU), ast.NewMul(ast.NewPower(cloneExprAST(u), ast.NewInteger(big.NewInt(2))), radical))
		if cscCall {
			dTheta = sfbpNegate(dTheta)
		}
	}
	remainder := ast.NewMul(cloneExprAST(g), dTheta)
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "theta-by-parts remainder of %q: %s\n", sfbpKey(normal), sfbpKey(remainder))
	}
	started := time.Now()
	stage := func(name string) {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "theta-by-parts stage %s done at %.1fs\n", name, time.Since(started).Seconds())
		}
	}
	symbolic := bppfHasSymbolicPower(remainder, variable)
	if symbolic {
		if text, okR := bppfRun(remainder, variable); okR {
			return fmt.Sprintf("%s-(%s)", sfbpKey(head), text), true, false
		}
	}
	// A NESTED request on the parent's limits: the exact core and the pre-exact routes, no rescue chain.
	// Before the special functions below, so that an elementary remainder keeps its elementary answer.
	tail, okT := postFailureFormula(integrateInnerOutcomeWith(sfbpKey(remainder), variable, params, func(inner *IntegrateOptions) {
		if inherit := inheritRequestLimits(opts); inherit != nil {
			inherit(inner)
		}
		inner.nestedWork = true
	}))
	stage("nested request")
	if okT {
		return fmt.Sprintf("%s-(%s)", sfbpKey(head), tail), true, false
	}
	if !symbolic {
		if text, okR := bppfRun(remainder, variable); okR {
			return fmt.Sprintf("%s-(%s)", sfbpKey(head), text), true, false
		}
	}
	if isCircular {
		text, okE := bppfCircularEllipticRemainder(g, u, dU, cscCall, variable, params, opts)
		stage(fmt.Sprintf("circular elliptic chart (ok %v)", okE))
		if okE {
			if !cscCall {
				text = "-(" + text + ")" // dtheta = -dv for asec: asec(u) = pi/2 - acsc(u)
			}
			return fmt.Sprintf("%s-(%s)", sfbpKey(head), text), true, true
		}
		return "", false, false
	}
	for _, sine := range []bool{false, true} {
		text, okE := bppfThetaEllipticRemainder(g, u, dU, csch, sine, variable, params, opts)
		stage(fmt.Sprintf("elliptic chart (sine %v, ok %v)", sine, okE))
		if okE {
			return fmt.Sprintf("%s-(%s)", sfbpKey(head), text), true, true
		}
	}
	return "", false, false
}

// bppfHasSymbolicPower reports a power of an expression of the variable with a non-numeric exponent.
func bppfHasSymbolicPower(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return bppfHasSymbolicPower(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
			if _, _, ok := bppfExpOfLog(n.Args[0], variable); ok {
				return true
			}
		}
		for _, a := range n.Args {
			if bppfHasSymbolicPower(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
			if _, numeric := evalNumericRationalConstant(n.Right); !numeric {
				return true
			}
		}
		return bppfHasSymbolicPower(n.Left, variable) || bppfHasSymbolicPower(n.Right, variable)
	}
	return false
}

func bppfThetaByPartsRun(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions, preCore bool) (answer string, ok bool, elliptic bool) {
	defer func() {
		if rec := recover(); rec != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "theta-by-parts panic: %v\n", rec)
			}
			answer, ok, elliptic = "", false, false
		}
	}()
	return bppfThetaByPartsAnswer(parsed, variable, params, opts, preCore)
}

// bppfThetaByPartsFallbackOutcome is the post-failure route of integrateExprPipeline, for the outermost
// request; bppfThetaByPartsPreCoreOutcome runs the same before the core. handled=true with an outcome that
// has no antiderivative ends the request: see bppfThetaByPartsAnswer.
func bppfThetaByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return bppfThetaByPartsOutcome(expr, variable, failed, opts, user, false)
}

func bppfThetaByPartsOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, preCore bool) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !bppfOutermostRequest() {
		return nil, false
	}
	if !strings.Contains(expr, "sech") && !strings.Contains(expr, "csch") && !(!preCore && bppfMentionsCircular(expr)) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(bppfThetaCallsAny(parsed, variable)) != 1 {
		return nil, false
	}
	if preCore && len(bppfThetaCalls(parsed, variable)) != 1 {
		return nil, false // the circular calls only run after the core
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok, elliptic := bppfThetaByPartsRun(parsed, variable, params, opts, preCore)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "theta-by-parts not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		if !elliptic {
			return nil, false
		}
		// Reduced to Legendre integrals, not certified: the chain ends (bppfThetaByPartsAnswer).
		if failed != nil {
			return failed, true
		}
		return sfbpCoreSkippedOutcome(expr, variable), true
	}
	if bppfRefutedOnRealAxis("theta-by-parts", expr, answer, variable, opts, parsed) {
		return nil, false
	}
	reason := "By parts over asech(u), acsch(u), asec(u) or acsc(u) against the antiderivative of an algebraic cofactor; the algebraic remainder " +
		"as binomial power products in 2F1 / Appell F1 (NIST Handbook 16.13.1, 15.2.1) or by the pipeline; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-by-parts", "By Parts over asech(u), acsch(u), asec(u), acsc(u)", reason), true
}

// bppfThetaEllipticRemainder integrates G*D(theta) for u = c*x by the chart x = cos(v)/c (asech) or
// x = i*cos(v)/c (acsch), v = acos(c*x) or acos(-i*c*x), a right inverse (NIST Handbook 4.23.19):
//
//	1/u = sec v:      sqrt(1/u-1)*sqrt(1/u+1) = kappa*tan(v),     G*D(theta) dx =  G/(kappa*cos v) dv,
//	1/u = -i*sec v:   sqrt(1+1/u^2)           = kappa*i*tan(v),   G*D(theta) dx = -G/(kappa*cos v) dv,
//
// with kappa locally constant (kappa^2 = 1: sec^2 - 1 = tan^2), and the same with sin, csc, cot, asin and
// the opposite signs (csc^2 - 1 = cot^2) for the chart x = sin(v)/c, x = i*sin(v)/c. A half-integer power of d + e*x or of
// d + e*x^2 in G becomes one of A + B*cos v or A + B*sin(v)^2, the class of integrate_trig_elliptic.go
// (Legendre forms, NIST 19.2.4, 19.2.5, 19.2.7), which integrates the image in v.
func bppfThetaEllipticRemainder(g, u, dU ast.Expr, csch, sine bool, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	c := s.tidy(cloneExprAST(dU))
	if containsVariable(c, variable) || sfbpIsZero(c) || !sfbpIsZero(s.tidy(substituteSymbolAST(cloneExprAST(u), variable, sfbpZero()))) {
		return "", false
	}
	v := freshVariableName("v", ast.NewMul(cloneExprAST(g), cloneExprAST(u)))
	V := ast.NewVar(v)
	var unit ast.Expr = sfbpOne()
	if csch {
		unit = ast.NewVar("i")
	}
	direct, inverse, companion := "cos", "acos", "tan"
	if sine {
		direct, inverse, companion = "sin", "asin", "cot"
	}
	xOfV := ast.NewDiv(ast.NewMul(cloneExprAST(unit), ast.NewCall(direct, V)), cloneExprAST(c))
	image := ast.Expr(ast.NewDiv(substituteSymbolAST(cloneExprAST(g), variable, xOfV), ast.NewCall(direct, V)))
	// Term by term: the reduction reads one product, and on a sum it works through every mode before it
	// declines (65 s of the 67 s of (d+e*x^2)^(3/2)*(a+b*asech(c*x))/x^8, whose four terms take 2.4 s).
	terms := sfbpDistribute(image)
	if len(terms) == 0 || len(terms) > bppfMaxTerms {
		return "", false
	}
	var pieces []string
	for _, term := range terms {
		termStart := time.Now()
		piece, okP := ellipticAnswer(term, v, params, opts)
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "theta-by-parts elliptic term %q: ok %v in %.1fs\n", sfbpKey(term), okP, time.Since(termStart).Seconds())
		}
		if !okP {
			return "", false
		}
		pieces = append(pieces, "("+piece+")")
	}
	text := strings.Join(pieces, "+")
	j, okJ := sfbpParse(text)
	if !okJ {
		return "", false
	}
	w := ast.NewDiv(sfbpOne(), cloneExprAST(u))
	vOfX := ast.NewCall(inverse, ast.NewDiv(cloneExprAST(u), cloneExprAST(unit)))
	radical := ast.Expr(ast.NewMul(ast.NewCall("sqrt", ast.NewSub(w, sfbpOne())), ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(w), sfbpOne()))))
	chart := ast.Expr(ast.NewCall(companion, cloneExprAST(vOfX)))
	if csch {
		radical = ast.NewCall("sqrt", ast.NewAdd(sfbpOne(), ast.NewPower(cloneExprAST(w), ast.NewInteger(big.NewInt(2)))))
		chart = sfbpNegate(ast.NewMul(ast.NewVar("i"), chart))
	}
	if sine {
		chart = sfbpNegate(chart)
	}
	return sfbpKey(ast.NewMul(ast.NewDiv(chart, radical), substituteSymbolAST(j, v, vOfX))), true
}

// bppfThetaByPartsPreCoreOutcome is the hook before the pre-core by-parts route (sfbpRunsBeforeCore): that
// route and the chain after it reach the algebraic remainder through one image after another, each a run of
// the exact core (minutes on the genus-1 remainders with five parameters), where this one decides it once.
func bppfThetaByPartsPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return bppfThetaByPartsOutcome(expr, variable, nil, opts, user, true)
}

// bppfMentionsCircular reports an asec/arcsec/acsc/arccsc spelling in the text.
func bppfMentionsCircular(expr string) bool {
	l := strings.ToLower(expr)
	return strings.Contains(l, "asec(") || strings.Contains(l, "arcsec(") || strings.Contains(l, "acsc(") || strings.Contains(l, "arccsc(")
}

// bppfCircularLinearRadicalFallbackOutcome runs the by-parts route over asec/acsc BEFORE the secant by-parts
// route of integrate_inverse_secant_by_parts.go when the cofactor holds a half-integer power of d + e*x:
// that route integrates G*D(theta) by the exact algebraic core over a parametric tower, which is the
// genus-1 integral of this family and ground for more than eight minutes on x*acsc(c*x)/(d+e*x)^(5/2),
// where the chart of integrate_bppf_circular_chart.go decides it in seconds. A decline falls through.
func bppfCircularLinearRadicalFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !bppfMentionsCircular(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(bppfCircularCallsOnly(parsed, variable)) != 1 {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	if !bppfHasLinearHalfPower(parsed, variable, params) {
		return nil, false
	}
	// Ahead of inverseSecantByPartsFallbackOutcome: an outcome without an antiderivative (an uncertified
	// Legendre reduction, which ends the chain in bppfThetaByPartsOutcome) must not end it here, so that route
	// still runs.
	out, ok := bppfThetaByPartsOutcome(expr, variable, failed, opts, user, false)
	if !ok || out == nil || outcomeHasNoAntiderivative(out) {
		return nil, false
	}
	return out, true
}

// bppfCircularCallsOnly lists the distinct asec/acsc calls of e.
func bppfCircularCallsOnly(e ast.Expr, variable string) []*ast.CallExpr {
	var out []*ast.CallExpr
	for _, c := range bppfThetaCallsAny(e, variable) {
		if _, _, ok := bppfCircularCall(c, variable); ok {
			out = append(out, c)
		}
	}
	return out
}
