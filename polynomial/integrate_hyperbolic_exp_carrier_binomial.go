package polynomial

// K * F^(c*(a+b*x)) (or exp(g)) times integer powers of hyperbolic calls of ONE affine argument
// u = d + e*x, with a symbolic exponent, in the Gauss hypergeometric function (RUBI 6.1.3, 6.2.4,
// 6.3.3, 6.4.3 families F^(c*(a+b*x))*csch(d+e*x)^k, e^(c*(a+b*x))*tanh(d+e*x)^k). Post-failure route.
//
// MATHEMATICS. Let G = F^g (or exp g) with g' = mu free of x (mu = log(F)*g' for the power F^g). Then
// G(x) = G(0) exp(mu x), and with t = exp(u), t^lam = exp(lam*u) for lam = mu/e on the real line, so
// G = K t^lam with K = G(0)/exp(lam*d) free of x. With the definitions (NIST Handbook 4.28.1-4.28.7)
//
//	sinh u = (t^2-1)/(2t), cosh u = (t^2+1)/(2t), tanh u = (t^2-1)/(t^2+1),
//	coth u = (t^2+1)/(t^2-1), sech u = 2t/(t^2+1), csch u = 2t/(t^2-1),
//
// the integrand is K t^lam R(t) with R rational, and dx = dt/(e t), so
//
//	int f dx = (K/e) int t^(lam-1) R(t) dt.
//
// The image is a binomial-quotient integral with the SYMBOLIC exponent lam (a fresh parameter), which the
// ordinary pipeline answers in 2F1 (x^m (a+b x^2)^p, partial fractions in the denominator); t -> exp(u)
// and lam -> mu/e are written back. Acceptance is only the branch-aware complex AD check against the
// ORIGINAL integrand; a decline is "not handled", never a verdict. Outermost request only.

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
	rotationRouteFuncNames = append(rotationRouteFuncNames, runtime.FuncForPC(reflect.ValueOf(hyperbolicExpCarrierBinomialFallbackOutcome).Pointer()).Name())
}

// expCarrierSplit splits the product f into the one exponential factor G, the hyperbolic factors and the
// x-free rest; ok only when the shape is exactly that.
type expCarrierParts struct {
	carrier ast.Expr   // F^g or exp(g)
	mu      ast.Expr   // d/dx log(carrier), free of x
	hyp     []ast.Expr // hyperbolic factors (call or call^integer), numerator side or reciprocal
	rest    ast.Expr   // x-free factors, nil for 1
	arg     ast.Expr   // the common hyperbolic argument
}

func expCarrierDecompose(parsed ast.Expr, variable string) (*expCarrierParts, bool) {
	var num, den []ast.Expr
	xe := 0
	logChartFactors(parsed, variable, 1, &xe, &num, &den)
	if xe != 0 {
		return nil, false
	}
	parts := &expCarrierParts{}
	var restNum, restDen []ast.Expr
	classify := func(f ast.Expr, sign int) bool {
		if !containsVariable(f, variable) {
			if sign > 0 {
				restNum = append(restNum, f)
			} else {
				restDen = append(restDen, f)
			}
			return true
		}
		// carrier
		var g, base ast.Expr
		switch n := f.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
				g = n.Args[0]
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && !containsVariable(n.Left, variable) && containsVariable(n.Right, variable) {
				base, g = n.Left, n.Right
			}
		}
		if g != nil {
			if parts.carrier != nil {
				return false
			}
			dg := mustParseOrNil(computeDerivative(g, variable))
			if dg == nil || containsVariable(dg, variable) {
				return false
			}
			mu := ast.Expr(dg)
			if base != nil {
				mu = ast.NewMul(ast.NewCall("log", cloneExprAST(base)), dg)
			}
			carrier := f
			if sign < 0 {
				// 1/G = exp(-g): carry the sign in mu.
				mu = ast.NewMul(ast.NewInteger(big.NewInt(-1)), mu)
			}
			parts.mu = mu
			parts.carrier = carrier
			if sign < 0 {
				parts.carrier = ast.NewDiv(ast.NewInteger(big.NewInt(1)), f)
			}
			return true
		}
		// hyperbolic call or integer power of one
		call, k := f, int64(1)
		if n, ok := f.(*ast.BinaryExpr); ok && n.Op == ast.BinaryPow {
			if r, okR := ratOfExpr(n.Right); okR && r.IsInt() && r.Num().IsInt64() {
				call, k = n.Left, r.Num().Int64()
			}
		}
		c, ok := call.(*ast.CallExpr)
		if !ok || c.Callee == nil || len(c.Args) != 1 || !isHyperbolicName(c.Callee.Name) {
			return false
		}
		if parts.arg == nil {
			parts.arg = c.Args[0]
		} else if sfbpKey(parts.arg) != sfbpKey(c.Args[0]) {
			return false
		}
		if sign < 0 {
			k = -k
		}
		parts.hyp = append(parts.hyp, ast.NewPower(cloneExprAST(c), ast.NewInteger(big.NewInt(k))))
		return true
	}
	for _, f := range num {
		if !classify(f, 1) {
			return nil, false
		}
	}
	for _, f := range den {
		if !classify(f, -1) {
			return nil, false
		}
	}
	if parts.carrier == nil || parts.arg == nil || len(parts.hyp) == 0 {
		return nil, false
	}
	var rest ast.Expr
	for _, f := range restNum {
		if rest == nil {
			rest = cloneExprAST(f)
		} else {
			rest = ast.NewMul(rest, cloneExprAST(f))
		}
	}
	for _, f := range restDen {
		if rest == nil {
			rest = ast.NewDiv(ast.NewInteger(big.NewInt(1)), cloneExprAST(f))
		} else {
			rest = ast.NewDiv(rest, cloneExprAST(f))
		}
	}
	parts.rest = rest
	return parts, true
}

// expCarrierAnswer is the antiderivative text of K*G*prod H^k through t = exp(u), unverified.
func expCarrierAnswer(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	parts, ok := expCarrierDecompose(parsed, variable)
	if !ok {
		return "", false
	}
	e, d, affine := invTrigAffine(parts.arg, variable)
	if !affine {
		return "", false
	}
	tVar := freshVariableName("tt", parsed)
	lam := freshVariableName("lam", parsed)
	// Each hyperbolic power H^k is 2^m * t^T * (t^2+1)^P * (t^2-1)^M; the exponents add.
	pow2, texp, expP, expM := 0, 0, 0, 0
	for _, h := range parts.hyp {
		c := h.(*ast.BinaryExpr).Left.(*ast.CallExpr)
		k, _ := ratOfExpr(h.(*ast.BinaryExpr).Right)
		kk := int(k.Num().Int64())
		switch strings.ToLower(c.Callee.Name) {
		case "sinh":
			pow2, texp, expM = pow2-kk, texp-kk, expM+kk
		case "cosh":
			pow2, texp, expP = pow2-kk, texp-kk, expP+kk
		case "tanh":
			expM, expP = expM+kk, expP-kk
		case "coth":
			expP, expM = expP+kk, expM-kk
		case "sech":
			pow2, texp, expP = pow2+kk, texp+kk, expP-kk
		case "csch":
			pow2, texp, expM = pow2+kk, texp+kk, expM-kk
		default:
			return "", false
		}
	}
	if pow2 < -64 || pow2 > 64 || texp < -64 || texp > 64 || expP < -64 || expP > 64 || expM < -64 || expM > 64 {
		return "", false
	}
	tv := ast.NewVar(tVar)
	t2 := func(sign int64) ast.Expr {
		return ast.NewAdd(ast.NewPower(cloneExprAST(tv), ast.NewInteger(big.NewInt(2))), ast.NewInteger(big.NewInt(sign)))
	}
	image := ast.Expr(ast.NewPower(cloneExprAST(tv), ast.NewAdd(ast.NewVar(lam), ast.NewInteger(big.NewInt(int64(texp-1))))))
	if expP != 0 {
		image = ast.NewMul(image, ast.NewPower(t2(1), ast.NewInteger(big.NewInt(int64(expP)))))
	}
	if expM != 0 {
		image = ast.NewMul(image, ast.NewPower(t2(-1), ast.NewInteger(big.NewInt(int64(expM)))))
	}
	if pow2 != 0 {
		image = ast.NewMul(ast.NewNumberLiteral(new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(1)).Set(ratPow2(pow2))), image)
	}
	if parts.rest != nil {
		image = ast.NewMul(cloneExprAST(parts.rest), image)
	}
	image = ast.NewDiv(image, cloneExprAST(e))
	inner, err := integrateInnerOutcomeWith(strings.TrimSpace(formatExpr(image)), tVar, append(append([]string(nil), params...), lam), func(o *IntegrateOptions) {
		if inherit := inheritRequestLimits(opts); inherit != nil {
			inherit(o)
		}
	})
	text, okT := postFailureFormula(inner, err)
	if !okT {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "hyperbolic-exp-carrier inner declined on %q\n", sfbpKey(parsed))
		}
		return "", false
	}
	ans := mustParseOrNil(text)
	if ans == nil {
		return "", false
	}
	lamExpr := ast.NewDiv(cloneExprAST(parts.mu), cloneExprAST(e))
	ans = substituteSymbolAST(ans, tVar, ast.NewCall("exp", cloneExprAST(parts.arg)))
	// exp(u)^s is the principal power, which differs from exp(s*u) by a factor locally constant in x where Im u
	// leaves (-pi, pi]; exp(s*u) is the branch the integrand has (G = K exp(lam*u)), so the answer carries it.
	ans = expPowersAsExp(ans)
	ans = substituteSymbolAST(ans, lam, lamExpr)
	// K = G(0)/exp(lam*d)
	g0 := substituteSymbolAST(cloneExprAST(parts.carrier), variable, ast.NewInteger(big.NewInt(0)))
	var kExpr ast.Expr = g0
	if d != nil {
		kExpr = ast.NewDiv(g0, ast.NewCall("exp", ast.NewMul(cloneExprAST(lamExpr), cloneExprAST(d))))
	}
	answer := strings.TrimSpace(formatExpr(ast.NewMul(kExpr, ans)))
	return answer, true
}

func hyperbolicExpCarrierBinomialFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	// Not inside a derivative-divides image: that pre-existing route then answered requests (tanh(a+b*log(x))^p, whose
	// image is exp(u/b)*tanh(u)^p) that its image used to decline, ahead of the routes that own them
	// (the Appell F1 hyperbolic-log route, tanh_log_power_appell_b16_test.go; route_reentry_guard.go).
	if routeFramesOnStack(derivativeDividesFallbackFuncName) > 0 {
		return nil, false
	}
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !hasHyperbolicOf(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := expCarrierAnswer(parsed, variable, params, opts)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "hyperbolic-exp-carrier not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "t = exp(u) makes the integrand K*t^lam*R(t) with the symbolic exponent lam = mu/e (NIST Handbook 4.28.1-4.28.7); the binomial-quotient image was " +
		"integrated in the Gauss hypergeometric function and written back; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-exp-carrier-binomial", "Hyperbolic Exponential Carrier, Binomial Image", reason), true
}

// ratPow2 is 2^n as a rational.
func ratPow2(n int) *big.Rat {
	p := new(big.Int).Lsh(big.NewInt(1), uint(absInt(n)))
	if n >= 0 {
		return new(big.Rat).SetInt(p)
	}
	return new(big.Rat).SetFrac(big.NewInt(1), p)
}

// expPowersAsExp rewrites every power exp(U)^S as exp(S*U).
func expPowersAsExp(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, r := expPowersAsExp(n.Left), expPowersAsExp(n.Right)
		if n.Op == ast.BinaryPow {
			if c, ok := l.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "exp") && len(c.Args) == 1 {
				return ast.NewCall("exp", ast.NewMul(r, cloneExprAST(c.Args[0])))
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: expPowersAsExp(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = expPowersAsExp(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}
