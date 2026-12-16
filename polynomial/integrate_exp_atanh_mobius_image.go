package polynomial

// exp(k*atanh(z)) as a power of one algebraic function (RUBI 7.3.4, 7.4.2, batch 18):
//
//	e^(1/4*acoth(a*x)),   x^3/e^(5/2*acoth(a*x)),   e^acoth(a*x)*(c-a*c*x).
//
// With k/2 = p/n in lowest terms and z = u (atanh) or z = 1/u (acoth, NIST Handbook 4.37.9), put
//
//	y = (1+z)^(1/n) * (1-z)^(-1/n).
//
// By the theorem of integrate_exp_inverse_hyperbolic_tangent.go, exp(k*atanh z) = (1+z)^(k/2)*(1-z)^(-k/2) =
// y^p, as values on the cut plane, and y^n = (1+z)/(1-z), so z = (y^n-1)/(y^n+1) and
// dz/dy = 2*n*y^(n-1)/(y^n+1)^2. For u affine in x, x is rational in z, and R(x)*exp(k*atanh z) dx is
// a rational function of y dy, with the parameters in its coefficients. Hermite reduction and the
// log part in y finish it, and the chain rule writes the answer back. The two-radical form of the integrand
// hides this field from the routes; x^2 happens to be found there and x^3 not.
//
// FOR A SYMBOLIC POWER (c - c*z)^q next to the exponential there is no such y, and the integrand is
// (1+z)^(k/2)*(1-z)^(q-k/2) * c-unit. With t = 1 + z, dx/dz = -1/(a*z^2) for u = a*x, it is the Euler
// integrand of NIST 16.15.1:
//
//	int t^(A-1)*(1-t/2)^B*(1-t)^(-2) dt = t^A/A * F1(A; -B, 2; A+1; t/2, t),   A = k/2+1,  B = q-k/2,
//
// by 16.13.1 termwise (the antiderivative lemma of integrate_appell_by_parts.go), and (c-c*z)^q*(1-z)^(-q) is
// locally constant (Corless-Jeffrey 1996, Thm 5).
//
// Only the check of the assembled answer against the ORIGINAL integrand decides; a decline is
// "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"regexp"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// expAtanhFactor is one exp(k*F(u)) of the integrand, F = atanh or acoth.
type expAtanhFactor struct {
	call  ast.Expr
	k     ast.Expr
	u     ast.Expr
	acoth bool
}

// readExpAtanhExponent reads exponent = k*F(u), k free of the variable.
func readExpAtanhExponent(exponent ast.Expr, variable string) (ast.Expr, ast.Expr, bool, bool) {
	nums, dens, sign := collectMulFactors(exponent)
	var call *ast.CallExpr
	var acoth bool
	var rest []ast.Expr
	for _, f := range nums {
		c, isCall := f.(*ast.CallExpr)
		if isCall && c.Callee != nil && len(c.Args) == 1 && containsVariable(c, variable) && call == nil {
			switch strings.ToLower(c.Callee.Name) {
			case "atanh", "arctanh", "artanh":
				call = c
				continue
			case "acoth", "arccoth", "arcoth":
				call, acoth = c, true
				continue
			}
		}
		if containsVariable(f, variable) {
			return nil, nil, false, false
		}
		rest = append(rest, f)
	}
	if call == nil {
		return nil, nil, false, false
	}
	for _, f := range dens {
		if containsVariable(f, variable) {
			return nil, nil, false, false
		}
	}
	var k ast.Expr = sfbpOne()
	if len(rest) > 0 {
		k = multiplyExprs(rest)
	}
	if len(dens) > 0 {
		k = ast.NewDiv(k, multiplyExprs(dens))
	}
	if sign < 0 {
		k = sfbpNegate(k)
	}
	return sfbpCanonicalOrder(k), call.Args[0], acoth, true
}

// findExpAtanhFactors lists the distinct factors of e, in a form where e^w is exp(w).
func findExpAtanhFactors(e ast.Expr, variable string) []expAtanhFactor {
	seen := map[string]bool{}
	var out []expAtanhFactor
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "exp") && len(v.Args) == 1 {
				if k, u, acoth, ok := readExpAtanhExponent(v.Args[0], variable); ok {
					key := sfbpKey(v)
					if !seen[key] {
						seen[key] = true
						out = append(out, expAtanhFactor{call: v, k: k, u: u, acoth: acoth})
					}
					return
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// sfbpIsRationalIn reports a rational function of the variable.
func sfbpIsRationalIn(e ast.Expr, variable string) bool {
	if !containsVariable(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return sfbpIsRationalIn(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return sfbpIsRationalIn(n.Left, variable) && sfbpIsRationalIn(n.Right, variable)
		case ast.BinaryPow:
			_, ok := sfbpSmallInteger(n.Right)
			return ok && sfbpIsRationalIn(n.Left, variable)
		}
	}
	return false
}

// expAtanhMobiusAnswer is the rational-image route of the file comment.
func expAtanhMobiusAnswer(expr ast.Expr, variable string, params []string) (string, bool) {
	normal := sfbpNormalForm(cloneExprAST(expr), variable)
	factors := findExpAtanhFactors(normal, variable)
	if len(factors) != 1 {
		return "", false
	}
	f := factors[0]
	k, isConst := evalNumericRationalConstant(f.k)
	if !isConst || k.Sign() == 0 {
		return "", false
	}
	half := new(big.Rat).Quo(k, big.NewRat(2, 1))
	p := new(big.Int).Set(half.Num())
	n := new(big.Int).Set(half.Denom())
	if !p.IsInt64() || !n.IsInt64() || n.Int64() > 16 {
		return "", false
	}
	engineX := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	dU, ok := sfbpParse(computeDerivative(f.u, variable))
	if !ok {
		return "", false
	}
	beta := engineX.tidy(dU)
	if containsVariable(beta, variable) || sfbpIsZero(beta) {
		return "", false
	}
	alpha := engineX.tidy(substituteSymbolAST(cloneExprAST(f.u), variable, sfbpZero()))
	y := freshVariableName("y", normal)
	engineY := &sfbpEngine{variable: y, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	Y := ast.NewVar(y)
	yn := ast.NewPower(Y, ast.NewInteger(n))
	one := sfbpOne()
	z := ast.Expr(ast.NewDiv(ast.NewSub(yn, one), ast.NewAdd(cloneExprAST(yn), sfbpOne())))
	dzdy := ast.NewDiv(ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(2)), ast.NewInteger(n)), ast.NewPower(Y, ast.NewInteger(new(big.Int).Sub(n, big.NewInt(1))))),
		ast.NewPower(ast.NewAdd(cloneExprAST(yn), sfbpOne()), ast.NewInteger(big.NewInt(2))))
	// x(z) and dx/dz.
	var xOfZ, dxdz ast.Expr
	if f.acoth {
		xOfZ = ast.NewDiv(ast.NewSub(ast.NewDiv(sfbpOne(), cloneExprAST(z)), cloneExprAST(alpha)), cloneExprAST(beta))
		dxdz = sfbpNegate(ast.NewDiv(sfbpOne(), ast.NewMul(cloneExprAST(beta), ast.NewPower(cloneExprAST(z), ast.NewInteger(big.NewInt(2))))))
	} else {
		xOfZ = ast.NewDiv(ast.NewSub(cloneExprAST(z), cloneExprAST(alpha)), cloneExprAST(beta))
		dxdz = ast.NewDiv(sfbpOne(), cloneExprAST(beta))
	}
	// The integrand: the exponential is y^p, and what is left must be rational in x.
	withPower := sfbpReplaceSubexpr(normal, sfbpKey(f.call), ast.NewPower(Y, ast.NewInteger(p)))
	if !sfbpIsRationalIn(substituteSymbolAST(cloneExprAST(withPower), y, sfbpOne()), variable) {
		return "", false
	}
	image := ast.NewMul(substituteSymbolAST(withPower, variable, xOfZ), ast.NewMul(dxdz, dzdy))
	tidied := engineY.tidy(image)
	answer, okA := postFailureFormula(integrateInnerOutcome(sfbpKey(tidied), y, params))
	if !okA {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "exp-atanh-image inner decline on %q\n", sfbpKey(tidied))
		}
		return "", false
	}
	var zOfX ast.Expr = cloneExprAST(f.u)
	if f.acoth {
		zOfX = ast.NewDiv(sfbpOne(), cloneExprAST(f.u))
	}
	root := sfbpRat(new(big.Rat).SetFrac(big.NewInt(1), n))
	back := ast.NewDiv(ast.NewPower(ast.NewAdd(sfbpOne(), cloneExprAST(zOfX)), root),
		ast.NewPower(ast.NewSub(sfbpOne(), cloneExprAST(zOfX)), cloneExprAST(root)))
	return regexp.MustCompile(`\b`+y+`\b`).ReplaceAllString(answer, "("+sfbpKey(back)+")"), true
}

// expAtanhAppellAnswer is the F1 route of the file comment, for u = a*x and the integrand
// exp(k*acoth(u))*(c - c/u)^q with q or k symbolic.
func expAtanhAppellAnswer(expr ast.Expr, variable string) (string, bool) {
	normal := sfbpNormalForm(cloneExprAST(expr), variable)
	factors := findExpAtanhFactors(normal, variable)
	if len(factors) != 1 || !factors[0].acoth {
		return "", false
	}
	f := factors[0]
	nums, dens, sign := collectMulFactors(normal)
	k := cloneExprAST(f.k)
	var q, base ast.Expr
	take := func(factor ast.Expr, scale int64) bool {
		if sfbpKey(factor) == sfbpKey(f.call) {
			if scale < 0 {
				k = sfbpNegate(k)
			}
			return true
		}
		b, isPow := factor.(*ast.BinaryExpr)
		if !isPow || b.Op != ast.BinaryPow || containsVariable(b.Right, variable) || q != nil {
			return false
		}
		q, base = b.Right, b.Left
		if scale < 0 {
			q = sfbpNegate(q)
		}
		return true
	}
	for _, g := range nums {
		if !take(g, 1) {
			return "", false
		}
	}
	for _, g := range dens {
		if !take(g, -1) {
			return "", false
		}
	}
	if q == nil || sign < 0 {
		return "", false
	}
	if _, isConst := evalNumericRationalConstant(q); isConst {
		if _, kConst := evalNumericRationalConstant(k); kConst {
			return "", false // the rational-image and radical routes own numeric exponents
		}
	}
	engine := &sfbpEngine{variable: variable, memo: map[string]ast.Expr{}}
	dU, ok := sfbpParse(computeDerivative(f.u, variable))
	if !ok {
		return "", false
	}
	a := engine.tidy(dU)
	if containsVariable(a, variable) || sfbpIsZero(a) || !sfbpIsZero(engine.tidy(substituteSymbolAST(cloneExprAST(f.u), variable, sfbpZero()))) {
		return "", false
	}
	z := ast.Expr(ast.NewDiv(sfbpOne(), cloneExprAST(f.u)))
	// base = c*(1 - z): c is free of x.
	cValue := engine.tidy(ast.NewDiv(cloneExprAST(base), ast.NewSub(sfbpOne(), cloneExprAST(z))))
	if containsVariable(cValue, variable) {
		return "", false
	}
	t := ast.Expr(ast.NewAdd(sfbpOne(), cloneExprAST(z)))
	halfK := sfbpCanonicalOrder(ast.NewDiv(k, ast.NewInteger(big.NewInt(2))))
	A := sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(halfK), sfbpOne()))
	B := sfbpCanonicalOrder(ast.NewSub(cloneExprAST(q), cloneExprAST(halfK)))
	unit := ast.NewDiv(ast.NewPower(cloneExprAST(base), cloneExprAST(q)), ast.NewPower(ast.NewSub(sfbpOne(), cloneExprAST(z)), cloneExprAST(q)))
	f1 := ast.NewCall("AppellF1", cloneExprAST(A), sfbpNegate(cloneExprAST(B)), ast.NewInteger(big.NewInt(2)),
		sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(A), sfbpOne())),
		ast.NewDiv(cloneExprAST(t), ast.NewInteger(big.NewInt(2))), cloneExprAST(t))
	out := ast.Expr(ast.NewMul(ast.NewMul(sfbpNegate(ast.NewDiv(sfbpOne(), a)), unit),
		ast.NewMul(ast.NewPower(ast.NewInteger(big.NewInt(2)), cloneExprAST(B)),
			ast.NewMul(ast.NewDiv(ast.NewPower(cloneExprAST(t), cloneExprAST(A)), cloneExprAST(A)), f1))))
	return sfbpKey(out), true
}

// expAtanhImageOutcome runs the routes of this file and checks their answer.
func expAtanhImageOutcome(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork {
		return nil, false
	}
	if !strings.Contains(expr, "acoth") && !strings.Contains(expr, "atanh") && !strings.Contains(expr, "arccoth") && !strings.Contains(expr, "arctanh") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	var kept []string
	for _, name := range params {
		if name != "e" {
			kept = append(kept, name)
		}
	}
	answer, ok := expAtanhMobiusAnswer(parsed, variable, kept)
	if !ok {
		answer, ok = expAtanhAppellAnswer(parsed, variable)
	}
	if !ok {
		return nil, false
	}
	ver, accepted := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !accepted {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "exp-atanh-image refuted on %q: %s\n", expr, answer)
		}
		return nil, false
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	reason := "exp(k*atanh z) = y^p with y = (1+z)^(1/n)*(1-z)^(-1/n), k/2 = p/n: the integrand is rational in y (or an Appell F1 Euler integrand " +
		"for a symbolic exponent); the answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "exp-atanh-rational-image", "Exponential of an Inverse Hyperbolic Tangent", reason), true
}
