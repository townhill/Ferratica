package polynomial

// exp(k*asec(c*x)) and exp(k*acsc(c*x)) times a power of x, in Gauss 2F1 (RUBI 5.5, 5.6, batch 25):
//
//	e^asec(a*x)*x^2,   e^asec(a*x)/x,   e^(n*acsc(a*x))*x^m.
//
// With theta = asec(u), E = exp(i*theta) and u = c*x, the principal values satisfy sec(theta) = u (NIST
// Handbook 4.23: right inverse), so
//
//	u = sec(theta) = 2*E/(E^2+1),    du = (2/(E^2+1)^2)*(1-E^2) dE,      exp(k*theta) = E^(-i*k),
//
// and for theta = acsc(u), csc(theta) = u = 2*i*E/(E^2-1), d(E/(E^2-1)) = -(1+E^2)/(E^2-1)^2 dE. A power
// x^m dx e^(k*theta) is then a sum of two products E^p*(E^2 +- 1)^q, a monomial times ONE binomial in E^2
// (1 - E^2 = 2 - (1+E^2), 1 + E^2 = 2 + (E^2-1)): the class of integrate_bppf_power_product.go, whose
// antiderivatives are 2F1 with argument -E^2 (resp. E^2), NIST Handbook 15.2.1 and 16.13.1 termwise. The
// pieces of the image carry the x-free factor (2/c)^(m+1) (resp. (2*i/c)^(m+1)); the powers of a quotient
// are split into the powers of its factors, which holds up to a locally constant factor
// (Corless-Jeffrey 1996, Thm 1-5). The answer is written in E = exp(i*theta) with theta the user's call.
//
// ACCEPTANCE. Only the check of the assembled answer against the ORIGINAL integrand decides (branch-aware
// complex AD, then the real-axis gate); a decline is "not handled", never a verdict. Post-failure only.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// readExpSecantExponent reads an exponent k*asec(u) or k*acsc(u) with k free of the variable; csc reports
// the second. The reader of readExpArctanExponent with the secant names.
func readExpSecantExponent(exponent ast.Expr, variable string) (k ast.Expr, call *ast.CallExpr, csc, ok bool) {
	nums, dens, sign := collectMulFactors(exponent)
	var rest []ast.Expr
	for _, f := range nums {
		c, isCall := f.(*ast.CallExpr)
		if isCall && c.Callee != nil && len(c.Args) == 1 && containsVariable(c, variable) && call == nil {
			if _, isCsc, isCirc := bppfCircularCall(c, variable); isCirc {
				call, csc = c, isCsc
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
	k = sfbpOne()
	if len(rest) > 0 {
		k = multiplyExprs(rest)
	}
	if len(dens) > 0 {
		k = ast.NewDiv(k, multiplyExprs(dens))
	}
	if sign < 0 {
		k = sfbpNegate(k)
	}
	return sfbpCanonicalOrder(k), call, csc, true
}

// bppfCircularExpFactor splits a term into the exponent of its exp(k*theta) factor and the rest.
func bppfCircularExpFactor(term ast.Expr, variable string) (arg ast.Expr, rest ast.Expr, ok bool) {
	nums, dens, sign := collectMulFactors(term)
	var restNums, restDens []ast.Expr
	found := false
	pick := func(f ast.Expr, inverse bool) bool {
		var exponent ast.Expr
		switch n := f.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
				exponent = n.Args[0]
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && isEulerSymbolExpr(n.Left) {
				exponent = n.Right
			}
		}
		if exponent == nil || !containsVariable(exponent, variable) {
			return false
		}
		if found {
			return false
		}
		found = true
		if inverse {
			arg = sfbpNegate(cloneExprAST(exponent))
		} else {
			arg = cloneExprAST(exponent)
		}
		return true
	}
	for _, f := range nums {
		if !pick(f, false) {
			restNums = append(restNums, f)
		}
	}
	for _, f := range dens {
		if !pick(f, true) {
			restDens = append(restDens, f)
		}
	}
	if !found {
		return nil, nil, false
	}
	var r ast.Expr = sfbpOne()
	if len(restNums) > 0 {
		r = multiplyExprs(restNums)
	}
	if len(restDens) > 0 {
		r = ast.NewDiv(r, multiplyExprs(restDens))
	}
	if sign < 0 {
		r = sfbpNegate(r)
	}
	return arg, r, true
}

// bppfCircularExpAnswer is the route; see the file comment.
func bppfCircularExpAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	terms := sfbpDistribute(normal)
	if len(terms) == 0 || len(terms) > bppfMaxTerms {
		return "", false
	}
	type piece struct {
		mono bppfMono
	}
	var pieces []piece
	var k ast.Expr
	var call *ast.CallExpr
	var csc bool
	for i, term := range terms {
		arg, rest, okF := bppfCircularExpFactor(term, variable)
		if !okF {
			return "", false
		}
		ki, ci, cscI, okE := readExpSecantExponent(arg, variable)
		if !okE {
			return "", false
		}
		if i == 0 {
			k, call, csc = ki, ci, cscI
		} else if sfbpKey(ki) != sfbpKey(k) || sfbpKey(ci) != sfbpKey(call) {
			return "", false
		}
		mono, okM := bppfReadMono(rest, variable)
		if !okM {
			return "", false
		}
		pieces = append(pieces, piece{mono})
	}
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	u := call.Args[0]
	dU, okD := sfbpParse(computeDerivative(u, variable))
	if !okD {
		return "", false
	}
	c0 := s.tidy(dU)
	if containsVariable(c0, variable) || sfbpIsZero(c0) || !sfbpIsZero(s.tidy(substituteSymbolAST(cloneExprAST(u), variable, sfbpZero()))) {
		return "", false
	}
	ev := freshVariableName("Eps", normal)
	E := ast.NewVar(ev)
	two := ast.NewInteger(big.NewInt(2))
	iUnit := ast.NewVar("i")
	var image ast.Expr
	for _, p := range pieces {
		m := p.mono.e
		power := ast.NewPower(cloneExprAST(E), ast.NewSub(cloneExprAST(m), ast.NewMul(cloneExprAST(iUnit), cloneExprAST(k))))
		m1 := ast.NewAdd(cloneExprAST(m), sfbpOne())
		var scale, body ast.Expr
		if !csc {
			// (2/c)^(m+1) * E^(m-i*k) * [2*(1+E^2)^(-m-2) - (1+E^2)^(-m-1)]
			beta := ast.NewAdd(sfbpOne(), ast.NewPower(cloneExprAST(E), cloneExprAST(two)))
			scale = ast.NewPower(ast.NewDiv(cloneExprAST(two), cloneExprAST(c0)), cloneExprAST(m1))
			body = ast.NewSub(
				ast.NewMul(cloneExprAST(two), ast.NewPower(cloneExprAST(beta), ast.NewSub(sfbpNegate(cloneExprAST(m)), cloneExprAST(two)))),
				ast.NewPower(cloneExprAST(beta), ast.NewSub(sfbpNegate(cloneExprAST(m)), sfbpOne())))
		} else {
			// -(2*i/c)^(m+1) * E^(m-i*k) * [(E^2-1)^(-m-1) + 2*(E^2-1)^(-m-2)]
			beta := ast.NewSub(ast.NewPower(cloneExprAST(E), cloneExprAST(two)), sfbpOne())
			scale = sfbpNegate(ast.NewPower(ast.NewDiv(ast.NewMul(cloneExprAST(two), cloneExprAST(iUnit)), cloneExprAST(c0)), cloneExprAST(m1)))
			body = ast.NewAdd(
				ast.NewPower(cloneExprAST(beta), ast.NewSub(sfbpNegate(cloneExprAST(m)), sfbpOne())),
				ast.NewMul(cloneExprAST(two), ast.NewPower(cloneExprAST(beta), ast.NewSub(sfbpNegate(cloneExprAST(m)), cloneExprAST(two)))))
		}
		term := ast.Expr(ast.NewMul(ast.NewMul(cloneExprAST(p.mono.c), scale), ast.NewMul(power, body)))
		if image == nil {
			image = term
		} else {
			image = ast.NewAdd(image, term)
		}
	}
	text, ok := bppfRun(image, ev)
	if !ok {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "circular-exp inner decline on %q\n", sfbpKey(image))
		}
		return "", false
	}
	answer, okP := sfbpParse(text)
	if !okP {
		return "", false
	}
	eOfX := ast.NewCall("exp", ast.NewMul(cloneExprAST(iUnit), cloneExprAST(call)))
	return sfbpKey(substituteSymbolAST(answer, ev, eOfX)), true
}

func bppfCircularExpRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if rec := recover(); rec != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "circular-exp panic: %v\n", rec)
			}
			answer, ok = "", false
		}
	}()
	return bppfCircularExpAnswer(parsed, variable, params)
}

// bppfCircularExpFallbackOutcome is the post-failure route of integrateExprPipeline.
func bppfCircularExpFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !bppfOutermostRequest() || !bppfMentionsCircular(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := bppfCircularExpRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "circular-exp not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if bppfRefutedOnRealAxis("circular-exp", expr, answer, variable, opts, parsed) {
		return nil, false
	}
	reason := "The substitution E = exp(i*theta), theta = asec(u) or acsc(u), u = sec or csc of theta (NIST Handbook 4.23.5, 4.23.6): " +
		"x^m*exp(k*theta) dx becomes monomials times one binomial in E^2, integrated in Gauss 2F1 (15.2.1, 16.13.1); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-secant-exp-substitution", "Substitution E = exp(i*asec(u)), exp(i*acsc(u))", reason), true
}
