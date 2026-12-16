package polynomial

// Square roots of a +- i*a*sinh(u) (Ferratica-egnyy, RUBI 6.1.1):
//
//	x^3*sqrt(a+i*a*sinh(e+f*x)),   (a+i*a*sinh(c+d*x))^(5/2)/x^2.
//
// THEOREM. (cosh(v) + s*i*sinh(v))^2 = cosh(v)^2 - sinh(v)^2 + 2*s*i*sinh(v)*cosh(v) = 1 + s*i*sinh(2v)
// (NIST Handbook 4.35.2 with u = v for cosh^2 - sinh^2 = 1, and 4.35.26), s = +-1. So B = a + s*i*a*sinh(u) = a*T^2 with
// T = cosh(u/2) + s*i*sinh(u/2), and kappa = sqrt(B)/T has kappa^2 = a: kappa is LOCALLY CONSTANT
// (Corless-Jeffrey 1996, Thm 5). Hence B^(n/2) = kappa^n * T^n for odd n, the integrand becomes
// kappa^n times an integrand free of radicals, int f dx = kappa^n * H with H computed by the full
// pipeline, and kappa is written back as sqrt(B)/T.
//
// The answer is accepted only when it passes the complex-AD certificate or the both-sign complex Match
// against the ORIGINAL integrand. A POST-FAILURE fallback of integrateExprPipeline.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hyperbolicSquareBase recognizes B = a + b*sinh(u) with b = s*i*a and returns a, s, u.
func hyperbolicSquareBase(b ast.Expr, variable string) (ast.Expr, int64, ast.Expr, bool) {
	var sinhCall *ast.CallExpr
	var walk func(e ast.Expr) bool
	walk = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sinh") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				if sinhCall != nil && strings.TrimSpace(formatExpr(sinhCall)) != strings.TrimSpace(formatExpr(n)) {
					return false
				}
				sinhCall = n
				return true
			}
			return !containsVariable(n, variable)
		case *ast.BinaryExpr:
			return walk(n.Left) && walk(n.Right)
		case *ast.UnaryExpr:
			return walk(n.Expr)
		case *ast.Symbol:
			return n.Name != variable
		}
		return true
	}
	if !walk(b) || sinhCall == nil {
		return nil, 0, nil, false
	}
	if _, _, affine := invTrigAffine(sinhCall.Args[0], variable); !affine {
		return nil, 0, nil, false
	}
	key := strings.TrimSpace(formatExpr(sinhCall))
	at := func(v ast.Expr) ast.Expr { return ddReplace(b, key, v) }
	a := at(ast.NewNumberLiteral(new(big.Rat)))
	coef := ast.NewSub(at(ast.NewNumberLiteral(big.NewRat(1, 1))), cloneExprAST(a))
	aText, cText := strings.TrimSpace(formatExpr(a)), strings.TrimSpace(formatExpr(coef))
	if radicalStringIsZero(aText) {
		return nil, 0, nil, false
	}
	// Linear in sinh(u): B(2) = a + 2*coef.
	if !radicalStringIsZero("(" + strings.TrimSpace(formatExpr(at(ast.NewNumberLiteral(big.NewRat(2, 1))))) + ")-(" + aText + ")-2*(" + cText + ")") {
		return nil, 0, nil, false
	}
	for _, s := range []int64{1, -1} {
		sign := "+"
		if s < 0 {
			sign = "-"
		}
		if radicalStringIsZero("(" + cText + ")" + sign + "(-i)*(" + aText + ")") {
			return a, s, sinhCall.Args[0], true
		}
	}
	return nil, 0, nil, false
}

// hyperbolicRadicalCollapseFallbackOutcome is the post-failure route of integrateExprPipeline.
func hyperbolicRadicalCollapseFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !astMentionsImaginaryUnit(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	kVar := freshVariableName("K", parsed)
	var kappa ast.Expr
	var baseKey string
	ok, found := true, false
	var rewrite func(e ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		if !ok {
			return e
		}
		var base ast.Expr
		var n int64
		switch t := e.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && strings.EqualFold(t.Callee.Name, "sqrt") && len(t.Args) == 1 && containsVariable(t.Args[0], variable) {
				base, n = t.Args[0], 1
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && containsVariable(t.Left, variable) {
				if lit, isLit := extractSimpleRationalLiteral(t.Right); isLit && lit != nil && lit.Denom().Cmp(big.NewInt(2)) == 0 && lit.Num().IsInt64() {
					base, n = t.Left, lit.Num().Int64()
				}
			}
			// An integer power (or the bare sum) of B is a^m*T^(2m) with no unit: the square is then
			// explicit to the exact core, which reads i as a free symbol in its squarefree factorization
			// and saw a + i*a*sinh(u) = i*a*(E - i)^2/(2E) as squarefree, reporting
			// (c+d*x)/(a+i*a*sinh(e+f*x)) non-elementary.
			if t.Op == ast.BinaryAdd || t.Op == ast.BinarySub {
				if a, s, u, isSq := hyperbolicSquareBase(t, variable); isSq {
					found = true
					return ast.NewMul(cloneExprAST(a), ast.NewPower(hyperbolicSquareRootT(s, u), ast.NewNumberLiteral(big.NewRat(2, 1))))
				}
			}
		}
		if base != nil {
			a, s, u, isSq := hyperbolicSquareBase(base, variable)
			if !isSq {
				ok = false
				return e
			}
			key := strings.TrimSpace(formatExpr(base))
			if baseKey != "" && baseKey != key {
				ok = false
				return e
			}
			tExpr := hyperbolicSquareRootT(s, u)
			found = true
			if baseKey == "" {
				baseKey = key
				kappa = ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(base)), cloneExprAST(tExpr))
			}
			_ = a
			nLit := ast.NewNumberLiteral(big.NewRat(n, 1))
			return ast.NewMul(ast.NewPower(ast.NewVar(kVar), nLit), ast.NewPower(tExpr, cloneExprAST(nLit)))
		}
		switch t := e.(type) {
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, arg := range t.Args {
				args[i] = rewrite(arg)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: rewrite(t.Left), Right: rewrite(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: rewrite(t.Expr)}
		}
		return cloneExprAST(e)
	}
	img := rewrite(parsed)
	if !ok || !found {
		return nil, false
	}
	imgText := strings.TrimSpace(formatExpr(img))
	innerParams := params
	if kappa != nil {
		innerParams = append(append([]string(nil), params...), kVar)
	}
	// kappa == nil: only integer powers were rewritten, so the original is rational in i and the
	// top-level conjugate split covers it (IntegrateOptions.skipConjugateSplit, Ferratica-sb2wq).
	inner, err := integrateInnerOutcomeWith(imgText, variable, innerParams, func(o *IntegrateOptions) {
		o.skipConjugateSplit = kappa == nil
	})
	if err != nil || inner == nil {
		return nil, false
	}
	hAns := strings.TrimSpace(inner.Formatted)
	if hAns == "" || isNonElementaryOutputString(hAns) || strings.Contains(strings.ToLower(hAns), "non-elementary") {
		return nil, false
	}
	hParsed := mustParseOrNil(hAns)
	if hParsed == nil {
		return nil, false
	}
	if kappa != nil {
		hParsed = substituteSymbolAST(hParsed, kVar, kappa)
	}
	answer := strings.TrimSpace(formatExpr(hParsed))
	ver, okV := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !okV {
		return nil, false
	}
	reason := fmt.Sprintf("Hyperbolic radical collapse: %s = a*T^2 with T = cosh(u/2) +- i*sinh(u/2) (NIST Handbook 4.35.2, 4.35.26), "+
		"so its square root is kappa*T with kappa^2 = a locally constant; the radical-free image was integrated and kappa written back. "+
		"The answer was checked against the original integrand.", baseKey)
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "hyperbolic-radical-collapse",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	return result, true
}

// hyperbolicRadicalCollapsePreCoreOutcome runs the collapse BEFORE the exact core and the pre-exact walk
// when the integrand holds a half-integer power of a +- i*a*sinh(u): the pre-exact monomial-cofactor route
// sent x/sqrt(a+i*a*sinh(e+f*x)) through the parameter-radical reparametrization into the parallel Risch
// heuristic, whose Darboux determinants ran past every time limit, while the radical-free image is a
// polynomial times a rational function of exp(u/2) that the polylogarithm ladder answers in a second
// (RUBI 6.1, batch 25). The collapse is an identity with a locally constant unit and its answer is checked
// against the original integrand; a decline leaves the core to run as before.
func hyperbolicRadicalCollapsePreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork || !hyperbolicRadicalCollapseHasHalfPower(expr, variable) {
		return nil, false
	}
	return hyperbolicRadicalCollapseFallbackOutcome(expr, variable, nil, opts, user)
}

// hyperbolicRadicalCollapseHasHalfPower reports a sqrt or an odd half-integer power of a +- i*a*sinh(u).
func hyperbolicRadicalCollapseHasHalfPower(expr, variable string) bool {
	if !strings.Contains(expr, "sinh") {
		return false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !astMentionsImaginaryUnit(parsed) {
		return false
	}
	found := false
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if found {
			return
		}
		switch t := e.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && strings.EqualFold(t.Callee.Name, "sqrt") && len(t.Args) == 1 {
				if _, _, _, ok := hyperbolicSquareBase(t.Args[0], variable); ok {
					found = true
					return
				}
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if lit, isLit := extractSimpleRationalLiteral(t.Right); isLit && lit != nil && lit.Denom().Cmp(big.NewInt(2)) == 0 {
					if _, _, _, ok := hyperbolicSquareBase(t.Left, variable); ok {
						found = true
						return
					}
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(parsed)
	return found
}

// hyperbolicSquareRootT is T = cosh(u/2) + s*i*sinh(u/2), with a + s*i*a*sinh(u) = a*T^2.
func hyperbolicSquareRootT(s int64, u ast.Expr) ast.Expr {
	half := ast.NewDiv(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1)))
	iS := ast.Expr(ast.NewVar("i"))
	if s < 0 {
		iS = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: iS}
	}
	return ast.NewAdd(ast.NewCall("cosh", cloneExprAST(half)), ast.NewMul(iS, ast.NewCall("sinh", cloneExprAST(half))))
}
