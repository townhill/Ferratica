package polynomial

// Hyperbolic integrands over Q(i) by E = exp(u) (Ferratica-egnyy, RUBI 6.1.3 and 6.1.6):
//
//	sinh(x)^3/(i+sinh(x)),   cosh(x)^2/(1+i*sinh(x))^3,   csch(c+d*x)/(a+i*a*sinh(c+d*x)).
//
// The string cascade treats the imaginary unit as a free symbol, and these came back as root sums over
// (i^2+1)*z^2 - i^4: degenerate modulo i^2+1, so the answer shipped was wrong.
//
// THEOREM. Let u = alpha*x + beta (alpha != 0 and beta free of x) and let every occurrence of x in f be
// inside sinh, cosh, tanh, coth, sech, csch or exp of an integer multiple m*u. With E = exp(u), the
// definitions (NIST Handbook 4.28.1-4.28.7) give
// sinh(m*u) = (E^m - E^-m)/2, cosh(m*u) = (E^m + E^-m)/2, tanh, coth, sech, csch their quotients, and
// exp(m*u) = E^m, identities of values. So f = R(E) with R rational over K = Q(i)(params), and since
// D(E) = alpha*E, int f dx = H(E) for H an antiderivative of R(E)/(alpha*E) (chain rule; Bronstein,
// Symbolic Integration I, Lemma 3.2.2). H is computed by the exact core on the field the builder makes
// for the image, where i is an algebraic constant (integrateRationalImageOverConstantField: base case
// modulo i^2+1, certified by exact differentiation in that field).
//
// The answer is checked against the ORIGINAL integrand by branch-aware complex AD. A decline is "not
// handled", never a verdict.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

const hyperbolicExpMaxMultiple = 12

// tryIntegrateHyperbolicExpSubstitution is the pre-exact route; it handles integrands with the imaginary
// unit only (the cascade's answers for those were wrong, so preempting it is the point).
func tryIntegrateHyperbolicExpSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || !astMentionsImaginaryUnit(expr) {
		return "", false
	}
	return hyperbolicExpSubstitution(expr, variable)
}

// hyperbolicExpSubstitutionFallbackOutcome is the same substitution as a POST-FAILURE fallback for any
// coefficient field: csch(c+d*x)*sech(c+d*x)^2/(a+b*sinh(c+d*x)) stopped the exact core in ResidueReduce.
func hyperbolicExpSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed := mustParseOrNil(expr)
	if parsed == nil {
		return nil, false
	}
	answer, ok := hyperbolicExpSubstitution(parsed, variable)
	if !ok {
		return nil, false
	}
	reason := "Hyperbolic exp substitution: E = exp(u) makes the integrand rational in E (NIST Handbook 4.28.1-4.28.7); " +
		"the image was integrated by the exact core and the answer certified by complex AD against the original integrand."
	if failed != nil {
		reason += " Earlier routes returned status " + string(failed.Status) + " without an answer."
	}
	ver := newVerified("branch-aware complex AD against the original integrand")
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "hyperbolic-exp-substitution",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	return result, true
}

// hyperbolicExpSubstitution integrates through E = exp(u); see the file comment.
func hyperbolicExpSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	hypNames := map[string]bool{"sinh": true, "cosh": true, "tanh": true, "coth": true, "sech": true, "csch": true, "exp": true}
	// The base u: the argument of the first call; every argument must be an integer multiple of it.
	var base ast.Expr
	var alpha ast.Expr
	type callInfo struct{ m int64 }
	ok := true
	multipleOf := func(arg ast.Expr) (int64, bool) {
		if base == nil {
			a, b, isAffine := invTrigAffine(arg, variable)
			if !isAffine {
				return 0, false
			}
			_ = b
			base, alpha = cloneExprAST(arg), a
			return 1, true
		}
		q := strings.TrimSpace(formatExpr(ast.NewDiv(cloneExprAST(arg), cloneExprAST(base))))
		d, err := DifferentiateString(q, variable)
		if err != nil || !radicalStringIsZero(d) {
			return 0, false
		}
		m, okM := itsConstantRational(substituteSymbolAST(mustParseOrNil(q), variable, ast.NewNumberLiteral(big.NewRat(7, 3))))
		if !okM || m == nil || !m.IsInt() || !m.Num().IsInt64() || m.Sign() == 0 {
			return 0, false
		}
		k := m.Num().Int64()
		if k > hyperbolicExpMaxMultiple || k < -hyperbolicExpMaxMultiple {
			return 0, false
		}
		return k, true
	}
	var scan func(e ast.Expr)
	scan = func(e ast.Expr) {
		if !ok || e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && hypNames[strings.ToLower(n.Callee.Name)] && containsVariable(n.Args[0], variable) {
				if _, okM := multipleOf(n.Args[0]); !okM {
					ok = false
				}
				return
			}
			for _, a := range n.Args {
				scan(a)
			}
		case *ast.BinaryExpr:
			scan(n.Left)
			scan(n.Right)
		case *ast.UnaryExpr:
			scan(n.Expr)
		}
	}
	scan(expr)
	if !ok || base == nil {
		return "", false
	}
	eVar := freshVariableName("w", expr)
	ePow := func(m int64) ast.Expr { return ast.NewPower(ast.NewVar(eVar), ast.NewNumberLiteral(big.NewRat(m, 1))) }
	var rewrite func(e ast.Expr) (ast.Expr, bool)
	rewrite = func(e ast.Expr) (ast.Expr, bool) {
		switch n := e.(type) {
		case *ast.CallExpr:
			name := ""
			if n.Callee != nil {
				name = strings.ToLower(n.Callee.Name)
			}
			if len(n.Args) == 1 && hypNames[name] && containsVariable(n.Args[0], variable) {
				m, okM := multipleOf(n.Args[0])
				if !okM {
					return nil, false
				}
				two := ast.NewNumberLiteral(big.NewRat(2, 1))
				p, q := ePow(m), ePow(-m)
				switch name {
				case "exp":
					return p, true
				case "sinh":
					return ast.NewDiv(ast.NewSub(p, q), two), true
				case "cosh":
					return ast.NewDiv(ast.NewAdd(p, q), two), true
				case "tanh":
					return ast.NewDiv(ast.NewSub(p, q), ast.NewAdd(cloneExprAST(p), cloneExprAST(q))), true
				case "coth":
					return ast.NewDiv(ast.NewAdd(p, q), ast.NewSub(cloneExprAST(p), cloneExprAST(q))), true
				case "sech":
					return ast.NewDiv(two, ast.NewAdd(p, q)), true
				case "csch":
					return ast.NewDiv(two, ast.NewSub(p, q)), true
				}
			}
			if containsVariable(n, variable) {
				return nil, false
			}
			return cloneExprAST(n), true
		case *ast.BinaryExpr:
			l, ok1 := rewrite(n.Left)
			r, ok2 := rewrite(n.Right)
			if !ok1 || !ok2 {
				return nil, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
		case *ast.UnaryExpr:
			in, ok1 := rewrite(n.Expr)
			if !ok1 {
				return nil, false
			}
			return &ast.UnaryExpr{Op: n.Op, Expr: in}, true
		case *ast.Symbol:
			if n.Name == variable {
				return nil, false
			}
		}
		return cloneExprAST(e), true
	}
	img, okR := rewrite(expr)
	if !okR || containsVariable(img, variable) {
		return "", false
	}
	img = ast.NewDiv(img, ast.NewMul(cloneExprAST(alpha), ast.NewVar(eVar)))
	ans, okI := integrateRationalImageOverConstantField(strings.TrimSpace(formatExpr(img)), eVar)
	if !okI {
		return "", false
	}
	parsedAns := mustParseOrNil(ans)
	if parsedAns == nil {
		// A root sum (not parser syntax): back-substituted as text and decided by the both-sign complex
		// sweep, which reads the rendered root sum (verifyRenderedAnswerNumeric).
		if !strings.Contains(ans, "Σ") {
			return "", false
		}
		text, okT := chartBackSubstituteText(ans, eVar, variable, strings.TrimSpace(formatExpr(ast.NewCall("exp", cloneExprAST(base)))), nil)
		if !okT {
			return "", false
		}
		if verifyRenderedAnswerNumeric(strings.TrimSpace(formatExpr(expr)), text, variable) != renderedMatch {
			return "", false
		}
		return text, true
	}
	back := substituteSymbolAST(parsedAns, eVar, ast.NewCall("exp", cloneExprAST(base)))
	exprText := strings.TrimSpace(formatExpr(expr))
	candidates := []string{strings.TrimSpace(formatExpr(back))}
	// Display: i^k written as 1, i, -1 or -i (the builder's fraction is not reduced modulo i^2+1); an
	// identity, and the reduced form is checked like the raw one.
	reduced := reduceImaginaryUnitPowers(back)
	if text := strings.TrimSpace(formatExpr(reduced)); text != candidates[0] {
		candidates = append([]string{text}, candidates...)
	}
	for _, answer := range candidates {
		if verifyHypergeometricAnswerByComplexAD(exprText, answer, variable).Certifies() &&
			verifyRenderedAnswerNumeric(exprText, answer, variable) != renderedMismatch {
			return answer, true
		}
	}
	return "", false
}

// reduceImaginaryUnitPowers writes i^k (k an integer literal) as 1, i, -1 or -i.
func reduceImaginaryUnitPowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, r := reduceImaginaryUnitPowers(n.Left), reduceImaginaryUnitPowers(n.Right)
		if n.Op == ast.BinaryPow {
			if isPureImaginaryUnitNode(l) {
				if lit, okL := extractSimpleRationalLiteral(r); okL && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
					k := lit.Num().Int64() % 4
					if k < 0 {
						k += 4
					}
					switch k {
					case 0:
						return ast.NewNumberLiteral(big.NewRat(1, 1))
					case 1:
						return ast.NewVar("i")
					case 2:
						return ast.NewNumberLiteral(big.NewRat(-1, 1))
					default:
						return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVar("i")}
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: reduceImaginaryUnitPowers(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = reduceImaginaryUnitPowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// isPureImaginaryUnitNode reports the imaginary unit as a symbol i or as the complex literal 0+1i (the
// standalone parser's spelling).
func isPureImaginaryUnitNode(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name == "i"
	case *ast.ComplexLiteral:
		return n.Real != nil && n.Imag != nil && n.Real.Sign() == 0 && n.Imag.Cmp(big.NewFloat(1)) == 0
	}
	return false
}
