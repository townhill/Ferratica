package polynomial

// Derivative-divides substitution (Ferratica-3pgle, RUBI 4.7.7 and 4.6.x):
//
//	x^2*cos(a+b*x^3)^7*sin(a+b*x^3),   x/(a+b*csc(c+d*x^2))^2,   x*cos(sqrt(3)*sqrt(2+x^2))/sqrt(2+x^2),
//	cos(x)*cos(cos(x))*sin(x)*sin(cos(x)),   sin(log(a+b*x)),   sin(2^x)/(1+2^x).
//
// THEOREM (chain rule; Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2 for a derivation with
// constant coefficients). If f(x) = h(g(x)) * g'(x) as values for a subexpression g of the integrand and
// a function h of one variable, then int f dx = H(g(x)) for any antiderivative H of h.
//
// FINDING h. f and g' are split into multiplicative factors with integer exponents; identical factors
// (same text) cancel, which is exact wherever both sides are defined. In what remains every occurrence
// of g is replaced by u, and three exact identities of values remove the remaining x:
//	g = x^k:     x^m      -> u^(m/k)     when k divides m (x^m = (x^k)^(m/k) for an integer m/k), as a
//	             factor and inside a base (a+b*x^3+c*x^6 -> a+b*u+c*u^2 for g = x^3, Ferratica-gfvik);
//	g = log(L):  L^m      -> exp(m*u)    (exp(m*log L) = L^m for integer m);
//	g = b^x:     handled by the replacement itself (b^x is the factor g).
// A candidate whose image keeps x is retried once with tan, cot, sec, csc and their hyperbolic twins written
// as factors of their sine/cosine pair, and D(g) for g = sin, cos, sinh, cosh in factor form
// (integrate_derivative_divides_quotients.go, Ferratica-69lb9).
// The candidate is accepted only when the result is free of x, its antiderivative H(u) comes back from
// the full pipeline, and the back-substituted answer passes the both-sign complex Match or the complex-AD
// certificate against the ORIGINAL integrand. A POST-FAILURE fallback; anything else is "not handled".

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const derivDividesMaxCandidates = 40

// ddFactor is one multiplicative factor base^exp with an integer exponent.
type ddFactor struct {
	base ast.Expr
	exp  int64
}

// ddFactors splits e into a rational coefficient and factors keyed by the text of their bases.
func ddFactors(e ast.Expr) (*big.Rat, map[string]*ddFactor, []string, bool) {
	coef := big.NewRat(1, 1)
	set := newDDFactorSet()
	add := set.add
	var walk func(x ast.Expr, sign int64) bool
	walk = func(x ast.Expr, sign int64) bool {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return walk(n.Left, sign) && walk(n.Right, sign)
			case ast.BinaryDiv:
				return walk(n.Left, sign) && walk(n.Right, -sign)
			case ast.BinaryPow:
				if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
					k := lit.Num().Int64()
					if c, isNum := extractNumericConstant(n.Left); isNum {
						if c.Sign() == 0 && k*sign < 0 {
							return false
						}
						coef.Mul(coef, ratPowIntSigned(c, int(k*sign)))
						return true
					}
					add(n.Left, k*sign)
					return true
				}
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				coef.Neg(coef)
				return walk(n.Expr, sign)
			}
		}
		if c, ok := extractNumericConstant(x); ok {
			if c.Sign() == 0 {
				return false
			}
			if sign > 0 {
				coef.Mul(coef, c)
			} else {
				coef.Quo(coef, c)
			}
			return true
		}
		add(x, sign)
		return true
	}
	if !walk(e, 1) {
		return nil, nil, nil, false
	}
	return coef, set.byKey, set.order, true
}

// ddIntegerPowerOf writes base^k for an integer k. A base X^r with a literal rational r is written X^(r*k), not
// (X^r)^k: on principal branches X^r = exp(r*log X), so (X^r)^k = exp(k*r*log X) = X^(r*k) for every INTEGER k
// (Corless-Jeffrey 1996, Theorem 5 (z^v)^w = z^(vw)*exp(2*pi*i*w*K(v*ln z)), pp.30-31: the factor is 1 for an
// integer w). The converse regrouping (X^k)^r is not exact and is not made. ddFactors merges only integer
// exponents, so 1/X^(1/2) arrives here as the base X^(1/2) with exponent -1; left as (X^(1/2))^(-1) the image
// of 1/(b*tan(c+d*x)^p)^(1/2) is a nested power that the binomial power-product reader does not read
// (RUBI 4.3.0 rows 48-50, Ferratica-um4m5).
func ddIntegerPowerOf(base ast.Expr, k int64) ast.Expr {
	if k == 1 {
		return base
	}
	if pow, ok := base.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
		if r, isLit := extractSimpleRationalLiteral(pow.Right); isLit && r != nil {
			rk := new(big.Rat).Mul(r, big.NewRat(k, 1))
			if rk.Cmp(big.NewRat(1, 1)) == 0 {
				return pow.Left
			}
			return ast.NewPower(pow.Left, ast.NewNumberLiteral(rk))
		}
	}
	return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(k, 1)))
}

// ddCandidates lists the distinct subexpressions that depend on the variable, larger first.
func ddCandidates(e ast.Expr, variable string) []ast.Expr {
	seen := map[string]bool{}
	var out []ast.Expr
	var walk func(x ast.Expr, top bool)
	walk = func(x ast.Expr, top bool) {
		if x == nil || !containsVariable(x, variable) {
			return
		}
		if s, ok := x.(*ast.Symbol); ok && s.Name == variable {
			return
		}
		if !top {
			key := strings.TrimSpace(formatExpr(x))
			if !seen[key] {
				seen[key] = true
				out = append(out, x)
			}
		}
		switch n := x.(type) {
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a, false)
			}
		case *ast.BinaryExpr:
			walk(n.Left, false)
			walk(n.Right, false)
		case *ast.UnaryExpr:
			walk(n.Expr, false)
		}
	}
	walk(e, true)
	sort.SliceStable(out, func(i, j int) bool {
		return len(formatExpr(out[i])) > len(formatExpr(out[j]))
	})
	if len(out) > derivDividesMaxCandidates {
		out = out[:derivDividesMaxCandidates]
	}
	return out
}

// ddReplace replaces every occurrence of g (by text) with u.
func ddReplace(e ast.Expr, gKey string, u ast.Expr) ast.Expr {
	if strings.TrimSpace(formatExpr(e)) == gKey {
		return cloneExprAST(u)
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = ddReplace(a, gKey, u)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: ddReplace(n.Left, gKey, u), Right: ddReplace(n.Right, gKey, u)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ddReplace(n.Expr, gKey, u)}
	}
	return cloneExprAST(e)
}

// ddReplaceVarPowers rewrites, for g = c*x^k (c nil for 1), every power x^m with an integer m divisible
// by k as (u/c)^(m/k): x^m = (x^k)^(m/k) exactly for an integer m/k, and x^k = g/c.
func ddReplaceVarPowers(e ast.Expr, variable string, k int64, c ast.Expr, u ast.Expr) ast.Expr {
	power := func(m int64) ast.Expr { // (u/c)^(m/k), k | m
		uOverC := ast.Expr(cloneExprAST(u))
		if c != nil {
			uOverC = ast.NewDiv(uOverC, cloneExprAST(c))
		}
		if m/k == 1 {
			return uOverC
		}
		return ast.NewPower(uOverC, ast.NewNumberLiteral(big.NewRat(m/k, 1)))
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if s, ok := n.Left.(*ast.Symbol); ok && s.Name == variable {
				if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
					if m := lit.Num().Int64(); m%k == 0 {
						return power(m)
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: ddReplaceVarPowers(n.Left, variable, k, c, u), Right: ddReplaceVarPowers(n.Right, variable, k, c, u)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = ddReplaceVarPowers(a, variable, k, c, u)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ddReplaceVarPowers(n.Expr, variable, k, c, u)}
	}
	return e
}

// derivativeDividesImage returns h(u) with f = h(g)*g', or ok=false. An image that still carries x is retried
// once with f and D(g) in sine/cosine factors (integrate_derivative_divides_quotients.go, Ferratica-69lb9);
// the unsplit image, when free of x, is the one returned.
func derivativeDividesImage(f, g ast.Expr, variable, uVar string) (ast.Expr, bool) {
	d, ok := ddCandidateDerivative(g, variable)
	if !ok {
		return nil, false
	}
	for _, split := range []bool{false, true} {
		coef, pieces, okP := derivativeDividesPieces(f, g, d, variable, uVar, split)
		if !okP {
			continue
		}
		var out ast.Expr = ast.NewNumberLiteral(coef)
		for _, piece := range pieces {
			out = ast.NewMul(out, piece)
		}
		if !containsVariable(out, variable) {
			return out, true
		}
	}
	return nil, false
}

// derivativeDividesImageWithUnit is derivativeDividesImage allowing a LOCALLY CONSTANT unit: the
// factors still carrying x after the substitution may form kappa with kappa^2 free of x (an exact zero
// test of D(kappa^2)), sqrt(a-c^2*x^2)/sqrt(d-c^2*d*x^2/a) for g = arctan(c*x/sqrt(a-c^2*x^2)). Then
// D(kappa) = 0 off the singular set and f = h(g)*kappa*g' with kappa a constant (Corless-Jeffrey 1996,
// Thm 5; Ferratica-egnyy). It returns h(u)*K with K the symbol kVar, and kappa (nil when none).
// A candidate whose unsplit image fails (x left outside such a unit) is retried once with f and D(g) in
// sine/cosine factors (integrate_derivative_divides_quotients.go, Ferratica-69lb9).
func derivativeDividesImageWithUnit(f, g ast.Expr, variable, uVar, kVar string) (ast.Expr, ast.Expr, bool) {
	d, ok := ddCandidateDerivative(g, variable)
	if !ok {
		return nil, nil, false
	}
	if h, unit, okU := derivativeDividesUnitImage(f, g, d, variable, uVar, kVar, false); okU {
		return h, unit, true
	}
	return derivativeDividesUnitImage(f, g, d, variable, uVar, kVar, true)
}

// derivativeDividesUnitImage is one attempt of derivativeDividesImageWithUnit, with D(g) = d given and f, d in
// sine/cosine factors when splitQuotients is set.
func derivativeDividesUnitImage(f, g, d ast.Expr, variable, uVar, kVar string, splitQuotients bool) (ast.Expr, ast.Expr, bool) {
	coef, pieces, ok := derivativeDividesPieces(f, g, d, variable, uVar, splitQuotients)
	if !ok {
		return nil, nil, false
	}
	var out ast.Expr = ast.NewNumberLiteral(coef)
	var unit ast.Expr
	for _, piece := range pieces {
		if containsVariable(piece, variable) {
			if containsVariable(piece, uVar) {
				return nil, nil, false
			}
			if unit == nil {
				unit = piece
			} else {
				unit = ast.NewMul(unit, piece)
			}
			continue
		}
		out = ast.NewMul(out, piece)
	}
	if unit == nil {
		return out, nil, true
	}
	unitSquared := ast.NewPower(cloneExprAST(unit), ast.NewNumberLiteral(big.NewRat(2, 1)))
	if ddUnitSquareVaries(unitSquared, variable) {
		return nil, nil, false
	}
	sq := strings.TrimSpace(formatExpr(unitSquared))
	dSq, err := DifferentiateString(sq, variable)
	if err != nil || !radicalStringIsZero(dSq) {
		return nil, nil, false
	}
	return ast.NewMul(out, ast.NewVar(kVar)), unit, true
}

// ddCandidateDerivative returns D(g) in the form the factor bookkeeping reads, or ok=false for a g whose
// derivative is free of x.
func ddCandidateDerivative(g ast.Expr, variable string) (ast.Expr, bool) {
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(g)), variable)
	if err != nil {
		return nil, false
	}
	d, err := parseStandaloneExpr(dText)
	if err != nil || d == nil || !containsVariable(d, variable) {
		return nil, false // a linear g is the affine routes' business
	}
	// g = T(theta) for T in {tan, cot, tanh, coth} with D(theta) = beta free of x: D(g) is a polynomial
	// in g, D(tan) = beta*(1+tan^2), D(cot) = -beta*(1+cot^2), D(tanh) = beta*(1-tanh^2),
	// D(coth) = -beta*csch^2 = beta*(1-coth^2) (identities of values). DifferentiateString prints the
	// sec^2 / csch^2 forms, whose factors never cancel against f and still carry x after the
	// substitution; the polynomial form is replaced by u below like every other factor
	// (cos(coth(a+b*x)), sin(coth(a+b*x))^3: RUBI 6.4.2, batch 16).
	if poly, ok := ddTangentDerivative(g, variable); ok {
		d = poly
	}
	return d, true
}

// derivativeDividesPieces is the factor bookkeeping of derivativeDividesImage: the rational coefficient
// and the pieces of h(u) (some may still carry x), for d = D(g) from ddCandidateDerivative. With
// splitQuotients, f and D(g) are first written in sine/cosine factors: D(g) by the chain rule for
// g = sin, cos, sinh or cosh of an argument with a constant derivative (ddSineCosineDerivative), and the
// quotient functions of both as factors of their pair (ddSplitQuotientFactors). When that changes neither,
// the attempt is the unsplit one and reports ok=false.
func derivativeDividesPieces(f, g, d ast.Expr, variable, uVar string, splitQuotients bool) (*big.Rat, []ast.Expr, bool) {
	dChanged := false
	if splitQuotients {
		if dFactorForm, ok := ddSineCosineDerivative(g, variable); ok && strings.TrimSpace(formatExpr(dFactorForm)) != strings.TrimSpace(formatExpr(d)) {
			d, dChanged = dFactorForm, true
		}
	}
	fc, ff, forder, ok1 := ddFactors(f)
	dc, df, dorder, ok2 := ddFactors(d)
	if !ok1 || !ok2 || dc.Sign() == 0 {
		return nil, nil, false
	}
	gKey := strings.TrimSpace(formatExpr(g))
	if splitQuotients {
		var splitF, splitD bool
		ff, forder, splitF = ddSplitQuotientFactors(ff, forder, gKey, variable)
		df, _, splitD = ddSplitQuotientFactors(df, dorder, gKey, variable)
		if !splitF && !splitD && !dChanged {
			return nil, nil, false
		}
	}
	coef := new(big.Rat).Quo(fc, dc)
	// Factors cancel when they are the same expression: by text, or by an exact zero test of the
	// difference (DifferentiateString reorders sums: b/(b*x + a) for log(a + b*x)).
	matchKey := func(key string) string {
		if ff[key] != nil {
			return key
		}
		for _, other := range forder {
			if ddSameExpr(key, other, variable) {
				return other
			}
		}
		return ""
	}
	for key, fac := range df {
		if hit := matchKey(key); hit != "" {
			ff[hit].exp -= fac.exp
			continue
		}
		ff[key] = &ddFactor{base: cloneExprAST(fac.base), exp: -fac.exp}
		forder = append(forder, key)
	}
	u := &ast.Symbol{Name: uVar}
	// g = x^k and g = log(L): the exact rewrites of the theorem.
	var powK int64
	var powC ast.Expr // g = powC * x^powK; nil means powC = 1
	if p, ok := g.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
		if s, isSym := p.Left.(*ast.Symbol); isSym && s.Name == variable {
			if lit, ok := extractSimpleRationalLiteral(p.Right); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
				powK = lit.Num().Int64()
			}
		}
	}
	// g = c*x^k with c free of x (b/x, b*x^2): x*D(g)/g = k a nonzero integer, decided exactly; then
	// x^m = (g/c)^(m/k) for k | m (Ferratica-egnyy: sinh(a+b/x)/x).
	if powK == 0 {
		if k, c, okK := derivDividesMonomialScale(g, variable); okK {
			powK, powC = k, c
		}
	}
	var logArgKey string
	if c, ok := g.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "log") && len(c.Args) == 1 {
		logArgKey = strings.TrimSpace(formatExpr(c.Args[0]))
	}
	var pieces []ast.Expr
	for _, key := range forder {
		fac := ff[key]
		if fac.exp == 0 {
			continue
		}
		var piece ast.Expr
		switch {
		case powK != 0 && key == variable && fac.exp%powK == 0:
			uOverC := ast.Expr(cloneExprAST(u))
			if powC != nil {
				uOverC = ast.NewDiv(uOverC, cloneExprAST(powC))
			}
			piece = ast.NewPower(uOverC, ast.NewNumberLiteral(big.NewRat(fac.exp/powK, 1)))
		case logArgKey != "" && ddSameExpr(key, logArgKey, variable):
			piece = ast.NewCall("exp", ast.NewMul(ast.NewNumberLiteral(big.NewRat(fac.exp, 1)), cloneExprAST(u)))
		case key != gKey && containsVariable(fac.base, variable) && ddSameExpr(key, gKey, variable):
			// g in another spelling (exp(x*log(2)) for 2^x from DifferentiateString).
			piece = ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(fac.exp, 1)))
		case fac.exp%2 == 0 && ddPythagoreanPartner(fac.base, g, variable):
			// tan(theta)^(2k) beside u = sec(theta), cot(theta)^(2k) beside u = csc(theta):
			// tan^2 = sec^2 - 1 and cot^2 = csc^2 - 1 (identities of values wherever both sides are
			// defined, NIST Handbook 4.14.3), so the piece is (u^2 - 1)^k. It is written expanded for
			// k > 0, so that the linearity retry of derivativeDividesFallbackOutcome can split it.
			piece = ddUnitSquareMinusOnePower(u, fac.exp/2)
		case fac.exp%2 == 0 && ddIsPartnerSquare(fac.base, g, u, variable):
			// cosh(t)^(2k) beside u = sinh(t) and the three sibling identities
			// (integrate_derivative_divides_partners.go).
			sq, _ := ddPartnerSquare(fac.base, g, u, variable)
			piece = ddPowerOf(sq, fac.exp/2)
		default:
			base := ddRewritePartners(ddReplace(fac.base, gKey, u), g, u, variable)
			if powK != 0 {
				// The same rewrite inside a base: a+b*x^3+c*x^6 -> a+b*u+c*u^2 for g = x^3
				// (Ferratica-gfvik).
				base = ddReplaceVarPowers(base, variable, powK, powC, u)
			}
			piece = ddIntegerPowerOf(base, fac.exp)
		}
		pieces = append(pieces, piece)
	}
	return coef, pieces, true
}

// derivativeDividesFallbackOutcome is the post-failure route of integrateExprPipeline.
func derivativeDividesFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	// Not again inside a derivative-divides image (route_reentry_guard.go, Ferratica-sb2wq):
	// this call's own frame plus an outer one.
	if routeFramesOnStack(derivativeDividesFallbackFuncName) > 1 {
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
	uVar := freshVariableName("u", parsed)
	kVar := freshVariableName("K", parsed)
	candidates := ddCandidates(parsed, variable)
	candidates = append(candidates, ddPartnerCandidates(parsed, variable, candidates)...)
	for _, g := range candidates {
		h, unit, ok := derivativeDividesImageWithUnit(parsed, g, variable, uVar, kVar)
		if !ok {
			continue
		}
		hText := strings.TrimSpace(formatExpr(h))
		innerParams := params
		if unit != nil {
			innerParams = append(append([]string(nil), params...), kVar)
		}
		// u = c/x that makes no kernel argument polynomial is the same integral in another variable
		// (derivative_divides_reciprocal_monomial.go, Ferratica-5md6u).
		if ddReciprocalSubstitutionIsVacuous(parsed, g, h, variable, uVar, params, innerParams) {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "derivative-divides skipped vacuous u = %s on %q\n", strings.TrimSpace(formatExpr(g)), expr)
			}
			continue
		}
		hAns, okH := ddInnerAnswer(hText, uVar, innerParams, opts)
		if !okH && ddHasSymbolicPower(h, uVar) {
			// Linearity (RUBI batch 24, 4.5.3): h = R * (c_1 m_1 + ... + c_j m_j) with a sum factor
			// whose terms each integrate (R = (a+b*(c*u)^n)^p, the sum (u^2 - 1)^k from tan^(2k+1)
			// beside sec) while the whole does not, since the special-function routes read one
			// monomial cofactor. int h = sum_i c_i int R m_i; the sum is checked below like any answer.
			hAns, okH = integrateByLinearTerms(h, uVar, func(term string) (string, bool) {
				return ddInnerAnswer(term, uVar, innerParams, opts)
			})
		}
		if !okH {
			continue
		}
		// A proved non-elementary verdict stays the outcome: an Ei/Si/erf primitive of the substituted
		// integral agrees with the theorem rather than contradicting it (int log(log(x)) = x*log(log(x))
		// - Ei(log(x)), int exp(exp(x)) = Ei(exp(x))), and the pipeline reports the theorem. Only an
		// elementary answer, which would refute the proof once checked, replaces it
		// (Ferratica-egnyy: cdEval learned Ei, so these answers now verify).
		if outcomeProofBlocksSpecialAnswers(failed) && containsNamedSpecialFunction(hAns) {
			continue
		}
		var answer string
		if parsedH, perrs := parser.Parse(hAns); len(perrs) == 0 && parsedH != nil {
			back := substituteSymbolAST(parsedH, uVar, cloneExprAST(g))
			if unit != nil {
				back = substituteSymbolAST(back, kVar, cloneExprAST(unit))
			}
			answer = strings.TrimSpace(formatExpr(ddFoldExpLog(back)))
		} else if unit == nil {
			text, okT := chartBackSubstituteText(hAns, uVar, variable, strings.TrimSpace(formatExpr(g)), nil)
			if !okT {
				continue
			}
			answer = text
		} else {
			continue
		}
		var ver *VerificationResult
		switch verifyRenderedAnswerNumeric(expr, answer, variable) {
		case renderedMatch:
		case renderedMismatch:
			continue
		default:
			ver = verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
			if !ver.Certifies() {
				continue
			}
		}
		// The independent refuter of the final veto (vetoRefutedFinalOutcome, refutation_veto.go) must not
		// disprove the candidate either. The both-sign sweep above samples only where log(e^w) = w holds. With
		// the partner candidate u = sin(x) (batch 20), log(e^cos(x)) gets the candidate log(e^cos(x))*tan(x).
		// Since log(e^w) = w + 2*pi*i*K(w) with K locally constant (Corless-Jeffrey 1996, eq. 5, p.29), its
		// derivative is cos(x) + 2*pi*i*K*sec(x)^2 against the integrand cos(x) + 2*pi*i*K: wrong wherever
		// K(cos(x)) != 0, e.g. x = 1.1 + 3i. The veto withholds it at IntegrateExpr anyway, but returned from
		// here it ends the post-failure chain before the by-parts rewrite, which answers the integrand on every
		// branch (RUBI independent suites batch 01, Ferratica-d3ix8). A refuted candidate is a decline of
		// this route, not a verdict.
		if refuted, detail := preExactIndependentRefutationLimits(expr, answer, variable, params, preExactVetoLimits); refuted {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "derivative-divides refuted on %q with u = %s: %s\n", expr, strings.TrimSpace(formatExpr(g)), detail)
			}
			continue
		}
		reason := fmt.Sprintf("Derivative-divides: with u = %s the integrand is h(u)*u' (factors cancelled exactly), "+
			"so int f dx = H(u) for H an antiderivative of h (chain rule, Bronstein, Symbolic Integration I, Lemma 3.2.2); "+
			"the answer was checked against the original integrand.", strings.TrimSpace(formatExpr(g)))
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		var structured *StructuredTracer
		if opts != nil && opts.CollectTrace {
			structured = NewStructuredTracer(variable)
		}
		tracePushBoth(structured, user, "Post-Failure Derivative-Divides Substitution")
		traceAddStepBoth(structured, user, "Method", "Substituted u = "+strings.TrimSpace(formatExpr(g))+".", hText)
		traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
		if ver != nil {
			appendServiceVerificationTrace(structured, ver)
			if user != nil {
				appendServiceVerificationTrace(user, ver)
			}
		}
		tracePopBoth(structured, user)
		if ver == nil || !ver.Certifies() {
			// Reached only after a certificate or a both-sign complex Match against the original integrand.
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
				Method:       "derivative-divides",
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       reason,
			},
			Trace: structuredTraceEntries(structured),
		}
		result.Semantics = classifyIntegrationOutcomeSemantics(result)
		result.Certificate.TraceEntries = len(result.Trace)
		return result, true
	}
	return nil, false
}

// ddSameExpr reports whether two expression texts are the same expression: equal text, or a difference
// that the exact zero test proves zero (every symbol, the variable included, treated as an indeterminate).
// Two texts whose values clearly differ in size at several sample points are reported different without
// the exact test (ddClearlyDistinct, derivative_divides_unit_prescreen.go); "the same" is only ever the
// exact test's answer.
func ddSameExpr(a, b, variable string) bool {
	if a == b {
		return true
	}
	if ddClearlyDistinct(a, b, variable) {
		return false
	}
	return radicalStringIsZero("(" + a + ")-(" + b + ")")
}

// ddFoldExpLog rewrites exp(log(L)) as L and exp(m*log(L)) as L^m for an integer literal m: exact for the
// principal log (exp(m*Log z) = z^m for integer m), and it undoes the g = log(L) rewrite in the display.
func ddFoldExpLog(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = ddFoldExpLog(a)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(args) == 1 {
			arg := args[0]
			var m *big.Rat = big.NewRat(1, 1)
			if mul, ok := arg.(*ast.BinaryExpr); ok && mul.Op == ast.BinaryMul {
				if lit, isLit := extractSimpleRationalLiteral(mul.Left); isLit && lit != nil && lit.IsInt() {
					m, arg = lit, mul.Right
				}
			}
			if lg, ok := arg.(*ast.CallExpr); ok && lg.Callee != nil && strings.EqualFold(lg.Callee.Name, "log") && len(lg.Args) == 1 {
				if m.Cmp(big.NewRat(1, 1)) == 0 {
					return cloneExprAST(lg.Args[0])
				}
				return ast.NewPower(cloneExprAST(lg.Args[0]), ast.NewNumberLiteral(new(big.Rat).Set(m)))
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: ddFoldExpLog(n.Left), Right: ddFoldExpLog(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ddFoldExpLog(n.Expr)}
	}
	return cloneExprAST(e)
}

// derivDividesMonomialScale recognizes g = c*x^k (k a nonzero integer, c free of x and not 1-only) by
// the exact test that x*D(g)/g is the constant k, and returns k and c = g/x^k.
func derivDividesMonomialScale(g ast.Expr, variable string) (int64, ast.Expr, bool) {
	if !containsVariable(g, variable) {
		return 0, nil, false
	}
	gText := strings.TrimSpace(formatExpr(g))
	dg, err := DifferentiateString(gText, variable)
	if err != nil {
		return 0, nil, false
	}
	q := "(" + variable + ")*(" + dg + ")/(" + gText + ")"
	qAST := mustParseOrNil(q)
	if qAST == nil || ddClearlyNotConstant(qAST, variable) {
		return 0, nil, false
	}
	dq, err := DifferentiateString(q, variable)
	if err != nil || !radicalStringIsZero(dq) {
		return 0, nil, false
	}
	kRat, ok := itsConstantRational(substituteSymbolAST(qAST, variable, ast.NewNumberLiteral(big.NewRat(7, 3))))
	if !ok || kRat == nil || !kRat.IsInt() || kRat.Sign() == 0 || !kRat.Num().IsInt64() {
		return 0, nil, false
	}
	// c = g/x^k is free of x, so c = g(1) (x^k = 1 there); the quotient itself would still mention x.
	c := substituteSymbolAST(cloneExprAST(g), variable, ast.NewNumberLiteral(big.NewRat(1, 1)))
	return kRat.Num().Int64(), c, true
}

// ddNotConstantRelativeGap is the relative disagreement between two samples that counts as "not
// constant". Far above float64 noise on a quotient that really is a constant, whose samples agree to
// about 1e-13.
const ddNotConstantRelativeGap = 1e-3

// ddClearlyNotConstant reports two sample values of e that disagree, relative to their size. It is a
// prescreen for the exact zero test of derivDividesMonomialScale, which builds a field over the whole
// quotient: for (-2*sin(2*x)+sqrt(cos(x)*sin(x)^3))/(-sqrt(cos(x)^3*sin(x))+sqrt(tan(x))) (RUBI
// Timofeev) that was 40 s of multivariate gcds at 2 GB/s to learn that no candidate is a monomial. A
// true here can only decline the substitution, and an evaluation failure says nothing (false), so the
// exact test still decides every candidate this lets through. Parameters take fixed generic values.
func ddClearlyNotConstant(e ast.Expr, variable string) bool {
	env := map[string]complex128{}
	names := map[string]bool{}
	collectSymbolNames(e, names)
	sorted := make([]string, 0, len(names))
	for name := range names {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)
	for i, name := range sorted {
		if lower := strings.ToLower(name); lower != "e" && lower != "pi" && name != variable {
			env[name] = complex(1.17+0.37*float64(i), 0.21)
		}
	}
	values := make([]complex128, 0, 2)
	for _, x := range []complex128{complex(0.61, 0.23), complex(0.37, -0.41)} {
		env[strings.ToLower(variable)] = x
		env[variable] = x
		v, err := cdEval(e, variable, env)
		if err != nil || cmplx.IsNaN(v.v) || cmplx.IsInf(v.v) {
			return false
		}
		values = append(values, v.v)
	}
	gap := cmplx.Abs(values[0] - values[1])
	return gap > ddNotConstantRelativeGap*math.Max(cmplx.Abs(values[0]), cmplx.Abs(values[1]))
}

// ddInnerAnswer integrates the image h (or one linear piece of it) in u by a nested request and returns the
// antiderivative text, or ok=false when the request gives none (a decline, an undecided or a non-elementary
// outcome).
//
// parent is the request this route is a rescue of (nil for none). The inner request shares the parent's
// algebraic-core memo and nothing else (shareAlgebraicCoreMemo, Ferratica-we20e): the pre-exact odd-parity
// chain has usually sent the SAME image to the exact core already (u = tan: both routes form f(u)/(p (1+u^2))), and
// without the memo Trager's algorithm ran on it a second time to the same decline (about 2.5 s of the 27 s of
// tan(d+e*x)^2/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2), HANG_INVESTIGATION_20261126.md). The memo's outcomes are a
// function of their key, so the inner request answers exactly what a fresh one would.
func ddInnerAnswer(hText, uVar string, params []string, parent *IntegrateOptions) (string, bool) {
	inner, err := integrateInnerOutcomeWith(hText, uVar, params, shareAlgebraicCoreMemo(parent))
	if err != nil || inner == nil {
		return "", false
	}
	hAns := strings.TrimSpace(inner.Formatted)
	if hAns == "" || isNonElementaryOutputString(hAns) || strings.Contains(strings.ToLower(hAns), "non-elementary") {
		return "", false
	}
	return hAns, true
}

// ddHasSymbolicPower reports a power of an expression in u whose exponent is not a number ((a+b*(c*u)^n)^p): the
// images the special-function routes answer, which read one monomial cofactor beside such a power. Other images
// are not retried term by term (the elementary routes integrate sums themselves).
func ddHasSymbolicPower(e ast.Expr, uVar string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, uVar) {
				if _, isNum := evalNumericRationalConstant(v.Right); !isNum {
					found = true
					return
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// ddPythagoreanPartner reports base = tan(theta) with g = sec(theta), or base = cot(theta) with g = csc(theta),
// the same argument decided by text or by an exact zero test of the difference.
func ddPythagoreanPartner(base, g ast.Expr, variable string) bool {
	bc, ok1 := base.(*ast.CallExpr)
	gc, ok2 := g.(*ast.CallExpr)
	if !ok1 || !ok2 || bc.Callee == nil || gc.Callee == nil || len(bc.Args) != 1 || len(gc.Args) != 1 {
		return false
	}
	pair := strings.ToLower(bc.Callee.Name) + "/" + strings.ToLower(gc.Callee.Name)
	if pair != "tan/sec" && pair != "cot/csc" {
		return false
	}
	if !containsVariable(bc.Args[0], variable) {
		return false
	}
	a, b := strings.TrimSpace(formatExpr(bc.Args[0])), strings.TrimSpace(formatExpr(gc.Args[0]))
	return a == b || ddSameExpr(a, b, variable)
}

// ddUnitSquareMinusOnePower returns (u^2 - 1)^k, expanded by the binomial theorem for k > 0
// (sum_j C(k, j) (-1)^(k-j) u^(2j)) and as a power for k < 0.
func ddUnitSquareMinusOnePower(u ast.Expr, k int64) ast.Expr {
	if k < 0 {
		sq := ast.NewSub(ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1))), ast.NewNumberLiteral(big.NewRat(1, 1)))
		return ast.NewPower(sq, ast.NewNumberLiteral(big.NewRat(k, 1)))
	}
	var out ast.Expr
	binom := big.NewInt(1)
	for j := int64(0); j <= k; j++ {
		if j > 0 {
			binom.Mul(binom, big.NewInt(k-j+1))
			binom.Quo(binom, big.NewInt(j))
		}
		c := new(big.Rat).SetInt(binom)
		if (k-j)%2 == 1 {
			c.Neg(c)
		}
		var term ast.Expr = ast.NewNumberLiteral(c)
		if j > 0 {
			term = ast.NewMul(term, ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2*j, 1))))
		}
		if out == nil {
			out = term
		} else {
			out = ast.NewAdd(out, term)
		}
	}
	return out
}

// outcomeProvesNonElementary reports whether an earlier route's outcome is a non-elementarity PROOF
// (status non_elementary, semantics proved_non_elementary), as opposed to a decline or an undecided
// "unsupported", which is no verdict at all.
func outcomeProvesNonElementary(o *IntegrationOutcome) bool {
	return o != nil && o.Status == IntegrationStatusNonElementary &&
		classifyIntegrationOutcomeSemantics(o) == IntegrationSemanticProvedNonElementary
}

// MixedLogCaseProofPrefix begins every reason the logarithmic mixed case of Bronstein 1990 proves
// (algebraic/mixed_log_case.go builds its reasons from it).
const MixedLogCaseProofPrefix = "certified non-elementary (logarithmic mixed case, Bronstein 1990)"

// outcomeProofBlocksSpecialAnswers reports a proved verdict after which the special-function routes
// that honour proofs (derivative-divides' special answers, exp-gamma, the log chart) decline. A
// proof by the logarithmic mixed case does not block them when it is the proof the outcome reports:
// the core's result carries the typed mark (IntegrationResult.NonElementaryByMixedLogCase) and the
// reported reason is the mixed case's. User decision of 2026-12-11 (Ferratica-pasar): their
// answers are certified against the integrand and agree with the proof. The reported reason is
// compared by its prefix only, because the service restores builder aliases in it (a parameter e
// reads ee inside the core).
func outcomeProofBlocksSpecialAnswers(o *IntegrationOutcome) bool {
	if !outcomeProvesNonElementary(o) {
		return false
	}
	r := o.ExactResult
	mixed := r != nil && r.NonElementaryByMixedLogCase && strings.HasPrefix(r.NonElementaryReason, MixedLogCaseProofPrefix) &&
		o.Certificate != nil && strings.HasPrefix(o.Certificate.Reason, MixedLogCaseProofPrefix)
	return !mixed
}

// ddTangentDerivative returns D(g) as beta*(1 +- g^2) for g = tan, cot, tanh or coth of an argument theta
// with D(theta) = beta free of the variable, or ok=false.
func ddTangentDerivative(g ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := g.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
		return nil, false
	}
	var plusSquare, negate bool
	name := strings.ToLower(call.Callee.Name)
	switch name {
	case "tan":
		plusSquare = true
	case "cot":
		plusSquare, negate = true, true
	case "tanh", "coth", "sec", "csc":
	default:
		return nil, false
	}
	betaText, err := DifferentiateString(strings.TrimSpace(formatExpr(call.Args[0])), variable)
	if err != nil {
		return nil, false
	}
	beta, err := parseStandaloneExpr(betaText)
	if err != nil || beta == nil || containsVariable(beta, variable) {
		return nil, false
	}
	if c, isConst := extractNumericConstant(beta); isConst && c.Sign() == 0 {
		return nil, false
	}
	// D sec = beta sec tan, D csc = -beta csc cot (RUBI batch 24): the factor form, whose sec and tan cancel
	// against the integrand's, where DifferentiateString prints sin/cos^2.
	switch name {
	case "sec":
		return ast.NewMul(beta, ast.NewMul(cloneExprAST(g), ast.NewCall("tan", cloneExprAST(call.Args[0])))), true
	case "csc":
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(beta, ast.NewMul(cloneExprAST(g), ast.NewCall("cot", cloneExprAST(call.Args[0]))))}, true
	}
	square := ast.NewPower(cloneExprAST(g), ast.NewNumberLiteral(big.NewRat(2, 1)))
	var poly ast.Expr
	if plusSquare {
		poly = ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), square)
	} else {
		poly = ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), square)
	}
	var out ast.Expr = ast.NewMul(beta, poly)
	if negate {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out, true
}
