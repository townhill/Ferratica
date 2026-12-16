package polynomial

// Trig radicals whose product is a perfect square (Ferratica-3pgle, RUBI 4.7.7):
//
//	sqrt(a-a*sin(e+f*x))*sqrt(c+c*sin(e+f*x))/x,   (a+b*sin(d+e*x))*sqrt(b^2+2*a*b*sin(d+e*x)+a^2*sin(d+e*x)^2).
//
// THEOREM. Let F = Prod_i B_i^(p_i) be the top-level radical factors of the integrand, p_i half-integers,
// every B_i a polynomial in S = T(theta) for one T in {sin, cos} and one argument theta. Then
// F^2 = Q(S) = Prod_i B_i^(2 p_i) is a rational function of S, and Yun's squarefree decomposition gives
// Q = R(S) * P(S)^2 with R squarefree and polynomial. When R = C*(1 - S^2)^j, C free of x and j in {0, 1},
// put W = cos(theta) (T = sin) or sin(theta) (T = cos), so that 1 - S^2 = W^2 (NIST Handbook 4.21.12),
// and G = P(S)*W^j. Then (F/G)^2 = Q/(P^2 W^(2j)) = C: F/G is algebraic over the constants, hence
// locally constant (Bronstein, Symbolic Integration I, Lemma 3.3.2), and
//
//	int F*rest dx = (F/G) * int G*rest dx,
//
// where the right-hand integrand has no radical of the trig function at all. F/G is printed as written,
// so no branch is chosen. The answer is accepted only after the both-sign complex Match or the
// branch-aware complex-AD certificate against the ORIGINAL integrand. A POST-FAILURE fallback.
//
// For arbitrary rational powers (Ferratica-p7n1z), take q to be
// their common denominator. If every nonconstant Yun multiplicity of F^q
// is divisible by q, then F^q=C*G^q and (F/G)^q=C proves the same locally
// constant transport. The q=2 complement 1-S^2 retains the reduction above.
// Source: Bronstein Ch.1 p.32 (Yun), Ch.3 Lemma 3.3.2 (constants).

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigRadicalSquareCollapse returns the radical-free integrand G*rest and the locally constant factor
// F/G, or ok=false.
func trigRadicalSquareCollapse(expr ast.Expr, variable string, params []string) (ast.Expr, ast.Expr, bool) {
	type radical struct {
		node  ast.Expr
		base  ast.Expr
		p     *big.Rat
		inDen bool
	}
	var rads []radical
	var rest []ast.Expr
	var walk func(e ast.Expr, inDen bool) bool
	walk = func(e ast.Expr, inDen bool) bool {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return walk(n.Left, inDen) && walk(n.Right, inDen)
			case ast.BinaryDiv:
				return walk(n.Left, inDen) && walk(n.Right, !inDen)
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				rest = append(rest, ast.NewNumberLiteral(big.NewRat(-1, 1)))
				return walk(n.Expr, inDen)
			}
		}
		if containsTrigCall(e) && containsVariable(e, variable) {
			if base, exp, expSym, ok := peelRadicalFactor(e, variable); ok && expSym == nil && exp != nil &&
				!exp.IsInt() {
				p := new(big.Rat).Set(exp)
				if inDen {
					p.Neg(p)
				}
				rads = append(rads, radical{node: e, base: base, p: p, inDen: inDen})
				return true
			}
		}
		if inDen {
			rest = append(rest, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(e)))
		} else {
			rest = append(rest, cloneExprAST(e))
		}
		return true
	}
	if !walk(expr, false) || len(rads) == 0 {
		return nil, nil, false
	}
	order := big.NewInt(1)
	for _, r := range rads {
		gcd := new(big.Int).GCD(nil, nil, order, r.p.Denom())
		order.Quo(new(big.Int).Mul(order, r.p.Denom()), gcd)
	}
	if !order.IsInt64() || int64(int(order.Int64())) != order.Int64() {
		return nil, nil, false
	}
	// One trig function of one argument inside every radicand.
	var fn string
	var theta ast.Expr
	sym := freshVariableName("S", expr)
	ok := true
	var subst func(e ast.Expr) ast.Expr
	subst = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && isCircularTrigName(strings.ToLower(n.Callee.Name)) &&
				containsVariable(n.Args[0], variable) {
				name := strings.ToLower(n.Callee.Name)
				if name != "sin" && name != "cos" {
					ok = false
					return e
				}
				if fn == "" {
					fn, theta = name, n.Args[0]
				} else if fn != name || !sameExprKey(theta, n.Args[0]) {
					ok = false
					return e
				}
				return &ast.Symbol{Name: sym}
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = subst(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: subst(n.Left), Right: subst(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: subst(n.Expr)}
		}
		return cloneExprAST(e)
	}
	// Q = Prod B_i^(q p_i), q the common radical order, in S.
	var q ast.Expr
	for _, r := range rads {
		b := subst(r.base)
		if !ok || containsVariable(b, variable) {
			return nil, nil, false
		}
		integerPower := new(big.Rat).Mul(r.p, new(big.Rat).SetInt(order))
		term := ast.NewPower(b, ast.NewNumberLiteral(integerPower))
		if q == nil {
			q = term
		} else {
			q = ast.NewMul(q, term)
		}
	}
	builder := NewFieldBuilderWithParams(sym, params)
	rf, err := builder.BuildNormalized(q)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return nil, nil, false
	}
	rf = rf.Simplify()
	var nsP, denominatorPart *PolyOverField
	j := 0
	if order.Int64() == 2 {
		var nqP, dsP, dqP *PolyOverField
		var okN, okD bool
		nsP, nqP, okN = squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(rf.Num, sym))
		dsP, dqP, okD = squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(rf.Den, sym))
		if !okN || !okD {
			return nil, nil, false
		}
		denominatorPart = dsP.Mul(dqP)
		rP := nqP.Mul(dqP)
		switch rP.Degree() {
		case 0:
		case 2:
			// R = C*(1 - S^2): the S^1 coefficient vanishes and the S^0 and S^2 coefficients are opposite.
			c0, c1, c2 := polyOverFieldCoeffRF(rP, 0), polyOverFieldCoeffRF(rP, 1), polyOverFieldCoeffRF(rP, 2)
			if c2 == nil || c0 == nil || (c1 != nil && !c1.IsZero()) || !c0.Add(c2).Simplify().IsZero() {
				return nil, nil, false
			}
			j = 1
		default:
			return nil, nil, false
		}
	} else {
		var okN, okD bool
		nsP, okN = trigPerfectNthPart(convertPolyMVToPolyOverField(rf.Num, sym), int(order.Int64()))
		denominatorPart, okD = trigPerfectNthPart(convertPolyMVToPolyOverField(rf.Den, sym), int(order.Int64()))
		if !okN || !okD {
			return nil, nil, false
		}
	}
	allowed := map[string]bool{sym: true}
	for _, name := range params {
		allowed[name] = true
	}
	toAST := func(p *PolyOverField) (ast.Expr, bool) {
		out, perr := parseStandaloneExpr(p.String())
		if perr != nil || out == nil {
			return nil, false
		}
		for _, name := range collectFreeParams(out, sym) {
			if !allowed[name] {
				return nil, false
			}
		}
		return out, true
	}
	nsAST, ok1 := toAST(nsP)
	dAST, ok2 := toAST(denominatorPart)
	if !ok1 || !ok2 {
		return nil, nil, false
	}
	trigCall := ast.NewCall(fn, cloneExprAST(theta))
	g := substituteSymbolAST(tcDiv(nsAST, dAST), sym, trigCall)
	if j == 1 {
		w := "cos"
		if fn == "cos" {
			w = "sin"
		}
		g = tcMul(g, ast.NewCall(w, cloneExprAST(theta)))
	}
	// Reconstruct F exactly as written: denominator position and a negative
	// exponent on the node are distinct, and each is preserved.
	var num, den ast.Expr
	for _, r := range rads {
		node := cloneExprAST(r.node)
		if r.inDen {
			if den == nil {
				den = node
			} else {
				den = ast.NewMul(den, node)
			}
			continue
		}
		if num == nil {
			num = node
		} else {
			num = ast.NewMul(num, node)
		}
	}
	if num == nil {
		num = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	f := num
	if den != nil {
		f = ast.NewDiv(num, den)
	}
	unit := tcDiv(f, g)
	integrand := cloneExprAST(g)
	for _, r := range rest {
		integrand = ast.NewMul(integrand, r)
	}
	return integrand, unit, true
}

// Yun's multiplicity layers decide whether p is a q-th power up to a
// coefficient-field unit. The unit is retained in F/G rather than rooted.
func trigPerfectNthPart(p *PolyOverField, order int) (*PolyOverField, bool) {
	layers, err := Squarefree(p)
	if err != nil || order < 1 {
		return nil, false
	}
	out := NewPolyOverFieldConst(rationalOne)
	for multiplicity := 1; multiplicity < len(layers); multiplicity++ {
		factor := layers[multiplicity]
		if factor == nil || factor.IsZero() {
			return nil, false
		}
		if factor.Degree() <= 0 {
			continue
		}
		if multiplicity%order != 0 {
			return nil, false
		}
		power, err := polyPow(factor, multiplicity/order)
		if err != nil {
			return nil, false
		}
		out = out.Mul(power)
	}
	return out, true
}

// polyOverFieldCoeffRF is the coefficient of v^k (nil for zero).
func polyOverFieldCoeffRF(p *PolyOverField, k int) *RationalFunc {
	if p == nil {
		return nil
	}
	if k == 0 {
		if p.Const == nil {
			return NewRationalFunc(polyZero, polyOne)
		}
		return p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == k {
			return t.Coeff
		}
	}
	return NewRationalFunc(polyZero, polyOne)
}

// trigRadicalSquareCollapseFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigRadicalSquareCollapseFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	integrand, unit, ok := trigRadicalSquareCollapse(parsed, variable, params)
	if !ok {
		return nil, false
	}
	innerText := strings.TrimSpace(formatExpr(integrand))
	inner, err := integrateInnerOutcome(innerText, variable, params)
	if err != nil || inner == nil {
		return nil, false
	}
	h := strings.TrimSpace(inner.Formatted)
	if h == "" || isNonElementaryOutputString(h) || strings.Contains(strings.ToLower(h), "non-elementary") {
		return nil, false
	}
	// The inner answer is in the same variable, so a root sum (not parser syntax) is carried as text;
	// the checks below evaluate it per root.
	var answer string
	if hAST, perrs := parser.Parse(h); len(perrs) == 0 && hAST != nil {
		answer = strings.TrimSpace(formatExpr(ast.NewMul(unit, hAST)))
	} else if strings.Contains(h, "Σ") {
		answer = "(" + strings.TrimSpace(formatExpr(unit)) + ")*(" + h + ")"
	} else {
		return nil, false
	}
	var ver *VerificationResult
	switch verifyRenderedAnswerNumeric(expr, answer, variable) {
	case renderedMatch:
	case renderedMismatch:
		return nil, false
	default:
		ver = verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			return nil, false
		}
	}
	reason := "Trig radicals with a perfect-power product: Yun's squarefree decomposition in S = sin or cos " +
		"of the argument gives F^q = C*G^q for the common radical order q; for q=2 the identity " +
		"1-S^2 = W^2 also removes a complementary trig factor (NIST Handbook 4.21.12). Thus F/G is " +
		"locally constant (Bronstein, Symbolic Integration I, Lemma 3.3.2) and int F*rest dx = " +
		"(F/G)*int G*rest dx; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Trig Radical Square Collapse")
	traceAddStepBoth(structured, user, "Method", "Replaced the product of trig radicals by a locally constant factor times a radical-free expression.", innerText)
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
			Method:       "trig-radical-square-collapse",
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

// squarefreeSquarePartOrConst is squarefreeSquarePart that also accepts a polynomial of degree 0
// (S = 1, Q = p), which Yun's decomposition returns as a single content factor.
func squarefreeSquarePartOrConst(p *PolyOverField) (*PolyOverField, *PolyOverField, bool) {
	if p == nil || p.IsZero() {
		return nil, nil, false
	}
	if p.Degree() <= 0 {
		return NewPolyOverFieldConst(rationalOne), p, true
	}
	return squarefreeSquarePart(p)
}
