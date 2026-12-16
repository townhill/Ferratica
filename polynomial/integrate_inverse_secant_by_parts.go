package polynomial

// Integration by parts for arcsec/arccsc of an affine argument (Ferratica-egnyy, RUBI 5.5, 5.6):
//
//	(a+b*asec(c*x))/(d+e*x)^2,   x*(a+b*acsc(c*x))/(d+e*x^2)^3,   asec(a+b*x)/x^3,
//	x^7*(a+b*asec(c*x))/sqrt(1-c^4*x^4).
//
// The builder adjoins sqrt(1-1/u^2) for D arcsec(u) = u'/(u^2*sqrt(1-1/u^2)), the principal-branch
// derivative for every u (NIST Handbook 4.23.7-4.23.8 with 4.24.7-4.24.8; builder_inverse_trig.go).
// That is a RATIONAL radicand, which the algebraic core does not integrate, so the exact core leaves
// these integrands "unsupported".
//
// THEOREM. Let W = arcsec(u) (s = 1) or arccsc(u) (s = -1) with u affine in x, and f = A + B*W with A,
// B free of W. By the product rule, with G an antiderivative of B,
//
//	int f dx = int A dx + W*G - int G*D(W) dx,   D(W) = s*u'/(u^2*sqrt(1-1/u^2)).
//
// Put sigma = u*sqrt(1-1/u^2). Then sigma^2 = u^2 - 1 and G*D(W) = H(x, sigma) with
// H(x, Y) = s*G*u'/(u*Y). The core integrates H(x, S), S = sqrt(u^2-1) a POLYNOMIAL radicand, to
// R(x, S). The roots +-S of Y^2 = u^2 - 1 are exchanged by a field automorphism commuting with D, and
// sigma/S is locally constant with square 1 (Corless-Jeffrey 1996, Thm 5), so substituting sigma for
// every S in R gives an antiderivative of G*D(W): the merged-radical transport of CLAUDE.md
// (Corless-Jeffrey entry) and transportMergedSquareRoot. G must not itself contain a square root of
// u^2 - 1, or the transport would also rewrite a radical of the integrand.
//
// The answer is accepted only when it passes inverseTrigSubstitutionCheck against the ORIGINAL integrand
// (branch-aware complex AD, or the both-sign complex sweep). A POST-FAILURE fallback of
// integrateExprPipeline; a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// inverseSecantByPartsAnswer returns the checked answer and a trace line, or ok=false.
func inverseSecantByPartsAnswer(expr, variable string, params []string) (string, string, bool) {
	return computeWithParameterERenamed(expr, variable, params, inverseSecantByPartsCompute)
}

// computeWithParameterERenamed runs compute with a parameter e renamed to a fresh symbol and renames
// it back in the answer, then checks the answer against the ORIGINAL integrand
// (inverseTrigSubstitutionCheck). Several inner routes read e as Euler's number, and the
// verification of an Ei candidate swelled for minutes over it. Sound for either reading: an
// antiderivative valid for a free constant stays valid at Euler's number.
func computeWithParameterERenamed(expr, variable string, params []string, compute func(expr, variable string, params []string) (string, string, bool)) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}
	work, workParams, fresh := expr, params, ""
	if exprMentionsSymbol(parsed, "e") {
		fresh = freshVariableName("eQ", parsed)
		work = strings.TrimSpace(formatExpr(substituteSymbolAST(cloneExprAST(parsed), "e", ast.NewVar(fresh))))
		workParams = make([]string, 0, len(params)+1)
		for _, p := range params {
			if p != "e" {
				workParams = append(workParams, p)
			}
		}
		workParams = append(workParams, fresh)
	}
	answer, line, ok := compute(work, variable, workParams)
	if !ok {
		return "", "", false
	}
	if fresh != "" {
		answer = regexp.MustCompile(`\b`+regexp.QuoteMeta(fresh)+`\b`).ReplaceAllString(answer, "e")
	}
	if _, okC := inverseTrigSubstitutionCheck(expr, answer, variable); !okC {
		return "", "", false
	}
	return answer, line, true
}

// inverseSecantByPartsCompute is the by-parts computation of the theorem; the caller checks the answer.
func inverseSecantByPartsCompute(expr, variable string, params []string) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}
	// Exactly one arcsec/arccsc call (by text) of an affine argument, and no other inverse circular call.
	var w *ast.CallExpr
	sign := int64(0)
	ok := true
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			name := ""
			if n.Callee != nil {
				name = invCircularCanonicalName(n.Callee.Name)
			}
			if name != "" && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				if name != "arcsec" && name != "arccsc" {
					ok = false
					return
				}
				if w != nil && strings.TrimSpace(formatExpr(w)) != strings.TrimSpace(formatExpr(n)) {
					ok = false
					return
				}
				w = n
				sign = 1
				if name == "arccsc" {
					sign = -1
				}
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(parsed)
	if !ok || w == nil {
		return "", "", false
	}
	u := w.Args[0]
	if _, _, affine := invTrigAffine(u, variable); !affine {
		return "", "", false
	}
	wKey := strings.TrimSpace(formatExpr(w))
	if !inverseTrigIBPNoNegativePower(parsed, w) {
		return "", "", false
	}
	// f = A + B*W, A and B free of W (exact zero test at W = 2).
	a, b, okLin := inverseSecantLinearSplit(parsed, wKey)
	if !okLin {
		return "", "", false
	}
	uText := strings.TrimSpace(formatExpr(u))
	m := mustParseOrNil("(" + uText + ")^2 - 1")
	if m == nil {
		return "", "", false
	}
	// G = int B. Its square roots must not include sqrt(u^2-1): the transport rewrites every one.
	bText := strings.TrimSpace(formatExpr(b))
	gOut, err := integrateInnerOutcome(bText, variable, params)
	if err != nil || gOut == nil {
		return "", "", false
	}
	gText := strings.TrimSpace(gOut.Formatted)
	if gText == "" || isNonElementaryOutputString(gText) || strings.Contains(strings.ToLower(gText), "non-elementary") || strings.Contains(gText, "Σ") {
		return "", "", false
	}
	gAST := mustParseOrNil(gText)
	if gAST == nil || inverseSecantMentionsRadicand(gAST, m, variable, params) || inverseSecantMentionsRadicand(parsed, m, variable, params) {
		return "", "", false
	}
	duText, err := DifferentiateString(uText, variable)
	if err != nil {
		return "", "", false
	}
	// H(x, S) = s*G*u'/(u*S), S = sqrt(u^2-1).
	// S is spelled with its radicand expanded (c^2*x^2 - 1, not (c*x)^2 - 1): the pre-exact closed-form
	// routes key on the spelling, and the transport tests elements, not text.
	mText := strings.TrimSpace(formatExpr(m))
	if expanded, okE := itsTidy(m, variable, params); okE && mustParseOrNil(expanded) != nil {
		mText = expanded
	}
	hText := fmt.Sprintf("(%d)*(%s)*(%s)/((%s)*sqrt(%s))", sign, gText, duText, uText, mText)
	// Like terms combined exactly, sqrt(B)^n reduced: G arrives as 1/(1/sqrt(B))^5 + ..., a spelling that
	// steered the inner pipeline to an unverified root sum where B^2*sqrt(B) integrates in closed form
	// (x^11*(a+b*asec(c*x))/sqrt(1-c^4*x^4)).
	// Tidy first (1/(1/sqrt(B))^5 becomes sqrt(B)^5), reduce the powers, tidy again to collect the
	// polynomial cofactor of the single sqrt(B) left.
	for pass := 0; pass < 2; pass++ {
		hAST := mustParseOrNil(hText)
		if hAST == nil {
			break
		}
		tidy, okT := itsTidy(hAST, variable, params)
		if !okT {
			break
		}
		tAST := mustParseOrNil(tidy)
		if tAST == nil {
			break
		}
		if pass == 0 {
			tAST = inverseSecantReduceSqrtPowers(tAST)
		}
		hText = strings.TrimSpace(formatExpr(tAST))
	}
	hOut, err := integrateInnerOutcome(hText, variable, params)
	if err != nil || hOut == nil {
		return "", "", false
	}
	rText := strings.TrimSpace(hOut.Formatted)
	if rText == "" || isNonElementaryOutputString(rText) || strings.Contains(strings.ToLower(rText), "non-elementary") {
		return "", "", false
	}
	sigmaText := "(" + uText + ")*sqrt(1 - 1/(" + uText + ")^2)"
	rTransported, okT := inverseSecantTransport(rText, m, sigmaText, variable, params)
	if !okT {
		return "", "", false
	}
	answer := "(" + wKey + ")*(" + gText + ") - (" + rTransported + ")"
	if a != nil {
		aText := strings.TrimSpace(formatExpr(a))
		aOut, err := integrateInnerOutcome(aText, variable, params)
		if err != nil || aOut == nil {
			return "", "", false
		}
		iA := strings.TrimSpace(aOut.Formatted)
		if iA == "" || isNonElementaryOutputString(iA) || strings.Contains(strings.ToLower(iA), "non-elementary") {
			return "", "", false
		}
		answer = "(" + iA + ") + " + answer
	}
	line := fmt.Sprintf("W = %s, G = int B = %s, remainder %s integrated with S = sqrt(%s) and S -> %s", wKey, gText, hText, mText, sigmaText)
	return answer, line, true
}

// inverseSecantReduceSqrtPowers rewrites sqrt(B)^n, n an integer with |n| >= 2, as
// B^floor(n/2) * sqrt(B)^(n mod 2). Exact for every complex B on the principal branch, since
// (B^(1/2))^2 = B always (unlike sqrt(B^2) = B, which is not an identity; Corless-Jeffrey 1996, p.28).
func inverseSecantReduceSqrtPowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, r := inverseSecantReduceSqrtPowers(n.Left), inverseSecantReduceSqrtPowers(n.Right)
		if n.Op == ast.BinaryPow {
			if c, isCall := l.(*ast.CallExpr); isCall && c.Callee != nil && strings.EqualFold(c.Callee.Name, "sqrt") && len(c.Args) == 1 {
				if lit, ok := extractSimpleRationalLiteral(r); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
					k := lit.Num().Int64()
					if k >= 2 || k <= -2 {
						q, rem := k/2, k%2
						if rem < 0 {
							q, rem = q-1, rem+2
						}
						var out ast.Expr = ast.NewPower(cloneExprAST(c.Args[0]), ast.NewNumberLiteral(big.NewRat(q, 1)))
						if rem == 1 {
							out = ast.NewMul(out, cloneExprAST(c))
						}
						return out
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: inverseSecantReduceSqrtPowers(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = inverseSecantReduceSqrtPowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// inverseSecantLinearSplit writes f = A + B*W with A, B free of W; A is nil when it vanishes. ok=false
// when f is not linear in W (exact zero test at W = 2). A panic in the zero test is a decline.
func inverseSecantLinearSplit(f ast.Expr, wKey string) (a, b ast.Expr, ok bool) {
	defer func() {
		if recover() != nil {
			a, b, ok = nil, nil, false
		}
	}()
	at := func(v int64) ast.Expr { return ddReplace(f, wKey, ast.NewNumberLiteral(big.NewRat(v, 1))) }
	a0 := at(0)
	aText := strings.TrimSpace(formatExpr(a0))
	bExpr := ast.NewSub(at(1), cloneExprAST(a0))
	bText := strings.TrimSpace(formatExpr(bExpr))
	if radicalStringIsZero(bText) {
		return nil, nil, false
	}
	if !radicalStringIsZero("(" + strings.TrimSpace(formatExpr(at(2))) + ")-(" + aText + ")-2*(" + bText + ")") {
		return nil, nil, false
	}
	if radicalStringIsZero(aText) {
		return nil, bExpr, true
	}
	return a0, bExpr, true
}

// inverseSecantMentionsRadicand reports a half-integer power in e whose radicand is m in the builder's
// tower (sameElementInTower).
func inverseSecantMentionsRadicand(e, m ast.Expr, variable string, params []string) bool {
	found := false
	var walk func(n ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		if base, k, ok := radicalPowerFactor(n, variable); ok && k.Denom().Cmp(big.NewInt(2)) == 0 {
			if sameElementInTower(base, m, variable, params) {
				found = true
				return
			}
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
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

// inverseSecantTransport substitutes sigma for every square root of m in the answer text. A parseable
// answer goes through transportMergedSquareRoot; a root sum (not parser syntax) is scanned as text for
// sqrt(...) calls whose radicand is m in the builder's tower. ok=false when nothing was replaced.
func inverseSecantTransport(answer string, m ast.Expr, sigmaText, variable string, params []string) (string, bool) {
	sigma := mustParseOrNil(sigmaText)
	if sigma == nil {
		return "", false
	}
	if parsed := mustParseOrNil(answer); parsed != nil {
		out, replaced := transportMergedSquareRoot(parsed, m, sigma, variable, params)
		if replaced == 0 {
			return "", false
		}
		return strings.TrimSpace(formatExpr(out)), true
	}
	var sb strings.Builder
	replaced := 0
	for i := 0; i < len(answer); {
		j := strings.Index(answer[i:], "sqrt(")
		if j < 0 {
			sb.WriteString(answer[i:])
			break
		}
		start := i + j
		// A longer identifier ending in sqrt is not the call.
		if start > 0 && isFreshIdentifierRune(rune(answer[start-1])) {
			sb.WriteString(answer[i : start+5])
			i = start + 5
			continue
		}
		depth, end := 0, -1
		for k := start + 4; k < len(answer) && end < 0; k++ {
			switch answer[k] {
			case '(':
				depth++
			case ')':
				depth--
				if depth == 0 {
					end = k
				}
			}
		}
		if end < 0 {
			return "", false
		}
		sb.WriteString(answer[i:start])
		inner := mustParseOrNil(answer[start+5 : end])
		if inner != nil && sameElementInTower(inner, m, variable, params) {
			sb.WriteString("(" + sigmaText + ")")
			replaced++
		} else {
			sb.WriteString(answer[start : end+1])
		}
		i = end + 1
	}
	if replaced == 0 {
		return "", false
	}
	return sb.String(), true
}

// inverseSecantByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseSecantByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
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
	answer, line, ok := inverseSecantByPartsAnswer(expr, variable, params)
	if !ok {
		return nil, false
	}
	ver, _ := inverseTrigSubstitutionCheck(expr, answer, variable)
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "Inverse secant by parts: int (A + B*W) = int A + W*G - int G*D(W) with G = int B; the remainder was integrated with the " +
		"polynomial radical S = sqrt(u^2-1) and S replaced by u*sqrt(1-1/u^2), which has the same square (Corless-Jeffrey 1996, Thm 5; " +
		"D arcsec(u) = u'/(u^2*sqrt(1-1/u^2)), NIST Handbook 4.23.7-4.23.8, 4.24.7-4.24.8). The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Inverse Secant By Parts")
	traceAddStepBoth(structured, user, "Method", "Integrated by parts and transported the remainder's radical.", line)
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "inverse-secant-by-parts",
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
