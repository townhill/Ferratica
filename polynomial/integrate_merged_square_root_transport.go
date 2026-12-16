package polynomial

// Two square roots of non-rational radicands merged into one, and the answer transported back
// (Ferratica-3pgle, RUBI 4.7.6):
//
//	csc(x)*sqrt(cos(x)+sin(x))/cos(x)^(3/2) = csc(x)/cos(x) * sigma,   sigma = sqrt(cos(x)+sin(x))/sqrt(cos(x)).
//
// Each additive term carries A^(a/2) * B^(b/2) with a, b odd and the same A, B. For principal powers
// A^(a/2) = A^((a-1)/2) * A^(1/2) and B^(b/2) = B^((b-s)/2) * B^(s/2) exactly (s = +-1; the shifted
// exponents are integers, and exp(k*Log z) = z^k for an integer k), so the integrand is h*sigma with
// h in the base field K and sigma = sqrt(A)*sqrt(B)^s, sigma^2 = M := A*B^s in K.
//
// TRANSPORT. Let F(x, w) be an antiderivative of h*w with w = sqrt(M) (the pipeline integrates h*sqrt(M),
// where M = 1 + tan(x) is a single radicand its charts handle). By Bronstein, Symbolic Integration I,
// Thm 3.2.3 (p.82) and Thm 3.2.4(i) (p.85) the derivation extends uniquely to K[w]/(w^2 - M) and commutes
// with its embeddings, so every expression t with t^2 = M identically satisfies D F(x, t) = h*t. With
// t = sigma this is the integrand. This is the argument of radical_branch_transport.go (Corless-Jeffrey,
// The Unwinding Number, Thm 5, p.31: sigma and sqrt(M) differ by the locally constant factor +-1), applied
// to radicands that are not rational in x, which that file's square-class machinery does not reach.
//
// Every square root of the inner answer whose radicand equals M in the builder's field (an exact zero test
// in the tower) is replaced by sigma, odd powers by powers of sigma. The transported answer is accepted only
// after the branch-aware complex-AD certificate against the ORIGINAL integrand and a both-sign complex
// numeric check that does not refute it. A POST-FAILURE fallback.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// mergedSquareRootSplit writes the integrand as h*sigma with sigma = sqrt(A)*sqrt(B)^s; it returns
// h, A, B, or ok=false.
func mergedSquareRootSplit(expr ast.Expr, variable string, s int64) (ast.Expr, ast.Expr, ast.Expr, bool) {
	var aBase, bBase ast.Expr
	var aKey, bKey string
	var hTerms []ast.Expr
	half := big.NewRat(1, 2)
	for _, term := range flattenSignedAddTerms(expr) {
		sp := splitRadicalTerm(term, variable)
		if len(sp.bases) != 2 {
			return nil, nil, nil, false
		}
		if aBase == nil {
			aBase, bBase, aKey, bKey = sp.bases[0], sp.bases[1], sp.keys[0], sp.keys[1]
		}
		var ea, eb *big.Rat
		for j, k := range sp.keys {
			switch k {
			case aKey:
				ea = sp.exps[j]
			case bKey:
				eb = sp.exps[j]
			}
		}
		if ea == nil || eb == nil || ea.Denom().Cmp(big.NewInt(2)) != 0 || eb.Denom().Cmp(big.NewInt(2)) != 0 {
			return nil, nil, nil, false
		}
		shiftA := new(big.Rat).Sub(ea, half)
		shiftB := new(big.Rat).Sub(eb, new(big.Rat).Mul(half, big.NewRat(s, 1)))
		rest := append([]ast.Expr{}, sp.rest...)
		if shiftA.Sign() != 0 {
			rest = append(rest, ast.NewPower(cloneExprAST(aBase), ast.NewNumberLiteral(shiftA)))
		}
		if shiftB.Sign() != 0 {
			rest = append(rest, ast.NewPower(cloneExprAST(bBase), ast.NewNumberLiteral(shiftB)))
		}
		hTerms = append(hTerms, productAST(rest))
	}
	if aBase == nil {
		return nil, nil, nil, false
	}
	var h ast.Expr
	for _, t := range hTerms {
		if h == nil {
			h = t
			continue
		}
		h = ast.NewAdd(h, t)
	}
	if hasRadicalPowerOfVariable(h, variable) {
		return nil, nil, nil, false
	}
	return h, aBase, bBase, true
}

// sameElementInTower reports whether X - M is zero in the builder's field over the variable.
func sameElementInTower(x, m ast.Expr, variable string, params []string) bool {
	fb := NewFieldBuilderWithParams(variable, params)
	rf, err := fb.BuildNormalized(ast.NewSub(cloneExprAST(x), cloneExprAST(m)))
	if err != nil || rf == nil {
		return false
	}
	if rf.Simplify().IsZero() {
		return true
	}
	if fb.Field == nil || len(fb.Field.Extensions) == 0 {
		return false
	}
	return CertifyZeroInField(rf, fb.Field).Status == ZeroInFieldZero
}

// mergedRadicandPrimitiveKind reports a primitive monomial: D(t) lies in the field below.
func mergedRadicandPrimitiveKind(k ExtensionType) bool {
	switch k {
	case ExtensionLog, ExtensionPrimitive, ExtensionArctan, ExtensionArcsin, ExtensionArccos, ExtensionArcsec,
		ExtensionArccsc, ExtensionArccot, ExtensionErf, ExtensionEi, ExtensionLi, ExtensionSi, ExtensionCi:
		return true
	}
	return false
}

// mergedRadicandDeclines reports that the route must decline M: M is rational in x (see
// below), or M = c*Q^2 in the builder's field (c constant): every
// variable of the tower (the integration variable and each monomial) leaves a squarefree non-square part
// of degree 0 in the numerator and the denominator. Then sqrt(M) is no radical over K at all (it is
// +-sqrt(c)*Q, locally constant sign), the merge has nothing to offer, and the square-collapse route
// (integrate_trig_radical_square_collapse.go) owns the integrand: sqrt(a-a*sin(t))/sqrt(c+c*sin(t)) has
// M = (a/c)*((1-sin(t))/cos(t))^2, and the nested integration of the merged form ran for minutes on the
// RUBI-unintegrable row sqrt(a-a*sin(e+f*x))/((g+h*x)*sqrt(c+c*sin(e+f*x))). A decline only: false
// declares nothing.
func mergedRadicandDeclines(m ast.Expr, variable string, params []string) bool {
	fb := NewFieldBuilderWithParams(variable, params)
	rf, err := fb.BuildNormalized(m)
	if err != nil || rf == nil || fb.Field == nil || rf.IsZero() {
		return false
	}
	if len(fb.Field.Extensions) == 0 {
		// M in Q(params)(x): radical_branch_transport.go and the compositum routes own rational
		// radicands, and the nested integration of a high-genus merged radical does not finish
		// (x*sqrt(1+x^3)*sqrt(1-2*x+x^5), TestRadicalCompositumHangDeclineGuard).
		return true
	}
	rf = rf.Simplify()
	vars := []string{variable}
	for _, ext := range fb.Field.Extensions {
		// An odd power of a PRIMITIVE monomial (log, arctan, arcsin, ...) under the merged root,
		// sqrt(arctan(a*x)^3/(c+a^2*c*x^2)) from arctan(a*x)^(3/2)/sqrt(c+a^2*c*x^2): the nested
		// integration of h*sqrt(M) over K(x, t)(y), y^2 = t^3*R, never finished (its phase-4 Darboux
		// search ran past 150 s on 46 RUBI 5.3 rows RUBI itself leaves unintegrable). The route's
		// theorem and its charts are for exponential and tangent radicands (RUBI 4.7.6); a decline is
		// "not handled", never a verdict (Ferratica-6kmsn).
		if mergedRadicandPrimitiveKind(ext.Type) {
			for _, p := range []*PolyMV{rf.Num, rf.Den} {
				if _, nonSquare, ok := squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(p, ext.Var)); !ok || nonSquare.Degree() > 0 {
					return true
				}
			}
		}
	}
	for _, ext := range fb.Field.Extensions {
		if ext.Type == ExtensionAlgebraic {
			return false
		}
		vars = append(vars, ext.Var)
	}
	for _, p := range []*PolyMV{rf.Num, rf.Den} {
		for _, v := range vars {
			_, nonSquare, ok := squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(p, v))
			if !ok || nonSquare.Degree() > 0 {
				return false
			}
		}
	}
	return true
}

// transportMergedSquareRoot replaces every power M'^(k/2) (k odd) of the answer with M' = M in the field
// by sigma^k.
func transportMergedSquareRoot(answer, m, sigma ast.Expr, variable string, params []string) (ast.Expr, int) {
	same := map[string]bool{}
	replaced := 0
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		if n == nil {
			return nil
		}
		if base, e, ok := radicalPowerFactor(n, variable); ok && e.Denom().Cmp(big.NewInt(2)) == 0 {
			key := strings.TrimSpace(formatExpr(base))
			eq, seen := same[key]
			if !seen {
				eq = sameElementInTower(base, m, variable, params)
				same[key] = eq
			}
			if eq {
				replaced++
				k := new(big.Rat).Mul(e, big.NewRat(2, 1))
				if k.Cmp(big.NewRat(1, 1)) == 0 {
					return cloneExprAST(sigma)
				}
				return ast.NewPower(cloneExprAST(sigma), ast.NewNumberLiteral(k))
			}
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		}
		return cloneExprAST(n)
	}
	return walk(answer), replaced
}

// mergedSquareRootTransport integrates h*sqrt(M) and transports the answer to h*sigma.
func mergedSquareRootTransport(expr ast.Expr, exprText, variable string, params []string) (string, string, bool) {
	return mergedSquareRootTransportWith(expr, exprText, variable, params, nil)
}

// mergedSquareRootTransportWith is mergedSquareRootTransport with an adjustment of the inner requests' options
// (nil for none).
func mergedSquareRootTransportWith(expr ast.Expr, exprText, variable string, params []string, adjust func(*IntegrateOptions)) (string, string, bool) {
	for _, s := range []int64{-1, 1} {
		h, aBase, bBase, ok := mergedSquareRootSplit(expr, variable, s)
		if !ok {
			return "", "", false
		}
		var m, sigma ast.Expr
		if s < 0 {
			m = ast.NewDiv(cloneExprAST(aBase), cloneExprAST(bBase))
			sigma = ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(aBase)), ast.NewCall("sqrt", cloneExprAST(bBase)))
		} else {
			m = ast.NewMul(cloneExprAST(aBase), cloneExprAST(bBase))
			sigma = ast.NewMul(ast.NewCall("sqrt", cloneExprAST(aBase)), ast.NewCall("sqrt", cloneExprAST(bBase)))
		}
		if mergedRadicandDeclines(m, variable, params) {
			continue
		}
		innerText := strings.TrimSpace(formatExpr(ast.NewMul(h, ast.NewCall("sqrt", m))))
		inner, err := integrateInnerOutcomeWith(innerText, variable, params, adjust)
		if err != nil || inner == nil {
			continue
		}
		innerAns := strings.TrimSpace(inner.Formatted)
		if innerAns == "" || isNonElementaryOutputString(innerAns) || strings.Contains(strings.ToLower(innerAns), "non-elementary") {
			continue
		}
		parsedAns, errs := parser.Parse(innerAns)
		if len(errs) > 0 || parsedAns == nil {
			continue
		}
		out, replaced := transportMergedSquareRoot(parsedAns, m, sigma, variable, params)
		if replaced == 0 {
			continue
		}
		answer := strings.TrimSpace(formatExpr(out))
		if !verifyHypergeometricAnswerByComplexAD(exprText, answer, variable).Certifies() ||
			verifyRenderedAnswerNumeric(exprText, answer, variable) == renderedMismatch {
			continue
		}
		return answer, innerText, true
	}
	return "", "", false
}

// mergedSquareRootTransportFallbackOutcome is the post-failure route of integrateExprPipeline.
func mergedSquareRootTransportFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !hasRadicalPowerOfVariable(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	// The merged forms decompose like the split forms the trig-elliptic route has already run on this
	// request: the inner requests share its memo of exhausted decompositions.
	answer, innerText, ok := mergedSquareRootTransportWith(parsed, expr, variable, params, shareEllipticExhaustMemo(opts))
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	reason := "Two square roots merged into one: the integrand is h*sqrt(A)*sqrt(B)^(+-1) with h in the base field; " +
		"h*sqrt(M), M = A*B^(+-1), was integrated by the full pipeline and every sqrt(M) of its answer replaced by " +
		"sqrt(A)*sqrt(B)^(+-1), which has the same square (Bronstein Thm 3.2.3-3.2.4: D commutes with the " +
		"embeddings; Corless-Jeffrey Thm 5); certified by complex AD against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Merged Square Root")
	traceAddStepBoth(structured, user, "Method", "Integrated the merged integrand.", innerText)
	traceAddStepBoth(structured, user, "Candidate", "Transported and certified by branch-aware complex AD.", answer)
	appendServiceVerificationTrace(structured, ver)
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "merged-square-root-transport",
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
