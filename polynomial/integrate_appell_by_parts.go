package polynomial

// Integration by parts against an exactly integrable binomial product, the remainder in Appell F1
// (Ferratica-b15, RUBI 5.3.4 batch 15):
//
//	x^(-3-2*p) * (d+e*x^2)^p * (a+b*arctan(c*x)).
//
// THEOREM. Let F = x^m (d+e*x^n)^p with (m+1) + n*(p+1) = 0 as an identity in the parameters, and
// m+1 not the zero form. Then
//
//	V = x^(m+1) (d+e*x^n)^(p+1) / (d*(m+1))
//
// is an exact antiderivative of F on the principal branches. Proof: x^(m+1)/x = x^m and
// B^(p+1)/B = B^p are exact for principal powers (exp((m+1) Log x - Log x), and likewise for B), so
//
//	V' = x^m B^p [ d*(m+1) + e*x^n*((m+1) + n*(p+1)) ] / (d*(m+1)) = x^m B^p,   B = d + e*x^n,
//
// the last step using (m+1) + n*(p+1) = 0 and B = d + e*x^n. The hypothesis is decided EXACTLY, by
// comparing the coefficients of the affine forms in the parameters (expForm, integrate_appell_linear_quadratic.go): a
// proof, not a numeric sample. (This is the case in which the exact core answers F only in an
// exp/log spelling rather than as a power.)
//
// For f = K * F * (A + B*w) with K, A, B free of x and w = W(c*x) an inverse circular or hyperbolic
// function, the product rule gives
//
//	int f dx = K * [ A*V + B*w*V - B * int V*w' dx ],
//
// and for the five w below w' = kappa * (1 + s*c^2*x^2)^q is itself a binomial in x^2:
//
//	arctan: kappa = c, s = +1, q = -1;      arccot: kappa = -c, s = +1, q = -1;
//	arcsin: kappa = c, s = -1, q = -1/2;    arccos: kappa = -c, s = -1, q = -1/2;
//	arcsinh: kappa = c, s = +1, q = -1/2
//
// (NIST Handbook 4.24.1-4.24.5, 4.37.1-4.37.2 on the principal branches). Hence
//
//	int V*w' dx = kappa/(d*(m+1)) * int x^(m+1) B^(p+1) (1 + s*c^2*x^2)^q dx,
//
// a product of two binomials in x^n (n = 2), whose antiderivative is the Appell F1 of Lemma A in
// integrate_binomial_hypergeometric.go (NIST Handbook of Mathematical Functions 2010, Ch.16,
// eq 16.13.1, p.413), formal in the symbolic exponent of x (appellF1BinomialProductCandidate).
//
// A special-function answer is a certified antiderivative and says NOTHING about elementarity. The
// route is a POST-FAILURE fallback after every elementary route, and ships only when the complex-AD
// certificate of the F1 piece AND of the assembled answer holds and the both-sign rendered sweep does
// not refute it. A decline is "not handled", never a verdict.
//
// A parameter named e is renamed to a fresh symbol for the whole computation and certified in that
// spelling, so that the verifier binds it as a parameter (hypergeometricFreeParams leaves the
// literal e unbound, reading it as Euler's number, which also shifts the values of the other
// parameters); the answer is then renamed back, sound for either reading of e since an
// antiderivative valid for a free constant stays valid at Euler's number.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// appellByPartsDerivative describes w'(x) = kappa * (1 + base*c^2*x^2)^exp, kappa = sign*c.
type appellByPartsDerivative struct {
	sign int64 // kappa = sign*c
	base int64 // +1 for 1 + c^2*x^2, -1 for 1 - c^2*x^2
	exp  *big.Rat
}

// appellByPartsCanonicalName returns the table key of an inverse circular/hyperbolic call, or "".
func appellByPartsCanonicalName(name string) string {
	switch strings.ToLower(name) {
	case "arctan", "atan":
		return "arctan"
	case "arccot", "acot":
		return "arccot"
	case "arcsin", "asin":
		return "arcsin"
	case "arccos", "acos":
		return "arccos"
	case "arcsinh", "asinh":
		return "arcsinh"
	}
	return ""
}

func appellByPartsDerivativeOf(canon string) (appellByPartsDerivative, bool) {
	switch canon {
	case "arctan":
		return appellByPartsDerivative{1, 1, big.NewRat(-1, 1)}, true
	case "arccot":
		return appellByPartsDerivative{-1, 1, big.NewRat(-1, 1)}, true
	case "arcsin":
		return appellByPartsDerivative{1, -1, big.NewRat(-1, 2)}, true
	case "arccos":
		return appellByPartsDerivative{-1, -1, big.NewRat(-1, 2)}, true
	case "arcsinh":
		return appellByPartsDerivative{1, 1, big.NewRat(-1, 2)}, true
	}
	return appellByPartsDerivative{}, false
}

// appellByPartsParts is the decomposition expr = K * F * (A + B*w).
type appellByPartsParts struct {
	k    ast.Expr // product of the x-free factors; nil when 1
	f    ast.Expr // the x-dependent factors other than the one carrying w
	a, b ast.Expr // a is nil when A = 0; b is never nil
	w    *ast.CallExpr
	c    ast.Expr // the argument of w is c*x
	deri appellByPartsDerivative
}

// splitAppellByParts writes expr = K * F * (A + B*w) structurally: exactly one distinct inverse call w
// of a homogeneous linear argument, exactly one multiplicative factor mentioning w, and that factor
// a sum of terms each either free of x or a product of x-free factors and a single w.
func splitAppellByParts(expr ast.Expr, variable string) (*appellByPartsParts, bool) {
	out, canon, ok := splitInverseCallLinear(expr, variable, appellByPartsCanonicalName)
	if !ok {
		return nil, false
	}
	deri, ok := appellByPartsDerivativeOf(canon)
	if !ok {
		return nil, false
	}
	out.deri = deri
	return out, true
}

// splitInverseCallLinear is the decomposition of splitAppellByParts for the calls canonical recognizes; it
// also returns the canonical name, and leaves deri unset.
func splitInverseCallLinear(expr ast.Expr, variable string, canonical func(string) string) (*appellByPartsParts, string, bool) {
	calls := collectNonSqrtCalls(expr)
	if len(calls) == 0 {
		return nil, "", false
	}
	w := calls[0]
	wKey := formatExpr(w)
	if w.Callee == nil || len(w.Args) != 1 {
		return nil, "", false
	}
	canon := canonical(w.Callee.Name)
	if canon == "" {
		return nil, "", false
	}
	for _, c := range calls {
		if formatExpr(c) != wKey {
			return nil, "", false
		}
	}
	c, ok := homogeneousLinearCoeff(w.Args[0], variable)
	if !ok || c == nil || exprDependsOnVariable(c, variable) {
		return nil, "", false
	}
	var kFactors, fFactors []ast.Expr
	var lin ast.Expr
	for _, f := range flattenMulFactors(expr) {
		switch {
		case exprMentionsSubexpr(f, wKey):
			if lin != nil {
				return nil, "", false
			}
			lin = f
		case !exprDependsOnVariable(f, variable):
			kFactors = append(kFactors, f)
		default:
			fFactors = append(fFactors, f)
		}
	}
	if lin == nil || len(fFactors) == 0 {
		return nil, "", false
	}
	a, b, ok := appellByPartsLinearTerms(lin, wKey, variable)
	if !ok || b == nil {
		return nil, "", false
	}
	out := &appellByPartsParts{f: buildMulFromFactors(fFactors), a: a, b: b, w: w, c: c}
	if len(kFactors) > 0 {
		out.k = buildMulFromFactors(kFactors)
	}
	return out, canon, true
}

type appellSignedTerm struct {
	neg  bool
	expr ast.Expr
}

func appellCollectSignedTerms(e ast.Expr, neg bool, out *[]appellSignedTerm) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			appellCollectSignedTerms(n.Left, neg, out)
			appellCollectSignedTerms(n.Right, neg, out)
			return
		case ast.BinarySub:
			appellCollectSignedTerms(n.Left, neg, out)
			appellCollectSignedTerms(n.Right, !neg, out)
			return
		}
	case *ast.UnaryExpr:
		switch n.Op {
		case ast.UnaryMinus:
			appellCollectSignedTerms(n.Expr, !neg, out)
			return
		case ast.UnaryPlus:
			appellCollectSignedTerms(n.Expr, neg, out)
			return
		}
	}
	*out = append(*out, appellSignedTerm{neg: neg, expr: e})
}

// appellAccumulate returns acc + (-1)^neg * term.
func appellAccumulate(acc ast.Expr, neg bool, term ast.Expr) ast.Expr {
	switch {
	case acc == nil && neg:
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
	case acc == nil:
		return term
	case neg:
		return ast.NewSub(acc, term)
	}
	return ast.NewAdd(acc, term)
}

// appellByPartsLinearTerms splits the factor lin into A + B*w with A, B free of x. Every term must
// be an x-free product (goes to A) or such a product times exactly one w (goes to B); a term that
// depends on x otherwise, or carries w twice or inside another call or power, declines.
func appellByPartsLinearTerms(lin ast.Expr, wKey, variable string) (a, b ast.Expr, ok bool) {
	var terms []appellSignedTerm
	appellCollectSignedTerms(lin, false, &terms)
	one := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	for _, t := range terms {
		var coef []ast.Expr
		count := 0
		for _, f := range flattenMulFactors(t.expr) {
			if formatExpr(f) == wKey {
				count++
				continue
			}
			if exprDependsOnVariable(f, variable) {
				return nil, nil, false
			}
			coef = append(coef, f)
		}
		switch count {
		case 0:
			a = appellAccumulate(a, t.neg, buildMulFromFactors(coef))
		case 1:
			if len(coef) == 0 {
				b = appellAccumulate(b, t.neg, one)
			} else {
				b = appellAccumulate(b, t.neg, buildMulFromFactors(coef))
			}
		default:
			return nil, nil, false
		}
	}
	return a, b, b != nil
}

// appellMulSkipOne is x*y with a literal 1 factor dropped.
func appellMulSkipOne(x, y ast.Expr) ast.Expr {
	if r, ok := evalNumericRationalConstant(x); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return y
	}
	if r, ok := evalNumericRationalConstant(y); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return x
	}
	return ast.NewMul(x, y)
}

// appellByPartsCompute is the computation of the theorem. It returns the answer certified against
// expr (as spelled here: the caller has renamed a parameter e), a trace line, and ok.
func appellByPartsCompute(expr ast.Expr, variable string) (answer, line string, ver *VerificationResult, ok bool) {
	parts, ok := splitAppellByParts(expr, variable)
	if !ok {
		return "", "", nil, false
	}
	in, ok := matchBinomialProductIntegrand(parts.f, variable)
	if !ok || len(in.bases) != 1 || in.n != 2 || len(in.scaled) > 0 || len(in.units) > 0 ||
		len(in.cAST) > 0 || in.cRat.Cmp(big.NewRat(1, 1)) != 0 {
		return "", "", nil, false
	}
	bf := in.bases[0]
	// (m+1) + n*(p+1) = 0 as an identity in the parameters, and m+1 not the zero form.
	mp1, ok := in.mPlusOneAffine()
	if !ok || mp1.isZero() {
		return "", "", nil, false
	}
	pForm, ok := peeledExpForm(bf.p, bf.pSym)
	if !ok {
		return "", "", nil, false
	}
	p1 := pForm.plusConst(big.NewRat(1, 1))
	if !mp1.plus(p1.scaled(big.NewRat(in.n, 1))).isZero() {
		return "", "", nil, false
	}

	// V = x^(m+1) B^(p+1) / (d*(m+1)).
	x := ast.Expr(ast.NewVar(variable))
	xPow := ast.NewPower(cloneExprAST(x), mp1.expr())
	basePow := ast.NewPower(cloneExprAST(bf.base), p1.expr())
	denom := mp1.expr()
	if bf.aRat == nil || bf.aRat.Cmp(big.NewRat(1, 1)) != 0 {
		denom = ast.NewMul(cloneExprAST(bf.a), denom)
	}
	v := ast.NewDiv(ast.NewMul(xPow, basePow), denom)

	// The remainder x^(m+1) B^(p+1) (1 + s*c^2*x^2)^q by the Appell F1 builder.
	var c2 ast.Expr
	cc := parts.c
	if inner, neg := splitLeadingMinus(cc); neg {
		cc = inner
	}
	if r, isRat := evalNumericRationalConstant(cc); isRat {
		c2 = ast.NewNumberLiteral(new(big.Rat).Mul(r, r))
	} else {
		c2 = ast.NewPower(cloneExprAST(cc), ast.NewNumberLiteral(big.NewRat(2, 1)))
	}
	cx2 := ast.NewMul(c2, ast.NewPower(cloneExprAST(x), ast.NewNumberLiteral(big.NewRat(2, 1))))
	one := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	var wBase ast.Expr
	if parts.deri.base > 0 {
		wBase = ast.NewAdd(one, cx2)
	} else {
		wBase = ast.NewSub(one, cx2)
	}
	remainder := ast.NewMul(
		ast.NewMul(ast.NewPower(cloneExprAST(x), mp1.expr()), cloneExprAST(basePow)),
		ast.NewPower(wBase, ast.NewNumberLiteral(new(big.Rat).Set(parts.deri.exp))))
	g0Text, _, okG := appellF1BinomialProductCandidate(remainder, variable)
	if !okG || strings.TrimSpace(g0Text) == "" {
		return "", "", nil, false
	}
	g0 := mustParseOrNil(g0Text)
	if g0 == nil {
		return "", "", nil, false
	}

	// K * [ (A + B*w) * V - B*kappa/(d*(m+1)) * G0 ].
	var lin ast.Expr = appellMulSkipOne(cloneExprAST(parts.b), cloneExprAST(parts.w))
	if parts.a != nil {
		lin = ast.NewAdd(cloneExprAST(parts.a), lin)
	}
	kappa := cloneExprAST(parts.c)
	if parts.deri.sign < 0 {
		kappa = negateExprAST(kappa)
	}
	remCoef := ast.NewDiv(appellMulSkipOne(cloneExprAST(parts.b), kappa), cloneExprAST(denom))
	body := ast.Expr(ast.NewSub(ast.NewMul(lin, v), ast.NewMul(remCoef, g0)))
	if parts.k != nil {
		body = ast.NewMul(cloneExprAST(parts.k), body)
	}
	answer = formatExpr(body)
	exprText := formatExpr(expr)
	// The acceptance gate: the branch-aware complex-AD certificate, and the both-sign rendered sweep
	// must not refute it.
	ver = verifyHypergeometricAnswerByComplexAD(exprText, answer, variable)
	if !ver.Certifies() {
		return "", "", nil, false
	}
	if verifyRenderedAnswerNumeric(exprText, answer, variable) == renderedMismatch {
		return "", "", nil, false
	}
	line = fmt.Sprintf("F = %s with (m+1)+n*(p+1) = 0, V = %s, w = %s, remainder %s -> %s",
		formatExpr(parts.f), formatExpr(v), formatExpr(parts.w), formatExpr(remainder), g0Text)
	return answer, line, ver, true
}

// appellByPartsAnswer runs appellByPartsCompute with a parameter e renamed to a fresh symbol (see the
// file comment), renames it back, and refuses an answer the original spelling refutes.
func appellByPartsAnswer(expr ast.Expr, variable string) (string, string, *VerificationResult, bool) {
	work := expr
	fresh := ""
	if exprMentionsSymbol(expr, "e") {
		fresh = freshVariableName("eQ", expr)
		work = substituteSymbolAST(cloneExprAST(expr), "e", ast.NewVar(fresh))
	}
	answer, line, ver, ok := appellByPartsCompute(work, variable)
	if !ok {
		return "", "", nil, false
	}
	if fresh != "" {
		parsed := mustParseOrNil(answer)
		if parsed == nil {
			return "", "", nil, false
		}
		answer = formatExpr(substituteSymbolAST(parsed, fresh, ast.NewVar("e")))
		line = strings.ReplaceAll(line, fresh, "e")
		// The renamed pair carried the certificate. The original spelling reads e as Euler's number,
		// which only specializes it; it may be inconclusive (a shifted parameter binding) but must
		// never be refuted.
		exprText := formatExpr(expr)
		if ver := verifyHypergeometricAnswerByComplexAD(exprText, answer, variable); ver.Refuted() {
			return "", "", nil, false
		}
		if verifyRenderedAnswerNumeric(exprText, answer, variable) == renderedMismatch {
			return "", "", nil, false
		}
	}
	return answer, line, ver, true
}

// appellByPartsFallbackOutcome is the post-failure route of integrateExprPipeline, tried after the
// elementary routes and the plain Appell F1 fallback so that it never preempts an answer.
func appellByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	// Recursive structural sub-integrations feed their result to a caller that treats any string
	// other than "Non-elementary" as an elementary primitive of a transformed integral.
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, line, ver, ok := appellByPartsAnswer(parsed, variable)
	if !ok || strings.TrimSpace(answer) == "" || ver == nil || !ver.Certifies() {
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): " +
		"integration by parts int K*F*(A+B*w) = K*(A*V + B*w*V - B*int V*w') with V an exact antiderivative of F = x^m*(d+e*x^n)^p, " +
		"V = x^(m+1)*(d+e*x^n)^(p+1)/(d*(m+1)), valid because (m+1)+n*(p+1) = 0 as an identity in the parameters; " +
		"the remainder int V*w' is a product of two binomials in x^2 and is integrated by Appell F1 (NIST Handbook of Mathematical " +
		"Functions 2010, eq 16.13.1, p.413, formal in the symbolic exponent). The result is certified by branch-aware complex-AD differentiation."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	assumptions := []IntegrationAssumption{{Kind: "base_field", Text: "K₀ = ℚ(" + variable + ") with D(" + variable + ") = 1"}}
	if params := extractSymbolicParams(parsed, variable); len(params) > 0 {
		assumptions = append(assumptions, IntegrationAssumption{Kind: "parameters", Text: "D(" + strings.Join(params, ", ") + ") = 0"})
	}
	tracePushBoth(structured, user, "Post-Failure Special Function")
	traceAddStepBoth(structured, user, "Method",
		"Detected K*x^m*(d+e*x^2)^p*(A+B*W(c*x)) with (m+1)+2*(p+1) = 0; integrated by parts against the exact antiderivative of the binomial product and emitted the remainder's Appell F1 antiderivative.", line)
	traceAddStepBoth(structured, user, "Candidate", "Accepted after all elementary routes declined; certified by branch-aware complex AD.", answer)
	appendServiceVerificationTrace(structured, ver)
	if user != nil {
		appendServiceVerificationTrace(user, ver)
	}
	tracePopBoth(structured, user)
	outcome := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Semantics:      IntegrationSemanticCertifiedSpecialFunction,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-special-function",
			Method:       "appell-f1-by-parts",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace:       structuredTraceEntries(structured),
		Assumptions: assumptions,
	}
	outcome.Certificate.TraceEntries = len(outcome.Trace)
	return outcome, true
}
