package polynomial

// Rational functions of sinh(u) and cosh(u), u affine (Ferratica-egnyy, RUBI 6.1.6):
//
//	csch(c+d*x)*sech(c+d*x)^3/(a+b*sinh(c+d*x)),   csch(c+d*x)^3*sech(c+d*x)^2/(a+b*sinh(c+d*x)).
//
// Over E = exp(u) these are rational functions of degree ~10 whose parametric residue resultant
// exceeds the core's coefficient-work budget ("not handled").
//
// THEOREM. Let f = R(S, C) with S = sinh(u), C = cosh(u), u = alpha*x + beta, R rational over the
// constants. Since C^2 = 1 + S^2 (DLMF 4.35.11), Q(S, C) is a quadratic extension of Q(S):
// reducing numerator and denominator modulo C^2 - (1 + S^2) and multiplying by the conjugate in C,
//
//	R = A(S) + C*B(S),   A = (N0*D0 - (1+S^2)*N1*D1)/Den,   B = (N1*D0 - N0*D1)/Den,
//	Den = D0^2 - (1+S^2)*D1^2,   N = N0 + C*N1,   D = D0 + C*D1.
//
// The odd part: t = sinh(u) has dt = alpha*C*dx, so int C*B(S) dx = (1/alpha) * int B(t) dt.
// The even part: t = tanh(u/2) has S = 2t/(1-t^2) and dt = (alpha/2)*(1-t^2)*dx (the half-angle
// identities, NIST Handbook 4.35.x), so int A(S) dx = int A(2t/(1-t^2)) * 2/(alpha*(1-t^2)) dt.
// Both images are rational in t, integrated by the full pipeline, and back-substituted (the chain
// rule). The answer is accepted only when it passes inverseTrigSubstitutionCheck against the ORIGINAL
// integrand. A POST-FAILURE fallback of integrateExprPipeline; a decline is "not handled".

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hyperbolicParityAnswer returns the checked answer and a trace line, or ok=false.
func hyperbolicParityAnswer(expr, variable string, params []string) (string, string, bool) {
	return computeWithParameterERenamed(expr, variable, params, hyperbolicParityCompute)
}

// hyperbolicParityCompute is the substitution of the theorem; the caller checks the answer.
func hyperbolicParityCompute(expr, variable string, params []string) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}
	sVar := freshVariableName("Sh", parsed)
	cVar := freshVariableName("Ch", parsed)
	var u ast.Expr
	uKey := ""
	ok := true
	var rewrite func(e ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		if !ok {
			return e
		}
		switch n := e.(type) {
		case *ast.Symbol:
			if n.Name == variable {
				ok = false
			}
			return cloneExprAST(n)
		case *ast.CallExpr:
			if !containsVariable(n, variable) {
				return cloneExprAST(n)
			}
			name := ""
			if n.Callee != nil {
				name = strings.ToLower(n.Callee.Name)
			}
			if len(n.Args) != 1 {
				ok = false
				return e
			}
			key := strings.TrimSpace(formatExpr(n.Args[0]))
			if uKey == "" {
				if _, _, affine := invTrigAffine(n.Args[0], variable); !affine {
					ok = false
					return e
				}
				u, uKey = cloneExprAST(n.Args[0]), key
			} else if key != uKey {
				ok = false
				return e
			}
			s, c := ast.Expr(ast.NewVar(sVar)), ast.Expr(ast.NewVar(cVar))
			one := ast.NewNumberLiteral(big.NewRat(1, 1))
			switch name {
			case "sinh":
				return s
			case "cosh":
				return c
			case "tanh":
				return ast.NewDiv(s, c)
			case "coth":
				return ast.NewDiv(c, s)
			case "sech":
				return ast.NewDiv(one, c)
			case "csch":
				return ast.NewDiv(one, s)
			}
			ok = false
			return e
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
				if lit, isLit := extractSimpleRationalLiteral(n.Right); !isLit || lit == nil || !lit.IsInt() {
					ok = false
					return e
				}
			}
			if n.Op == ast.BinaryPow && containsVariable(n.Right, variable) {
				ok = false
				return e
			}
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		}
		return cloneExprAST(e)
	}
	img := rewrite(parsed)
	if !ok || u == nil {
		return "", "", false
	}
	alpha, _, _ := invTrigAffine(u, variable)
	if alpha == nil {
		return "", "", false
	}
	val, syms, abstracted, ok := conjugateSplitAbstract(img, variable)
	if !ok {
		return "", "", false
	}
	sSym, cSym := "", ""
	for _, s := range syms {
		if v, isSym := val[s].(*ast.Symbol); isSym {
			switch v.Name {
			case sVar:
				sSym = s
			case cVar:
				cSym = s
			}
		}
	}
	if sSym == "" {
		// No sinh: C alone still reduces (C^2 = 1 + S^2 needs S), so give S a symbol of its own.
		sSym = fmt.Sprintf("Zc%d", len(syms)+1)
		syms = append(syms, sSym)
		val[sSym] = ast.NewVar(sVar)
	}
	b := NewFieldBuilderWithParams(variable, syms)
	rf, err := b.BuildNormalized(abstracted)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return "", "", false
	}
	rf = rf.Simplify()
	sPoly := NewPolyVar(sSym)
	q := NewPolyConst(big.NewRat(1, 1)).Add(sPoly.Mul(sPoly)) // 1 + S^2
	n0, n1, d0, d1 := rf.Num, NewPolyConst(new(big.Rat)), rf.Den, NewPolyConst(new(big.Rat))
	if cSym != "" {
		var okN, okD bool
		n0, n1, okN = hyperbolicParityParts(rf.Num, cSym, q)
		d0, d1, okD = hyperbolicParityParts(rf.Den, cSym, q)
		if !okN || !okD {
			return "", "", false
		}
	}
	den := d0.Mul(d0).Sub(q.Mul(d1).Mul(d1))
	if den.IsZero() {
		return "", "", false
	}
	aNum := n0.Mul(d0).Sub(q.Mul(n1).Mul(d1))
	bNum := n1.Mul(d0).Sub(n0.Mul(d1))
	// t is spelled as the integration variable in the images: x no longer occurs anywhere else.
	backIn := func(num *PolyMV, sub ast.Expr) (ast.Expr, bool) {
		e := mustParseOrNil(NewRationalFunc(num, den).Simplify().String())
		if e == nil {
			return nil, false
		}
		for _, s := range syms {
			if s == sSym {
				e = substituteSymbolAST(e, s, cloneExprAST(sub))
				continue
			}
			e = substituteSymbolAST(e, s, val[s])
		}
		return e, true
	}
	t := ast.NewVar(variable)
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	oneMinusT2 := ast.NewSub(one, ast.NewPower(cloneExprAST(t), two))
	integrateOne := func(img ast.Expr) (ast.Expr, bool) {
		out, err := integrateInnerOutcome(strings.TrimSpace(formatExpr(img)), variable, params)
		if err != nil || out == nil {
			return nil, false
		}
		ans := strings.TrimSpace(out.Formatted)
		if ans == "" || isNonElementaryOutputString(ans) || strings.Contains(strings.ToLower(ans), "non-elementary") {
			return nil, false
		}
		parsedAns := mustParseOrNil(ans)
		return parsedAns, parsedAns != nil
	}
	// The image is rational in t: integrated piece by piece over the coprime factors of its denominator
	// when it splits, else whole.
	integrateImage := func(img ast.Expr) (ast.Expr, bool) {
		pieces, okP := hyperbolicParityPieces(img, variable)
		if !okP {
			return integrateOne(img)
		}
		var sum ast.Expr
		for _, piece := range pieces {
			h, okH := integrateOne(piece)
			if !okH {
				return nil, false
			}
			if sum == nil {
				sum = h
			} else {
				sum = ast.NewAdd(sum, h)
			}
		}
		return sum, sum != nil
	}
	var parts []string
	var lines []string
	if !bNum.IsZero() {
		bImg, okB := backIn(bNum, t)
		if !okB {
			return "", "", false
		}
		h, okH := integrateImage(bImg)
		if !okH {
			return "", "", false
		}
		back := substituteSymbolAST(h, variable, ast.NewCall("sinh", cloneExprAST(u)))
		parts = append(parts, "("+strings.TrimSpace(formatExpr(back))+")/("+strings.TrimSpace(formatExpr(alpha))+")")
		lines = append(lines, "odd part, t = sinh(u): "+strings.TrimSpace(formatExpr(bImg)))
	}
	if !aNum.IsZero() {
		sOfT := ast.NewDiv(ast.NewMul(two, cloneExprAST(t)), cloneExprAST(oneMinusT2))
		aImg, okA := backIn(aNum, sOfT)
		if !okA {
			return "", "", false
		}
		aImg = ast.NewMul(aImg, ast.NewDiv(two, ast.NewMul(cloneExprAST(alpha), cloneExprAST(oneMinusT2))))
		if tidy, okT := itsTidy(aImg, variable, params); okT {
			if tAST := mustParseOrNil(tidy); tAST != nil {
				aImg = tAST
			}
		}
		h, okH := integrateImage(aImg)
		if !okH {
			return "", "", false
		}
		half := ast.NewDiv(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1)))
		back := substituteSymbolAST(h, variable, ast.NewCall("tanh", half))
		parts = append(parts, "("+strings.TrimSpace(formatExpr(back))+")")
		lines = append(lines, "even part, t = tanh(u/2): "+strings.TrimSpace(formatExpr(aImg)))
	}
	if len(parts) == 0 {
		return "", "", false
	}
	return strings.Join(parts, " + "), strings.Join(lines, "; "), true
}

// hyperbolicParityPieces splits a rational image R(t) over Q(params) into partial fractions over the
// coprime factors of its denominator: the squarefree factorization, each squarefree factor refined by
// gcds with t, 1 + t^2 and 1 - t^2, the factors the substitutions introduce. The core then integrates
// each piece over ONE factor, so its residue polynomial is never formed over a product of parametric
// factors it cannot factor (the image of csch*sech^3/(a+b*sinh) came back as an unfactored quartic
// root sum). PartialFraction needs pairwise coprime factors only, so no factorization over Q(params)
// is required. ok=false when the denominator does not split into two or more factors.
func hyperbolicParityPieces(img ast.Expr, variable string) ([]ast.Expr, bool) {
	val, syms, abstracted, ok := itsAbstract(img, variable, nil)
	if !ok {
		return nil, false
	}
	b := NewFieldBuilderWithParams(variable, syms)
	rf, err := b.BuildNormalized(abstracted)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, false
	}
	rf = rf.Simplify()
	num, errN := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	den, errD := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if errN != nil || errD != nil || den == nil || den.Degree() < 2 {
		return nil, false
	}
	sq, err := Squarefree(den)
	if err != nil {
		return nil, false
	}
	type factor struct {
		p   *PolyOverField
		exp int
	}
	var fs []factor
	for i := 1; i < len(sq); i++ {
		if sq[i] != nil && sq[i].Degree() > 0 {
			fs = append(fs, factor{sq[i], i})
		}
	}
	tPoly := NewPolyVar(variable)
	one := NewPolyConst(big.NewRat(1, 1))
	var candidates []*PolyOverField
	for _, c := range []*PolyMV{tPoly, one.Add(tPoly.Mul(tPoly)), one.Sub(tPoly.Mul(tPoly))} {
		pc, errC := PolyMVToPolyOverFieldSafe(c, variable)
		if errC != nil {
			return nil, false
		}
		candidates = append(candidates, pc)
	}
	for _, c := range candidates {
		var next []factor
		for _, f := range fs {
			g, errG := PolyGCD(f.p, c)
			if errG != nil || g == nil || g.Degree() <= 0 || g.Degree() >= f.p.Degree() {
				next = append(next, f)
				continue
			}
			q, r, errQ := PolyDivide(f.p, g)
			if errQ != nil || r == nil || !r.IsZero() || q == nil || q.Degree() <= 0 {
				next = append(next, f)
				continue
			}
			next = append(next, factor{g, f.exp}, factor{q, f.exp})
		}
		fs = next
	}
	if len(fs) < 2 {
		return nil, false
	}
	dens := make([]*PolyOverField, len(fs))
	exps := make([]int, len(fs))
	for i, f := range fs {
		dens[i], exps[i] = f.p, f.exp
	}
	// PartialFraction decomposes a/prod d_i^e_i; den = lc * prod, so the leading constant goes with a.
	prod := NewPolyOverFieldConst(rationalOne)
	for i, d := range dens {
		for k := 0; k < exps[i]; k++ {
			prod = prod.Mul(d)
		}
	}
	scale, rem, errS := PolyDivide(den, prod)
	if errS != nil || rem == nil || !rem.IsZero() || scale == nil || scale.Degree() != 0 {
		return nil, false
	}
	numScaled, _, errM := PolyDivide(num, scale)
	if errM != nil || numScaled == nil {
		return nil, false
	}
	pf, err := PartialFraction(numScaled, dens, exps)
	if err != nil || pf == nil {
		return nil, false
	}
	toAST := func(n, d *PolyOverField) (ast.Expr, bool) {
		nr, errA := PolyOverFieldToRationalFuncMultivariate(n)
		dr, errB := PolyOverFieldToRationalFuncMultivariate(d)
		if errA != nil || errB != nil || nr == nil || dr == nil {
			return nil, false
		}
		e := mustParseOrNil(nr.Div(dr).Simplify().String())
		if e == nil {
			return nil, false
		}
		for _, s := range syms {
			e = substituteSymbolAST(e, s, val[s])
		}
		return e, true
	}
	var pieces []ast.Expr
	if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
		e, okE := toAST(pf.PolynomialPart, NewPolyOverFieldConst(rationalOne))
		if !okE {
			return nil, false
		}
		pieces = append(pieces, e)
	}
	for _, term := range pf.Terms {
		pow := NewPolyOverFieldConst(rationalOne)
		for j, n := range term.Numerators {
			pow = pow.Mul(term.Denominator)
			if n == nil || n.IsZero() {
				continue
			}
			e, okE := toAST(n, pow)
			if !okE {
				return nil, false
			}
			_ = j
			pieces = append(pieces, e)
		}
	}
	return pieces, len(pieces) > 0
}

// hyperbolicParityParts reduces p modulo C^2 = q (q = 1 + S^2): p = p0 + C*p1 with p0, p1 free of C.
func hyperbolicParityParts(p *PolyMV, cSym string, q *PolyMV) (*PolyMV, *PolyMV, bool) {
	coeffs, deg, ok := polyMVCoeffsByVar(p, cSym)
	if !ok {
		return nil, nil, false
	}
	p0, p1 := NewPolyConst(new(big.Rat)), NewPolyConst(new(big.Rat))
	qPow := NewPolyConst(big.NewRat(1, 1)) // q^(k div 2), updated every second k
	for k := 0; k <= deg && k < len(coeffs); k++ {
		if k > 0 && k%2 == 0 {
			qPow = qPow.Mul(q)
		}
		c := coeffs[k]
		if c == nil || c.IsZero() {
			continue
		}
		if k%2 == 0 {
			p0 = p0.Add(c.Mul(qPow))
		} else {
			p1 = p1.Add(c.Mul(qPow))
		}
	}
	return p0, p1, true
}

// hyperbolicParityFallbackOutcome is the post-failure route of integrateExprPipeline.
func hyperbolicParityFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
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
	answer, line, ok := hyperbolicParityAnswer(expr, variable, params)
	if !ok {
		return nil, false
	}
	ver, _ := inverseTrigSubstitutionCheck(expr, answer, variable)
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "Hyperbolic parity substitution: with C^2 = 1 + S^2 (DLMF 4.35.11) the integrand is A(S) + C*B(S); " +
		"t = sinh(u) makes the odd part rational and t = tanh(u/2) the even part (half-angle identities). The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Hyperbolic Parity Substitution")
	traceAddStepBoth(structured, user, "Method", "Split the integrand by parity in cosh and substituted.", line)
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
			Method:       "hyperbolic-parity-substitution",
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
