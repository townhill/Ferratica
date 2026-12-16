package polynomial

// A radical of an expression that is itself affine in x and in a square root of a quadratic
// (RUBI 1.3.2, batch 09):
//
//	(d + e*x + f*sqrt(a + b*x + e^2*x^2/f^2))^(k/2),   1/(d + e*x + f*sqrt(a + e^2*x^2/f^2))^(k/2).
//
// The exact core reads this as a degree-4 tower K(x)(s)(t), s^2 = Q(x), t^2 = d + e*x + f*s, and
// grinds in it (343 GB allocated in eight minutes on the first row). The tower is genus 0 and
// rationalized by the FIRST EULER SUBSTITUTION (Bronstein, Symbolic Integration I, §2.6: a
// quadratic radicand whose leading coefficient is a square): with Q = alpha*x^2 + beta*x + gamma
// and the integrand's own combination
//
//	w = e*x + f*s,          s = sqrt(Q),
//
// the condition e^2 = alpha*f^2 kills the x^2 term of (w - e*x)^2 = f^2*Q, so
//
//	w^2 - 2*e*w*x = f^2*beta*x + f^2*gamma,   x = (w^2 - f^2*gamma)/(2*e*w + f^2*beta),
//	s = (w - e*x)/f,                           dx = (2*e*w^2 + 2*f^2*beta*w + 2*e*f^2*gamma)/(2*e*w + f^2*beta)^2 dw,
//
// all rational in w, and the outer radicand becomes L = d + w, LINEAR in w. So R(x, s, t) dx is
// R1(w, sqrt(d + w)) dw, which the ordinary integrator rationalizes with u = sqrt(d + w). The change
// of variable is an identity of the function field K(x, s) (it uses only s^2 = Q), and w is built
// from the integrand's own s, so no branch is chosen here: the antiderivative in w, written back
// with w = e*x + f*s, differentiates to the integrand by the chain rule wherever the w-answer
// differentiates to its integrand. The answer is accepted ONLY by the branch-aware complex-AD check
// against the ORIGINAL integrand (verifyHypergeometricAnswerByComplexAD, parameters at both signs);
// a decline is "not handled", never a verdict.
//
// Scope: exactly one inner radical sqrt(Q) with Q quadratic in x, exactly one outer radicand L
// (any half-integer power of it), L affine in x and s with e, f nonzero and e^2 = alpha*f^2, and
// nothing else irrational in x. R(x, s) alone (no outer radical) is the core's and the Euler
// routes' already; this route claims only the nested shape that grinds there.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// nestedEulerRadical is the matched shape, coefficients as expression text.
type nestedEulerRadical struct {
	innerKey, outerKey string   // formatted inner radical and outer radicand (with S for the inner)
	outer              ast.Expr // the outer radicand with S for the inner radical
	alpha, beta, gamma string   // Q = alpha*x^2 + beta*x + gamma
	affine             bool     // L = d + e*x + f*s; otherwise L is a polynomial in x and s and w = e*x + s
	d, e, f            string
	sSym, lSym, wSym   string
	withSymbols        ast.Expr // the integrand with S for sqrt(Q) and Lsym for the outer radicand
}

// nerIsHalfIntegerPower reports a power with an exponent k/2, k odd.
func nerIsHalfIntegerPower(e ast.Expr) (base ast.Expr, ok bool) {
	pow, isPow := e.(*ast.BinaryExpr)
	if !isPow || pow.Op != ast.BinaryPow {
		return nil, false
	}
	// The parser keeps 1/2 as a quotient of literals, so the exponent is evaluated, not matched.
	r, isRat := evalNumericRationalConstant(pow.Right)
	if !isRat || r == nil || r.Denom().Cmp(big.NewInt(2)) != 0 {
		return nil, false
	}
	return pow.Left, true
}

// nerRadicand reads a square-root node: sqrt(arg) or arg^(k/2) with k odd.
func nerRadicand(e ast.Expr) (ast.Expr, bool) {
	if c, ok := e.(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 1 && strings.EqualFold(c.Callee.Name, "sqrt") {
		return c.Args[0], true
	}
	return nerIsHalfIntegerPower(e)
}

// nerIrrationalIn reports a radical or fractional power whose argument involves any of the names.
func nerIrrationalIn(e ast.Expr, names ...string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 {
				switch strings.ToLower(v.Callee.Name) {
				case "sqrt", "cbrt":
					for _, name := range names {
						if containsVariable(v.Args[0], name) {
							found = true
						}
					}
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := evalNumericRationalConstant(v.Right); !ok || r == nil || !r.IsInt() {
					for _, name := range names {
						if containsVariable(v.Left, name) {
							found = true
						}
					}
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(e)
	return found
}

// matchNestedEulerRadical reads the shape; ok=false is "not this shape".
func matchNestedEulerRadical(parsed ast.Expr, variable string) (*nestedEulerRadical, bool) {
	// Every radical node whose argument depends on x: an inner one has a radical-free argument.
	var inners, outers []ast.Expr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil {
			return
		}
		if arg, ok := nerRadicand(n); ok && containsVariable(arg, variable) {
			if nerIrrationalIn(arg, variable) {
				outers = append(outers, arg)
			} else {
				inners = append(inners, n)
			}
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(parsed)
	if len(inners) == 0 || len(outers) == 0 {
		return nil, false
	}
	innerKey := strings.TrimSpace(formatExpr(inners[0]))
	for _, in := range inners[1:] {
		if strings.TrimSpace(formatExpr(in)) != innerKey {
			return nil, false // two different inner radicals
		}
	}
	// The inner radical is sqrt(Q) with Q quadratic in x; the node may be written as Q^(1/2).
	innerArg, _ := nerRadicand(inners[0])
	if base, ok := nerIsHalfIntegerPower(inners[0]); ok {
		if r, _ := evalNumericRationalConstant(inners[0].(*ast.BinaryExpr).Right); r == nil || r.Cmp(big.NewRat(1, 2)) != 0 {
			return nil, false // Q^(3/2) as the inner node is a product with sqrt(Q); other routes read it
		}
		innerArg = base
	}
	q, okQ := polyCoefficientsInSymbol(innerArg, variable, 2)
	if !okQ || radicalStringIsZero(q[2]) {
		return nil, false
	}
	sSym := freshVariableName("S", parsed)
	lSym := freshVariableName("L", parsed)
	wSym := freshVariableName("W", parsed)
	withS := ddReplace(parsed, innerKey, ast.NewVar(sSym))
	// The outer radicands, with S for the inner radical, must all be one expression.
	outerKey := ""
	for _, o := range outers {
		key := strings.TrimSpace(formatExpr(ddReplace(o, innerKey, ast.NewVar(sSym))))
		if outerKey == "" {
			outerKey = key
		} else if key != outerKey {
			return nil, false
		}
	}
	outerParsed, err := parseStandaloneExpr(outerKey)
	if err != nil || outerParsed == nil || !containsVariable(outerParsed, sSym) {
		return nil, false
	}
	if nerIrrationalIn(outerParsed, variable, sSym) {
		return nil, false
	}
	withSymbols := ddReplace(withS, outerKey, ast.NewVar(lSym))
	if !containsVariable(withSymbols, lSym) || nerIrrationalIn(withSymbols, variable, sSym) {
		return nil, false
	}
	shape := &nestedEulerRadical{
		innerKey: innerKey, outerKey: outerKey, outer: outerParsed,
		alpha: q[2], beta: q[1], gamma: q[0],
		sSym: sSym, lSym: lSym, wSym: wSym,
		withSymbols: withSymbols,
	}
	// The affine case L = d + e*x + f*s, with w = e*x + f*s read off L itself and e^2 = alpha*f^2 checked.
	if lInS, okL := polyCoefficientsInSymbol(outerParsed, sSym, 1); okL && !radicalStringIsZero(lInS[1]) {
		if fParsed, err := parseStandaloneExpr(lInS[1]); err == nil && fParsed != nil && !containsVariable(fParsed, variable) {
			if l0Parsed, err := parseStandaloneExpr(lInS[0]); err == nil && l0Parsed != nil {
				if lInX, okX := polyCoefficientsInSymbol(l0Parsed, variable, 1); okX && !radicalStringIsZero(lInX[1]) &&
					radicalStringIsZero("("+lInX[1]+")^2 - ("+q[2]+")*("+lInS[1]+")^2") {
					if radicalStringIsZero(lInX[0]) {
						// d = 0: L = e*x + f*s is w itself, the integrand is a rational function of w and sqrt(w), and
						// the nested asinh rationalization owns it in the integrand's own radical
						// (sqrt(x+sqrt(a^2+x^2))/x, TestSymbolicRadicalRationalizationRegressions). Not this shape.
						return nil, false
					}
					shape.affine = true
					shape.d, shape.e, shape.f = lInX[0], lInX[1], lInS[1]
					return shape, true
				}
			}
		}
	}
	// Otherwise L is any polynomial in x and s (sqrt(1 - x^2 + x*sqrt(x^2 - 1)): L = s*(x - s)), and the
	// substitution is w = E*x + s with E^2 = alpha, which needs alpha to be a visible square.
	lInS, okL := polyCoefficientsInSymbol(outerParsed, sSym, 2)
	if !okL {
		return nil, false
	}
	for _, c := range lInS {
		cParsed, err := parseStandaloneExpr(c)
		if err != nil || cParsed == nil {
			return nil, false
		}
		if _, okX := polyCoefficientsInSymbol(cParsed, variable, 2); !okX {
			return nil, false
		}
	}
	root, okRoot := nerSqrtOfVisibleSquare(q[2])
	if !okRoot {
		return nil, false
	}
	shape.e, shape.f = root, "1"
	return shape, true
}

// nerSqrtOfVisibleSquare returns E with E^2 = text for a constant that is visibly a square: a square
// rational number, a square of an expression, or a product or quotient of such.
func nerSqrtOfVisibleSquare(text string) (string, bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil || parsed == nil {
		return "", false
	}
	var sqrtOf func(ast.Expr) (string, bool)
	sqrtOf = func(e ast.Expr) (string, bool) {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			if n.Value == nil || n.Value.Sign() <= 0 {
				return "", false
			}
			num, den := new(big.Int).Sqrt(n.Value.Num()), new(big.Int).Sqrt(n.Value.Denom())
			if new(big.Int).Mul(num, num).Cmp(n.Value.Num()) != 0 || new(big.Int).Mul(den, den).Cmp(n.Value.Denom()) != 0 {
				return "", false
			}
			return "(" + new(big.Rat).SetFrac(num, den).RatString() + ")", true
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryPow:
				if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && r.Cmp(big.NewRat(2, 1)) == 0 {
					return "(" + strings.TrimSpace(formatExpr(n.Left)) + ")", true
				}
				if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && r.IsInt() && new(big.Int).Rem(r.Num(), big.NewInt(2)).Sign() == 0 {
					half := new(big.Int).Quo(r.Num(), big.NewInt(2))
					return "(" + strings.TrimSpace(formatExpr(n.Left)) + ")^" + half.String(), true
				}
			case ast.BinaryMul, ast.BinaryDiv:
				l, okL := sqrtOf(n.Left)
				r, okR := sqrtOf(n.Right)
				if !okL || !okR {
					return "", false
				}
				if n.Op == ast.BinaryMul {
					return l + "*" + r, true
				}
				return l + "/" + r, true
			}
		}
		return "", false
	}
	return sqrtOf(parsed)
}

// nestedEulerRadicalPreCoreOutcome is the pre-core route of integrateExprPipeline.
func nestedEulerRadicalPreCoreOutcome(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	shape, ok := matchNestedEulerRadical(parsed, variable)
	if !ok {
		return nil, false
	}
	// The shape is often a u-substitution in disguise: x/(sqrt(1+x^2)*sqrt(1+sqrt(1+x^2))) is
	// 2*sqrt(1+sqrt(1+x^2)) by u = 1 + sqrt(1+x^2). Derivative divides answers it in the integrand's own
	// radicals, where the Euler image is a radical of w = x + sqrt(1+x^2) written back
	// (TestRubiRegression_RationalPowerDerivativeFamilies), so that post-failure route is tried first here.
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	if dd, okDD := derivativeDividesFallbackOutcome(expr, variable, nil, opts, user); okDD && dd != nil {
		return dd, true
	}
	w := shape.wSym
	parse := func(text string) (ast.Expr, bool) {
		e, err := parseStandaloneExpr(text)
		return e, err == nil && e != nil
	}
	denom := "(2*(" + shape.e + ")*" + w + " + (" + shape.f + ")^2*(" + shape.beta + "))"
	xw, ok1 := parse("(" + w + "^2 - (" + shape.f + ")^2*(" + shape.gamma + "))/" + denom)
	sw, ok2 := parse("(" + w + " - (" + shape.e + ")*(" + w + "^2 - (" + shape.f + ")^2*(" + shape.gamma + "))/" + denom + ")/(" + shape.f + ")")
	dxdw, ok3 := parse("(2*(" + shape.e + ")*" + w + "^2 + 2*(" + shape.f + ")^2*(" + shape.beta + ")*" + w + " + 2*(" + shape.e + ")*(" + shape.f + ")^2*(" + shape.gamma + "))/" + denom + "^2")
	var lw ast.Expr
	ok4 := true
	if shape.affine {
		lw, ok4 = parse("(" + shape.d + ") + " + w)
	} else {
		lw = substituteSymbolAST(substituteSymbolAST(shape.outer, shape.sSym, sw), variable, xw)
	}
	if !ok1 || !ok2 || !ok3 || !ok4 || lw == nil {
		return nil, false
	}
	body := substituteSymbolAST(shape.withSymbols, shape.lSym, lw)
	body = substituteSymbolAST(body, shape.sSym, sw)
	body = substituteSymbolAST(body, variable, xw)
	var inW ast.Expr = ast.NewMul(body, dxdw)
	if containsVariable(inW, variable) || containsVariable(inW, shape.sSym) || containsVariable(inW, shape.lSym) {
		return nil, false
	}
	params := extractSymbolicParams(inW, w)
	inWOriginalText := strings.TrimSpace(formatExpr(inW))
	// The image's outer radicand is a rational function of w (a quotient for a polynomial L): its square factors
	// and denominator come out here, since integrate_radicand_square_factor.go is a route of the outermost request
	// only. Each rewrite changes a radical by a locally constant unit (Corless-Jeffrey 1996, Thm 1 and 5), so that
	// unit times an antiderivative of the rewritten image is one of the image; it is carried explicitly below, as
	// the square-factor route carries it, and the certificate against the original integrand decides.
	unitW := ""
	for _, rw := range radicandSquareFactorRewrites(inW, w, params) {
		inW = ddReplace(inW, rw.key, rw.replacement)
		ratio := "((" + rw.key + ")/(" + strings.TrimSpace(formatExpr(rw.replacement)) + "))"
		if unitW == "" {
			unitW = ratio
		} else {
			unitW += "*" + ratio
		}
	}
	inWText := strings.TrimSpace(formatExpr(inW))
	// The substituted image is a nest of rational expressions in w; the simplifier brings it to a form the
	// radical routes read (one radical of a polynomial or quotient, a rational cofactor).
	if simplified, serr := SimplifyString(inWText, w); serr == nil && strings.TrimSpace(simplified) != "" && len(simplified) < len(inWText) {
		inWText = strings.TrimSpace(simplified)
	}
	primitiveW, err := integrateStringWithParamsSentinel(inWText, w, params)
	if err != nil || strings.TrimSpace(primitiveW) == "" || isNonElementaryOutputString(primitiveW) ||
		strings.Contains(primitiveW, UndecidedIntegralText) {
		lpbpDebugf("nested-euler-radical: image int %s d%s declined (%v, %q)", inWText, w, err, primitiveW)
		return nil, false
	}
	// Candidates in w: the antiderivative with its radicals written through the image's own radicals (sign by
	// samples) and, when radicals were rewritten, the explicit unit times the antiderivative.
	candidatesW := []string{primitiveW}
	if unitW != "" {
		if transported, _, ok := transportAnswerRadicalsToIntegrandDetailed(primitiveW, inWOriginalText, w); ok && strings.TrimSpace(transported) != "" {
			candidatesW[0] = strings.TrimSpace(transported)
		}
		candidatesW = append(candidatesW, unitW+"*("+primitiveW+")")
	}
	// Back-substitution with the integrand's own radical: w = e*x + f*sqrt(Q).
	wOfX, okW := parse("(" + shape.e + ")*" + variable + " + (" + shape.f + ")*(" + shape.innerKey + ")")
	if !okW {
		return nil, false
	}
	wOfX = simplifyOutputAST(wOfX, variable)
	wOfXText := strings.TrimSpace(formatExpr(wOfX))
	backSubstitute := func(primitive string) (string, bool) {
		if answerHasRootSum(primitive) {
			// The root-sum display is not parser syntax: substitute lexically on standalone identifiers, as the
			// linear-radical pullback does.
			return normalizeRedundantSymbolParens(strings.TrimSpace(replaceFreshStandaloneIdentifier(primitive, w, "("+wOfXText+")"))), true
		}
		primitiveAST, perrs := parser.Parse(primitive)
		if len(perrs) > 0 || primitiveAST == nil {
			return "", false
		}
		back := rewriteNeutralElements(substituteSymbolAST(primitiveAST, w, wOfX))
		if containsVariable(back, w) {
			return "", false
		}
		return normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(back))), true
	}
	certify := func(candidate string) (*VerificationResult, bool) {
		ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if ver.Certifies() {
			return ver, true
		}
		// A rendered root sum has no complex-AD evaluation; the both-sign rendered sweep decides it, and
		// only a Match counts (verifyRenderedAnswerNumeric).
		if answerHasRootSum(candidate) && verifyRenderedAnswerNumeric(expr, candidate, variable) == renderedMatch {
			return newVerified("both-sign complex numeric Match of the rendered root-sum answer against the original integrand (verifyRenderedAnswerNumeric)"), true
		}
		lpbpDebugf("nested-euler-radical: candidate not certified on %q: %s (%s)", expr, candidate, ver.Details)
		return nil, false
	}
	var answer string
	var ver *VerificationResult
	for _, primitive := range candidatesW {
		candidate, okB := backSubstitute(primitive)
		if !okB || candidate == "" || containsExposedInternalVar(candidate, variable) {
			continue
		}
		if v, okV := certify(candidate); okV {
			answer, ver = candidate, v
			break
		}
	}
	if ver == nil {
		return nil, false
	}
	var structured *StructuredTracer
	if opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	outerInW := "a rational function of w"
	if shape.affine {
		outerInW = "the linear (" + shape.d + ") + w"
	}
	reason := fmt.Sprintf("First Euler substitution w = (%s)*%s + (%s)*%s (Bronstein, Symbolic Integration I, §2.6: the quadratic radicand's "+
		"leading coefficient %s is the square (%s)^2/(%s)^2), under which x, sqrt(Q) and dx are rational in w and the outer radicand "+
		"is %s; integrated in w and written back; certified by branch-aware complex AD against the original integrand.",
		shape.e, variable, shape.f, shape.innerKey, shape.alpha, shape.e, shape.f, outerInW)
	tracePushBoth(structured, user, "Nested Radical Euler Substitution")
	traceAddStepBoth(structured, user, "Substitution", "w = "+strings.TrimSpace(formatExpr(wOfX))+"; integrand in w:", inWText)
	traceAddStepBoth(structured, user, "Candidate", "Certified against the original integrand.", answer)
	appendServiceVerificationTrace(structured, ver)
	if user != nil {
		appendServiceVerificationTrace(user, ver)
	}
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-precore-theorem",
			Method:       "nested-euler-radical-substitution",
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
