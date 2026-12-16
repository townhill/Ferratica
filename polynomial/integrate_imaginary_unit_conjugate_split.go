package polynomial

// Real and imaginary parts of an integrand rational in i (Ferratica-egnyy, RUBI 6.1.1):
//
//	(e+f*x)*sinh(c+d*x)/(a+i*a*sinh(c+d*x)),   (e+f*x)^2*cosh(c+d*x)^3/(a+i*a*sinh(c+d*x)),
//	cosh(c+d*x)^2/((e+f*x)*(a+i*a*sinh(c+d*x))),   (e+f*x)*sech(c+d*x)^2/(a+i*a*sinh(c+d*x)).
//
// The exact core reads i as a free symbol, so it misses the square in a + i*a*sinh(u) =
// i*a*(E - i)^2/(2*E), E = exp(u): its Hermite reduction fails ("c not in ideal") or the routes
// report a residual. No factorization over Q(i) is needed to integrate these.
//
// THEOREM. Let f be a rational function of i and of x, the parameters and finitely many calls and
// fractional powers, none of which contains i. Hold the calls and powers as opaque atoms and reduce
// modulo i^2 + 1: f = (N0 + i*N1)/(D0 + i*D1) with N0, N1, D0, D1 free of i. Multiplying by the
// conjugate D0 - i*D1 (an identity wherever D0 + i*D1 and D0 - i*D1 do not vanish),
//
//	f = Re + i*Im,   Re = (N0*D0 + N1*D1)/(D0^2 + D1^2),   Im = (N1*D0 - N0*D1)/(D0^2 + D1^2),
//
// and int f dx = int Re dx + i * int Im dx by linearity. Re and Im are free of i, so the full
// pipeline integrates them over the real constant field; for a + i*a*sinh(u) the new denominator
// is a^2*(1 + sinh(u)^2) = a^2*cosh(u)^2 (DLMF 4.35.11 with the definitions 4.28.1-4.28.2). For
// D = cos(u) + i*sin(u) = exp(i*u) the new denominator is cos(u)^2 + sin(u)^2 = 1 (DLMF 4.21.12), a
// factor removed by exact division (conjugateSplitCancelUnitModulus, Ferratica-4ghr4).
//
// The answer is accepted only when it passes inverseTrigSubstitutionCheck against the ORIGINAL
// integrand. A POST-FAILURE fallback of integrateExprPipeline, tried after the other routes for i;
// a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// imaginaryUnitConjugateSplitAnswer returns the checked answer and a trace line, or ok=false. parent
// is the request the split is a stage of (nil for none): the two parts are integrated as stages of
// it (inheritRequestLimits), sharing its algebraic-core memo (Ferratica-yb5nk).
func imaginaryUnitConjugateSplitAnswer(expr, variable string, params []string, parent *IntegrateOptions) (string, string, bool) {
	return computeWithParameterERenamed(expr, variable, params, func(e, v string, p []string) (string, string, bool) {
		return imaginaryUnitConjugateSplitCompute(e, v, p, parent)
	})
}

// imaginaryUnitConjugateSplitUnitModulusAnswer is the same split over the conjugate denominator with its
// cos(u)^2 + sin(u)^2 factors divided out (Ferratica-4ghr4); ok=false when there are none.
func imaginaryUnitConjugateSplitUnitModulusAnswer(expr, variable string, params []string, parent *IntegrateOptions) (string, string, bool) {
	return computeWithParameterERenamed(expr, variable, params, func(e, v string, p []string) (string, string, bool) {
		return imaginaryUnitConjugateSplitUnitModulusCompute(e, v, p, parent)
	})
}

// imaginaryUnitConjugateSplitCompute is the split of the theorem; the caller checks the answer.
func imaginaryUnitConjugateSplitCompute(expr, variable string, params []string, parent *IntegrateOptions) (string, string, bool) {
	parts, den, ok := conjugateSplitPrepare(expr, variable, params)
	if !ok {
		return "", "", false
	}
	return parts.integrate(den, parent)
}

// imaginaryUnitConjugateSplitUnitModulusCompute is the split with the conjugate denominator reduced by
// conjugateSplitCancelUnitModulus. It declines before integrating anything when no factor divides out,
// so on every integrand the plain split already saw it costs one exact division per sin/cos pair.
func imaginaryUnitConjugateSplitUnitModulusCompute(expr, variable string, params []string, parent *IntegrateOptions) (string, string, bool) {
	parts, den, ok := conjugateSplitPrepare(expr, variable, params)
	if !ok {
		return "", "", false
	}
	reduced := conjugateSplitCancelUnitModulus(den, parts.syms, parts.val)
	if reduced.Sub(den).IsZero() {
		return "", "", false
	}
	return parts.integrate(reduced, parent)
}

// conjugateSplitPrepare reduces expr modulo i^2 + 1 over opaque atoms and returns the real and imaginary
// numerators N0*D0 + N1*D1, N1*D0 - N0*D1 and the conjugate denominator D0^2 + D1^2 of the theorem.
func conjugateSplitPrepare(expr, variable string, params []string) (conjugateSplitNumerators, *PolyMV, bool) {
	var none conjugateSplitNumerators
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !astMentionsImaginaryUnit(parsed) {
		return none, nil, false
	}
	iVar := freshVariableName("iU", parsed)
	img, ok := conjugateSplitReplaceUnit(conjugateSplitPythagorean(parsed), iVar)
	if !ok {
		return none, nil, false
	}
	val, syms, abstracted, ok := conjugateSplitAbstract(img, variable)
	if !ok {
		return none, nil, false
	}
	iSym := ""
	for _, s := range syms {
		if v, isSym := val[s].(*ast.Symbol); isSym && v.Name == iVar {
			iSym = s
		}
	}
	if iSym == "" {
		return none, nil, false
	}
	b := NewFieldBuilderWithParams(variable, syms)
	rf, err := b.BuildNormalized(abstracted)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return none, nil, false
	}
	rf = rf.Simplify()
	n0, n1, okN := conjugateSplitParts(rf.Num, iSym)
	d0, d1, okD := conjugateSplitParts(rf.Den, iSym)
	if !okN || !okD {
		return none, nil, false
	}
	den := d0.Mul(d0).Add(d1.Mul(d1))
	if den.IsZero() {
		return none, nil, false
	}
	parts := conjugateSplitNumerators{
		reNum: n0.Mul(d0).Add(n1.Mul(d1)), imNum: n1.Mul(d0).Sub(n0.Mul(d1)),
		syms: syms, val: val, iVar: iVar, variable: variable, params: params,
	}
	return parts, den, true
}

// conjugateSplitNumerators holds the real and imaginary numerators of the conjugate split over the opaque
// atoms syms (val maps each atom back to its expression).
type conjugateSplitNumerators struct {
	reNum, imNum *PolyMV
	syms         []string
	val          map[string]ast.Expr
	iVar         string
	variable     string
	params       []string
}

// integrate writes Re = reNum/den and Im = imNum/den back as expressions free of i, integrates each
// with the full pipeline at the caller's level, and returns Re-answer + i*Im-answer with a trace line.
// Each part is integrated as a stage of parent when it is non-nil (inheritRequestLimits).
func (p conjugateSplitNumerators) integrate(den *PolyMV, parent *IntegrateOptions) (string, string, bool) {
	syms, val, iVar, variable, params := p.syms, p.val, p.iVar, p.variable, p.params
	back := func(num *PolyMV) (string, bool) {
		if num.IsZero() {
			return "", true
		}
		e := mustParseOrNil(NewRationalFunc(num, den).Simplify().String())
		if e == nil {
			return "", false
		}
		for _, s := range syms {
			e = substituteSymbolAST(e, s, val[s])
		}
		if astMentionsImaginaryUnit(e) || exprMentionsSymbol(e, iVar) {
			return "", false
		}
		return strings.TrimSpace(formatExpr(e)), true
	}
	reText, okR := back(p.reNum)
	imText, okI := back(p.imNum)
	if !okR || !okI || imText == "" {
		return "", "", false
	}
	integratePart := func(text string) (string, bool) {
		if text == "" {
			return "", true
		}
		out, err := integrateInnerSplitOutcomeWith(text, variable, params, inheritRequestLimits(parent))
		if err != nil || out == nil {
			return "", false
		}
		ans := strings.TrimSpace(out.Formatted)
		if ans == "" || isNonElementaryOutputString(ans) || strings.Contains(strings.ToLower(ans), "non-elementary") {
			return "", false
		}
		return ans, true
	}
	reAns, okRA := integratePart(reText)
	if !okRA {
		return "", "", false
	}
	imAns, okIA := integratePart(imText)
	if !okIA {
		return "", "", false
	}
	answer := "i*(" + imAns + ")"
	if reAns != "" {
		answer = "(" + reAns + ") + " + answer
	}
	line := fmt.Sprintf("Re = %s; Im = %s", reText, imText)
	return answer, line, true
}

// conjugateSplitReplaceUnit replaces the imaginary unit (the symbol i or I, or a complex literal with
// rational parts) by the symbol iVar. ok=false when i occurs inside a call argument or under a
// non-integer power, where the real/imaginary split is not algebraic.
func conjugateSplitReplaceUnit(e ast.Expr, iVar string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == "i" || n.Name == "I" {
			return ast.NewVar(iVar), true
		}
		return cloneExprAST(n), true
	case *ast.ComplexLiteral:
		if n.Real == nil || n.Imag == nil {
			return nil, false
		}
		re, accR := new(big.Rat).SetString(n.Real.Text('f', -1))
		im, accI := new(big.Rat).SetString(n.Imag.Text('f', -1))
		if !accR || !accI {
			return nil, false
		}
		out := ast.Expr(ast.NewMul(ast.NewNumberLiteral(im), ast.NewVar(iVar)))
		if re.Sign() != 0 {
			out = ast.NewAdd(ast.NewNumberLiteral(re), out)
		}
		return out, true
	case *ast.CallExpr:
		for _, a := range n.Args {
			if astMentionsImaginaryUnit(a) {
				return nil, false
			}
		}
		return cloneExprAST(n), true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && astMentionsImaginaryUnit(n.Left) {
			if lit, ok := extractSimpleRationalLiteral(n.Right); !ok || lit == nil || !lit.IsInt() {
				return nil, false
			}
		}
		if n.Op == ast.BinaryPow && astMentionsImaginaryUnit(n.Right) {
			return nil, false
		}
		l, ok1 := conjugateSplitReplaceUnit(n.Left, iVar)
		r, ok2 := conjugateSplitReplaceUnit(n.Right, iVar)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.UnaryExpr:
		in, ok := conjugateSplitReplaceUnit(n.Expr, iVar)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: in}, true
	}
	return cloneExprAST(e), true
}

// conjugateSplitPythagorean rewrites cosh(u)^n and sech(u)^n, n an integer with |n| >= 2, through
// cosh(u)^2 = 1 + sinh(u)^2 (DLMF 4.35.11): cosh(u)^n = cosh(u)^(n mod 2) * (1 + sinh(u)^2)^(n div 2),
// sech(u)^n = cosh(u)^(-n). An identity, so the value is unchanged; it lets the factor 1 + sinh(u)^2
// of the conjugate denominator cancel when the atoms are opaque (cosh(c+d*x)^2/((e+f*x)^2*(a+i*a*sinh(c+d*x)))).
func conjugateSplitPythagorean(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, r := conjugateSplitPythagorean(n.Left), conjugateSplitPythagorean(n.Right)
		if n.Op == ast.BinaryPow {
			if c, isCall := l.(*ast.CallExpr); isCall && c.Callee != nil && len(c.Args) == 1 {
				name := strings.ToLower(c.Callee.Name)
				if lit, ok := extractSimpleRationalLiteral(r); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() && (name == "cosh" || name == "sech") {
					k := lit.Num().Int64()
					if name == "sech" {
						k = -k
					}
					if k >= 2 || k <= -2 {
						q, rem := k/2, k%2
						if rem < 0 {
							q, rem = q-1, rem+2
						}
						arg := c.Args[0]
						one := ast.NewNumberLiteral(big.NewRat(1, 1))
						sq := ast.NewAdd(one, ast.NewPower(ast.NewCall("sinh", cloneExprAST(arg)), ast.NewNumberLiteral(big.NewRat(2, 1))))
						var out ast.Expr = ast.NewPower(sq, ast.NewNumberLiteral(big.NewRat(q, 1)))
						if rem == 1 {
							out = ast.NewMul(out, ast.NewCall("cosh", cloneExprAST(arg)))
						}
						return out
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: conjugateSplitPythagorean(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = conjugateSplitPythagorean(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// conjugateSplitAbstract makes e a rational expression in the variable over opaque atoms: every call
// and every non-integer power (with or without the variable inside), and every other symbol, becomes a
// fresh symbol Zc#, so the builder neither expands the calls nor reinterprets a parameter (it reads e
// as Euler's number). ok=false past 32 atoms.
func conjugateSplitAbstract(e ast.Expr, variable string) (map[string]ast.Expr, []string, ast.Expr, bool) {
	symFor := map[string]string{}
	val := map[string]ast.Expr{}
	var syms []string
	failed := false
	atom := func(x ast.Expr) ast.Expr {
		key := strings.TrimSpace(formatExpr(x))
		if sy, ok := symFor[key]; ok {
			return ast.NewVar(sy)
		}
		if len(syms) >= 32 {
			failed = true
			return cloneExprAST(x)
		}
		sy := fmt.Sprintf("Zc%d", len(syms)+1)
		symFor[key] = sy
		val[sy] = cloneExprAST(x)
		syms = append(syms, sy)
		return ast.NewVar(sy)
	}
	var abs func(x ast.Expr) ast.Expr
	abs = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.Symbol:
			if n.Name == variable {
				return cloneExprAST(n)
			}
			return atom(n)
		case *ast.CallExpr:
			return atom(n)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if lit, ok := extractSimpleRationalLiteral(n.Right); !ok || lit == nil || !lit.IsInt() {
					return atom(n)
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: abs(n.Left), Right: abs(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: abs(n.Expr)}
		}
		return cloneExprAST(x)
	}
	out := abs(e)
	if failed {
		return nil, nil, nil, false
	}
	return val, syms, out, true
}

// conjugateSplitCancelUnitModulus removes from the conjugate denominator D0^2 + D1^2 every factor
// cos(u)^2 + sin(u)^2, which is 1 (DLMF 4.21.12). The factor arises when D carries cos(u) + i*sin(u) =
// exp(i*u): the conjugate product is exp(i*u)*exp(-i*u) = 1. Under x = tan(t)/c the factor 1 + i*c*x of
// RUBI 5.3.4's (a+b*arctan(c*x))/(x^m*(d+i*c*d*x)) becomes exp(i*t)/cos(t), and for m >= 3 the
// uncancelled factor hid the cot(t)^m form of the parts from every route (Ferratica-4ghr4).
// Only exact polynomial division is used (the quotient is multiplied back and compared), so the
// rational function keeps its value; den is returned unchanged when no sin/cos atom pair of one
// argument divides it.
func conjugateSplitCancelUnitModulus(den *PolyMV, syms []string, val map[string]ast.Expr) *PolyMV {
	atomOf := func(name string) map[string]string {
		out := map[string]string{}
		for _, s := range syms {
			if c, ok := val[s].(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 1 && strings.EqualFold(c.Callee.Name, name) {
				out[strings.TrimSpace(formatExpr(c.Args[0]))] = s
			}
		}
		return out
	}
	sines, cosines := atomOf("sin"), atomOf("cos")
	for arg, sSym := range sines {
		cSym, ok := cosines[arg]
		if !ok {
			continue
		}
		s, c := NewPolyVar(sSym), NewPolyVar(cSym)
		unit := c.Mul(c).Add(s.Mul(s))
		for !den.IsConstant() {
			q, err := PolyMVExactDiv(den, unit)
			if err != nil || q == nil || q.IsZero() || !den.Sub(q.Mul(unit)).IsZero() {
				break
			}
			den = q
		}
	}
	return den
}

// conjugateSplitParts reduces p modulo iSym^2 + 1: p = p0 + iSym*p1 with p0, p1 free of iSym.
func conjugateSplitParts(p *PolyMV, iSym string) (*PolyMV, *PolyMV, bool) {
	coeffs, deg, ok := polyMVCoeffsByVar(p, iSym)
	if !ok {
		return nil, nil, false
	}
	p0, p1 := NewPolyConst(new(big.Rat)), NewPolyConst(new(big.Rat))
	for k := 0; k <= deg && k < len(coeffs); k++ {
		c := coeffs[k]
		if c == nil || c.IsZero() {
			continue
		}
		// i^k = (-1)^(k/2) for even k, (-1)^((k-1)/2)*i for odd k.
		if (k/2)%2 == 1 {
			c = c.Neg()
		}
		if k%2 == 0 {
			p0 = p0.Add(c)
		} else {
			p1 = p1.Add(c)
		}
	}
	return p0, p1, true
}

// conjugateSplitMode is one form of the split as a post-failure route: its answer function, the
// certificate's method and reason, and the trace title.
type conjugateSplitMode struct {
	answer func(expr, variable string, params []string, parent *IntegrateOptions) (string, string, bool)
	method string
	title  string
	reason string
}

var conjugateSplitPlainMode = conjugateSplitMode{
	answer: imaginaryUnitConjugateSplitAnswer,
	method: "imaginary-unit-conjugate-split",
	title:  "Post-Failure Imaginary-Unit Conjugate Split",
	reason: "Imaginary-unit conjugate split: f = (N0 + i*N1)/(D0 + i*D1) with i-free parts, multiplied by the conjugate, " +
		"gives f = Re + i*Im with Re, Im free of i; each was integrated by the full pipeline. The answer was checked against the original integrand.",
}

var conjugateSplitUnitModulusMode = conjugateSplitMode{
	answer: imaginaryUnitConjugateSplitUnitModulusAnswer,
	method: "imaginary-unit-conjugate-split-unit-modulus",
	title:  "Post-Failure Imaginary-Unit Conjugate Split (cos^2 + sin^2 = 1)",
	reason: "Imaginary-unit conjugate split: f = (N0 + i*N1)/(D0 + i*D1) with i-free parts, multiplied by the conjugate, " +
		"gives f = Re + i*Im with Re, Im free of i; the factors cos(u)^2 + sin(u)^2 = 1 (DLMF 4.21.12) of D0^2 + D1^2 were divided out " +
		"exactly, and each part was integrated by the full pipeline. The answer was checked against the original integrand.",
}

// imaginaryUnitConjugateSplitFallbackOutcome is the post-failure route of integrateExprPipeline.
func imaginaryUnitConjugateSplitFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return conjugateSplitFallbackOutcome(expr, variable, failed, opts, user, conjugateSplitPlainMode)
}

// imaginaryUnitConjugateSplitUnitModulusFallbackOutcome is the split over the conjugate denominator without
// its cos(u)^2 + sin(u)^2 factors, a post-failure route of integrateExprPipeline placed after the
// exp-polylog route (Ferratica-4ghr4). Not in the plain split's slot: the theta-image of
// x^4*(a+b*arctan(c*x))^2/(d+i*c*d*x)^3 also integrates this way, to an answer three times as long as
// exp-polylog's in twice the time. The plain split's parts over d^2*sin(t)^6*(cos(t)^2 + sin(t)^2) fail
// for (a+b*arctan(c*x))/(x^m*(d+i*c*d*x)) with m >= 3, and those over d^2*sin(t)^6 integrate.
func imaginaryUnitConjugateSplitUnitModulusFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return conjugateSplitFallbackOutcome(expr, variable, failed, opts, user, conjugateSplitUnitModulusMode)
}

// conjugateSplitFallbackOutcome runs one mode of the split as a post-failure route. Every mode
// declines unless inverseTrigSubstitutionCheck accepts the answer against the original integrand
// (Ferratica-3ch1w): a rendered mismatch, or a special-function answer the complex-AD
// certificate does not certify, is "not handled". The Match record below is written only for the
// check's own Match, the one case where it returns no record.
func conjugateSplitFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, mode conjugateSplitMode) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	// Not on the image of an integer-power hyperbolic collapse (IntegrateOptions.skipConjugateSplit,
	// Ferratica-sb2wq): the top-level chain splits the original integrand itself.
	if opts != nil && opts.skipConjugateSplit {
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
	answer, line, ok := mode.answer(expr, variable, params, opts)
	if !ok {
		return nil, false
	}
	ver, checked := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !checked {
		return nil, false
	}
	if ver == nil {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := mode.reason
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, mode.title)
	traceAddStepBoth(structured, user, "Method", "Split the integrand into real and imaginary parts.", line)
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
			Method:       mode.method,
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
