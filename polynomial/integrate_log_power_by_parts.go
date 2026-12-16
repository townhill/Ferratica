package polynomial

// A rational cofactor times an integer power of A + B*log(G), where G is a product of powers of
// polynomials with SYMBOLIC exponents (RUBI 3.2.3 and 3.3, batch 09):
//
//	(a+b*x)^4*log(e*(f*(a+b*x)^p*(c+d*x)^q)^r),   log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/(a+b*x)^2,
//	(g+h*x)^3*(a+b*log(c*(d*(e+f*x)^p)^q))^2.
//
// The exact core reads (a+b*x)^p as exp(p*log(a+b*x)) and the outer log as the logarithm of a
// product of exponentials, so it builds a tower of several transcendental monomials over nine
// parameters, takes 20-25 s, and prints the branch bookkeeping as hundreds of characters of
// log(exp(log(c+x*d)*q)*exp(log(a+x*b)*p)*f) - (log(a+x*b)*p + log(c+x*d)*q); the comparison then
// times out on it. The integral is one integration by parts (Bronstein, Symbolic Integration I,
// §5.12 / the primitive case of Thm 5.12.1 reduced by hand): with L = A + B*log(G) and V = int R,
//
//	int R*L^s dx = V*L^s - s * int V*L'*L^(s-1) dx,         L' = B * dlog(G),
//
// and dlog(G) is the RATIONAL function sum p_i * u_i'/u_i read off the product structure of G:
// d/dx log(c * prod u_i^p_i) = sum p_i*u_i'/u_i on EVERY branch of the logarithm, since the branches
// differ by locally constant multiples of 2*pi*i (Corless-Jeffrey 1996, eq. (5), p.29). So V*L' is
// rational, the remainder is the same shape with s-1, and the pipeline (which re-enters this route)
// finishes it; at s = 0 what is left is a rational function. L itself is kept as written, as RUBI
// does, which is what makes the answer right on every branch: nothing here ever splits the
// logarithm. The answer is accepted ONLY by the branch-aware complex-AD check against the ORIGINAL
// integrand (parameters at both signs); a decline is "not handled", never a verdict.
//
// Scope: exactly one logarithm call depending on x, G with at least one power whose exponent is not
// an integer literal (a rational G is the core's, fast), L affine in that logarithm, R free of the
// logarithm and of other transcendental calls, V = int R without a root sum.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lpbpLogDerivative is dlog(G) = G'/G as a list of terms c_i * u_i'/u_i, by the product and power
// rules; ok=false when G has a structure other than constants, polynomials in x, products, quotients
// and powers with x-free exponents. The terms are kept apart so that the by-parts remainder can be
// integrated term by term: each term has one polynomial pole, which the core closes with one
// logarithm, while the sum over two poles came back as a root sum over the two residues.
func lpbpLogDerivative(g ast.Expr, variable string) ([]ast.Expr, bool) {
	if !containsVariable(g, variable) {
		return nil, true
	}
	switch n := g.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return lpbpLogDerivative(n.Expr, variable)
		}
		return nil, false
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			l, okL := lpbpLogDerivative(n.Left, variable)
			r, okR := lpbpLogDerivative(n.Right, variable)
			if !okL || !okR {
				return nil, false
			}
			return append(l, r...), true
		case ast.BinaryDiv:
			l, okL := lpbpLogDerivative(n.Left, variable)
			r, okR := lpbpLogDerivative(n.Right, variable)
			if !okL || !okR {
				return nil, false
			}
			for _, t := range r {
				l = append(l, ast.NewMul(itsNum(-1), t))
			}
			return l, true
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return nil, false
			}
			inner, ok := lpbpLogDerivative(n.Left, variable)
			if !ok {
				return nil, false
			}
			out := make([]ast.Expr, 0, len(inner))
			for _, t := range inner {
				out = append(out, ast.NewMul(n.Right, t))
			}
			return out, true
		}
	}
	// A polynomial (or rational function) in x with no further structure: its own derivative over itself.
	if nerIrrationalIn(g, variable) || lpbpHasTranscendental(g, variable) {
		return nil, false
	}
	d, err := DifferentiateString(strings.TrimSpace(formatExpr(g)), variable)
	if err != nil {
		return nil, false
	}
	dAST, perr := parseStandaloneExpr(d)
	if perr != nil || dAST == nil {
		return nil, false
	}
	return []ast.Expr{ast.NewDiv(dAST, g)}, true
}

// lpbpHasTranscendental reports a function call depending on x.
func lpbpHasTranscendental(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if containsVariable(v, variable) && !(v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt")) {
				found = true
				return
			}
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
	walk(e)
	return found
}

// lpbpSymbolicPower reports a power of an x-dependent base whose exponent is not an integer literal.
func lpbpSymbolicPower(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, ok := evalNumericRationalConstant(v.Right); !ok || r == nil || !r.IsInt() {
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

// logPowerByParts is the matched shape.
type logPowerByParts struct {
	logKey string   // the log(G) node as written
	g      ast.Expr // G
	a      string   // L = a + log(G) after dividing the log's coefficient into R (b = 1)
	s      int64    // the power of L
	r      ast.Expr // the cofactor R (log-free)
}

// lpbpFlattenProduct splits e into numerator and denominator factors.
func lpbpFlattenProduct(e ast.Expr, num, den *[]ast.Expr) {
	switch v := e.(type) {
	case *ast.BinaryExpr:
		switch v.Op {
		case ast.BinaryMul:
			lpbpFlattenProduct(v.Left, num, den)
			lpbpFlattenProduct(v.Right, num, den)
			return
		case ast.BinaryDiv:
			lpbpFlattenProduct(v.Left, num, den)
			lpbpFlattenProduct(v.Right, den, num)
			return
		}
	case *ast.UnaryExpr:
		if v.Op == ast.UnaryMinus {
			*num = append(*num, itsNum(-1))
			lpbpFlattenProduct(v.Expr, num, den)
			return
		}
	}
	*num = append(*num, e)
}

// lpbpIsLogCall reports a log/ln call depending on the variable.
func lpbpIsLogCall(e ast.Expr, variable string) (*ast.CallExpr, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || c.Callee == nil || len(c.Args) != 1 || !containsVariable(c.Args[0], variable) {
		return nil, false
	}
	if !strings.EqualFold(c.Callee.Name, "log") && !strings.EqualFold(c.Callee.Name, "ln") {
		return nil, false
	}
	return c, true
}

// lpbpAffineInLog reads base as a + b*log(G) (any arrangement of the sum, one log call) and returns the
// log call, a and b as text; ok=false otherwise.
func lpbpAffineInLog(base ast.Expr, variable string) (logCall *ast.CallExpr, a, b string, ok bool) {
	var calls []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if c, isLog := lpbpIsLogCall(n, variable); isLog {
			calls = append(calls, c)
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			for _, x := range v.Args {
				walk(x)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(base)
	if len(calls) == 0 {
		return nil, "", "", false
	}
	key := strings.TrimSpace(formatExpr(calls[0]))
	for _, c := range calls[1:] {
		if strings.TrimSpace(formatExpr(c)) != key {
			return nil, "", "", false
		}
	}
	sym := freshVariableName("LG", base)
	withL := ddReplace(base, key, ast.NewVar(sym))
	if containsVariable(withL, variable) || lpbpHasTranscendental(withL, variable) {
		return nil, "", "", false
	}
	coeffs, okC := polyCoefficientsInSymbol(withL, sym, 1)
	if !okC || radicalStringIsZero(coeffs[1]) {
		return nil, "", "", false
	}
	return calls[0], coeffs[0], coeffs[1], true
}

// matchLogPowerByParts reads R * (a + b*log(G))^s, with R free of the logarithm.
func matchLogPowerByParts(parsed ast.Expr, variable string) (*logPowerByParts, bool) {
	var num, den []ast.Expr
	lpbpFlattenProduct(parsed, &num, &den)
	var rNum []ast.Expr
	var logFactor ast.Expr
	for _, f := range num {
		if lpbpIsLogCallOrPowerThereof(f, variable) {
			if logFactor != nil {
				return nil, false
			}
			logFactor = f
			continue
		}
		if lpbpMentionsLog(f, variable) {
			return nil, false
		}
		rNum = append(rNum, f)
	}
	for _, f := range den {
		if lpbpMentionsLog(f, variable) {
			return nil, false
		}
	}
	if logFactor == nil {
		return nil, false
	}
	base, s := logFactor, int64(1)
	if pow, isPow := logFactor.(*ast.BinaryExpr); isPow && pow.Op == ast.BinaryPow {
		r, okR := evalNumericRationalConstant(pow.Right)
		if !okR || r == nil || !r.IsInt() || r.Sign() <= 0 || r.Num().Int64() > 8 {
			return nil, false
		}
		base, s = pow.Left, r.Num().Int64()
	}
	logCall, aText, bText, ok := lpbpAffineInLog(base, variable)
	if !ok {
		return nil, false
	}
	g := logCall.Args[0]
	if !lpbpSymbolicPower(g, variable) {
		return nil, false // a rational G is the core's
	}
	// R = (product of the log-free numerator factors) * b^s / (product of the denominator factors);
	// L = a/b + log(G).
	var r ast.Expr = itsNum(1)
	for _, f := range rNum {
		r = ast.NewMul(r, f)
	}
	if !radicalStringIsZero("(" + bText + ") - 1") {
		bAST, err := parseStandaloneExpr(bText)
		if err != nil || bAST == nil {
			return nil, false
		}
		r = ast.NewMul(r, ast.NewPower(bAST, itsNum(s)))
	}
	for _, f := range den {
		r = ast.NewDiv(r, f)
	}
	a := "0"
	if !radicalStringIsZero(aText) {
		aAST, err := parseStandaloneExpr("(" + aText + ")/(" + bText + ")")
		if err != nil || aAST == nil {
			return nil, false
		}
		if tidy, okT := itsTidy(aAST, variable, nil); okT {
			a = tidy
		} else {
			a = strings.TrimSpace(formatExpr(aAST))
		}
	}
	return &logPowerByParts{
		logKey: strings.TrimSpace(formatExpr(logCall)), g: g, a: a, s: s, r: r,
	}, true
}

// lpbpIsLogCallOrPowerThereof reports log(G), (a + b*log(G)) or a positive integer power of either.
func lpbpIsLogCallOrPowerThereof(f ast.Expr, variable string) bool {
	if !lpbpMentionsLog(f, variable) {
		return false
	}
	if pow, isPow := f.(*ast.BinaryExpr); isPow && pow.Op == ast.BinaryPow {
		f = pow.Left
	}
	_, _, _, ok := lpbpAffineInLog(f, variable)
	return ok
}

// lpbpMentionsLog reports a log call of the variable anywhere in f.
func lpbpMentionsLog(f ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		if _, ok := lpbpIsLogCall(n, variable); ok {
			found = true
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			for _, x := range v.Args {
				walk(x)
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		}
	}
	walk(f)
	return found
}

// logPowerByPartsPreCoreOutcome is the pre-core route of integrateExprPipeline.
func logPowerByPartsPreCoreOutcome(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	shape, ok := matchLogPowerByParts(parsed, variable)
	if !ok {
		return nil, false
	}
	// Chebyshev's elementary binomial weight: V is exact and the tail a 2F1, so the nested remainder request below (minutes
	// in the hyperexponential core on the symbolic-exponent tail) is skipped (integrate_maxima_b21_log_chebyshev.go).
	if !opts.nestedWork {
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if cheb, okC := logChebyshevFallbackOutcome(expr, variable, nil, opts, user); okC {
			return cheb, true
		}
	}
	lpbpDebugf("log-power-by-parts: matched %q: R = %s, L = %s + %s, s = %d", expr, formatExpr(shape.r), shape.a, shape.logKey, shape.s)
	dlogTerms, ok := lpbpLogDerivative(shape.g, variable)
	if !ok || len(dlogTerms) == 0 {
		lpbpDebugf("log-power-by-parts: no logarithmic derivative for G of %q", expr)
		return nil, false
	}
	params := extractSymbolicParams(parsed, variable)
	// The sub-integrals are rational functions (or the same shape one power down); their own
	// heuristic verification is not asked for (opts.Verify off), since only the check of the assembled
	// answer against the ORIGINAL integrand decides, and that verification spent minutes instantiating
	// ten parameters on (g+h*x)^3*(a+b*log(c*(d*(e+f*x)^p)^q))^2.
	//
	// They are NESTED requests (nestedWork) that share the request's deadline and work budget: the
	// post-failure rescues that honour the flag (trig by parts, the inverse-trig substitution, the
	// conjugate split, ...) do not fire inside a remainder. As plain full requests, the remainder
	// log(c*(a+b*x^2)^p)^2/(a+b*x^2) of the RUBI-unintegrable log(c*(a+b*x^2)^p)^3/x^2 (RUBI 3.3) went
	// through the inverse-trig substitution, three nested trig-by-parts/inverse-trig-IBP rounds and the
	// tan-square substitution into a field build, twelve pipeline levels and 25 minutes where the base
	// declined in a second; the by-parts recursion itself (one power down per level) is unchanged.
	sub := func(text string) (string, error) {
		innerOpts := &IntegrateOptions{
			Params:          append([]string(nil), params...),
			AllowSplit:      true,
			AllowHeuristics: true,
			Verify:          false,
			DisplayMode:     AlgebraicLogDisplayExplicit,
			TimeLimit:       opts.TimeLimit,
			nestedWork:      true,
		}
		if adjust := inheritRequestLimits(opts); adjust != nil {
			adjust(innerOpts)
		}
		out, err := IntegrateExpr(text, variable, innerOpts)
		if err != nil {
			return "", err
		}
		if out == nil || outcomeHasNoAntiderivative(out) {
			return "", fmt.Errorf("no antiderivative")
		}
		return normalizeRedundantSymbolParens(normalizeKeptPatternResult(out.Formatted)), nil
	}
	// V = int R.
	rText := strings.TrimSpace(formatExpr(shape.r))
	v, err := sub(rText)
	if err != nil || strings.TrimSpace(v) == "" || isNonElementaryOutputString(v) || strings.Contains(v, UndecidedIntegralText) || answerHasRootSum(v) {
		lpbpDebugf("log-power-by-parts: V = int %s declined (%v, %q)", rText, err, v)
		return nil, false
	}
	vAST, perrs := parser.Parse(v)
	if len(perrs) > 0 || vAST == nil {
		lpbpDebugf("log-power-by-parts: V did not parse: %q", v)
		return nil, false
	}
	lText := "(" + shape.a + " + " + shape.logKey + ")"
	if radicalStringIsZero(shape.a) {
		lText = shape.logKey
	}
	// The remainder s * V * L' * L^(s-1), with L' = dlog(G) (b = 1), one pole term at a time.
	var remAST ast.Expr
	var remTexts []string
	for _, term := range dlogTerms {
		remainder := ast.NewMul(ast.NewMul(itsNum(shape.s), vAST), term)
		remText := "(" + strings.TrimSpace(formatExpr(remainder)) + ")"
		if shape.s > 1 {
			remText += "*" + lText + "^" + fmt.Sprint(shape.s-1)
		}
		remTexts = append(remTexts, remText)
		remInt, err := sub(remText)
		if err != nil || strings.TrimSpace(remInt) == "" || isNonElementaryOutputString(remInt) || strings.Contains(remInt, UndecidedIntegralText) {
			lpbpDebugf("log-power-by-parts: remainder int %s declined (%v, %q)", remText, err, remInt)
			return nil, false
		}
		// A root sum over a quadratic is the sum of its two terms at the explicit roots (the same sum whichever
		// root the square root names), which parses: (d+e*x^2)*acosh(a*x)*log(c*x^n), whose remainder
		// int V*n/x closes with Sigma_{z: 81*a^6*z^2 + ... = 0} (RUBI 3.1.5, Ferratica-qbjtu).
		if answerHasRootSum(remInt) {
			if explicit, okE := expandQuadraticRootSums(remInt); okE {
				remInt = explicit
			}
		}
		termAST, perrs := parser.Parse(remInt)
		if len(perrs) > 0 || termAST == nil {
			lpbpDebugf("log-power-by-parts: the remainder's antiderivative did not parse: %q (%v)", remInt, perrs)
			return nil, false
		}
		if remAST == nil {
			remAST = termAST
		} else {
			remAST = ast.NewAdd(remAST, termAST)
		}
	}
	remText := strings.Join(remTexts, " + ")
	lAST, perrs := parser.Parse(lText)
	if len(perrs) > 0 || lAST == nil {
		return nil, false
	}
	var lPow ast.Expr = lAST
	if shape.s > 1 {
		lPow = ast.NewPower(lAST, itsNum(shape.s))
	}
	answerAST := ast.NewSub(ast.NewMul(vAST, lPow), remAST)
	answer := ""
	answer = normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(rewriteNeutralElements(answerAST))))
	if answer == "" || containsExposedInternalVar(answer, variable) {
		lpbpDebugf("log-power-by-parts: candidate exposes an internal variable: %q", answer)
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		lpbpDebugf("log-power-by-parts: candidate not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	var structured *StructuredTracer
	if opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	reason := fmt.Sprintf("Integration by parts with L = %s: int R*L^%d = V*L^%d - %d*int V*L'*L^%d, V = int R = %s, "+
		"L' = dlog(G) = %s read off the product structure of G (the same rational function on every branch of the logarithm, "+
		"Corless-Jeffrey 1996 eq. (5)); the remainder was integrated by the pipeline one pole at a time; certified by branch-aware complex AD against the original integrand.",
		lText, shape.s, shape.s, shape.s, shape.s-1, v, formatExpr(lpbpSum(dlogTerms)))
	tracePushBoth(structured, user, "Logarithm Power by Parts")
	traceAddStepBoth(structured, user, "By parts", "V = int R, then the remainder:", remText)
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
			Method:       "log-power-by-parts",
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

// lpbpDebugf prints the route's decline reasons under BL_PREEXACT_DECISIONS, as the other routes do.
func lpbpDebugf(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, format+"\n", args...)
	}
}

// lpbpSum adds the terms.
func lpbpSum(terms []ast.Expr) ast.Expr {
	var out ast.Expr
	for _, t := range terms {
		if out == nil {
			out = t
		} else {
			out = ast.NewAdd(out, t)
		}
	}
	if out == nil {
		return itsNum(0)
	}
	return out
}
