package polynomial

// Trig functions of IMAGINARY multiples of a logarithm (Ferratica-3pgle, RUBI 4.7.5):
//
//	tan(a+i*log(x)),   x^2*cot(a+i*log(x))^2,   1/sin(a-2*i*log(c*x))^(3/2),   sec(a+2*log(c*x^(i/2)))^3.
//
// The field builder declines them ("dependent tangent is algebraic but not rational over the current
// generators: with sqrt(-1) in the field ...") and the pipeline answers Undecided.
//
// THEOREM. Let theta(x) have theta' = i*q/x with q a nonzero rational, and w = exp(i*theta). Then
// D(w) = i*theta'*w = -(q/x)*w, so K = w*x^q has D(K) = K*(-q/x + q/x) = 0: K is LOCALLY CONSTANT, and
// w = K*x^(-q) as values wherever x^q is defined (principal power; x^q x^(-q) = 1). Euler's formula
// (NIST Handbook 4.14.1-4.14.2) gives each circular function of theta as a rational function of w:
//
//	sin = (w - 1/w)/(2i),  cos = (w + 1/w)/2,  tan = (w - 1/w)/(i (w + 1/w)),  cot = i (w + 1/w)/(w - 1/w),
//	sec = 2/(w + 1/w),     csc = 2i/(w - 1/w),
//
// identities of VALUES, so a radical of a trig function becomes a radical of the same value. With K
// replaced by a fresh constant symbol, the integrand is a function F(x, K) free of trig; if H(x, K) is
// an antiderivative in x for constant K, then d/dx H(x, K(x)) = H_x + H_K K' = F, since K' = 0. So
// int f dx = H(x, exp(i*theta)*x^q). When theta = alpha + i*q*log(x) with alpha free of x, K is exactly
// exp(i*alpha) (exp(-q log x) x^q = 1 for the principal log and power), which is what is printed.
//
// GENERALIZATION: ANY SQUARE ROOT OF -1 (Ferratica-o8us8.2, RUBI 4.7.5
// x^m*sin(a+log(c*x^n)*sqrt(-(1+m)^2/n^2)), cos(a+log(c*x^n)*sqrt((-1)/n^2))). Let theta' = beta/x with
// beta a nonzero constant and beta^2 = -r^2 for an r in Q(params), and put iota := r/beta. Then
// iota^2 = r^2/beta^2 = r^2/(-r^2) = -1 as VALUES, so iota is +i or -i at each point (which one depends on
// the branch of the radicals in beta at that point), and iota is never undefined because beta != 0.
// NIST Handbook 4.14.1-4.14.2 are invariant under i -> -i: (e^(-iz) - e^(iz))/(-2i) = (e^(iz) - e^(-iz))/(2i)
// and (e^(-iz) + e^(iz))/2 = (e^(iz) + e^(-iz))/2. So for EITHER square root iota of -1,
//
//	sin z = (e^(iota z) - e^(-iota z))/(2 iota),   cos z = (e^(iota z) + e^(-iota z))/2,
//
// and the forms of tan, cot, sec, csc above hold with iota in place of i (NIST 4.14.4-4.14.7). With
// w = exp(iota*theta), D(w) = iota*theta'*w = (iota*beta/x)*w = (r/x)*w, so K = w*x^(-r) has D(K) = 0: the
// THEOREM above with iota for i and q = -r in Q(params) for a rational q. The integrand becomes F(x, K, iota),
// free of trig, whose x-exponents are r times rationals, elements of Q(params) with NO radical: a resonant
// mode x^(-1) is decided by exact arithmetic there and integrates to log(x), with no zero test on a radical.
// iota enters the inner integrand only as a fresh constant symbol J (an antiderivative for every constant J
// is one for J = iota) and K as the fresh constant K; both are restored afterwards, iota as r/beta with the
// radicals exactly as written in the integrand, so iota is evaluated on the integrand's own branch at every
// point. When theta = alpha + gamma*log(u) with rho = iota*gamma in Q(params) (theta = a + s*log(c*x^n):
// rho = r/n), exp(iota*theta) = exp(iota*alpha)*u^rho by the principal power z^a = exp(a ln z)
// (NIST 4.2.26), so K = exp(iota*alpha)*u^rho*x^(-r), the factor u^rho*x^(-r) kept as written (Corless-
// Jeffrey, The Unwinding Number, Thm 1-5, pp.30-31). The premise beta^2 = -r^2 is decided EXACTLY
// (integrate_trig_imaginary_log_iota.go), never numerically; this kind is tried only for an argument the
// unit-i detection below declines.
//
// The detection of q is numeric (theta'*x evaluated at several points and parameter sets must be one
// imaginary rational with a small denominator); the answer is ACCEPTED only after the branch-aware
// complex-AD or both-sign numeric check against the ORIGINAL integrand, so a mis-detection declines.
// A POST-FAILURE fallback (integrateExprPipeline): only integrands with no formula reach it.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigImagLogArg is one distinct trig argument theta with theta' = i*q/x (unit kind), or theta' = beta/x
// with beta^2 = -r^2 exactly (iota kind, iota != nil).
type trigImagLogArg struct {
	theta ast.Expr
	text  string
	q     *big.Rat
	k     string   // fresh constant symbol K = exp(i*theta)*x^q (iota kind: exp(iota*theta)*x^(-r))
	alpha ast.Expr // non-nil when theta = alpha + i*q*log(x) exactly (then K = exp(i*alpha))
	iota  *trigIotaSlope
	j     string // iota kind: fresh constant symbol standing for iota = r/beta
}

// wExponent is the exponent of x in w = K*x^e: -q (unit kind) or r (iota kind).
func (a *trigImagLogArg) wExponent() ast.Expr {
	if a.iota != nil {
		return cloneExprAST(a.iota.r)
	}
	return ast.NewNumberLiteral(new(big.Rat).Neg(a.q))
}

// unit is the square root of -1 of the Euler forms: i, or the symbol J of the iota kind.
func (a *trigImagLogArg) unit() ast.Expr {
	if a.iota != nil {
		return &ast.Symbol{Name: a.j}
	}
	return trigEulerImaginaryUnit()
}

// trigImagLogQ returns q when theta'*x is the constant i*q (q rational, denominator <= 12), checked at
// several points and two parameter sets.
func trigImagLogQ(theta ast.Expr, variable string, params []string) (*big.Rat, bool) {
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(theta)), variable)
	if err != nil {
		return nil, false
	}
	deriv, err := parseStandaloneExpr(dText)
	if err != nil || deriv == nil {
		return nil, false
	}
	xs := []complex128{complex(0.73, 0.21), complex(1.37, -0.44), complex(0.41, 0.87), complex(2.2, 0.3)}
	sets := []map[string]complex128{{}, {}}
	for i, p := range params {
		sets[0][p] = complex(0.61+0.37*float64(i), 0.13)
		sets[1][p] = complex(-0.83+0.29*float64(i), -0.21)
	}
	var s0 complex128
	first := true
	for _, set := range sets {
		for _, x := range xs {
			env := map[string]complex128{variable: x}
			for k, v := range set {
				env[k] = v
			}
			v, err := cdEval(deriv, variable, env)
			if err != nil {
				return nil, false
			}
			s := v.v * x
			if first {
				s0, first = s, false
				continue
			}
			if cmplx.Abs(s-s0) > 1e-11*(1+cmplx.Abs(s0)) {
				return nil, false
			}
		}
	}
	if math.Abs(real(s0)) > 1e-11 || math.Abs(imag(s0)) < 1e-9 {
		return nil, false
	}
	im := imag(s0)
	for den := int64(1); den <= 12; den++ {
		num := math.Round(im * float64(den))
		if math.Abs(num/float64(den)-im) < 1e-11 && num != 0 {
			return big.NewRat(int64(num), den), true
		}
	}
	return nil, false
}

// trigImagLogAlpha returns alpha when theta - i*q*log(x) is free of x, theta having log(x) as its only
// x-dependence (checked by replacing log(x) with 0 and comparing numerically).
func trigImagLogAlpha(theta ast.Expr, q *big.Rat, variable string, params []string) ast.Expr {
	logX := ast.NewCall("log", ast.NewVariable(variable))
	var replace func(ast.Expr) ast.Expr
	replace = func(e ast.Expr) ast.Expr {
		if call, ok := e.(*ast.CallExpr); ok && sameExprKey(call, logX) {
			return ast.NewNumberLiteral(new(big.Rat))
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: replace(n.Left), Right: replace(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: replace(n.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = replace(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return cloneExprAST(e)
	}
	alpha := simplifyOutputAST(replace(theta), variable)
	if alpha == nil || containsVariable(alpha, variable) {
		return nil
	}
	qf, _ := q.Float64()
	env := map[string]complex128{variable: complex(1.3, 0.4)}
	for i, p := range params {
		env[p] = complex(0.7+0.31*float64(i), 0.17)
	}
	tv, err1 := cdEval(theta, variable, env)
	av, err2 := cdEval(alpha, variable, env)
	if err1 != nil || err2 != nil {
		return nil
	}
	if cmplx.Abs(tv.v-av.v-complex(0, qf)*cmplx.Log(env[variable])) > 1e-11*(1+cmplx.Abs(tv.v)) {
		return nil
	}
	return alpha
}

// trigImagLogTransform replaces every trig call by its Euler form in w = K*x^(-q); ok=false when a
// trig argument is not of the supported kind.
func trigImagLogTransform(e ast.Expr, variable string, args map[string]*trigImagLogArg) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && isCircularTrigName(strings.ToLower(n.Callee.Name)) &&
			containsVariable(n.Args[0], variable) {
			arg := args[strings.TrimSpace(formatExpr(n.Args[0]))]
			if arg == nil {
				return nil, false
			}
			return trigImagLogEuler(strings.ToLower(n.Callee.Name), arg, variable), true
		}
		out := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			t, ok := trigImagLogTransform(a, variable, args)
			if !ok {
				return nil, false
			}
			out[i] = t
		}
		return &ast.CallExpr{Callee: n.Callee, Args: out}, true
	case *ast.BinaryExpr:
		l, ok := trigImagLogTransform(n.Left, variable, args)
		if !ok {
			return nil, false
		}
		r, ok := trigImagLogTransform(n.Right, variable, args)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.UnaryExpr:
		inner, ok := trigImagLogTransform(n.Expr, variable, args)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	}
	return cloneExprAST(e), true
}

// trigImagLogEuler is the Euler form of name(theta) in w = K*x^(-q) (iota kind: w = K*x^r, iota for i).
func trigImagLogEuler(name string, arg *trigImagLogArg, variable string) ast.Expr {
	w := func() ast.Expr {
		return ast.NewMul(&ast.Symbol{Name: arg.k}, ast.NewPower(ast.NewVariable(variable), arg.wExponent()))
	}
	inv := func() ast.Expr { return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), w()) }
	i := arg.unit
	two := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(2, 1)) }
	minus := func() ast.Expr { return ast.NewSub(w(), inv()) }
	plus := func() ast.Expr { return ast.NewAdd(w(), inv()) }
	switch name {
	case "sin":
		return ast.NewDiv(minus(), ast.NewMul(two(), i()))
	case "cos":
		return ast.NewDiv(plus(), two())
	case "tan":
		return ast.NewDiv(minus(), ast.NewMul(i(), plus()))
	case "cot":
		return ast.NewDiv(ast.NewMul(i(), plus()), minus())
	case "sec":
		return ast.NewDiv(two(), plus())
	default: // csc
		return ast.NewDiv(ast.NewMul(two(), i()), minus())
	}
}

// trigImaginaryLogFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigImaginaryLogFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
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
	// Distinct trig arguments, each with theta' = i*q/x.
	args := map[string]*trigImagLogArg{}
	var order []string
	ok := true
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if !ok || e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && isCircularTrigName(strings.ToLower(n.Callee.Name)) &&
				containsVariable(n.Args[0], variable) {
				text := strings.TrimSpace(formatExpr(n.Args[0]))
				if args[text] == nil {
					q, qok := trigImagLogQ(n.Args[0], variable, params)
					if qok {
						args[text] = &trigImagLogArg{theta: n.Args[0], text: text, q: q}
					} else if slope, sok := trigIotaSlopeOf(n.Args[0], variable, params, parsed); sok {
						args[text] = &trigImagLogArg{theta: n.Args[0], text: text, iota: slope}
					} else {
						ok = false
						return
					}
					order = append(order, text)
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
	if !ok || len(order) == 0 {
		return nil, false
	}
	innerParams := append([]string(nil), params...)
	used := ast.Expr(parsed)
	hasIota := false
	for idx, text := range order {
		arg := args[text]
		arg.k = freshVariableName(fmt.Sprintf("K%d", idx+1), used)
		used = ast.NewMul(used, &ast.Symbol{Name: arg.k})
		innerParams = append(innerParams, arg.k)
		if arg.iota != nil {
			hasIota = true
			arg.j = freshVariableName(fmt.Sprintf("J%d", idx+1), used)
			used = ast.NewMul(used, &ast.Symbol{Name: arg.j})
			innerParams = append(innerParams, arg.j)
			continue
		}
		arg.alpha = trigImagLogAlpha(arg.theta, arg.q, variable, params)
	}
	transformed, ok := trigImagLogTransform(parsed, variable, args)
	if !ok {
		return nil, false
	}
	innerText := strings.TrimSpace(formatExpr(transformed))
	outcome, err := integrateInnerOutcome(innerText, variable, innerParams)
	if err != nil || outcome == nil {
		return nil, false
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) ||
		strings.Contains(strings.ToLower(formatted), "non-elementary") || strings.Contains(formatted, "Σ") {
		return nil, false
	}
	inner, perrs := parser.Parse(formatted)
	if len(perrs) > 0 || inner == nil {
		return nil, false
	}
	back := inner
	for _, text := range order {
		arg := args[text]
		var kExpr ast.Expr
		if arg.iota != nil {
			// K first (its printed form carries the symbol J), then J = iota = r/beta.
			back = substituteSymbolAST(back, arg.k, arg.iota.kExpr(arg.theta, arg.j, variable))
			back = substituteSymbolAST(back, arg.j, arg.iota.iotaExpr())
			continue
		}
		if arg.alpha != nil {
			kExpr = ast.NewCall("exp", ast.NewMul(trigEulerImaginaryUnit(), cloneExprAST(arg.alpha)))
		} else {
			kExpr = ast.NewMul(ast.NewCall("exp", ast.NewMul(trigEulerImaginaryUnit(), cloneExprAST(arg.theta))),
				ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(new(big.Rat).Set(arg.q))))
		}
		back = substituteSymbolAST(back, arg.k, kExpr)
	}
	raw := strings.TrimSpace(formatExpr(back))
	answer := raw
	if simplified := simplifyOutputAST(back, variable); simplified != nil {
		if text := strings.TrimSpace(formatExpr(simplified)); text != "" {
			answer = text
		}
	}
	candidates := []string{answer}
	if hasIota && raw != "" && raw != answer {
		// The output simplifier may rewrite the parameter radicals of iota = r/beta; the unsimplified
		// answer keeps them exactly as written.
		candidates = append(candidates, raw)
	}
	var ver *VerificationResult
	accepted := false
	for _, cand := range candidates {
		if cand == "" {
			continue
		}
		if v, ok := trigImagLogAccept(expr, cand, variable); ok {
			answer, ver, accepted = cand, v, true
			break
		}
	}
	if !accepted {
		return nil, false
	}
	reason := "Trig of an imaginary multiple of log(x): with theta' = i*q/x, w = exp(i*theta) = K*x^(-q) where " +
		"K = exp(i*theta)*x^q has zero derivative; the circular functions were written by Euler's formula " +
		"(NIST Handbook 4.14.1-4.14.2) as rational functions of w, the integrand integrated with K a constant, and " +
		"K restored; the answer was checked against the original integrand."
	if hasIota {
		reason = "Trig of a radical multiple of log(x): with theta' = beta/x and beta^2 = -r^2 decided exactly " +
			"(r in Q(params)), iota = r/beta is a square root of -1 on the integrand's own branch, and " +
			"w = exp(iota*theta) = K*x^r where K = exp(iota*theta)*x^(-r) has zero derivative; the circular " +
			"functions were written by Euler's formula (NIST Handbook 4.14.1-4.14.2, invariant under i -> -i) as " +
			"rational functions of w, the integrand integrated with K and iota constants, and both restored; " +
			"the answer was checked against the original integrand."
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Imaginary-Logarithm Trig")
	traceAddStepBoth(structured, user, "Method", "Wrote the trig functions of imaginary multiples of log(x) as rational functions of x.", innerText)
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
			Method:       "trig-imaginary-log-euler",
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

// trigImagLogAccept is the acceptance of the route: the branch-aware complex-AD certificate against the
// ORIGINAL integrand, or (for an answer without named special functions) a both-sign complex numeric Match.
func trigImagLogAccept(expr, answer, variable string) (*VerificationResult, bool) {
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if ver.Certifies() {
		return ver, true
	}
	if containsNamedSpecialFunction(answer) {
		return nil, false
	}
	if verifyRenderedAnswerNumeric(expr, answer, variable) != renderedMatch {
		return nil, false
	}
	return ver, true
}
