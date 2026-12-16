package polynomial

// Ratio substitution for a two-term radicand (Ferratica-m47he, RUBI Timofeev):
//
//	1/((1+x^(2*n))*sqrt((1+x^(2*n))^(1/n)-x^2)),   s = x^2/(1+x^(2*n))^(1/n),   int = arcsin-type in s.
//
// FAMILY. Chebyshev's binomial differential x^m*(a+b*x^n)^p dx becomes s^alpha*(1+s)^beta ds in the ratio
// s = b*x^n/a of the two terms of its binomial. The same holds for a radicand T1 + T2 whose terms are not
// monomials: with s = +-T2/T1 (the sign sigma taken out of s), an integrand f is in the family when
//
//	f = kappa * s^alpha * (1 + sigma*s)^beta * D(s),   alpha, beta rational,   D(kappa) = 0.
//
// The radical only PROPOSES s; alpha and beta are found from f itself, so the radical's own exponent, other
// powers of the terms and the factors of D(s) are all absorbed. Then, for H an antiderivative of
// h(u) = u^alpha*(1+sigma*u)^beta,
//
//	D(kappa*H(s)) = kappa*h(s)*D(s) = f
//
// (chain rule; Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2 for a constant kappa).
//
// THE UNIT. kappa = f/(D(s)*s^alpha*(1+sigma*s)^beta) is locally constant, not constant: sqrt(A-B) and
// sqrt(A)*sqrt(1-B/A) differ by exp(2*pi*i*w*K) with K the unwinding number (Corless-Jeffrey, The Unwinding
// Number, SIGSAM Bulletin 30(2) (1996), Theorem 5, p.31), which is +-1 on regions of the plane. The answer
// carries kappa as that quotient, so it is an antiderivative on every branch, not only where kappa takes one
// value.
//
// CERTIFICATE. alpha and beta are fitted numerically from the logarithmic derivative
// D(f/D(s))/(f/D(s)) = alpha*D(s)/s + beta*sigma*D(s)/(1+sigma*s) at sample points, then D(kappa) = 0 is
// PROVED: kappa is differentiated structurally (D(B^c) = c*B^c*D(B)/B for c free of x), every power with
// a non-integer exponent is replaced by an indeterminate, and the result must be the zero rational function.
// An identity of rational functions in indeterminates holds under every specialisation, so this is sound
// whatever relations the powers satisfy; a relation among them can only make the test miss, which declines.
// The assembled answer is then checked against the ORIGINAL integrand by the engine's verifiers and the
// independent refuter, like every post-failure candidate.
//
// SCOPE. Both terms of the radicand depend on x (a constant term gives s proportional to the other term,
// which the binomial routes own); alpha, beta rational with a small denominator; f built from sums, products,
// powers with x-free exponents and sqrt. The LAST route of integrateExprPipeline that produces an
// antiderivative (after the last-resort routes), for the outermost request only, so no earlier answer changes. Anything
// else is "not handled", never a verdict.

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

const (
	// rrsMaxRadicals bounds the radicals whose term ratios are tried.
	rrsMaxRadicals = 4
	// rrsMaxExponentDenominator bounds the denominators of alpha and beta read from the numeric fit.
	rrsMaxExponentDenominator = 24
	// rrsFitTolerance is the agreement required between the fitted exponents and a rational, and between
	// the fit and the further sample points.
	rrsFitTolerance = 1e-7
	// rrsMaxCertificateNodes bounds the size of D(kappa) handed to the exact zero test.
	rrsMaxCertificateNodes = 20000
)

// rrsCandidate is one proposed ratio s of the two terms of a radicand T1 + T2 = T1*(1 + sigma*s).
type rrsCandidate struct {
	s     ast.Expr
	sigma int
}

// rrsDerivative differentiates e structurally, keeping every power as a power: D(B^c) = c*B^c*D(B)/B for an
// exponent c free of x, D(sqrt(B)) = sqrt(B)*D(B)/(2*B). A nil result is zero. ok=false for anything else that
// depends on x (other functions, exponents in x).
func rrsDerivative(e ast.Expr, variable string) (ast.Expr, bool) {
	if e == nil {
		return nil, false
	}
	if !containsVariable(e, variable) {
		return nil, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return ast.NewNumberLiteral(big.NewRat(1, 1)), true
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus {
			return nil, false
		}
		d, ok := rrsDerivative(n.Expr, variable)
		if !ok || d == nil {
			return nil, ok
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: d}, true
	case *ast.CallExpr:
		if n.Callee == nil || !strings.EqualFold(n.Callee.Name, "sqrt") || len(n.Args) != 1 {
			return nil, false
		}
		return rrsPowerDerivative(e, n.Args[0], ast.NewNumberLiteral(big.NewRat(1, 2)), variable)
	case *ast.BinaryExpr:
		return rrsBinaryDerivative(n, variable)
	}
	return nil, false
}

// rrsPowerDerivative returns c*whole*D(base)/base for whole = base^c.
func rrsPowerDerivative(whole, base, c ast.Expr, variable string) (ast.Expr, bool) {
	d, ok := rrsDerivative(base, variable)
	if !ok || d == nil {
		return nil, ok
	}
	return ast.NewDiv(ast.NewMul(ast.NewMul(cloneExprAST(c), cloneExprAST(whole)), d), cloneExprAST(base)), true
}

func rrsBinaryDerivative(n *ast.BinaryExpr, variable string) (ast.Expr, bool) {
	if n.Op == ast.BinaryPow {
		if containsVariable(n.Right, variable) {
			return nil, false
		}
		return rrsPowerDerivative(n, n.Left, n.Right, variable)
	}
	dl, okL := rrsDerivative(n.Left, variable)
	dr, okR := rrsDerivative(n.Right, variable)
	if !okL || !okR {
		return nil, false
	}
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		switch {
		case dl == nil && dr == nil:
			return nil, true
		case dr == nil:
			return dl, true
		case dl == nil && n.Op == ast.BinaryAdd:
			return dr, true
		case dl == nil:
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: dr}, true
		}
		return &ast.BinaryExpr{Op: n.Op, Left: dl, Right: dr}, true
	case ast.BinaryMul:
		var out ast.Expr
		if dl != nil {
			out = ast.NewMul(dl, cloneExprAST(n.Right))
		}
		if dr != nil {
			term := ast.NewMul(cloneExprAST(n.Left), dr)
			if out == nil {
				out = term
			} else {
				out = ast.NewAdd(out, term)
			}
		}
		return out, true
	case ast.BinaryDiv:
		var out ast.Expr
		if dl != nil {
			out = ast.NewDiv(dl, cloneExprAST(n.Right))
		}
		if dr != nil {
			term := ast.NewDiv(ast.NewMul(cloneExprAST(n.Left), dr), ast.NewPower(cloneExprAST(n.Right), ast.NewNumberLiteral(big.NewRat(2, 1))))
			if out == nil {
				out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
			} else {
				out = ast.NewSub(out, term)
			}
		}
		return out, true
	}
	return nil, false
}

// rrsCandidates lists the term ratios of the two-term radicands of e, both terms depending on x: for each
// radicand the ratio over the longer term first (x^2/(1+x^(2*n))^(1/n)), then its reciprocal.
func rrsCandidates(e ast.Expr, variable string) []rrsCandidate {
	var out []rrsCandidate
	seen := map[string]bool{}
	radicals := 0
	var walk func(x ast.Expr)
	walk = func(x ast.Expr) {
		if x == nil || radicals >= rrsMaxRadicals || !containsVariable(x, variable) {
			return
		}
		if base, _, ok := radicalPowerFactor(x, variable); ok {
			if terms := flattenSignedAddTerms(base); len(terms) == 2 &&
				containsVariable(terms[0], variable) && containsVariable(terms[1], variable) {
				b0, s0 := stripLeadingSign(terms[0])
				b1, s1 := stripLeadingSign(terms[1])
				if len(formatExpr(b0)) > len(formatExpr(b1)) {
					b0, b1 = b1, b0
				}
				key := strings.TrimSpace(formatExpr(b0)) + " / " + strings.TrimSpace(formatExpr(b1))
				if !seen[key] {
					seen[key] = true
					radicals++
					out = append(out,
						rrsCandidate{s: ast.NewDiv(cloneExprAST(b0), cloneExprAST(b1)), sigma: s0 * s1},
						rrsCandidate{s: ast.NewDiv(cloneExprAST(b1), cloneExprAST(b0)), sigma: s0 * s1})
				}
			}
		}
		switch n := x.(type) {
		case *ast.CallExpr:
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
	walk(e)
	return out
}

// rrsOnePlusSigma returns 1 + sigma*s.
func rrsOnePlusSigma(s ast.Expr, sigma int) ast.Expr {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	if sigma < 0 {
		return ast.NewSub(one, cloneExprAST(s))
	}
	return ast.NewAdd(one, cloneExprAST(s))
}

// rrsNearRational reads a complex sample as a rational with a small denominator.
func rrsNearRational(z complex128) (*big.Rat, bool) {
	if cmplx.IsNaN(z) || cmplx.IsInf(z) || math.Abs(imag(z)) > rrsFitTolerance {
		return nil, false
	}
	x := real(z)
	for d := int64(1); d <= rrsMaxExponentDenominator; d++ {
		n := math.Round(x * float64(d))
		if math.Abs(x-n/float64(d)) <= rrsFitTolerance && math.Abs(n) < 1e6 {
			return big.NewRat(int64(n), d), true
		}
	}
	return nil, false
}

// rrsFitSamples and rrsFitParameterSeeds are the sample points of the numeric fit: two points determine
// (alpha, beta) and the others, under two parameter bindings, must agree with them.
var (
	rrsFitSamples        = []complex128{complex(0.61, 0.23), complex(0.37, -0.41), complex(1.43, 0.31), complex(-0.52, 0.67)}
	rrsFitParameterSeeds = []float64{1.17, 0.83}
)

// rrsFitExponents finds rational alpha, beta with D(rho)/rho = alpha*D(s)/s + beta*sigma*D(s)/(1+sigma*s)
// at every sample, for rho = f/D(s). It is a numeric prescreen: the caller proves the identity.
func rrsFitExponents(rho, s ast.Expr, sigma int, variable string, symbols []string) (alpha, beta *big.Rat, ok bool) {
	for _, seed := range rrsFitParameterSeeds {
		env := map[string]complex128{}
		for i, name := range symbols {
			env[name] = complex(seed+0.37*float64(i), 0)
		}
		var l, a, b []complex128
		for _, x := range rrsFitSamples {
			env[variable] = x
			env[strings.ToLower(variable)] = x
			rv, errR := cdEval(rho, variable, env)
			sv, errS := cdEval(s, variable, env)
			if errR != nil || errS != nil || rv.v == 0 || sv.v == 0 {
				return nil, nil, false
			}
			onePlus := 1 + complex(float64(sigma), 0)*sv.v
			if onePlus == 0 {
				return nil, nil, false
			}
			l = append(l, rv.d/rv.v)
			a = append(a, sv.d/sv.v)
			b = append(b, complex(float64(sigma), 0)*sv.d/onePlus)
		}
		det := a[0]*b[1] - a[1]*b[0]
		if cmplx.Abs(det) < 1e-9*(cmplx.Abs(a[0]*b[1])+cmplx.Abs(a[1]*b[0])) || cmplx.IsNaN(det) {
			return nil, nil, false
		}
		al, okA := rrsNearRational((l[0]*b[1] - l[1]*b[0]) / det)
		be, okB := rrsNearRational((a[0]*l[1] - a[1]*l[0]) / det)
		if !okA || !okB {
			return nil, nil, false
		}
		if alpha != nil && (al.Cmp(alpha) != 0 || be.Cmp(beta) != 0) {
			return nil, nil, false
		}
		alpha, beta = al, be
		af, _ := alpha.Float64()
		bf, _ := beta.Float64()
		for i := 2; i < len(l); i++ {
			fit := complex(af, 0)*a[i] + complex(bf, 0)*b[i]
			if gap := cmplx.Abs(l[i] - fit); math.IsNaN(gap) || gap > rrsFitTolerance*(1+cmplx.Abs(l[i])) {
				return nil, nil, false
			}
		}
	}
	return alpha, beta, alpha != nil
}

// rrsAtomize replaces every function call and every power with a non-integer exponent by an indeterminate,
// the same one for the same text, leaving a rational expression in symbols.
func rrsAtomize(e ast.Expr, atoms map[string]string, taken map[string]bool) ast.Expr {
	atom := func() ast.Expr {
		key := strings.TrimSpace(formatExpr(e))
		name, ok := atoms[key]
		if !ok {
			for i := len(atoms); ; i++ {
				name = fmt.Sprintf("rrsatom%d", i)
				if !taken[name] {
					break
				}
			}
			taken[name] = true
			atoms[key] = name
		}
		return ast.NewVar(name)
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		return atom()
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			lit, ok := extractSimpleRationalLiteral(n.Right)
			if !ok || lit == nil || !lit.IsInt() {
				return atom()
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: rrsAtomize(n.Left, atoms, taken), Right: rrsAtomize(n.Right, atoms, taken)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: rrsAtomize(n.Expr, atoms, taken)}
	}
	return cloneExprAST(e)
}

// rrsProvablyConstant proves D(kappa) = 0: the structural derivative, with its non-integer powers as
// indeterminates, is the zero rational function.
func rrsProvablyConstant(kappa ast.Expr, variable string) bool {
	d, ok := rrsDerivative(kappa, variable)
	if !ok {
		return false
	}
	if d == nil {
		return true
	}
	if astNodeCount(d) > rrsMaxCertificateNodes {
		return false
	}
	taken := map[string]bool{}
	collectSymbolNames(d, taken)
	rational := rrsAtomize(d, map[string]string{}, taken)
	return radicalStringIsZero(strings.TrimSpace(formatExpr(rational)))
}

// rrsPower writes base^r, omitting the factor for r = 0 (nil) and the exponent for r = 1.
func rrsPower(base ast.Expr, r *big.Rat) ast.Expr {
	switch {
	case r.Sign() == 0:
		return nil
	case r.Cmp(big.NewRat(1, 1)) == 0:
		return base
	}
	return ast.NewPower(base, ast.NewNumberLiteral(new(big.Rat).Set(r)))
}

// rrsProduct multiplies the non-nil factors, 1 for none.
func rrsProduct(factors ...ast.Expr) ast.Expr {
	var out ast.Expr
	for _, f := range factors {
		if f == nil {
			continue
		}
		if out == nil {
			out = f
		} else {
			out = ast.NewMul(out, f)
		}
	}
	if out == nil {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	return out
}

// rrsPlan is an accepted decomposition f = kappa*h(s)*D(s).
type rrsPlan struct {
	s, kappa    ast.Expr
	sigma       int
	alpha, beta *big.Rat
}

// rrsFindPlan returns the first candidate ratio for which f = kappa*s^alpha*(1+sigma*s)^beta*D(s) with
// D(kappa) = 0 proved.
func rrsFindPlan(f ast.Expr, variable string) (*rrsPlan, bool) {
	if _, ok := rrsDerivative(f, variable); !ok {
		return nil, false
	}
	names := map[string]bool{}
	collectSymbolNames(f, names)
	var symbols []string
	for name := range names {
		if lower := strings.ToLower(name); lower != "e" && lower != "pi" && lower != "i" && name != variable {
			symbols = append(symbols, name)
		}
	}
	sort.Strings(symbols)
	for _, c := range rrsCandidates(f, variable) {
		ds, ok := rrsDerivative(c.s, variable)
		if !ok || ds == nil {
			continue
		}
		rho := ast.NewDiv(cloneExprAST(f), ds)
		alpha, beta, ok := rrsFitExponents(rho, c.s, c.sigma, variable, symbols)
		if !ok {
			continue
		}
		h := rrsProduct(rrsPower(cloneExprAST(c.s), alpha), rrsPower(rrsOnePlusSigma(c.s, c.sigma), beta))
		kappa := ast.NewDiv(cloneExprAST(f), ast.NewMul(cloneExprAST(ds), h))
		if !rrsProvablyConstant(kappa, variable) {
			continue
		}
		return &rrsPlan{s: c.s, kappa: kappa, sigma: c.sigma, alpha: alpha, beta: beta}, true
	}
	return nil, false
}

// radicandRatioSubstitutionFallbackOutcome is the last-resort route of integrateExprPipeline.
func radicandRatioSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	// Outermost request only: inside another route's image a new answer could change that route's result.
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	plan, ok := rrsFindPlan(parsed, variable)
	if !ok {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	uVar := freshVariableName("u", parsed)
	u := ast.NewVar(uVar)
	hText := strings.TrimSpace(formatExpr(rrsProduct(rrsPower(u, plan.alpha), rrsPower(rrsOnePlusSigma(u, plan.sigma), plan.beta))))
	sText := strings.TrimSpace(formatExpr(plan.s))
	hAns, okH := ddInnerAnswer(hText, uVar, params, opts)
	if !okH {
		return nil, false
	}
	// A proved non-elementary verdict stays the outcome unless the answer is elementary (as in derivative divides).
	if outcomeProvesNonElementary(failed) && containsNamedSpecialFunction(hAns) {
		return nil, false
	}
	parsedH, perrs := parser.Parse(hAns)
	if len(perrs) > 0 || parsedH == nil {
		return nil, false
	}
	back := substituteSymbolAST(parsedH, uVar, cloneExprAST(plan.s))
	answer := strings.TrimSpace(formatExpr(ast.NewMul(cloneExprAST(plan.kappa), back)))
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
	if refuted, detail := preExactIndependentRefutationLimits(expr, answer, variable, params, preExactVetoLimits); refuted {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "radicand-ratio substitution refuted on %q with s = %s: %s\n", expr, sText, detail)
		}
		return nil, false
	}
	reason := fmt.Sprintf("Radicand-ratio substitution: with s = %s, the ratio of the two terms of a radicand, the integrand is "+
		"kappa*h(s)*s' for h(u) = %s and kappa = f/(h(s)*s') with D(kappa) = 0 proved as an identity of rational functions "+
		"(kappa is locally constant: Corless-Jeffrey 1996, Theorem 5), so int f dx = kappa*H(s) for H an antiderivative of h "+
		"(chain rule, Bronstein, Symbolic Integration I, Lemma 3.2.2); the answer was checked against the original integrand.",
		sText, hText)
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Radicand-Ratio Substitution")
	traceAddStepBoth(structured, user, "Method", "Substituted s = "+sText+", the ratio of the two terms of a radicand.", hText)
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
			Method:       "radicand-ratio-substitution",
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
