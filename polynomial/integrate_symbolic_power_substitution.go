package polynomial

// The substitution U = x^n for a symbolic (or non-integer rational) n: post-failure route (RUBI batch 24,
// 4.6 (e*x)^(-1+2*n)*(a+b*csc(c+d*x^n))^k).
//
// CLASS. f = P(x) * F(x^n), where P is a product of powers (k*x)^q of the variable (k free of x, q free of x)
// with total exponent Q, F depends on x only through x^n (one power x^n, n free of x and not an integer),
// and Q + 1 = j*n for an integer j >= 0 (j = 0: the prefactor is 1/x, x^(-1) dx = dU/(n U)).
// A radical factor whose radicand is a sum of monomials in x with two exponents, sqrt(a/x^3+b*x^n), is
// first rewritten x^(-3/2) * sqrt(a+b*x^(n+3)) up to a locally constant unit that stays in P
// (integrate_symbolic_power_radicand.go, Ferratica-jfumo).
//
// MATHEMATICS. With U = x^n, dU = n x^(n-1) dx (chain rule, Bronstein, Symbolic Integration I, Lemma 3.2.2),
// and x^(j n - 1) = U^(j-1) x^(n-1) (for j = 0 as well: x^(-1) = U^(-1) x^(n-1)), so
//
//	f dx = kappa * U^(j-1) F(U) dU / n,   kappa = P / x^Q,
//
// where kappa = prod (k x)^q / x^q has zero logarithmic derivative, i.e. is a locally constant unit
// (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1-5, pp.30-31). An
// antiderivative H of h(U) = U^(j-1) F(U) (a nested request) gives int f dx = P/(n x^(n-1) (x^n)^(j-1)) *
// H(x^n), the prefactor written exactly as kappa/n. The derivative-divides route cannot see this when n is
// symbolic: (e*x)^(2n-1)/x^(n-1) does not simplify to e^(2n-1) x^n for it.
//
// SEVERAL POWERS. F may contain x^(k*n) for several integers k (a trinomial a+b*x^n+c*x^(2*n)): the
// powers are first written over the generator of their exponent lattice, x^(2*n) = (x^n)^2
// (power_exponent_lattice.go), and the class is unchanged otherwise.
//
// NO POWER LEFT. When the rewritten radicals move a power of x into P and the total exponent Q is 0,
// f = kappa * F with kappa = P a locally constant unit and no substitution is needed: int f dx =
// P * int F dx, F integrated by a nested request (RUBI 1.2.4 x^(3/2*(-1+n))/(a*x^(-1+n)+b*x^n+
// c*x^(1+n))^(3/2) = kappa/(a+b*x+c*x^2)^(3/2)).
//
// ACCEPTANCE. Like derivative-divides: a both-sign complex numeric Match of the rendered answer, or the
// branch-aware complex-AD certificate, against the ORIGINAL integrand. A decline is "not handled", never a
// verdict.

import (
	"fmt"
	"math/big"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// spsMaxJ bounds the integer j of Q + 1 = j*n.
const spsMaxJ = 6

var symbolicPowerSubstitutionFuncName string

func init() {
	symbolicPowerSubstitutionFuncName = runtime.FuncForPC(reflect.ValueOf(symbolicPowerSubstitutionFallbackOutcome).Pointer()).Name()
}

// spsPlan is the decomposition f = P * F(x^n).
type spsPlan struct {
	prefactor ast.Expr // P, the product of the powers of the (scaled) variable
	powerNode ast.Expr // the node x^n as written
	n         expForm
	j         int
	image     ast.Expr // F(U)
	uName     string
	// direct: Q = 0 after a radicand rewrite, so f = P * image with P a locally constant unit and
	// image is integrated in the variable itself (uName), with no substitution.
	direct bool
}

// spsPrefactorExp reads a factor (k*x)^q, x^q, k*x or x as its exponent q; ok=false for any other factor.
func spsPrefactorExp(f ast.Expr, variable string) (expForm, bool) {
	if trigChartIsScaledVariable(f, variable) {
		return newExpForm(big.NewRat(1, 1)), true
	}
	pow, ok := f.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow || exprDependsOnVariable(pow.Right, variable) || !trigChartIsScaledVariable(pow.Left, variable) {
		return expForm{}, false
	}
	return parseExpForm(pow.Right)
}

// spsPowers collects the nodes x^p (p free of x) of e by printed exponent.
func spsPowers(e ast.Expr, variable string, out map[string]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if s, ok := n.Left.(*ast.Symbol); ok && s.Name == variable && !exprDependsOnVariable(n.Right, variable) {
				out[strings.TrimSpace(formatExpr(n.Right))] = n
				return
			}
		}
		spsPowers(n.Left, variable, out)
		spsPowers(n.Right, variable, out)
	case *ast.UnaryExpr:
		spsPowers(n.Expr, variable, out)
	case *ast.CallExpr:
		for _, a := range n.Args {
			spsPowers(a, variable, out)
		}
	}
}

// spsExtra seeds the prefactor with factors that are not powers of the variable, and their exponent:
// the radicals rewritten by integrate_symbolic_power_radicand.go.
type spsExtra struct {
	pre, preDen []ast.Expr
	q           expForm
}

// spsDecompose finds the plan, or ok=false: first as written, then with radicands that are sums of
// monomials in x rewritten as x^(e0) * S' (integrate_symbolic_power_radicand.go, Ferratica-jfumo).
func spsDecompose(parsed ast.Expr, variable string) (*spsPlan, bool) {
	nums, dens, sign := collectMulFactors(parsed)
	if plan, ok := spsDecomposeFactors(nums, dens, sign, parsed, variable, spsExtra{q: newExpForm(nil)}); ok {
		return plan, true
	}
	return spsDecomposeRadicands(nums, dens, sign, parsed, variable)
}

// spsDecomposeFactors decomposes the factor lists of parsed, with the prefactor seeded by extra.
func spsDecomposeFactors(nums, dens []ast.Expr, sign int, parsed ast.Expr, variable string, extra spsExtra) (*spsPlan, bool) {
	q := extra.q.clone()
	pre := append([]ast.Expr{}, extra.pre...)
	preDen := append([]ast.Expr{}, extra.preDen...)
	var rest, restDen []ast.Expr
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			if exprDependsOnVariable(f, variable) {
				if e, ok := spsPrefactorExp(f, variable); ok {
					if side == 0 {
						q, pre = q.plus(e), append(pre, f)
					} else {
						q, preDen = q.plus(e.neg()), append(preDen, f)
					}
					continue
				}
			}
			if side == 0 {
				rest = append(rest, f)
			} else {
				restDen = append(restDen, f)
			}
		}
	}
	// A prefactor is a power of the (scaled) variable, or a rewritten radical that moved a power of x
	// into it; the radical alone with nothing moved (q unchanged) is not one, so the class is unchanged
	// for integrands like 1/sqrt(1+x^(1/3)).
	if len(pre)+len(preDen) == len(extra.pre)+len(extra.preDen) && extra.q.isZero() || len(rest)+len(restDen) == 0 {
		return nil, false
	}
	restExpr := multiplyExprs(rest)
	if len(restDen) > 0 {
		restExpr = ast.NewDiv(restExpr, multiplyExprs(restDen))
	}
	if sign < 0 {
		restExpr = negateExprAST(restExpr)
	}
	// Only when a SYMBOLIC power of x was moved out of the radicands: factoring a rational power out of
	// sqrt(1+x) = sqrt(x)*sqrt(1/x+1) is no simplification, and gave the exp-carrier route an Appell F1
	// image for sqrt(u)*sqrt(1+u)*sqrt(2+u)/u where it had declined.
	if _, shiftIsRational := extra.q.constant(); q.isZero() && !shiftIsRational && len(extra.pre)+len(extra.preDen) > 0 {
		return &spsPlan{prefactor: spsQuotient(pre, preDen), image: restExpr, uName: variable, direct: true}, true
	}
	powers := map[string]ast.Expr{}
	spsPowers(restExpr, variable, powers)
	if len(powers) > 1 {
		// x^(k*n) for several k: write them over one generator (power_exponent_lattice.go).
		restExpr = NewFieldBuilderWithParams(variable, nil).rewriteSymbolicPowersOverLattice(restExpr)
		powers = map[string]ast.Expr{}
		spsPowers(restExpr, variable, powers)
	}
	if len(powers) != 1 {
		return nil, false
	}
	var node ast.Expr
	for _, nd := range powers {
		node = nd
	}
	n, ok := parseExpForm(node.(*ast.BinaryExpr).Right)
	if !ok || n.isRationalInteger() {
		return nil, false
	}
	j := -1
	for k := 0; k <= spsMaxJ; k++ {
		if q.plusConst(big.NewRat(1, 1)).plus(n.scaled(big.NewRat(int64(-k), 1))).isZero() {
			j = k
			break
		}
	}
	if j < 0 {
		return nil, false
	}
	u := freshVariableName("U", parsed)
	image := trigChartReplacePower(restExpr, variable, formatExpr(node), ast.NewVar(u))
	if exprDependsOnVariable(image, variable) {
		return nil, false
	}
	return &spsPlan{prefactor: spsQuotient(pre, preDen), powerNode: node, n: n, j: j, image: image, uName: u}, true
}

// spsQuotient is prod(nums)/prod(dens).
func spsQuotient(nums, dens []ast.Expr) ast.Expr {
	out := multiplyExprs(nums)
	if len(dens) > 0 {
		out = ast.NewDiv(out, multiplyExprs(dens))
	}
	return out
}

// answer integrates h(U) = U^(j-1) F(U) by a nested request and maps it back; ok=false declines.
func (p *spsPlan) answer(params []string) (answer, hText string, ok bool) {
	uSym := ast.NewVar(p.uName)
	h := cloneExprAST(p.image)
	if p.direct {
		hText = strings.TrimSpace(formatExpr(h))
		inner, err := integrateInnerOutcome(hText, p.uName, params)
		hAns, ok := postFailureFormula(inner, err)
		// The route's purpose is the elementary image; a special-function image is left to the routes
		// that certify those.
		if !ok || strings.Contains(hAns, UndecidedIntegralText) || containsNamedSpecialFunction(hAns) {
			return "", hText, false
		}
		H, perrs := parser.Parse(hAns)
		if len(perrs) > 0 || H == nil {
			return "", hText, false
		}
		return strings.TrimSpace(formatExpr(rewriteNeutralElements(ast.NewMul(cloneExprAST(p.prefactor), H)))), hText, true
	}
	switch {
	case p.j > 1:
		h = ast.NewMul(ast.NewPower(uSym, ast.NewInteger(big.NewInt(int64(p.j-1)))), h)
	case p.j == 0:
		h = ast.NewDiv(h, uSym)
	}
	hText = strings.TrimSpace(formatExpr(h))
	inner, err := integrateInnerOutcome(hText, p.uName, params)
	if err != nil || inner == nil {
		return "", hText, false
	}
	hAns := strings.TrimSpace(inner.Formatted)
	if hAns == "" || isNonElementaryOutputString(hAns) || strings.Contains(strings.ToLower(hAns), "non-elementary") ||
		strings.Contains(hAns, UndecidedIntegralText) {
		return "", hText, false
	}
	H, perrs := parser.Parse(hAns)
	if len(perrs) > 0 || H == nil {
		return "", hText, false
	}
	back := substituteSymbolAST(H, p.uName, cloneExprAST(p.powerNode))
	// prefactor / (n x^(n-1) (x^n)^(j-1)) = kappa / n
	variable := p.powerNode.(*ast.BinaryExpr).Left
	den := ast.Expr(ast.NewMul(p.n.expr(), ast.NewPower(cloneExprAST(variable), p.n.plusConst(big.NewRat(-1, 1)).expr())))
	if p.j != 1 {
		den = ast.NewMul(den, ast.NewPower(cloneExprAST(p.powerNode), ast.NewInteger(big.NewInt(int64(p.j-1)))))
	}
	unit := ast.NewDiv(cloneExprAST(p.prefactor), den)
	return strings.TrimSpace(formatExpr(rewriteNeutralElements(ast.NewMul(unit, back)))), hText, true
}

// symbolicPowerSubstitutionFallbackOutcome is the post-failure route of integrateExprPipeline.
func symbolicPowerSubstitutionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	// Not again inside its own image (the image of an image is a nested request: route_reentry_guard.go).
	if routeFramesOnStack(symbolicPowerSubstitutionFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	plan, ok := spsDecompose(parsed, variable)
	if !ok {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, hText, ok := plan.answer(params)
	if !ok {
		return nil, false
	}
	var ver *VerificationResult
	switch verifyRenderedAnswerNumeric(expr, answer, variable) {
	case renderedMatch:
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	case renderedMismatch:
		return nil, false
	default:
		ver = verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			return nil, false
		}
	}
	if plan.direct {
		return spsDirectOutcome(expr, variable, answer, hText, ver, failed, opts, user), true
	}
	reason := fmt.Sprintf("Substitution U = %s (n = %s free of the variable): x^(j n - 1) dx = U^(j-1) dU/n with j = %d "+
		"(chain rule, Bronstein, Symbolic Integration I, Lemma 3.2.2), the powers (k x)^q of the prefactor differing from x^q only by "+
		"a locally constant unit (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), kept as written; the image %s was integrated "+
		"by a nested request and the answer was checked against the original integrand.",
		strings.TrimSpace(formatExpr(plan.powerNode)), strings.TrimSpace(formatExpr(plan.n.expr())), plan.j, hText)
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Symbolic Power Substitution")
	traceAddStepBoth(structured, user, "Method", "Substituted U = "+strings.TrimSpace(formatExpr(plan.powerNode))+".", hText)
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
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
			Engine:       "service-postcore-substitution",
			Method:       "symbolic-power-substitution",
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

// spsDirectOutcome is the outcome of the no-power-left case: f = P * F with P a locally constant unit.
func spsDirectOutcome(expr, variable, answer, hText string, ver *VerificationResult, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) *IntegrationOutcome {
	reason := "The radical factors were rewritten S^p = omega * x^(p*e0) * S'^p with omega a locally constant unit " +
		"(Corless-Jeffrey, The Unwinding Number, Thm 5 p.31) and the powers of the variable cancelled, so the integrand is a " +
		"locally constant unit times " + hText + "; that was integrated by a nested request and the answer was checked " +
		"against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Symbolic Power Substitution")
	traceAddStepBoth(structured, user, "Method", "Factored the common power of the variable out of the radicands.", hText)
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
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
			Engine:       "service-postcore-substitution",
			Method:       "symbolic-power-substitution",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result
}
