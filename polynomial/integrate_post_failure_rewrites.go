package polynomial

// Post-failure rewrites of the integrand (RUBI independent test suites, batch 01).
//
// Each step below replaces the integrand by a sum of simpler integrands with the SAME VALUE, or
// reduces it by parts, integrates the pieces through the full pipeline (so that every route sees
// them), and checks the assembled answer against the ORIGINAL integrand
// (inverseTrigSubstitutionCheck: the both-sign complex Match, or the branch-aware complex-AD
// certificate). The checks are the evidence; a decline is "not handled", never a verdict.
//
// They run last in the post-failure chain, so none preempts an answer. The pieces of an additive
// split stay at the caller's level (integrateInnerSplitOutcome), a by-parts remainder is an image one
// level below it (integrateInnerOutcome), and a nested request runs no step at all, which bounds
// the recursion (post-failure-rescues-nest-without-limit, innerOutcomeRescueLevels).

import (
	"fmt"
	"math/big"
	"os"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// postFailureRewriteMaxTerms bounds the pieces of one split. It is a cost guard, not mathematics: more
// pieces is a decline ("not handled"), and the integrand stays with whichever route comes next.
const postFailureRewriteMaxTerms = 16

// postFailureRewriteMaxDepth bounds how many steps of this chain can be open at once, each with a piece of the
// one above it. A cost guard, not mathematics: the pieces of a sum, of a product over a sum, and of those fit, and a
// shape that keeps producing additive pieces is a decline rather than a recursion that ends only with the clock.
const postFailureRewriteMaxDepth = 4

// postFailureRewriteSteps runs in order; the first step whose answer is accepted wins.
//
// The radical normal form comes before the plain additive split, because it also separates an additive
// numerator by its radical monomials, and an integrand with a radical sum in its denominator
// (Timofeev (-2*sin(2*x)+sqrt(cos(x)*sin(x)^3))/(-sqrt(cos(x)^3*sin(x))+sqrt(tan(x)))) has to be
// rationalized before any of its pieces can be integrated.
//
// afterProof marks the steps that may answer in special functions outright, and so may run after a proof
// of non-elementarity. Everywhere else a proved verdict stays the outcome, as in derivative divides: an
// Ei or F1 primitive agrees with the theorem rather than contradicting it, and the pipeline reports the
// theorem (Trager's certificates for x/((x+2)*sqrt(1+x^4)), the exp-of-exp decider for a*exp(exp(x))+x).
// The later quartic elliptic, even-quartic and quadratic-power routes follow the same rule since the user decision
// of 2026-11-25 (Ferratica-d3ix8): they decline after a proof.
//
// specialPieces marks the steps that assemble their answer from the antiderivatives of PIECES (the summands
// of a split, V and the remainder of a by-parts reduction). Such a step ships a special-function answer only
// under postFailureSpecialPiecesCertified: every piece that carries special functions is a certified
// special-function antiderivative of the exponential-integral kind (Si, Ci, Shi, Chi, Ei, li, erf, the Fresnel
// integrals, the upper incomplete gamma: the integrals of Liouville's theorem, RUBI 3.3 log(x)*sin(a+b*x) by
// parts), no special-function call is shared by two pieces (exp(x)/x + exp(x)*log(x) = D(exp(x)*log(x)) has
// Ei(x) in both pieces, and the sum is elementary), and the other pieces are elementary. An algebraic-kind
// piece (an F1 or 2F1 remainder, sqrt(x)*arcsin(x)) never ships: its family has elementary members the earlier
// routes find. The shipped outcome is a certified special-function antiderivative, not a non-elementarity
// proof, and it never displaces a proved verdict: these steps do not run after one.
//
// Every other step declines a special-function answer, because a later stage of the pipeline may still prove
// the verdict (the pinned rows of TestPostFailureRewritesKeepVerdictsB01).
var postFailureRewriteSteps = []struct {
	method        string
	reason        string
	line          string
	answer        func(expr, variable string, params []string, share func(*IntegrateOptions)) (postFailureAnswer, bool)
	afterProof    bool
	specialPieces bool
}{
	{"radical-rational-subfield-descent-over-radicand-factors",
		"Rational subfield: the integrand lies in K(t^n), t = h/g^(1/n), for a linear factor h of the radicand g, by the membership proof of the radical-rational pullback; the image was integrated by the full pipeline.",
		"Used a linear factor of the radicand as the coordinate.", postFailurePlain(radicalPullbackOverRadicandFactorsAnswer), false, false},
	// afterProof: the normal form separates the rational part of 1/(a*c + b*c*x^3 + d*sqrt(a+b*x^3)) from its
	// radical part, and the radical part sqrt(a+b*x^3)/(c^2*(a+b*x^3)-d^2)^2 is an Appell F1 antiderivative while the
	// rational part is elementary (RUBI 1.3.2, batch 09). The core proves the whole non-elementary, correctly; the
	// special-function antiderivative agrees with that proof, as in the binomial cofactor split below.
	{"radical-conjugate-normal-form",
		"Radical normal form: over the square roots y_j of the integrand, y_j^2 = E_j and multiplying a denominator d0 + d1*y_j by its conjugate give f = sum c_S(x)*prod y_j^(s_j) with c_S free of the y_j; each piece was integrated by the full pipeline.",
		"Separated the integrand by its square-root monomials.", postFailurePlain(radicalConjugateNormalFormAnswer), true, false},
	{"binomial-cofactor-split",
		"Binomial cofactor: a denominator D(x) divides x^n - c, so f = N*C/(x^n - c) * B^r with B = a + b*x^n splits by the residue of the exponent of x modulo n, and each piece was integrated by the full pipeline.",
		"Made the rational cofactor a function of x^n.", postFailurePlain(binomialCofactorSplitAnswer), true, false},
	{"additive-split",
		"Additive split: each summand of the integrand was integrated by the full pipeline.",
		"Integrated the summands separately.", additiveSplitAnswer, false, true},
	{"grouped-additive-split",
		"Grouped additive split: the summands that share the argument of a function of another function were integrated together, and each group by the full pipeline.",
		"Integrated the summands in groups.", groupedAdditiveSplitAnswer, false, true},
	{"double-angle-normal-form",
		"Double-angle normal form: sinh(2u) = 2*sinh(u)*cosh(u), cosh(2u) = cosh(u)^2 + sinh(u)^2, sin(2u) = 2*sin(u)*cos(u), cos(2u) = cos(u)^2 - sin(u)^2 are identities of values, so no branch is chosen, and the integrand then has one argument.",
		"Wrote double angles through the single angle.", postFailurePlain(doubleAngleNormalFormAnswer), false, false},
	{"inverse-function-by-parts",
		"By parts: int w*f = w*V - int V*D(w) with V = int f, for w an inverse trigonometric or logarithmic call; V and the remainder were integrated by the full pipeline.",
		"Integrated by parts against an inverse function.", inverseFunctionByPartsAnswer, false, true},
}

// postFailureRewriteRun is the frame the guard of postFailureRewriteFallbackOutcome looks for: it runs one
// step, so a request below it is a piece of this chain. A panic in the exact arithmetic of a step is
// a decline: the integrand has already failed every other route, and this must not turn that into a crash.
//
// share is applied to the options of every inner request of the step: shareAlgebraicCoreMemo of the
// request that failed, so the pieces are fresh requests that only reuse its algebraic-core memo
// (Ferratica-i6r87); nil runs them as fully fresh requests.
func postFailureRewriteRun(answer func(expr, variable string, params []string, share func(*IntegrateOptions)) (postFailureAnswer, bool), expr, variable string, params []string, share func(*IntegrateOptions)) (result postFailureAnswer, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "post-failure-rewrite panic on %q: %v\n", expr, r)
			}
			result, ok = postFailureAnswer{}, false
		}
	}()
	return answer(expr, variable, params, share)
}

// postFailureAnswer is a step's assembled antiderivative. pieces are the outcomes of the sub-integrals it was
// assembled from (the summands of a split; V and the remainder of a by-parts reduction), nil for a step that
// integrates the rewritten integrand whole.
type postFailureAnswer struct {
	formula, line string
	pieces        []*IntegrationOutcome
}

// postFailurePlain adapts a step that returns only its formula.
func postFailurePlain(f func(expr, variable string, params []string, share func(*IntegrateOptions)) (string, string, bool)) func(expr, variable string, params []string, share func(*IntegrateOptions)) (postFailureAnswer, bool) {
	return func(expr, variable string, params []string, share func(*IntegrateOptions)) (postFailureAnswer, bool) {
		formula, line, ok := f(expr, variable, params, share)
		return postFailureAnswer{formula: formula, line: line}, ok
	}
}

// exponentialIntegralKindTokens are the named special functions of Liouville's theorem on the exponential and
// logarithmic integrals (Bronstein, Symbolic Integration I, Ch. 5 examples; Singer-Saunders-Caviness 1985 for erf):
// each is the antiderivative of exp(g)*r with g, r elementary (Ei, erf, erfc, erfi, FresnelS, FresnelC, the upper
// incomplete gamma function), that integral at an imaginary argument (Si, Ci, Shi, Chi), or li(x) = Ei(log x).
// A certified antiderivative in them is non-elementary wherever they occur; the hypergeometric, Appell, elliptic,
// Bessel and polylogarithm families are left out, since elementary members of their integrand families exist
// and are found by the earlier routes (the Appell F1 fallback's own rule).
var exponentialIntegralKindTokens = map[string]bool{
	"Ei(": true, "Si(": true, "Ci(": true, "Shi(": true, "Chi(": true,
	"erf(": true, "erfc(": true, "erfi(": true, "FresnelS(": true, "FresnelC(": true,
	"li(": true, "GAMMA(": true, "GammaInc(": true,
}

// specialFunctionsOfExponentialIntegralKind reports a formula whose named special functions are all of the
// exponential-integral kind, and at least one.
func specialFunctionsOfExponentialIntegralKind(formula string) bool {
	found := false
	for _, token := range namedSpecialFunctionTokens {
		if strings.Contains(formula, token) {
			if !exponentialIntegralKindTokens[token] {
				return false
			}
			found = true
		}
	}
	return found
}

// postFailureSpecialPiecesCertified decides whether a specialPieces step may ship an answer with named special
// functions: every piece that carries them is a certified special-function antiderivative (a reviewed theorem
// route such as trig-power-sici-fresnel, or a verified candidate) of the exponential-integral kind, no
// special-function call (name and argument) occurs in two pieces, and every other piece is a Success without
// special functions. An elementary function plus a non-elementary one is non-elementary, and the special terms of
// distinct pieces cannot cancel when they share no call, so the special-function form is the only form there is.
// A shared call is where cancellation lives (exp(x)/x + exp(x)*log(x): Ei(x) and -Ei(x)), and then nothing
// follows. The description is for the certificate's reason.
func postFailureSpecialPiecesCertified(pieces []*IntegrationOutcome) (string, bool) {
	var special []string
	seen := map[string]bool{}
	for _, p := range pieces {
		if p == nil || p.Status != IntegrationStatusSuccess {
			return "", false
		}
		formula := strings.TrimSpace(p.Formatted)
		if !containsNamedSpecialFunction(formula) {
			continue
		}
		if classifyIntegrationOutcomeSemantics(p) != IntegrationSemanticCertifiedSpecialFunction ||
			p.Certificate == nil || !p.Certificate.Verified || !specialFunctionsOfExponentialIntegralKind(formula) {
			return "", false
		}
		for _, call := range namedSpecialFunctionCalls(formula) {
			if seen[call] {
				return "", false
			}
			seen[call] = true
		}
		special = append(special, strings.TrimSpace(p.Expr)+" ("+p.Certificate.Method+")")
	}
	if len(special) == 0 {
		return "", false
	}
	return fmt.Sprintf("the pieces %s carry them, each a certified special-function antiderivative of the exponential-integral kind with special-function calls of its own, and every other piece is elementary",
		strings.Join(special, ", ")), true
}

// postFailureLaterStageProves asks the decided-verdict steps that follow this chain in integrateExprPipeline
// (the exp-of-exp Risch DE decider, the decided-verdict linear transport) whether they prove the integral
// non-elementary. A special-function sum of pieces must not displace that proof (exp(exp(x))^2 + x is
// Ei(2*exp(x)) + x^2/2 by the additive split, and TestPostFailureRewritesKeepVerdictsB01 keeps the verdict), so the
// chain declines and the pipeline ships the verdict itself.
func postFailureLaterStageProves(expr, variable string, opts *IntegrateOptions, failed *IntegrationOutcome) bool {
	if decided, ok := expOfExpTowerVerdictOutcome(expr, variable, opts, failed); ok && outcomeProvesNonElementary(decided) {
		return true
	}
	if transported, ok := decidedVerdictLinearTransportOutcome(expr, variable, opts, failed); ok && outcomeProvesNonElementary(transported) {
		return true
	}
	return false
}

// namedSpecialFunctionCalls lists the named special-function calls of a formula, name and argument with the
// spaces removed ("Ei(b*x)"), each once.
func namedSpecialFunctionCalls(formula string) []string {
	var calls []string
	seen := map[string]bool{}
	for _, token := range namedSpecialFunctionTokens {
		for from := 0; ; {
			at := strings.Index(formula[from:], token)
			if at < 0 {
				break
			}
			start := from + at
			// A token is a whole name: "Ci(" inside "FresnelC(" does not occur, but "GAMMA(" inside "lnGAMMA(" does.
			if start > 0 {
				prev := formula[start-1]
				if prev == '_' || ('a' <= prev && prev <= 'z') || ('A' <= prev && prev <= 'Z') || ('0' <= prev && prev <= '9') {
					from = start + len(token)
					continue
				}
			}
			depth, end := 0, -1
			for i := start + len(token) - 1; i < len(formula); i++ {
				switch formula[i] {
				case '(':
					depth++
				case ')':
					depth--
					if depth == 0 {
						end = i
					}
				}
				if end >= 0 {
					break
				}
			}
			if end < 0 {
				break
			}
			call := strings.ReplaceAll(formula[start:end+1], " ", "")
			if !seen[call] {
				seen[call] = true
				calls = append(calls, call)
			}
			from = end + 1
		}
	}
	return calls
}

// postFailureRewriteFuncName is the runtime name of postFailureRewriteRun, resolved in init from the
// function itself so that a rename cannot silently disable the guard.
var postFailureRewriteFuncName string

func init() {
	postFailureRewriteFuncName = runtime.FuncForPC(reflect.ValueOf(postFailureRewriteRun).Pointer()).Name()
}

// postFailureRewriteFallbackOutcome runs postFailureRewriteSteps on an integrand no earlier route
// produced an antiderivative for. See the file comment.
func postFailureRewriteFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		lpbpDebugf("post-failure rewrites: nested request %q, not run", expr)
		return nil, false
	}
	// The outermost request and the pieces of this chain, never the inner request of another route:
	// "last in the chain" holds for one request only, and a decomposing route re-enters the pipeline for
	// each of its pieces (last-resort routes: integrate_mobius_radical_reparametrization.go).
	if routeFramesOnStack(integrateExprPipelineFuncName) > 1 && routeFramesOnStack(postFailureRewriteFuncName) == 0 {
		lpbpDebugf("post-failure rewrites: inner request %q, not run", expr)
		return nil, false
	}
	if routeFramesOnStack(postFailureRewriteFuncName) >= postFailureRewriteMaxDepth {
		lpbpDebugf("post-failure rewrites: depth cap at %q", expr)
		return nil, false
	}
	lpbpDebugf("post-failure rewrites: running on %q (proved non-elementary: %v)", expr, outcomeProvesNonElementary(failed))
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
	proved := outcomeProvesNonElementary(failed)
	share := shareAlgebraicCoreMemo(opts)
	for _, step := range postFailureRewriteSteps {
		if proved && !step.afterProof {
			continue
		}
		got, ok := postFailureRewriteRun(step.answer, expr, variable, params, share)
		if !ok {
			continue
		}
		answer, line := got.formula, got.line
		specialPieces := ""
		if !step.afterProof && containsNamedSpecialFunction(answer) {
			why, okPieces := "", false
			if step.specialPieces {
				why, okPieces = postFailureSpecialPiecesCertified(got.pieces)
			}
			if !okPieces {
				lpbpDebugf("post-failure rewrite %s: special-function answer declined without a proof: %s", step.method, answer)
				continue
			}
			if postFailureLaterStageProves(expr, variable, opts, failed) {
				lpbpDebugf("post-failure rewrite %s: special-function answer declined, a decider below proves the verdict: %s", step.method, answer)
				continue
			}
			specialPieces = why
		}
		ver, accepted := inverseTrigSubstitutionCheck(expr, answer, variable)
		if !accepted {
			details := ""
			if ver != nil {
				details = ver.Details
			}
			lpbpDebugf("post-failure rewrite %s: candidate not accepted on %q: %s (%s)", step.method, expr, answer, details)
			continue
		}
		if ver == nil || !ver.Certifies() {
			ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
		}
		reason := step.reason + " The answer was checked against the original integrand."
		if specialPieces != "" {
			reason += " Its special functions: " + specialPieces + "; a certified special-function antiderivative, not a non-elementarity proof."
		}
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		var structured *StructuredTracer
		if opts != nil && opts.CollectTrace {
			structured = NewStructuredTracer(variable)
		}
		tracePushBoth(structured, user, "Post-Failure Integrand Rewrite")
		traceAddStepBoth(structured, user, "Method", step.line, line)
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
				Method:       step.method,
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
	return nil, false
}

// postFailureFormula reads the antiderivative of an inner outcome, ok=false when it has none.
func postFailureFormula(out *IntegrationOutcome, err error) (string, bool) {
	if err != nil || out == nil {
		return "", false
	}
	answer := strings.TrimSpace(out.Formatted)
	if answer == "" || isNonElementaryOutputString(answer) || strings.Contains(strings.ToLower(answer), "non-elementary") {
		return "", false
	}
	return answer, true
}

// postFailureIntegrateTerms integrates the pieces of an additive split and adds their antiderivatives.
// share adjusts each piece's options (shareAlgebraicCoreMemo; nil: a fresh request).
func postFailureIntegrateTerms(terms []ast.Expr, variable string, params []string, share func(*IntegrateOptions)) (string, []*IntegrationOutcome, bool) {
	if len(terms) < 2 || len(terms) > postFailureRewriteMaxTerms {
		return "", nil, false
	}
	sum := ""
	var pieces []*IntegrationOutcome
	for _, term := range terms {
		text := strings.TrimSpace(formatExpr(term))
		out, err := integrateInnerSplitOutcomeWith(text, variable, params, share)
		answer, ok := postFailureFormula(out, err)
		if !ok {
			return "", nil, false
		}
		pieces = append(pieces, out)
		if answer == "0" {
			continue
		}
		if sum == "" {
			sum = "(" + answer + ")"
		} else {
			sum += " + (" + answer + ")"
		}
	}
	return sum, pieces, sum != ""
}

// additiveSplitAnswer integrates the summands of the integrand. The string pipeline has the same split
// (tryIntegrateSumFallback), but its pieces only run the string routes: cos(2*x)/sqrt(cos(x)^3*sin(x)) and
// sqrt(sin(2*x))/sqrt(cos(x)^3*sin(x)) are each answered by a service route, and their difference was not.
func additiveSplitAnswer(expr, variable string, params []string, share func(*IntegrateOptions)) (postFailureAnswer, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return postFailureAnswer{}, false
	}
	// A summand with an inverse function goes to its own routes, which have already declined: splitting
	// (a+b*asec(c*x))/sqrt(d+e*x^2) only reruns the whole pipeline per piece (25 s -> past 120 s).
	if !byPartsCofactorIsSimpler(strings.TrimSpace(formatExpr(parsed)), variable) {
		return postFailureAnswer{}, false
	}
	terms := collectAddTerms(parsed)
	if len(terms) < 2 {
		if expanded, ok := expandTopLevelQuotientOverAdd(parsed, variable); ok {
			terms = collectAddTerms(expanded)
		} else {
			terms = distributeOverAdditiveFactor(parsed)
		}
	}
	answer, pieces, ok := postFailureIntegrateTerms(terms, variable, params, share)
	if !ok {
		return postFailureAnswer{}, false
	}
	return postFailureAnswer{formula: answer, line: fmt.Sprintf("%d summands", len(terms)), pieces: pieces}, true
}

// distributeOverAdditiveFactor writes a product or quotient with an additive numerator factor as the
// sum over that factor's summands: (tanh(x) - tanh(x)^3/3)*cosh(x)/sqrt(1-sinh(x)^2), the remainder of
// arcsin(sinh(x))*sech(x)^4 by parts, has an elementary antiderivative term by term.
func distributeOverAdditiveFactor(parsed ast.Expr) []ast.Expr {
	num, den, sign := collectMulFactors(parsed)
	for i, factor := range num {
		summands := collectAddTerms(factor)
		if len(summands) < 2 {
			continue
		}
		out := make([]ast.Expr, 0, len(summands))
		for _, summand := range summands {
			factors := append(append(append([]ast.Expr(nil), num[:i]...), summand), num[i+1:]...)
			term := multiplyExprs(factors)
			if len(den) > 0 {
				term = &ast.BinaryExpr{Op: ast.BinaryDiv, Left: term, Right: multiplyExprs(den)}
			}
			if sign < 0 {
				term = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
			}
			out = append(out, term)
		}
		return out
	}
	return nil
}

// doubleAngleCalls are the functions doubleAngleNormalForm rewrites at a doubled argument.
var doubleAngleCalls = map[string]func(u ast.Expr) ast.Expr{
	"sinh": func(u ast.Expr) ast.Expr {
		return ast.NewMul(ast.NewInteger(big.NewInt(2)), ast.NewMul(ast.NewCall("sinh", cloneExprAST(u)), ast.NewCall("cosh", cloneExprAST(u))))
	},
	"cosh": func(u ast.Expr) ast.Expr {
		return ast.NewAdd(ast.NewPower(ast.NewCall("cosh", cloneExprAST(u)), ast.NewInteger(big.NewInt(2))), ast.NewPower(ast.NewCall("sinh", cloneExprAST(u)), ast.NewInteger(big.NewInt(2))))
	},
	"sin": func(u ast.Expr) ast.Expr {
		return ast.NewMul(ast.NewInteger(big.NewInt(2)), ast.NewMul(ast.NewCall("sin", cloneExprAST(u)), ast.NewCall("cos", cloneExprAST(u))))
	},
	"cos": func(u ast.Expr) ast.Expr {
		return &ast.BinaryExpr{Op: ast.BinarySub, Left: ast.NewPower(ast.NewCall("cos", cloneExprAST(u)), ast.NewInteger(big.NewInt(2))), Right: ast.NewPower(ast.NewCall("sin", cloneExprAST(u)), ast.NewInteger(big.NewInt(2)))}
	},
}

// halfOfDoubledArgument returns u for an argument written 2*u or u*2.
func halfOfDoubledArgument(arg ast.Expr) (ast.Expr, bool) {
	bin, ok := arg.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return nil, false
	}
	isTwo := func(e ast.Expr) bool {
		lit, ok := e.(*ast.NumberLiteral)
		return ok && lit.Value != nil && lit.Value.Cmp(big.NewRat(2, 1)) == 0
	}
	switch {
	case isTwo(bin.Left):
		return bin.Right, true
	case isTwo(bin.Right):
		return bin.Left, true
	}
	return nil, false
}

// doubleAngleNormalForm rewrites a doubled argument 2*u whenever the integrand also carries u, so that
// the tangent charts, which read one argument, can see it (Timofeev
// cosh(x)*(-cosh(2*x)+tanh(x))/((sinh(x)^2+sinh(2*x))*sqrt(sinh(2*x)))). ok=false when nothing changed.
func doubleAngleNormalForm(e ast.Expr, variable string) (ast.Expr, bool) {
	arguments := map[string]bool{}
	var collect func(ast.Expr)
	collect = func(x ast.Expr) {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			collect(n.Left)
			collect(n.Right)
		case *ast.UnaryExpr:
			collect(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && isCircularOrHyperbolicName(strings.ToLower(n.Callee.Name)) {
				arguments[strings.TrimSpace(formatExpr(n.Args[0]))] = true
			}
			for _, a := range n.Args {
				collect(a)
			}
		}
	}
	collect(e)
	changed := false
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 {
				if expand, known := doubleAngleCalls[strings.ToLower(n.Callee.Name)]; known && containsVariable(n.Args[0], variable) {
					if u, doubled := halfOfDoubledArgument(n.Args[0]); doubled && arguments[strings.TrimSpace(formatExpr(u))] {
						changed = true
						return expand(u)
					}
				}
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return x
	}
	out := rewrite(e)
	return out, changed
}

func isCircularOrHyperbolicName(name string) bool {
	switch name {
	case "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch":
		return true
	}
	return false
}

func doubleAngleNormalFormAnswer(expr, variable string, params []string, share func(*IntegrateOptions)) (string, string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}
	rewritten, changed := doubleAngleNormalForm(parsed, variable)
	if !changed {
		return "", "", false
	}
	text := strings.TrimSpace(formatExpr(rewritten))
	answer, ok := postFailureFormula(integrateInnerSplitOutcomeWith(text, variable, params, share))
	if !ok {
		return "", "", false
	}
	return answer, text, true
}

// inverseFunctionByPartsAnswer is int w*f = w*V - int V*D(w) at the service level. The string pipeline
// has the same reduction (tryIntegratePrimitiveCofactorIBPWithWork) for parameter-free integrands
// only, and its V and remainder see only the string routes; arcsin(sinh(x))*sech(x)^4 needs the
// derivative-divides route on tanh(x)^k*cosh(x)/sqrt(1-sinh(x)^2), and log(e^cos(x)) has the cofactor 1.
func inverseFunctionByPartsAnswer(expr, variable string, params []string, share func(*IntegrateOptions)) (postFailureAnswer, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return postFailureAnswer{}, false
	}
	numFactors, denFactors, sign := collectMulFactors(parsed)
	for i, factor := range numFactors {
		w, power, ok := matchPrimitiveCofactorCandidate(factor, variable)
		if !ok || power != 1 {
			continue
		}
		rest := make([]ast.Expr, 0, len(numFactors))
		rest = append(rest, numFactors[:i]...)
		rest = append(rest, numFactors[i+1:]...)
		var cofactor ast.Expr = ast.NewInteger(big.NewInt(1))
		if len(rest) > 0 {
			cofactor = multiplyExprs(rest)
		}
		if len(denFactors) > 0 {
			cofactor = &ast.BinaryExpr{Op: ast.BinaryDiv, Left: cofactor, Right: multiplyExprs(denFactors)}
		}
		if exprHasFactorMatching(cofactor, variable) {
			continue // a second inverse function: V would carry it into the remainder.
		}
		v := "(" + strings.TrimSpace(formatExpr(cofactor)) + ")*" + variable
		var pieces []*IntegrationOutcome
		if containsVariable(cofactor, variable) {
			vOutcome, vErr := integrateInnerOutcomeWith(strings.TrimSpace(formatExpr(cofactor)), variable, params, share)
			var okV bool
			v, okV = postFailureFormula(vOutcome, vErr)
			// V must be elementary: the special-function rule of postFailureSpecialPiecesCertified reads the
			// remainder alone, and a special V makes w*V a second special-function term.
			if !okV || !byPartsCofactorIsSimpler(v, variable) || containsNamedSpecialFunction(v) {
				continue
			}
			pieces = append(pieces, vOutcome)
		}
		wPrime, ok := inverseFunctionChainRule(w, variable)
		if !ok {
			continue
		}
		// V as the pipeline printed it, then with exp(2*u) written through tanh(u): the cofactor
		// sech(x)^4 comes back rational in exp(2*x), and multiplied by cosh(x)/sqrt(1-sinh(x)^2) that
		// hides the polynomial tanh(x) - tanh(x)^3/3 the remainder's routes read.
		for _, candidate := range inverseFunctionByPartsCofactors(v, variable) {
			rOutcome, rErr := integrateInnerOutcomeWith("("+candidate+")*("+wPrime+")", variable, params, share)
			remainder, ok := postFailureFormula(rOutcome, rErr)
			if !ok {
				continue
			}
			answer := strings.TrimSpace(formatExpr(w)) + "*(" + candidate + ") - (" + remainder + ")"
			if sign < 0 {
				answer = "-(" + answer + ")"
			}
			return postFailureAnswer{formula: answer, line: "V = " + candidate, pieces: append(pieces, rOutcome)}, true
		}
	}
	return postFailureAnswer{}, false
}

// byPartsCofactorIsSimpler reports a V that adds no new primitive to the remainder V*D(w). By parts is a
// reduction only then: for acot(c+d*tanh(a+b*x))/x, V = log(x) leaves log(x)*D(w), which is harder than
// the integral it came from, and the row that declined in 1 s ran past 120 s. A root sum is out for the
// same reason, and it is not parser syntax.
func byPartsCofactorIsSimpler(v, variable string) bool {
	if answerHasRootSum(v) {
		return false
	}
	parsed, errs := parser.Parse(v)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	simpler := true
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && containsVariable(n, variable) && inverseTrigLogFuncNames[strings.ToLower(strings.TrimSpace(n.Callee.Name))] {
				simpler = false
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(parsed)
	return simpler
}

// inverseFunctionChainRule is D(w) = D(u)*W'(u) with W' in its raw radical form. DifferentiateString
// simplifies D(arcsin(tanh(x))) to sech(x), which holds only where Re cosh(x) > 0: sqrt(1-tanh(x)^2) is
// sqrt(sech(x)^2), and the ratio is a locally constant unit that an antiderivative valid on the whole
// plane has to carry (Corless-Jeffrey 1996, Thm 1 p.30). Functions outside the list use the general rule.
func inverseFunctionChainRule(w ast.Expr, variable string) (string, bool) {
	call, ok := w.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	u := "(" + strings.TrimSpace(formatExpr(call.Args[0])) + ")"
	var outer string
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "arcsin", "asin":
		outer = "1/sqrt(1 - " + u + "^2)"
	case "arccos", "acos":
		outer = "(-1)/sqrt(1 - " + u + "^2)"
	case "arctan", "atan":
		outer = "1/(1 + " + u + "^2)"
	default:
		return primitiveDerivativeForIBP(w, variable)
	}
	inner, err := DifferentiateString(strings.TrimSpace(formatExpr(call.Args[0])), variable)
	if err != nil || strings.TrimSpace(inner) == "" {
		return "", false
	}
	return "(" + inner + ")*(" + outer + ")", true
}

// inverseFunctionByPartsCofactors lists V, then V with exp(2*u) = (1+tanh(u))/(1-tanh(u)) when V is a
// rational function of exp(2*u) for one u. That is an identity of values, so no branch is chosen.
func inverseFunctionByPartsCofactors(v, variable string) []string {
	out := []string{v}
	parsed, errs := parser.Parse(v)
	if len(errs) > 0 || parsed == nil {
		return out
	}
	theta := ""
	valid := true
	t := freshVariableName("tDouble", parsed)
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		case *ast.CallExpr:
			// Any other call, even an x-free one, is a decline: the builder would mint a constant for
			// it, and rf.String() below would print that internal name.
			if n.Callee == nil || len(n.Args) != 1 || !containsVariable(n, variable) || !strings.EqualFold(n.Callee.Name, "exp") {
				valid = false
				return n
			}
			k, u, ok := exponentialEvenMultiple(n.Args[0], variable)
			if !ok || (theta != "" && theta != u) {
				valid = false
				return n
			}
			theta = u
			ratio := ast.NewDiv(ast.NewAdd(ast.NewInteger(big.NewInt(1)), ast.NewVar(t)), ast.NewSub(ast.NewInteger(big.NewInt(1)), ast.NewVar(t)))
			return ast.NewPower(ratio, ast.NewInteger(big.NewInt(k)))
		}
		return x
	}
	image := rewrite(parsed)
	if !valid || theta == "" {
		return out
	}
	b := NewFieldBuilderWithParams(variable, append(extractSymbolicParams(image, variable), t))
	rf, err := b.BuildNormalized(image)
	if err != nil || rf == nil || len(b.Field.Extensions) > 0 {
		return out
	}
	tanh := "tanh(" + theta + ")"
	text := mustParseOrNil(rf.Simplify().String())
	u := mustParseOrNil(tanh)
	if text == nil || u == nil {
		return out
	}
	return append(out, strings.TrimSpace(formatExpr(substituteSymbolAST(text, t, u))))
}

// exponentialEvenMultiple reads an argument 2*k*u with k a positive integer, as k and the text of u.
func exponentialEvenMultiple(arg ast.Expr, variable string) (int64, string, bool) {
	bin, ok := arg.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return 0, "", false
	}
	literal, rest := bin.Left, bin.Right
	if _, isLit := literal.(*ast.NumberLiteral); !isLit {
		literal, rest = bin.Right, bin.Left
	}
	lit, isLit := literal.(*ast.NumberLiteral)
	if !isLit || lit.Value == nil || !lit.Value.IsInt() || !lit.Value.Num().IsInt64() {
		return 0, "", false
	}
	n := lit.Value.Num().Int64()
	if n < 2 || n%2 != 0 || !containsVariable(rest, variable) {
		return 0, "", false
	}
	return n / 2, strings.TrimSpace(formatExpr(rest)), true
}

// exprHasFactorMatching reports a factor of e that is itself a primitive candidate.
func exprHasFactorMatching(e ast.Expr, variable string) bool {
	num, _, _ := collectMulFactors(e)
	for _, factor := range num {
		if _, _, ok := matchPrimitiveCofactorCandidate(factor, variable); ok {
			return true
		}
	}
	return false
}
