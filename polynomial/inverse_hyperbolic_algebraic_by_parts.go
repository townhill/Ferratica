package polynomial

// By parts over one atanh/acoth call of an ALGEBRAIC argument (RUBI 7.3.5 and 7.4.1, batch 26 family C):
//
//	x^(5/2)*atanh(x*sqrt(e)/sqrt(d+e*x^2)),  atanh(x*sqrt(e)/sqrt(d+e*x^2))/x^(7/2),
//	(e+f*x)^m*(a+b*acoth(c+d*x)).
//
// The call u = atanh(g) or acoth(g) is kept as the user's symbol; only its derivative is used
// (NIST Handbook 4.38.11, 4.38.14):  D u = D g/(1 - g^2), an algebraic function when g is one. For the
// integrand P0 + P1*u with P0, P1 free of u,
//
//	int (P0 + P1*u) dx = int P0 dx + S*u - int S*D u dx,   S = int P1 dx,
//
// where each of the three integrals is a NESTED request to the full pipeline (the last one is, for the
// first family above, x^r/sqrt(d+e*x^2), a 2F1 or elliptic integral there). Nothing is decided here: the
// assembled answer is certified against the ORIGINAL integrand by complex AD, and a decline is "not
// handled", never a verdict.

import (
	"fmt"
	"os"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ihbpAlgebraic reports an expression whose only calls of the variable are square roots.
func ihbpAlgebraic(e ast.Expr, variable string) bool {
	if !containsVariable(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return ihbpAlgebraic(n.Expr, variable)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Right, variable) {
			return false
		}
		return ihbpAlgebraic(n.Left, variable) && ihbpAlgebraic(n.Right, variable)
	case *ast.CallExpr:
		name, _ := epCallName(n)
		return name == "sqrt" && len(n.Args) == 1 && ihbpAlgebraic(n.Args[0], variable)
	}
	return true
}

var ihbpParameterRadicalReparamFuncName string

func init() {
	ihbpParameterRadicalReparamFuncName = runtime.FuncForPC(reflect.ValueOf(integrateByReparametrizingParameterRadicals).Pointer()).Name()
}

// ihbpOutermostRequest reports the outermost request of the pipeline. The reparametrization of parameter
// radicals (sqrt(e) -> a fresh symbol, integrate_parameter_radical_reparam.go) re-enters the pipeline
// once with the SAME integrand in an isomorphic presentation; that frame is not a nested request.
func ihbpOutermostRequest() bool {
	return routeFramesOnStack(integrateExprPipelineFuncName)-routeFramesOnStack(ihbpParameterRadicalReparamFuncName) <= 1
}

// ihbpAffinePower is the closed case P1 = k*T^m, T = e+f*x, with a NON-INTEGER (symbolic) exponent m and
// a call whose derivative has simple poles only, D u = sum_i n_i/(x - beta_i) (the letters of
// integrate_log_polylog.go). Then S = k*T^(m+1)/(f*(m+1)) and, with p = m+1 and T_i = e + f*beta_i,
//
//	int T^p/(x - beta_i) dx = -T^(p+1)/((p+1)*T_i) * F(1, p+1; p+2; T/T_i)
//
// (NIST 15.5.4 at c = p+2 and 15.4.6: d/dT [T^(p+1)/(p+1)*F(1, p+1; p+2; T/T_i)] = T^p/(1 - T/T_i)).
// It returns S and int S*D u dx.
func ihbpAffinePower(p1 ast.Expr, call *ast.CallExpr, eng *sfbpEngine) (s, tail ast.Expr, ok bool) {
	variable := eng.variable
	var num, den []ast.Expr
	epFlattenMul(p1, &num, &den)
	var t, m ast.Expr
	k := ast.Expr(sfbpOne())
	for _, f := range den {
		if containsVariable(f, variable) {
			return nil, nil, false
		}
		k = ast.NewDiv(k, cloneExprAST(f))
	}
	for _, f := range num {
		if !containsVariable(f, variable) {
			k = ast.NewMul(k, cloneExprAST(f))
			continue
		}
		pw, isPow := f.(*ast.BinaryExpr)
		if t != nil || !isPow || pw.Op != ast.BinaryPow || containsVariable(pw.Right, variable) {
			return nil, nil, false
		}
		t, m = pw.Left, pw.Right
	}
	if t == nil {
		return nil, nil, false
	}
	if _, integer := sfbpSmallInteger(eng.tidy(cloneExprAST(m))); integer {
		return nil, nil, false
	}
	f, _, affine := invTrigAffine(t, variable)
	if !affine {
		return nil, nil, false
	}
	lp := &lpEngine{variable: variable, params: eng.params, memo: map[string]ast.Expr{}, failed: map[string]bool{}, s: eng}
	sym, okS := lp.makeSymbol(call)
	if !okS {
		return nil, nil, false
	}
	p := sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(m), sfbpOne()))
	p1k, p2k := sfbpKey(sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(p), sfbpOne()))), sfbpKey(sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(p), lpInt(2))))
	front := ast.NewDiv(k, ast.NewMul(f, cloneExprAST(p)))
	s = ast.NewMul(cloneExprAST(front), ast.NewPower(cloneExprAST(t), cloneExprAST(p)))
	for _, letter := range sym.letters {
		ti := eng.tidy(substituteSymbolAST(cloneExprAST(t), variable, cloneExprAST(letter.beta)))
		text := fmt.Sprintf("-(%s)*(%s)*(%s)^(%s)/((%s)*(%s))*Hypergeometric2F1(1,%s,%s,(%s)/(%s))", sfbpKey(front), sfbpKey(letter.n),
			sfbpKey(t), p1k, p1k, sfbpKey(ti), p1k, p2k, sfbpKey(t), sfbpKey(ti))
		piece, okP := sfbpParse(text)
		if !okP {
			return nil, nil, false
		}
		tail = sfbpAdd2(tail, piece)
	}
	return s, tail, tail != nil
}

// ihbpAnswer is the route; see the file comment.
func ihbpAnswer(expr ast.Expr, variable string, params []string) (ast.Expr, bool) {
	calls := ihepCalls(expr, variable)
	if len(calls) != 1 || !ihbpAlgebraic(calls[0].Args[0], variable) {
		return nil, false
	}
	call := calls[0]
	image := sfbpReplaceSubexpr(cloneExprAST(expr), sfbpKey(call), ast.NewVar(ihepSymbol))
	p0, p1 := ihepLinear(image, ihepSymbol)
	if p1 == nil || !ihbpAlgebraic(p1, variable) {
		return nil, false
	}
	// binomialSpecial: a remainder x^m*(d+e*x^2)^p/(1+c^2*x^2) with a symbolic p has its Appell F1 only from
	// the binomial builders, which the nested pipeline does not reach (integrate_inverse_circular_by_parts.go).
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}, binomialSpecial: true}
	du, ok := sfbpParse(computeDerivative(call, variable))
	if !ok {
		return nil, false
	}
	s, tail, ok := ihbpAffinePower(p1, call, eng)
	if !ok {
		if s, ok = eng.elementary(eng.tidy(cloneExprAST(p1))); !ok {
			return nil, false
		}
		// exp(p*log(x)) = x^p on the principal branch: the pipeline writes a symbolic power through exp, and an
		// exp in the remainder sends it to the Ei candidates (special_functions_phase3_ei_direct.go).
		s = sfbpExpLogsToPowers(s, variable)
		if tail, ok = eng.elementary(eng.tidy(ast.NewMul(cloneExprAST(s), cloneExprAST(du)))); !ok {
			// S carries a logarithm (P1 = 1/x) beside the radical of D u: the chart of that radical into the
			// polylogarithm ladders (inverse_hyperbolic_radical_chart.go).
			if tail, ok = ihrcAnswer(ast.NewMul(cloneExprAST(s), du), variable, params); !ok {
				return nil, false
			}
		}
	}
	answer := ast.Expr(ast.NewSub(ast.NewMul(s, cloneExprAST(call)), tail))
	if p0 != nil && !sfbpIsZero(eng.tidy(cloneExprAST(p0))) {
		rest, okR := eng.elementary(eng.tidy(cloneExprAST(p0)))
		if !okR {
			return nil, false
		}
		answer = ast.NewAdd(answer, rest)
	}
	return answer, true
}

// inverseHyperbolicAlgebraicByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseHyperbolicAlgebraicByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !ihbpOutermostRequest() {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(ihepCalls(parsed, variable)) != 1 {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	ans, ok := epRun(func() (ast.Expr, bool) { return ihbpAnswer(parsed, variable, params) })
	if !ok || ans == nil {
		return nil, false
	}
	answer := strings.TrimSpace(formatExpr(ans))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-hyperbolic-algebraic-by-parts not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if real, why := ihRealAxisAccept(expr, answer, variable, ihRouteParams(opts, parsed, variable)); !real {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s declined on the real axis for %q: %s\n", "inverse-hyperbolic-algebraic-by-parts", expr, why)
		}
		return nil, false
	}
	reason := "By parts on the inverse hyperbolic call with the algebraic derivative D g/(1-g^2) (NIST Handbook 4.38.11, 4.38.14); the remaining integrals came from nested requests; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-algebraic-by-parts", "Inverse Hyperbolic By Parts (algebraic argument)", reason), true
}
