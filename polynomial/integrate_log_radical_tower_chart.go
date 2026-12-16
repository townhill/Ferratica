package polynomial

// Logarithms over a TOWER of linear square roots: the polynomial chart into the logarithm-polylogarithm
// engine (Ferratica-b20d3; RUBI Bondarenko lines 6, 7 and 29).
//
//	log(1+x)/(x*sqrt(1+sqrt(1+x))),   log(1+x)*sqrt(1+sqrt(1+x))/x,   log(x+sqrt(1+x))/(1+x^2).
//
// THE CLASS. The square roots of the integrand form one chain
//
//	y_1 = sqrt(a_1 + b_1*x),   y_2 = sqrt(a_2 + b_2*y_1),   ...,   y_n = sqrt(a_n + b_n*y_(n-1)),
//
// with a_j, b_j free of x and b_j != 0 (every sqrt call that depends on x is one of the y_j), and after the
// substitution below the integrand is in the class of lpCore: a rational cofactor times a polynomial in
// logarithms whose derivatives are rational.
//
// THE CHART. With t = y_n,
//
//	y_(j-1) = (y_j^2 - a_j)/b_j   (j = n, ..., 2),      x = (y_1^2 - a_1)/b_1,
//
// so every y_j and x are POLYNOMIALS in t over Q(params), and dx = x'(t) dt. Each identity is sqrt(z)^2 = z,
// true for every value of the square root, so x(t(x)) = x and y_j(t(x)) = y_j on every branch: the chart
// carries no unwinding term (Corless-Jeffrey, The Unwinding Number, SIGSAM Bull. 30(2) 1996, section 3).
// The image f(x(t), y_1(t), ..., t)*x'(t) is integrated by lpCore (NIST Handbook 25.12.1-25.12.2,
// d/dz Li_2(z) = -log(1-z)/z); each image call is then replaced by the user's call and t by the user's
// outermost radical.
//
// The caller certifies the answer against the ORIGINAL integrand by complex AD and on the real axis
// (lpRouteOutcome). A decline is "not handled", never a verdict. A POST-FAILURE fallback, outermost
// request only, tried after every older logarithm route.

import (
	"sort"
	"strings"

	"ferratica/ast"
)

// lrtMaxHeight bounds the height of the tower (x has degree 2^n in t).
const lrtMaxHeight = 3

// lrtLevel is one radical y_j = sqrt(a + b*w), w the radical below (or x at the bottom).
type lrtLevel struct {
	call *ast.CallExpr
	key  string
	a, b ast.Expr
}

// lrtCollect lists the distinct sqrt calls of e that depend on the variable.
func lrtCollect(e ast.Expr, variable string, out map[string]*ast.CallExpr) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if c, ok := lqrIsSqrtCall(n); ok && containsVariable(c, variable) {
			out[sfbpKey(c)] = c
		}
		for _, a := range n.Args {
			lrtCollect(a, variable, out)
		}
	case *ast.BinaryExpr:
		lrtCollect(n.Left, variable, out)
		lrtCollect(n.Right, variable, out)
	case *ast.UnaryExpr:
		lrtCollect(n.Expr, variable, out)
	}
}

// lrtAffine reads arg = a + b*w for the symbol w, with a, b free of w and of the variable and b != 0.
func lrtAffine(arg ast.Expr, w, variable string, s *sfbpEngine) (a, b ast.Expr, ok bool) {
	if !sfbpIsPolynomial(arg, w) {
		return nil, nil, false
	}
	b = s.tidy(computeDerivativeAST(arg, w))
	if containsVariable(b, w) || sfbpIsZero(b) {
		return nil, nil, false
	}
	a = s.tidy(substituteSymbolAST(cloneExprAST(arg), w, sfbpZero()))
	if w != variable && (containsVariable(a, variable) || containsVariable(b, variable)) {
		return nil, nil, false
	}
	return a, b, true
}

// lrtTower orders the radicals of work as a chain, outermost first, or declines.
func lrtTower(work ast.Expr, variable string, s *sfbpEngine) ([]lrtLevel, bool) {
	found := map[string]*ast.CallExpr{}
	lrtCollect(work, variable, found)
	if len(found) == 0 || len(found) > lrtMaxHeight {
		return nil, false
	}
	keys := make([]string, 0, len(found))
	for k := range found {
		keys = append(keys, k)
	}
	// A radical contains every radical below it, so its text is strictly longer.
	sort.Slice(keys, func(i, j int) bool {
		if len(keys[i]) != len(keys[j]) {
			return len(keys[i]) > len(keys[j])
		}
		return keys[i] < keys[j]
	})
	levels := make([]lrtLevel, len(keys))
	for i, k := range keys {
		lv := lrtLevel{call: found[k], key: k}
		arg := found[k].Args[0]
		if i == len(keys)-1 {
			a, b, ok := lrtAffine(arg, variable, variable, s)
			if !ok {
				return nil, false
			}
			lv.a, lv.b = a, b
		} else {
			wName := freshVariableName("wrt", work)
			inner := lqrReplaceRadical(cloneExprAST(arg), keys[i+1], ast.NewVar(wName))
			a, b, ok := lrtAffine(inner, wName, variable, s)
			if !ok {
				return nil, false
			}
			lv.a, lv.b = a, b
		}
		levels[i] = lv
	}
	return levels, true
}

// lrtAnswer integrates work (already renamed) by the chart and returns the answer in x with the user's calls.
func lrtAnswer(work ast.Expr, variable string, safe []string) (ast.Expr, bool) {
	s := &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	if !lpMentionsLog(work, variable) {
		return nil, false
	}
	levels, ok := lrtTower(work, variable, s)
	if !ok {
		lpDebug("radical tower chart: the radicals are not one chain of linear square roots")
		return nil, false
	}
	tName := freshVariableName("trt", work)
	// y_j as polynomials in t, outermost first, then x.
	current := ast.Expr(ast.NewVar(tName))
	withY := cloneExprAST(work)
	for _, lv := range levels {
		withY = lqrReplaceRadical(withY, lv.key, current)
		below := ast.NewDiv(ast.NewSub(ast.NewPower(cloneExprAST(current), lpInt(2)), cloneExprAST(lv.a)), cloneExprAST(lv.b))
		current = s.tidy(below)
	}
	xOfT := current
	if lqrHasRadical(withY, variable) {
		return nil, false
	}
	jac := s.tidy(computeDerivativeAST(xOfT, tName))
	calls := map[string]ast.Expr{}
	lpMobiusCalls(withY, variable, xOfT, calls)
	image := ast.NewMul(substituteSymbolAST(cloneExprAST(withY), variable, xOfT), jac)
	inT, ok := lpCore(image, tName, safe)
	if !ok {
		lpDebug("radical tower chart: lpCore declined the image")
		return nil, false
	}
	for key, call := range calls {
		inT = sfbpReplaceSubexpr(inT, key, cloneExprAST(call))
	}
	return substituteSymbolAST(inT, tName, cloneExprAST(levels[0].call)), true
}

// lrtRun is the chart run through the shared request preparation.
func lrtRun(parsed ast.Expr, variable string, params []string) (string, bool) {
	return lpAnswerVia(parsed, variable, params, lrtAnswer)
}

// logRadicalTowerChartFallbackOutcome is the post-failure route of integrateExprPipeline for this class.
func logRadicalTowerChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !strings.Contains(expr, "sqrt") {
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): with t the outermost of a chain of " +
		"linear square roots, every radical and x are polynomials in t on every branch (sqrt(z)^2 = z); the image, a rational cofactor " +
		"times logarithms with rational derivatives, was reduced to logarithms and dilogarithms (NIST Handbook 25.12.1-25.12.2) and " +
		"carried back with the user's calls and radicals. The answer was checked against the original integrand by complex AD and on the real axis."
	return lpRouteOutcome(expr, variable, failed, opts, user, "log-radical-tower-chart", lrtRun, "log-radical-tower-chart", "Logarithm Radical-Tower Chart Reduction", reason)
}
