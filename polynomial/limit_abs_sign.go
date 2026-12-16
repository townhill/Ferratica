package polynomial

// Finite-point limits of abs and sign (Ferratica-w8caq).
//
// abs(u) is continuous but not analytic where u = 0, and sign(u) is continuous exactly where
// u != 0, so the analytic machinery of the limit engine (direct substitution of the VALUE sign(0),
// L'Hopital through the kink, the Taylor-series fallback) is not valid across them:
//
//	sign(x) at 0 came back 0 (the value sgn(0), not a limit: the sides are 1 and -1),
//	sign(x^2) at 0 came back 0 (true limit 1),
//	abs(x) at 5 ground through the series fallback for minutes (it differentiates abs 16 times).
//
// The rule used instead is local. On a one-sided punctured neighbourhood of the point a rational
// argument u keeps one sign: u ~ c*(x-a)^k with c and k read exactly from the Laurent leading term
// (finitePointLeadingTerm), so the sign is sign(c) on the right and sign(c)*(-1)^k on the left.
// On that side abs(u) IS u or -u and sign(u) IS +1 or -1, and the call is replaced by it. The two
// one-sided expressions are then analytic and go through the ordinary engine; the two-sided
// answer is the common value, or "Does not exist" when the sides are certifiably different
// (combineOneSidedLimits). A call whose argument is not a rational function of x, or whose
// leading coefficient has no decidable sign, is left alone, and the engine then declines rather
// than differentiate through it (limitHasUnresolvedNonAnalyticCall).

import (
	"ferratica/ast"
	"errors"
	"math/big"
	"strings"
)

// errLimitUndetermined is the decline the finite-point limit engine reports when no route decides.
var errLimitUndetermined = errors.New("unable to determine limit symbolically")

// limitHasUnresolvedNonAnalyticCall reports whether expr still contains an abs-like or sign-like
// call, i.e. a call at which the analytic limit routes (L'Hopital, series, complex heuristics)
// are not valid.
func limitHasUnresolvedNonAnalyticCall(expr ast.Expr) bool {
	return containsAbsLikeCall(expr) || containsSignLikeCall(expr)
}

// limitIsSyntacticallyRational reports whether expr is built from numbers, symbols, + - * / and
// integer powers only: no function call and no fractional power, so its value is the rational
// function it spells and not a branch-dependent reading of it.
func limitIsSyntacticallyRational(expr ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && limitIsSyntacticallyRational(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return limitIsSyntacticallyRational(n.Left) && limitIsSyntacticallyRational(n.Right)
		case ast.BinaryPow:
			exp, ok := evalNumericRationalConstant(n.Right)
			if !ok || exp == nil || !exp.IsInt() {
				return false
			}
			return limitIsSyntacticallyRational(n.Left)
		}
		return false
	default:
		return false
	}
}

// limitSideSign is the sign of the rational expression u on the right (side > 0) or left
// (side < 0) of a finite point: 0 for an identically zero u, and ok = false when u is not a
// rational function of the variable or its leading coefficient has no decidable sign (a free
// parameter, or an algebraic constant).
func limitSideSign(u ast.Expr, variable string, point ast.Expr, side int) (int, bool) {
	// The rational model must be rational as WRITTEN. The field builder reads sqrt(x^2) as x and
	// (x^2)^(1/2) likewise, which is the abstract field element and not the principal value
	// (sqrt(x^2) = |x| on the reals), so a sign read off that model is wrong on the left of 0.
	if !limitIsSyntacticallyRational(u) {
		return 0, false
	}
	lead, ok, err := finitePointLeadingTerm(u, variable, point)
	if err != nil || !ok {
		return 0, false
	}
	if lead.zero {
		return 0, true
	}
	sign := getSignOfRationalFunc(lead.coeff)
	if sign == 0 {
		return 0, false
	}
	if side < 0 && lead.exp&1 != 0 {
		sign = -sign
	}
	return sign, true
}

// limitResolveAbsSignOnSide replaces the abs-like and sign-like calls of expr by the expression
// they equal on the given side of the point. Calls are resolved innermost first, so abs(sign(x))
// is decided from the already-resolved argument. A call it cannot decide is kept (with its
// arguments resolved). replaced counts the calls resolved.
func limitResolveAbsSignOnSide(expr ast.Expr, variable string, point ast.Expr, side int) (out ast.Expr, replaced int) {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr, 0
		}
		inner, count := limitResolveAbsSignOnSide(n.Expr, variable, point, side)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, count
	case *ast.BinaryExpr:
		if n == nil {
			return expr, 0
		}
		left, lc := limitResolveAbsSignOnSide(n.Left, variable, point, side)
		right, rc := limitResolveAbsSignOnSide(n.Right, variable, point, side)
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, lc + rc
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr, 0
		}
		args := make([]ast.Expr, len(n.Args))
		total := 0
		for i, arg := range n.Args {
			var c int
			args[i], c = limitResolveAbsSignOnSide(arg, variable, point, side)
			total += c
		}
		rebuilt := ast.NewCall(n.Callee.Name, args...)
		if len(args) != 1 || (!isAbsLikeName(n.Callee.Name) && !isSignLikeName(n.Callee.Name)) {
			return rebuilt, total
		}
		if limitHasUnresolvedNonAnalyticCall(args[0]) {
			return rebuilt, total
		}
		sign, ok := limitSideSign(args[0], variable, point, side)
		if !ok {
			return rebuilt, total
		}
		if isSignLikeName(n.Callee.Name) {
			return ast.NewNumberLiteral(big.NewRat(int64(sign), 1)), total + 1
		}
		switch {
		case sign > 0:
			return cloneExprAST(args[0]), total + 1
		case sign < 0:
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(args[0])}, total + 1
		default:
			return zeroExprAST(), total + 1
		}
	default:
		return expr, 0
	}
}

// limitResolveAbsSignFinitePoint decides the finite-point limit of an expression containing
// abs/sign calls by one-sided resolution (see the file comment). handled is false when no call
// could be resolved, in which case nothing was decided and the caller continues; once handled the
// answer (or the decline error) is final.
func limitResolveAbsSignFinitePoint(parsed ast.Expr, variable string, point ast.Expr, dir string, budget int, traceCtx *limitTraceContext) (out string, sidesCertified bool, handled bool, err error) {
	if !limitHasUnresolvedNonAnalyticCall(parsed) || (point != nil && containsComplexLiteralOrI(point)) {
		return "", false, false, nil
	}

	var right, left ast.Expr
	rightCount, leftCount := 0, 0
	if dir != "-" {
		right, rightCount = limitResolveAbsSignOnSide(parsed, variable, point, 1)
	}
	if dir != "+" {
		left, leftCount = limitResolveAbsSignOnSide(parsed, variable, point, -1)
	}
	if rightCount+leftCount == 0 {
		return "", false, false, nil
	}

	out, sidesCertified, err = limitFinitePointFromSides(right, left, variable, point, dir, budget, traceCtx, limitSideNarration{
		title:  "Sign resolution",
		right:  "On the right of the point every abs/sign argument keeps one sign, so the call is replaced by its value there.",
		left:   "On the left of the point every abs/sign argument keeps one sign, so the call is replaced by its value there.",
		same:   "Every abs/sign argument keeps the same sign on both sides of the point, so the call is replaced by its value there.",
		differ: "An abs/sign argument changes sign at the point, so the two one-sided limits are computed separately.",
		result: "Compared the right-hand limit ",
	})
	return out, sidesCertified, true, err
}

// limitSideNarration is the trace wording of limitFinitePointFromSides for one kind of one-sided
// resolution (abs/sign arguments, principal roots on the cut).
type limitSideNarration struct {
	title, right, left, same, differ, result string
}

// limitFinitePointFromSides decides a finite-point limit from the expression right that equals the
// original on a right punctured neighbourhood of the point and the expression left that equals it
// on a left one (either is nil for a one-sided request in the other direction). Both are analytic
// where the original was not, so they go through the ordinary engine; the two-sided answer is the
// common value, or "Does not exist" when the sides are certifiably different.
func limitFinitePointFromSides(right, left ast.Expr, variable string, point ast.Expr, dir string, budget int, traceCtx *limitTraceContext, say limitSideNarration) (out string, sidesCertified bool, err error) {
	// The one-sided runs are bookkeeping, not part of the story: keep the caller's switches but
	// not its tracer (as limitFromOneSidedLHopital does).
	var quiet *limitTraceContext
	if traceCtx != nil {
		quiet = &limitTraceContext{
			tracer:                   NoOpTracer{},
			disableSeriesFallback:    traceCtx.disableSeriesFallback,
			disableComplexHeuristics: traceCtx.disableComplexHeuristics,
		}
	}
	oneSided := func(expr ast.Expr, side string) (string, error) {
		res, _, runErr := limitAtFinitePointStringCert(expr, variable, point, side, budget, quiet)
		return res, runErr
	}

	switch dir {
	case "+":
		traceLimitStep(traceCtx, say.title, say.right, formatExpr(right))
		res, runErr := oneSided(right, "+")
		return res, false, runErr
	case "-":
		traceLimitStep(traceCtx, say.title, say.left, formatExpr(left))
		res, runErr := oneSided(left, "-")
		return res, false, runErr
	}

	// Two-sided. When both sides give the same expression it is a punctured-neighbourhood
	// identity and the ordinary two-sided limit applies (abs(x) at 5, sign(x^2) at 0).
	if formatExpr(right) == formatExpr(left) {
		traceLimitStep(traceCtx, say.title, say.same, formatExpr(right))
		return limitAtFinitePointStringCert(right, variable, point, "", budget, traceCtx)
	}
	traceLimitStep(traceCtx, say.title, say.differ, "right: "+formatExpr(right)+"; left: "+formatExpr(left))
	rightOut, runErr := oneSided(right, "+")
	if runErr != nil {
		return "", false, runErr
	}
	leftOut, runErr := oneSided(left, "-")
	if runErr != nil {
		return "", false, runErr
	}
	if combined, ok := combineOneSidedLimits(rightOut, leftOut); ok {
		traceLimitStep(traceCtx, say.title+" result", say.result+rightOut+" with the left-hand limit "+leftOut+".", combined)
		return combined, combined == limitDoesNotExist, nil
	}
	// Closed forms with a free parameter (i*sqrt(a^2+1) against -i*sqrt(a^2+1)) are not comparable
	// numerically: prove the difference of the two computed limits nonzero instead.
	if limitSidesCertifiedDifferent(rightOut, leftOut, variable, point) {
		traceLimitStep(traceCtx, say.title+" result", say.result+rightOut+" with the left-hand limit "+leftOut+", whose difference is a nonzero constant.", limitDoesNotExist)
		return limitDoesNotExist, true, nil
	}
	return "", false, errLimitUndetermined
}

// limitJumpCallBlocksSubstitution reports whether expr contains a call that is discontinuous at
// the limit point or whose continuity there cannot be shown: sign(u) and heaviside(u) with u not
// provably nonzero at the point, and floor/ceil/trunc/round(u) with u(point) not provably away
// from their jumps. Substituting the point into such a call yields the call's VALUE there
// (sgn(0) = 0), which is not the limit. abs is continuous and needs no guard.
func limitJumpCallBlocksSubstitution(expr ast.Expr, variable string, point ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && limitJumpCallBlocksSubstitution(n.Expr, variable, point)
	case *ast.BinaryExpr:
		return n != nil && (limitJumpCallBlocksSubstitution(n.Left, variable, point) ||
			limitJumpCallBlocksSubstitution(n.Right, variable, point))
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		for _, arg := range n.Args {
			if limitJumpCallBlocksSubstitution(arg, variable, point) {
				return true
			}
		}
		if len(n.Args) != 1 {
			return false
		}
		arg := n.Args[0]
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch {
		case isSignLikeName(name), name == "signum", name == "csgn", name == "heaviside":
			// A call whose argument does not involve the variable is constant on the neighbourhood.
			if !containsVariable(arg, variable) {
				return false
			}
			return !limitArgCertifiedNonzeroAtPoint(arg, variable, point)
		case name == "floor", name == "ceil", name == "ceiling", name == "trunc":
			r, ok := limitRationalValueAtPoint(arg, variable, point)
			return !ok || r.IsInt()
		case name == "round":
			r, ok := limitRationalValueAtPoint(arg, variable, point)
			if !ok {
				return true
			}
			// round jumps at the half-integers.
			return new(big.Rat).Mul(r, big.NewRat(2, 1)).IsInt() && !r.IsInt()
		}
		return false
	default:
		return false
	}
}

// limitRationalValueAtPoint is the exact rational value of expr at variable = point, if it has one.
func limitRationalValueAtPoint(expr ast.Expr, variable string, point ast.Expr) (*big.Rat, bool) {
	value := foldKnownZeroValues(substituteSymbolAST(cloneExprAST(expr), variable, cloneExprAST(point)))
	return evalNumericRationalConstant(value)
}

// limitArgCertifiedNonzeroAtPoint reports whether expr(point) is a constant that is provably not 0.
// A value that mentions a free parameter does not qualify: the parameter may well be 0, and
// sign(x + a) at x = 0 is then discontinuous.
func limitArgCertifiedNonzeroAtPoint(expr ast.Expr, variable string, point ast.Expr) bool {
	if limitEvalStatus(expr, variable, point) != pointEvaluationNonzero {
		return false
	}
	value := foldKnownZeroValues(substituteSymbolAST(cloneExprAST(expr), variable, cloneExprAST(point)))
	return limitTextIsCertifiedNonzeroConstant(formatExpr(value))
}

// limitStandIn records a variable-free abs/sign call replaced by a fresh symbol.
type limitStandIn struct {
	name string
	call ast.Expr
}

// limitAbstractConstantNonAnalyticCalls replaces every abs-like and sign-like call whose argument
// does not involve the variable by a fresh symbol. Such a call is a constant of the limit
// (abs(a) is a number as x varies), and the engine's routes would otherwise decline on it.
//
// The stand-in is fresh against EVERY expression it can meet: the integrand, the variable, the
// stand-ins already chosen, and the limit POINT. The point reaches the answer (abs(a)*x at k is
// k*abs(a)), so a stand-in that shared a name with a symbol of the point would be replaced in the
// point's occurrence too on restoration: abs(a)*x at k came back abs(a)^2 and sign(a)+x at k came
// back 2*sgn(a) (Ferratica-w8caq, review of PR #291). point may be nil for a point with no
// symbols.
func limitAbstractConstantNonAnalyticCalls(expr ast.Expr, variable string, point ast.Expr) (ast.Expr, []limitStandIn) {
	var standIns []limitStandIn
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n == nil {
				return e
			}
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			if n == nil {
				return e
			}
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.CallExpr:
			if n == nil || n.Callee == nil {
				return e
			}
			if len(n.Args) == 1 && (isAbsLikeName(n.Callee.Name) || isSignLikeName(n.Callee.Name)) && !containsVariable(n.Args[0], variable) {
				used := ast.Expr(ast.NewAdd(expr, ast.NewVariable(variable)))
				if point != nil {
					used = ast.NewAdd(used, point)
				}
				for _, si := range standIns {
					used = ast.NewAdd(used, ast.NewVariable(si.name))
				}
				name := chooseFreshAuxVar(used, "k")
				standIns = append(standIns, limitStandIn{name: name, call: cloneExprAST(e)})
				return ast.NewVariable(name)
			}
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				args[i] = walk(arg)
			}
			return ast.NewCall(n.Callee.Name, args...)
		default:
			return e
		}
	}
	out := walk(expr)
	return out, standIns
}

// limitRestoreStandIns substitutes the recorded calls back into a limit result.
func limitRestoreStandIns(result string, standIns []limitStandIn) string {
	switch strings.TrimSpace(result) {
	case limitPositiveInfinity, limitNegativeInfinity, limitDoesNotExist, "":
		return result
	}
	parsed, err := parseStandaloneExpr(result)
	if err != nil {
		return result
	}
	for _, si := range standIns {
		parsed = substituteSymbolAST(parsed, si.name, cloneExprAST(si.call))
	}
	return formatExpr(parsed)
}
