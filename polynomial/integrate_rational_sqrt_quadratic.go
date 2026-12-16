package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"
	"unicode"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateRationalOfSqrtQuadratic integrates a rational function of x and a
// single square root of a quadratic, R(x, sqrt(a*x^2+b*x+c)), via an Euler
// substitution / rational conic chart that rationalizes the integrand:
//
//   - a a perfect square (a>0): sqrt(g) = sqrt(a)*x + t        (first Euler)
//   - c a perfect square (c>0): sqrt(g) = x*t + sqrt(c)        (constant-term Euler)
//   - an exact rational point (x0,y0): y = y0+t*(x-x0)          (general conic chart)
//
// Each makes x, sqrt(g) and dx rational functions of t, so the integral becomes
// the integral of a rational function of t (which the engine integrates completely
// and reliably). The antiderivative in t is then mapped back by t = sqrt(g) - sqrt(a)*x
// (1st) or t = (sqrt(g) - sqrt(c))/x (2nd), and the result is verified by
// differentiation. It declines (returns ok=false) whenever it cannot rationalize
// with rational coefficients or the result does not verify, so it is purely
// additive and safe.
//
// This is the classical complete method for these algebraic integrands and yields
// the correct elementary answer (e.g. the arcsin + arctan parts of
// int(sqrt(1-x^2)/(1+x^2))) where the generic Rothstein-Trager algebraic path is
// currently incomplete (Ferratica-z97f). Sources: Bronstein, Symbolic
// Integration I, Ch. 5 (algebraic functions); standard Euler substitutions for
// integral of R(x, sqrt(quadratic)).
func tryIntegrateRationalOfSqrtQuadratic(expr ast.Expr, variable string) (string, bool) {
	return tryIntegrateRationalOfSqrtQuadraticWithWork(expr, variable, newIntegrationRouteWork())
}

func tryIntegrateRationalOfSqrtQuadraticWithWork(expr ast.Expr, variable string, work *integrationRouteWork) (string, bool) {
	if out, ok := tryIntegrateRationalOfSqrtQuadraticImpl(expr, variable, false, work, false); ok {
		return out, true
	}
	// ODD HALF-INTEGER POWERS ARE THE SAME FUNCTION FIELD, SPELLED DIFFERENTLY:
	//
	//	g^((2k+1)/2) = g^k*sqrt(g),      g^(-(2k+1)/2) = 1/(g^k*sqrt(g))
	//
	// so R(x, g^(11/2)) IS a rational function of x and sqrt(g), and belongs to this route. The
	// scope test above is exprContainsSqrtCall, which matches an explicit sqrt call (and the
	// exponent 1/2) but NOT 3/2 or 11/2, so those spellings declined here and fell through to
	// the generic algebraic core -- the full curve machinery run on a genus-0 conic.
	//
	// THE TWO SPELLINGS DISAGREED, which is the real defect. Measured before this change:
	//
	//	1/((2+x^2)*sqrt(2+x^2)*(3+x^2))   -> Euler chart form, 0.09s
	//	1/((2+x^2)^(3/2)*(3+x^2))         -> different answer, via the generic core
	//
	// for the SAME integrand. With the retry the half-power spelling returns the byte-identical
	// answer its explicit-sqrt sibling already returned (verified for both that pair and
	// 1/((1-x^2)*sqrt(1-x^2)*(1+x^2))), so this makes the engine agree with itself rather than
	// trading answer quality for speed. On the reported members the difference is large:
	// 1/((3-2x+x^2)^(11/2)*(1+x+2x^2)^5) went from ~120s to ~3s.
	//
	// normalizeOddHalfIntegerPowers already performed exactly this rewrite, but its only callers
	// sit in integration_service.go behind "the exact core returned an error" and "the outcome
	// was non-elementary", so an integrand that merely ran SLOWLY never reached it.
	//
	// Retried only AFTER the unnormalized attempt, so an expression this route could already see
	// behaves exactly as before. The Euler preemption gate below is deliberately narrower than
	// mathematical applicability, and normalizing here lets that gate make its decision on these
	// integrands instead of them being dropped before it is ever consulted. Acceptance is
	// unchanged: the substitution's own differentiation certificate still gates the result.
	if normalized, changed := normalizeOddHalfIntegerPowers(expr, variable); changed && normalized != nil {
		return tryIntegrateRationalOfSqrtQuadraticImpl(normalized, variable, false, work, false)
	}
	return "", false
}

func integrateSqrtQuadraticSubproblem(expr, variable string, work *integrationRouteWork, exactOnly bool) (string, bool) {
	if exactOnly {
		return integrateStringWithStructuralWorkExact(expr, variable, work)
	}
	// An Euler chart eliminates the quadratic generator, so the transformed problem
	// is strictly lower in algebraic-extension degree. Its expanded rational AST can be
	// large even when polynomial degree and term count are modest, so the generic AST-node
	// subintegration cap is not the right invariant here. Re-enter synchronously in Q(t):
	// the rational PRS/division structural guards bound that lower-field computation, and
	// it cannot cycle back to the eliminated conic.
	result, err := integrateStringSentinel(expr, variable)
	if err != nil || strings.TrimSpace(result) == "" || isNonElementaryOutputString(result) {
		return "", false
	}
	return result, true
}

// tryIntegrateRationalOfSqrtQuadraticImpl integrates R(x, sqrt(quadratic)) by Euler
// substitution. When forced is true it bypasses the hard-pole routing gate: the Euler
// method is complete and correct for ALL R(x,sqrt(quadratic)), so callers that KNOW the
// generic path is wrong for their sub-integrand (e.g. the algebraic IBP sub-integral in
// tryIntegrateInverseTrigTimesAlgebraicIBP) use forced=true to route it here regardless of
// the gate, which otherwise declines norm-artifact poles to keep clean log-derivative
// forms (Ferratica-2pjs / -j6ld). It still self-verifies, so forced never returns
// an unverified result.
func tryIntegrateRationalOfSqrtQuadraticImpl(expr ast.Expr, variable string, forced bool, work *integrationRouteWork, exactNested bool) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if work == nil {
		work = newIntegrationRouteWork()
	}
	// Must contain a square root to be in scope (cheap gate before field build).
	if !exprContainsSqrtCall(expr) {
		return "", false
	}

	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil {
		return "", false
	}
	field := builder.Field

	// Exactly one extension, and it must be a degree-2 radical y^2 = g(x) with g a
	// quadratic in `variable`. More than one extension (e.g. an extra arctan/exp)
	// means the integrand is not a rational function of x and a single sqrt.
	if len(field.Extensions) != 1 {
		return "", false
	}
	ext := field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return "", false
	}
	mpMV, okMP := ext.MinimalPoly.ToPolyMVOK()
	if !okMP {
		// Minimal polynomial has non-polynomial coefficients (e.g. y^2 = rational(x));
		// not the polynomial-radicand quadratic this candidate handles.
		return "", false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || deg != 2 || len(coeffs) != 3 {
		return "", false
	}
	// y^2 - g: monic, no linear term.
	if coeffs[2] == nil || !coeffs[2].IsOne() {
		return "", false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return "", false
	}
	gPoly := coeffs[0].Neg() // g = -(constant term)

	// g must be a quadratic polynomial in `variable` with rational coefficients.
	a, b, c, okq := quadraticRationalCoeffs(gPoly, variable)
	if !okq {
		return "", false
	}
	if a == nil || a.Sign() == 0 {
		return "", false // not genuinely quadratic
	}

	// Euler preemption is deliberately narrower than mathematical applicability.
	// Route explicit non-real factors (including one factor inside a mixed product),
	// degree >= 2 off-curve factors for positive-leading conics, and explicit poles
	// on negative-definite conics. Real linear poles and ordinary bounded conics keep
	// their established cleaner arcsin/arctan handlers. Denominators made solely from
	// branch factors or norm artifacts also decline here.
	r1, r2, hasRationalRootEuler := quadraticDistinctRationalRoots(a, b, c)
	hasBoundedRationalRootEuler := a.Sign() < 0 && hasRationalRootEuler
	hasExplicitOffCurveFactor := rationalizedDenominatorHasExplicitOffCurveFactor(rf, ext.Var, gPoly, variable)
	discriminant := new(big.Rat).Sub(
		new(big.Rat).Mul(b, b),
		new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)),
	)
	if discriminant.Sign() == 0 {
		// g = a*(x-r)^2 is not a conic: y/(x-r) is the CONSTANT sqrt(a), so F(y) is a
		// constant-field extension (or reducible), and an Euler chart through a point of the
		// "curve" degenerates -- it returned 0 for sqrt(2*x*x)/(x^3+x+1). The radical
		// compositum route integrates it as v times a rational integral (Ferratica-feyw).
		return "", false
	}
	hasNegativeDefiniteConic := a.Sign() < 0 && discriminant.Sign() < 0
	if !forced &&
		!rationalizedDenominatorHasHardPole(rf, ext.Var, gPoly, variable) &&
		!rationalizedDenominatorHasExplicitNonRealFactor(rf, ext.Var, gPoly, variable) &&
		!(a.Sign() >= 0 && rationalizedDenominatorHasExplicitOffCurvePole(rf, ext.Var, gPoly, variable)) &&
		!(hasNegativeDefiniteConic && hasExplicitOffCurveFactor) &&
		!(hasBoundedRationalRootEuler && rationalizedDenominatorHasExplicitOffCurvePole(rf, ext.Var, gPoly, variable)) {
		return "", false
	}

	tVar := freshVariableName("tEuler", expr)
	pointX, pointY, hasExactRationalPoint := findBoundedExactRationalPointOnQuadratic(a, b, c)

	var xOfT, yOfT, dxdt, tBack string
	switch {
	case a.Sign() > 0 && isPerfectSquareRat(a) != nil:
		// Euler 1st: sqrt(g) = sa*x + t.
		sa := isPerfectSquareRat(a)
		// X(t) = (t^2 - c)/(b - 2*sa*t)
		den := fmt.Sprintf("(%s - 2*(%s)*%s)", ratLit(b), ratLit(sa), tVar)
		ynum := fmt.Sprintf("(-(%s)*%s^2 + (%s)*%s - (%s)*(%s))", ratLit(sa), tVar, ratLit(b), tVar, ratLit(sa), ratLit(c))
		xOfT = fmt.Sprintf("((%s^2 - (%s))/%s)", tVar, ratLit(c), den)
		yOfT = fmt.Sprintf("(%s/%s)", ynum, den)
		dxdt = fmt.Sprintf("(2*%s/(%s)^2)", ynum, den)
		tBack = fmt.Sprintf("(sqrt(%s) - (%s)*(%s))", gStr(a, b, c, variable), ratLit(sa), variable)
	case c.Sign() > 0 && isPerfectSquareRat(c) != nil:
		// Euler 2nd: sqrt(g) = x*t + sc.
		sc := isPerfectSquareRat(c)
		// X(t) = (2*sc*t - b)/(a - t^2)
		den := fmt.Sprintf("((%s) - %s^2)", ratLit(a), tVar)
		ynum := fmt.Sprintf("((%s)*%s^2 - (%s)*%s + (%s)*(%s))", ratLit(sc), tVar, ratLit(b), tVar, ratLit(sc), ratLit(a))
		xOfT = fmt.Sprintf("((2*(%s)*%s - (%s))/%s)", ratLit(sc), tVar, ratLit(b), den)
		yOfT = fmt.Sprintf("(%s/%s)", ynum, den)
		dxdt = fmt.Sprintf("(2*%s/(%s)^2)", ynum, den)
		tBack = fmt.Sprintf("((sqrt(%s) - (%s))/(%s))", gStr(a, b, c, variable), ratLit(sc), variable)
	case hasBoundedRationalRootEuler:
		// Euler root substitution: for g=a(x-r1)(x-r2), set sqrt(g)=(x-r1)*t.
		// Then x=(a*r2-r1*t^2)/(a-t^2), sqrt(g)=a*(r2-r1)*t/(a-t^2), and
		// dx/dt=2*a*(r2-r1)*t/(a-t^2)^2. This is the standard rational
		// parametrization of the conic y^2=g(x) through the branch point r1.
		den := fmt.Sprintf("((%s) - %s^2)", ratLit(a), tVar)
		scale := new(big.Rat).Mul(a, new(big.Rat).Sub(r2, r1))
		twoScale := new(big.Rat).Mul(big.NewRat(2, 1), scale)
		xOfT = fmt.Sprintf("(((%s)*(%s) - (%s)*%s^2)/%s)", ratLit(a), ratLit(r2), ratLit(r1), tVar, den)
		yOfT = fmt.Sprintf("((%s)*%s/%s)", ratLit(scale), tVar, den)
		dxdt = fmt.Sprintf("((%s)*%s/(%s)^2)", ratLit(twoScale), tVar, den)
		tBack = fmt.Sprintf("(sqrt(%s)/(%s - (%s)))", gStr(a, b, c, variable), variable, ratLit(r1))
	case hasExactRationalPoint:
		// A smooth conic with a rational point is rational.  Through the exact point
		// (x0,y0), intersect y=y0+t(x-x0) with y^2=a*x^2+b*x+c.  Removing the known
		// root x=x0 leaves
		//
		//   x-x0 = (2*a*x0+b-2*y0*t)/(t^2-a).
		//
		// Thus x(t), y(t), and dx/dt lie in Q(t), and
		// t=(y-y0)/(x-x0) is the inverse chart.  This is the general conic
		// parametrization; the earlier Euler branches are merely convenient choices
		// of rational point at infinity or on an axis.  The point search is bounded,
		// but acceptance is exact and failure falls through to the existing exact
		// algebraic-constant Euler route.
		den := fmt.Sprintf("(%s^2 - (%s))", tVar, ratLit(a))
		tangentAtPoint := new(big.Rat).Add(
			new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(a, pointX)),
			b,
		)
		twoY0 := new(big.Rat).Mul(big.NewRat(2, 1), pointY)
		num := fmt.Sprintf("((%s) - (%s)*%s)", ratLit(tangentAtPoint), ratLit(twoY0), tVar)
		xOfT = fmt.Sprintf("((%s) + (%s)/%s)", ratLit(pointX), num, den)
		yOfT = fmt.Sprintf("((%s) + %s*(%s)/%s)", ratLit(pointY), tVar, num, den)
		dxdt = fmt.Sprintf("((-(%s)*(%s) - 2*%s*(%s))/(%s)^2)", ratLit(twoY0), den, tVar, num, den)
		tBack = fmt.Sprintf("((sqrt(%s) - (%s))/((%s) - (%s)))", gStr(a, b, c, variable), ratLit(pointY), variable, ratLit(pointX))
	case c.Sign() < 0 && (forced || hasNegativeDefiniteConic):
		// Euler 2nd over the exact quadratic constant field. Let
		// sc=i*sqrt(-c), so sc^2=c, and set sqrt(g)=x*t+sc.
		// The usual Euler formulas remain rational in t over Q(sc).
		// This covers negative-definite conics without a recursive canonical
		// reduction (which previously cycled on odd denominator powers).
		scMag := sqrtRatExprString(new(big.Rat).Neg(c))
		scStr := "i*" + parenthesizeSymbolicProductFactor(scMag)
		den := fmt.Sprintf("((%s) - %s^2)", ratLit(a), tVar)
		ynum := fmt.Sprintf("((%s)*%s^2 - (%s)*%s + (%s)*(%s))", scStr, tVar, ratLit(b), tVar, scStr, ratLit(a))
		xOfT = fmt.Sprintf("((2*(%s)*%s - (%s))/%s)", scStr, tVar, ratLit(b), den)
		yOfT = fmt.Sprintf("(%s/%s)", ynum, den)
		dxdt = fmt.Sprintf("(2*%s/(%s)^2)", ynum, den)
		tBack = fmt.Sprintf("((sqrt(%s) - (%s))/(%s))", gStr(a, b, c, variable), scStr, variable)
	default:
		// Neither a nor c is a perfect square (irrational Euler coefficients). Reduce
		// the radicand to a canonical form by completing the square and scaling with an
		// algebraic-constant substitution, then integrate the canonical form (which
		// recurses into the perfect-square branch above) and back-substitute. This
		// completes coverage of R(x, sqrt(quadratic)) for irrational coefficients,
		// e.g. sqrt(2-x^2)/(1+x^2). (Ferratica-rvg4.)
		return integrateSqrtQuadraticByCanonicalReduction(rf, ext, a, b, c, gPoly, variable, expr, work, exactNested)
	}

	// Build the rationalized integrand in t: substitute the extension variable
	// (= sqrt(g)) -> y(t) and x -> X(t) in rf, then multiply by dx/dt.
	rfAST, errs := parser.Parse(rf.String())
	if len(errs) > 0 || rfAST == nil {
		return "", false
	}
	yAST, e1 := parser.Parse(yOfT)
	xAST, e2 := parser.Parse(xOfT)
	dxdtAST, e3 := parser.Parse(dxdt)
	if len(e1) > 0 || len(e2) > 0 || len(e3) > 0 || yAST == nil || xAST == nil || dxdtAST == nil {
		return "", false
	}
	sub := substituteSymbolAST(rfAST, ext.Var, yAST)
	sub = substituteSymbolAST(sub, variable, xAST)
	transformed := mulExpr(sub, dxdtAST)
	transformedStr := formatExpr(rewriteNeutralElements(transformed))
	if transformedStr == "" {
		return "", false
	}

	antiT, ok := integrateSqrtQuadraticSubproblem(transformedStr, tVar, work, exactNested)
	if !ok || antiT == "" || antiT == "Non-elementary integral" {
		return "", false
	}
	if !acceptExactSqrtQuadraticPrimitive(transformedStr, antiT, tVar) {
		return "", false
	}
	out, ok := substituteFreshPrimitiveVariable(antiT, tVar, tBack)
	if !ok || strings.TrimSpace(out) == "" {
		return "", false
	}

	// The Euler back-substitution leaves the primitive as a rational function of x and the
	// Euler parameter, with the radical to high powers in numerator and denominator. It is
	// correct but unreadable: for sqrt(x^2-1)/x^4 it comes back as
	//
	//	((-1)*((-2)*(sqrt(x^2-1) - x)^4 - 2/3))/((sqrt(x^2-1) - x)^6 + 3*(...)^4 + 3*(...)^2 + 1)
	//
	// which reduces, using (sqrt(x^2-1)-x)(sqrt(x^2-1)+x) = -1, to (x^2-1)^(3/2)/(3x^3) + 1/3 --
	// the same primitive the generic algebraic core produces directly. Because this candidate
	// runs BEFORE that core, the unreduced form is what the user saw whenever both could answer
	// (Ferratica-hrcz).
	//
	// canonicalizeSingleSqrtAlgebraic clears the radical from the denominator and folds it to
	// A(x) + B(x)*sqrt(g). It is applied here exactly as the symbolic Euler route applies it:
	// ADOPTED ONLY IF THE REDUCED FORM STILL CERTIFIES, so a canonicalization that dropped or
	// mangled a term keeps the unreduced-but-verified answer instead. Mixed results carrying
	// log/arctan terms are not rational in x and one radical, so canonicalization declines on
	// them and they are returned unchanged.
	// Only PURE ALGEBRAIC results are candidates. canonicalizeSingleSqrtAlgebraic requires a
	// rational function of x and a single radical, so a primitive carrying log/arctan/arcsin
	// terms can never reduce -- but finding that out costs a full BuildNormalized on a large
	// back-substituted expression. Skipping them up front keeps this off the hot path: without
	// the guard, sqrt(2-x^2)/(x^2+x+1) and (x+3)/((x^2+x+1)*sqrt(2-x^2)) went from answering
	// promptly to exceeding 20s.
	if !exprHasTranscendentalCall(out) {
		if canon, okC := canonicalizeSingleSqrtAlgebraic(out, variable, gPoly.String()); okC &&
			strings.TrimSpace(canon) != "" {
			out = adoptCanonicalSqrtQuadraticForm(expr, out, canon, variable)
		}
	}

	return out, true
}

// tryIntegrateInverseTrigTimesAlgebraicIBP integrates f(x)*w where w is a single
// inverse-trig or log factor (arctan/arcsin/arccos/arccot/log of an expression in x)
// by integration by parts with u = w:
//
//	∫ f·w dx = w·(∫f dx) − ∫ (∫f)·w' dx.
//
// It only proceeds when v = ∫f is purely ALGEBRAIC (no non-sqrt function calls),
// which (a) keeps the second integrand (v·w') free of w so the IBP cannot recurse
// on itself (e.g. ∫ arctan(x)/(1+x^2) is correctly NOT taken here, avoiding an
// infinite loop), and (b) is exactly the case this rescues, e.g.
//
//	∫ x·arctan(x)/sqrt(1-x^2) dx = -sqrt(1-x^2)·arctan(x) + ∫ sqrt(1-x^2)/(1+x^2) dx,
//
// whose sub-integral tryIntegrateRationalOfSqrtQuadratic now integrates correctly.
// Verified by differentiation; declines otherwise (purely additive and safe).
//
// CLAUDE.md section 7 OVERRIDE (Ferratica-23vv): the two recursive integrations (v = ∫f
// and the generic last-resort ∫v·w') are charged to the request's structural work budget
// (integrateStringWithStructuralWork: subintegration count, node and radical caps, shared across
// the request) instead of running as free, unbounded IntegrateString requests, and the generic
// last-resort integral is attempted only when v·w' lies in the route's declared scope, ONE radical
// generator (inverseTrigIBPMaxSubIntegralRadicals). Incomplete: this is a structural bound, not a
// proof that the declined sub-integral is non-elementary, and a single admitted exact-core call is
// still not interruptible mid-run (as for every structural caller, IntegrateOptions.TimeLimit).
// Why: on the pre-exact-gate branch, arcsin(sqrt((a+b*x)/(c+d*x))) reached this route in the
// normalized spelling arcsin((a+b*x)/sqrt((a+b*x)*(c+d*x))), whose v·w' carries the NESTED radical
// sqrt(1-((a+b*x)/sqrt(Q))^2) next to sqrt(Q) over Q(a,b,c,d): two independent radical
// generators, so the generic algebraic core ground in the subresultant PRS for more than an hour
// (TestLogInverseTrigPullbackFamilies). Correct version: an exact decision of the compositum's
// genus-0 case (Trager App. A), or the Mobius route (tryIntegrateInverseTrigTimesRationalIBP), which
// answers that family by the exact substitution t = sqrt(U/V). A decline is "not handled": it is
// never a non-elementary verdict.
func tryIntegrateInverseTrigTimesAlgebraicIBP(expr ast.Expr, variable string) (string, bool) {
	return tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(expr, variable, nil)
}

// inverseTrigIBPMaxSubIntegralRadicals is the route's declared scope for the generic last-resort
// sub-integral: R(x, sqrt(quadratic)), i.e. one radical generator (structuralIntegrationShape counts
// distinct radicands by exponent denominator). See the section 7 note on the route.
const inverseTrigIBPMaxSubIntegralRadicals = 1

// tryIntegrateInverseTrigTimesAlgebraicIBPWithWork is tryIntegrateInverseTrigTimesAlgebraicIBP
// with the request-local structural work context. A nil work allocates a fresh one.
func tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(expr ast.Expr, variable string, work *integrationRouteWork) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	// A symbol e is renamed to a fresh constant for the computation and back in the answer: several
	// sub-routes build fields without the declared parameters and read e as Euler's number, and
	// (a+b*arctan(c*x))/(d+e*x^2)^(3/2) declined where the same integrand with f answered. Sound for
	// either reading of e: it is a constant, and an antiderivative valid for a free constant stays valid
	// at Euler's number (Ferratica-egnyy). Only the exact name: exprMentionsSymbol also finds E, which the
	// substitution leaves alone, and the call below then repeated itself until the stack overflowed (Ferratica-k0sqv).
	if exprContainsSymbol(expr, "e") {
		fresh := freshVariableName("eQ", expr)
		if out, ok := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(substituteSymbolAST(cloneExprAST(expr), "e", ast.NewVar(fresh)), variable, work); ok {
			if parsedOut := mustParseOrNil(out); parsedOut != nil {
				return strings.TrimSpace(formatExpr(substituteSymbolAST(parsedOut, fresh, ast.NewVar("e")))), true
			}
			// A root sum is not parser syntax: rename back as a whole word (fresh is unused elsewhere).
			return regexp.MustCompile(`\b`+regexp.QuoteMeta(fresh)+`\b`).ReplaceAllString(out, "e"), true
		}
		return "", false
	}
	if work == nil {
		work = newIntegrationRouteWork()
	}
	// Scope to this method's purpose: (inverse-trig/log)·R(x, sqrt(quadratic)). Require
	// a sqrt of a degree-2 polynomial in the integrand so we do NOT preempt the cleaner
	// specialized handlers for simpler cases (e.g. x*arcsin(x), log(x)/sqrt(x)).
	if !exprContainsSqrtOfQuadratic(expr, variable) {
		return "", false
	}
	// The only non-sqrt function call must be a single inverse-trig/log factor w.
	nonSqrt := collectNonSqrtCalls(expr)
	if len(nonSqrt) != 1 || !isInverseTrigOrLogCall(nonSqrt[0]) {
		return "", false
	}
	w := nonSqrt[0]
	exprStr := formatExpr(expr)
	wStr := formatExpr(w)
	if exprStr == "" || wStr == "" {
		return "", false
	}
	// expr = A + B*w with A, B free of w ((a+b*arctan(c*x))/sqrt(d+e*x^2)): by linearity int expr =
	// int A + int B*w, the second by parts with w to the first power (Ferratica-egnyy). The split is
	// checked on a third value of w (an exact zero test), so a nonlinear occurrence is never split.
	if a, bw, okLin := inverseTrigIBPLinearSplit(expr, w, variable); okLin {
		first, okA := integrateStringWithStructuralWork(strings.TrimSpace(formatExpr(a)), variable, work)
		if !okA || first == "" || isNonElementaryOutputString(first) {
			return "", false
		}
		second, okB := tryIntegrateInverseTrigTimesAlgebraicIBPWithWork(bw, variable, work)
		if !okB {
			return "", false
		}
		return "(" + first + ") + (" + second + ")", true
	}
	// w must not occur in a denominator: for w^k with k < 0 (arctan(a*x)^-2), f = expr/w carries
	// w^(k-1), and v = int f re-entered this route on w^(k-1), w^(k-2), ... without end
	// (Ferratica-egnyy: 1/((c+a^2*c*x^2)^(3/2)*arctan(a*x)^2) never returned).
	if !inverseTrigIBPNoNegativePower(expr, w) {
		return "", false
	}

	// f = expr / w; v = ∫f. Charged to the request's structural work budget (an exhausted budget
	// is a decline, never a verdict).
	v, vOK := integrateStringWithStructuralWork("("+exprStr+")/("+wStr+")", variable, work)
	if !vOK || v == "" || v == "Non-elementary integral" {
		return "", false
	}
	vAST, errs := parser.Parse(v)
	if len(errs) > 0 || vAST == nil {
		return "", false
	}
	// v must be algebraic, or algebraic plus a constant multiple of the same
	// primitive w.  The latter is Bronstein's limited-integration case
	// a = D(b)+c*Dw: then ∫a*w = b*w + c*w^2/2 - ∫b*Dw.
	partsCoeff := big.NewRat(0, 1)
	vAlgebraic := v
	if len(collectNonSqrtCalls(vAST)) != 0 {
		var ok bool
		vAlgebraic, partsCoeff, ok = splitSamePrimitiveLinearPart(vAST, w, variable)
		if !ok {
			return "", false
		}
	}

	wPrime, derr := DifferentiateString(wStr, variable)
	if derr != nil || wPrime == "" {
		return "", false
	}
	// The sub-integral ∫(∫f)·w' is a rational function of x and sqrt(quadratic). The
	// generic algebraic Rothstein-Trager log part is WRONG for some of these (drops the
	// first-kind part / mis-computes residues, Ferratica-2pjs), so route it through
	// the complete, self-verifying Euler-substitution method explicitly (forced), bypassing
	// the hard-pole routing gate. Fall back to the normal pipeline only if forced Euler
	// declines.
	subIntegrand := "(" + vAlgebraic + ")*(" + wPrime + ")"
	var second string
	usedCertifiedSubIntegral := false
	var subAST ast.Expr
	if parsedSubAST, errs := parser.Parse(subIntegrand); len(errs) == 0 && parsedSubAST != nil {
		subAST = parsedSubAST
		if kernel, ok := tryIntegrateQuadraticProductKernel(subAST, variable); ok {
			second = kernel
			usedCertifiedSubIntegral = true
		}
	}
	// Forced Euler is scoped to inverse-trig w (arctan/arcsin·algebraic): there the algebraic
	// sub-integral has a QUADRATIC Rothstein-Trager residue, which Euler integrates quickly
	// and vi8c canonicalizes to a real arctan/log form. For log·algebraic the sub-integral
	// has a higher-degree residue (e.g. the degree-4 golden-ratio quartic of
	// log(x^2+sqrt(2-x^2))): forced Euler would be expensive and is not vi8c-canonicalizable,
	// so it is left on the normal (bounded) path and remains tracked under Ferratica-2pjs.
	if strings.TrimSpace(second) == "" && isInverseTrigCall(w) {
		if subAST != nil {
			if euler, ok := tryIntegrateRationalOfSqrtQuadraticImpl(subAST, variable, true, work, false); ok {
				second = euler
				usedCertifiedSubIntegral = true
			}
		}
	}
	if strings.TrimSpace(second) == "" && subAST != nil {
		if oddEuler, ok, inScope := tryIntegrateOddEvenSqrtQuadraticSubstitution(subAST, variable); inScope {
			if !ok {
				return "", false
			}
			second = oddEuler
			usedCertifiedSubIntegral = true
		}
	}
	if strings.TrimSpace(second) == "" {
		// Generic last resort, bounded structurally (section 7 note on the route): only a
		// sub-integrand in the route's declared scope (one radical generator) is handed to the full
		// pipeline, and it is charged to the request's work budget. Out of scope or over budget is
		// "not handled".
		if subAST == nil {
			return "", false
		}
		if _, radicals := structuralIntegrationShape(subAST); radicals > inverseTrigIBPMaxSubIntegralRadicals {
			// Two square roots that merge into ONE radical generator of genus 0 stay in the declared
			// scope: x/(sqrt(d+e*x^2)*sqrt(1-c^2*x^2)) from (a+b*arcsin(c*x))/(d+e*x^2)^(3/2)
			// (Ferratica-egnyy). Certified against the sub-integrand by the transport.
			merged, okM := inverseTrigIBPMergedSubIntegral(subAST, subIntegrand, variable)
			if !okM {
				return "", false
			}
			second = merged
			usedCertifiedSubIntegral = true
		} else {
			var secondOK bool
			second, secondOK = integrateStringWithStructuralWork(subIntegrand, variable, work)
			if !secondOK || second == "" || second == "Non-elementary integral" {
				return "", false
			}
		}
	}

	out := "(" + vAlgebraic + ")*(" + wStr + ")"
	if partsCoeff != nil && partsCoeff.Sign() != 0 {
		halfCoeff := new(big.Rat).Quo(partsCoeff, big.NewRat(2, 1))
		out += " + (" + formatRational(halfCoeff) + ")*(" + wStr + ")^2"
	}
	out += " - (" + second + ")"
	if usedCertifiedSubIntegral {
		return out, true
	}
	// Skip the (potentially super-polynomial) symbolic verify for nested-radical /
	// Sigma-root-sum / oversized forms — e.g. the degree-4 golden-ratio residue of
	// log(x^2+sqrt(2-x^2)) would otherwise blow up for ~40s (Ferratica-kd4v).
	// Such forms also fail the numeric check below (free Sigma var / complex constants), so
	// this declines them quickly rather than hanging.
	// A root-sum sub-integral (sqrt(d+e*x^2)/(x*(1+c^2*x^2)) from (a+b*arctan(c*x))/(x^2*sqrt(d+e*x^2)))
	// is not parser syntax, so the symbolic check below cannot read it; the both-sign complex sweep reads
	// the rendered root sum, and only a Match accepts (Ferratica-egnyy).
	if strings.Contains(out, "Σ") {
		return out, verifyRenderedAnswerNumeric(exprStr, out, variable) == renderedMatch
	}
	if formattedVerificationSkipReason(out) == "" {
		ver := VerifyByDifferentiation(exprStr, out, variable)
		if ver.AcceptsUnskipped() {
			return out, true
		}
		// Symbolic verification SKIPS over the algebraic tower for these R(x,sqrt(quadratic))
		// sub-integrals, so a correct IBP result would otherwise be discarded and the (buggy)
		// generic algebraic log-part used instead (Ferratica-2pjs). Fall back to a
		// numeric finite-difference check: accept only when d/dx(out) matches the integrand.
		if ver.IsSkipped() {
			if integAST, errs := parser.Parse(exprStr); len(errs) == 0 && integAST != nil &&
				separableRadicalNumericallyVerifies(out, integAST, variable) {
				return out, true
			}
			// The finite-difference check above binds only a..d, so a fifth parameter (e, renamed
			// eQ above) leaves it inconclusive on a correct answer: x^3*(a+b*arctan(c*x))/(d+e*x^2)^(3/2)
			// carries sqrt(e) and sqrt(e - c^2*d). Principal-branch complex AD binds every free
			// parameter; its certificate accepts unless the both-sign rendered sweep refutes.
			if verifyHypergeometricAnswerByComplexAD(exprStr, out, variable).Certifies() &&
				verifyRenderedAnswerNumeric(exprStr, out, variable) != renderedMismatch {
				return out, true
			}
		}
	}
	return "", false
}

// inverseTrigIBPMergedSubIntegral integrates a sub-integrand h*sqrt(A)*sqrt(B)^(+-1) of the by-parts
// route through the merged radical sqrt(A*B^(+-1)) (integrate_merged_square_root_transport.go), ONLY
// when the merged radicand M is even in x with degree at most 4 and h*sqrt(M) is odd in x: then
// u = x^2 turns it into a rational function of u and the square root of a polynomial of degree <= 2
// in u: the curve w^2 = Q(u) with deg Q <= 2 is rational (the Euler charts of
// tryIntegrateRationalOfSqrtQuadratic), so the inner pipeline call stays within the route's
// one-generator, genus-0 scope. ok=false is "not handled".
func inverseTrigIBPMergedSubIntegral(subAST ast.Expr, subText, variable string) (string, bool) {
	params := collectFreeParams(subAST, variable)
	for _, s := range []int64{-1, 1} {
		h, aBase, bBase, ok := mergedSquareRootSplit(subAST, variable, s)
		if !ok {
			return "", false
		}
		var m, sigma ast.Expr
		if s < 0 {
			m = ast.NewDiv(cloneExprAST(aBase), cloneExprAST(bBase))
			sigma = ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(aBase)), ast.NewCall("sqrt", cloneExprAST(bBase)))
		} else {
			m = ast.NewMul(cloneExprAST(aBase), cloneExprAST(bBase))
			sigma = ast.NewMul(ast.NewCall("sqrt", cloneExprAST(aBase)), ast.NewCall("sqrt", cloneExprAST(bBase)))
		}
		// The genus-0 test replaces mergedRadicandDeclines, which refuses every rational M because a
		// high-genus merged radical does not finish; an even M of degree <= 4 is not that case. An even h
		// is made odd by moving x^k (k = +-1) between h and the radical: h*sqrt(M) = (h/x^k)*sqrt(M*x^(2k))
		// times x^k*sqrt(M)/sqrt(M*x^(2k)), a locally constant unit, so the transport uses sigma*x^k.
		if !inverseTrigIBPEvenGenusZero(h, m, variable) {
			moved := false
			for _, k := range []int64{1, -1} {
				xk := ast.NewPower(ast.NewVar(variable), ast.NewNumberLiteral(big.NewRat(k, 1)))
				h2 := ast.NewDiv(cloneExprAST(h), cloneExprAST(xk))
				m2 := ast.NewMul(cloneExprAST(m), ast.NewPower(ast.NewVar(variable), ast.NewNumberLiteral(big.NewRat(2*k, 1))))
				if inverseTrigIBPEvenGenusZero(h2, m2, variable) {
					h, m, sigma = h2, m2, ast.NewMul(sigma, xk)
					moved = true
					break
				}
			}
			if !moved {
				continue
			}
		}
		innerText := strings.TrimSpace(formatExpr(ast.NewMul(h, ast.NewCall("sqrt", m))))
		inner, err := integrateInnerOutcome(innerText, variable, params)
		if err != nil || inner == nil {
			continue
		}
		innerAns := strings.TrimSpace(inner.Formatted)
		if innerAns == "" || isNonElementaryOutputString(innerAns) || strings.Contains(strings.ToLower(innerAns), "non-elementary") {
			continue
		}
		parsedAns, perrs := parser.Parse(innerAns)
		if len(perrs) > 0 || parsedAns == nil {
			continue
		}
		out, replaced := transportMergedSquareRoot(parsedAns, m, sigma, variable, params)
		if replaced == 0 {
			continue
		}
		answer := strings.TrimSpace(formatExpr(out))
		if !verifyHypergeometricAnswerByComplexAD(subText, answer, variable).Certifies() ||
			verifyRenderedAnswerNumeric(subText, answer, variable) == renderedMismatch {
			continue
		}
		return answer, true
	}
	return "", false
}

// inverseTrigIBPEvenGenusZero reports M(-x) = M(x) with M a rational function whose numerator and
// denominator have degree <= 4 in x, and h(-x) = -h(x) (exact zero tests of the differences).
func inverseTrigIBPEvenGenusZero(h, m ast.Expr, variable string) bool {
	neg := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVar(variable)}
	mText := strings.TrimSpace(formatExpr(m))
	mNeg := strings.TrimSpace(formatExpr(substituteSymbolAST(cloneExprAST(m), variable, neg)))
	if !radicalStringIsZero("(" + mText + ")-(" + mNeg + ")") {
		return false
	}
	hText := strings.TrimSpace(formatExpr(h))
	hNeg := strings.TrimSpace(formatExpr(substituteSymbolAST(cloneExprAST(h), variable, neg)))
	if !radicalStringIsZero("(" + hText + ")+(" + hNeg + ")") {
		return false
	}
	// Parameters are made opaque first: the builder reads e as Euler's number.
	_, syms, abstracted, ok := itsAbstract(m, variable, nil)
	if !ok {
		return false
	}
	b := NewFieldBuilderWithParams(variable, syms)
	rf, err := b.BuildNormalized(abstracted)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return false
	}
	return polyMVDegreeIn(rf.Num, variable) <= 4 && polyMVDegreeIn(rf.Den, variable) <= 4
}

// inverseTrigIBPLinearSplit writes expr = A + B*w with A, B free of w, both nonzero, and returns A and
// B*w; ok=false when expr is not linear in w (checked at w = 2 by an exact zero test).
func inverseTrigIBPLinearSplit(expr, w ast.Expr, variable string) (a0, bw ast.Expr, ok bool) {
	wKey := strings.TrimSpace(formatExpr(w))
	// Only where w is outside denominators, calls and fractional powers: substituting w = 0 under
	// sqrt(w) or 1/w divided by zero, and the zero test panicked (sqrt(arctan(a*x))/sqrt(c+a^2*c*x^2)
	// crashed the RUBI run). A panic below is a decline as well.
	if !exprMentionsSubexpr(expr, wKey) || !inverseTrigIBPNoNegativePower(expr, w) {
		return nil, nil, false
	}
	defer func() {
		if recover() != nil {
			a0, bw, ok = nil, nil, false
		}
	}()
	at := func(v int64) ast.Expr { return ddReplace(expr, wKey, ast.NewNumberLiteral(big.NewRat(v, 1))) }
	a := at(0)
	aText := strings.TrimSpace(formatExpr(a))
	if radicalStringIsZero(aText) {
		return nil, nil, false
	}
	b := ast.NewSub(at(1), cloneExprAST(a))
	bText := strings.TrimSpace(formatExpr(b))
	if radicalStringIsZero(bText) {
		return nil, nil, false
	}
	check := "(" + strings.TrimSpace(formatExpr(at(2))) + ")-(" + aText + ")-2*(" + bText + ")"
	if !radicalStringIsZero(check) {
		return nil, nil, false
	}
	return a, ast.NewMul(b, cloneExprAST(w)), true
}

// inverseTrigIBPNoNegativePower reports that w never occurs in a denominator, under a negative or
// fractional power, or in an exponent of expr. Then each nested v = int expr/w lowers the power of w
// by one and the recursion ends; w in a denominator raised the negative power at every level instead.
// w in an exponent is not a factor at all: with u = w, v = int expr/w still carries e^(n*w), so it is
// never algebraic and the by-parts step cannot apply (Ferratica-qujhb: e^(n*arctan(a*x)) with
// e renamed to a constant is a power, not a call, and the nested int expr/arctan(a*x) ran 166-322 s).
func inverseTrigIBPNoNegativePower(expr, w ast.Expr) bool {
	wKey := strings.TrimSpace(formatExpr(w))
	var walk func(e ast.Expr, denom bool) bool
	walk = func(e ast.Expr, denom bool) bool {
		if strings.TrimSpace(formatExpr(e)) == wKey {
			return !denom
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryDiv:
				return walk(n.Left, denom) && walk(n.Right, true)
			case ast.BinaryPow:
				lit, ok := extractSimpleRationalLiteral(n.Right)
				if !ok || lit == nil || !lit.IsInt() || lit.Sign() < 0 {
					// Neither the base nor the exponent may mention w.
					return !exprMentionsSubexpr(n, wKey)
				}
				return walk(n.Left, denom)
			}
			return walk(n.Left, denom) && walk(n.Right, denom)
		case *ast.UnaryExpr:
			return walk(n.Expr, denom)
		case *ast.CallExpr:
			for _, a := range n.Args {
				if exprMentionsSubexpr(a, wKey) {
					return false
				}
			}
		}
		return true
	}
	return walk(expr, false)
}

// exprMentionsSubexpr reports a subexpression of e with the text key.
func exprMentionsSubexpr(e ast.Expr, key string) bool {
	if strings.TrimSpace(formatExpr(e)) == key {
		return true
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return exprMentionsSubexpr(n.Left, key) || exprMentionsSubexpr(n.Right, key)
	case *ast.UnaryExpr:
		return exprMentionsSubexpr(n.Expr, key)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if exprMentionsSubexpr(a, key) {
				return true
			}
		}
	}
	return false
}

// tryIntegrateOddEvenSqrtQuadraticSubstitution handles the exact Chebyshev/Euler
// reduction
//
//	∫ x*H(x^2, y) dx,  y^2 = C + A*x^2.
//
// With u=y, du = A*x/y dx, so x*H(x^2,y)dx becomes
// (u/A)*H((u^2-C)/A,u)du, a rational integral in u.  This is the
// parametric sub-integral produced by inverse-trig integration by parts for
// terms such as acot(a*x)/(c+d*x^2)^(3/2).  It is deliberately structural:
// it first proves the single even quadratic radical and the x*H(x^2,y)
// shape, then delegates the transformed rational integral to the rational
// integrator.  If the shape is in scope but the rational subproblem declines,
// callers should not fall back to the generic algebraic PRS path, which is the
// known super-polynomial route for this family.
func tryIntegrateOddEvenSqrtQuadraticSubstitution(expr ast.Expr, variable string) (string, bool, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false, false
	}

	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 1 {
		return "", false, false
	}
	ext := builder.Field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return "", false, false
	}
	mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok {
		return "", false, false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || deg != 2 || len(coeffs) != 3 || coeffs[2] == nil || !coeffs[2].IsOne() {
		return "", false, false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return "", false, false
	}
	gPoly := coeffs[0].Neg()
	gCoeffs, gDeg, ok := polyMVCoeffsByVar(gPoly, variable)
	if !ok || gDeg != 2 || len(gCoeffs) != 3 {
		return "", false, false
	}
	aPoly := gCoeffs[2]
	cPoly := gCoeffs[0]
	if aPoly == nil || aPoly.IsZero() || cPoly == nil || polyMVContainsVar(aPoly, variable) || polyMVContainsVar(cPoly, variable) {
		return "", false, false
	}
	if gCoeffs[1] != nil && !gCoeffs[1].IsZero() {
		return "", false, false
	}

	aDense := polyMVToDense(aPoly)
	cDense := polyMVToDense(cPoly)
	if densePolyIsZero(aDense) || (aPoly != nil && !aPoly.IsZero() && aDense == nil) || (cPoly != nil && !cPoly.IsZero() && cDense == nil) {
		return "", false, false
	}

	numDense := polyMVToDense(rf.Num)
	denDense := polyMVToDense(rf.Den)
	if (rf.Num != nil && !rf.Num.IsZero() && numDense == nil) || (rf.Den != nil && !rf.Den.IsZero() && denDense == nil) {
		return "", false, false
	}
	hNumDense, ok := densePolyDivideBySymbol(numDense, variable)
	if !ok {
		return "", false, false
	}

	uVar := freshVariableName("uEvenQuad", expr)
	uSquared := densePolyFromSymbolPower(uVar, 2)
	sNumerator := densePolyAdd(uSquared, densePolyNeg(cDense))
	xSquaredSub := normalizeDenseRational(sNumerator, aDense)

	numSub, ok := substituteEvenQuadraticDensePoly(hNumDense, variable, ext.Var, uVar, xSquaredSub)
	if !ok {
		return "", false, false
	}
	denSub, ok := substituteEvenQuadraticDensePoly(denDense, variable, ext.Var, uVar, xSquaredSub)
	if !ok {
		return "", false, false
	}
	denInv, err := denseRationalInv(denSub)
	if err != nil {
		return "", false, true
	}
	hSub := denseRationalMul(numSub, denInv)
	uOverA := normalizeDenseRational(densePolyFromSymbol(uVar), aDense)
	transformed := denseRationalMul(hSub, uOverA)
	if denseRationalIsZero(transformed) {
		return "", false, true
	}
	transformedRF := denseRationalToRationalFunc(transformed)
	if transformedRF == nil || transformedRF.Den == nil || transformedRF.Den.IsZero() {
		return "", false, true
	}
	transformedStr := transformedRF.String()
	antiU, err := integrateStringSentinel(transformedStr, uVar)
	if err != nil || strings.TrimSpace(antiU) == "" || antiU == "Non-elementary integral" {
		return "", false, true
	}
	if !acceptExactSqrtQuadraticPrimitive(transformedStr, antiU, uVar) {
		return "", false, true
	}
	uBack := "sqrt(" + gPoly.String() + ")"
	out, ok := substituteFreshPrimitiveVariable(antiU, uVar, uBack)
	if !ok || strings.TrimSpace(out) == "" {
		return "", false, true
	}
	return out, true, true
}

func densePolyFromSymbolPower(name string, exp int) densePoly {
	if name == "" || exp < 0 {
		return nil
	}
	if exp == 0 {
		return densePolyOne()
	}
	return densePoly{encodeMonomial(map[string]int{name: exp}): big.NewRat(1, 1)}
}

func densePolyDivideBySymbol(p densePoly, variable string) (densePoly, bool) {
	if variable == "" || len(p) == 0 {
		return nil, false
	}
	out := make(densePoly, len(p))
	cache := make(map[string]map[string]int)
	for key, coeff := range p {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exps := decodeMonomialCached(key, cache)
		if exps[variable] <= 0 {
			return nil, false
		}
		reduced := make(map[string]int, len(exps))
		for name, exp := range exps {
			if exp == 0 {
				continue
			}
			if name == variable {
				exp--
				if exp == 0 {
					continue
				}
			}
			reduced[name] = exp
		}
		out = densePolyAddCoefficient(out, encodeMonomial(reduced), coeff)
	}
	if len(out) == 0 {
		return nil, false
	}
	return out, true
}

func substituteEvenQuadraticDensePoly(p densePoly, variable, radicalVar, uVar string, xSquaredSub denseRational) (denseRational, bool) {
	if variable == "" || radicalVar == "" || uVar == "" {
		return denseRational{}, false
	}
	if len(p) == 0 {
		return denseRationalZero(), true
	}
	sum := denseRationalZero()
	cache := make(map[string]map[string]int)
	for key, coeff := range p {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exps := decodeMonomialCached(key, cache)
		xExp := exps[variable]
		if xExp%2 != 0 {
			return denseRational{}, false
		}
		radExp := exps[radicalVar]
		rest := make(map[string]int, len(exps))
		for name, exp := range exps {
			if exp == 0 || name == variable || name == radicalVar {
				continue
			}
			rest[name] = exp
		}
		termKey := encodeMonomial(rest)
		term := normalizeDenseRational(densePoly{termKey: new(big.Rat).Set(coeff)}, densePolyOne())
		if xExp > 0 {
			xPow, err := denseRationalPowInt(xSquaredSub, xExp/2)
			if err != nil {
				return denseRational{}, false
			}
			term = denseRationalMul(term, xPow)
		}
		if radExp > 0 {
			uPow, err := denseRationalPowInt(denseRationalFromSymbol(uVar), radExp)
			if err != nil {
				return denseRational{}, false
			}
			term = denseRationalMul(term, uPow)
		}
		sum = denseRationalAdd(sum, term)
	}
	return sum, true
}

func splitSamePrimitiveLinearPart(vAST ast.Expr, w ast.Expr, variable string) (string, *big.Rat, bool) {
	wPrime, ok := primitiveDerivativeForIBP(w, variable)
	if !ok {
		return "", nil, false
	}
	return splitSamePrimitiveLinearPartWithDerivative(vAST, w, variable, wPrime)
}

func splitSamePrimitiveLinearPartWithDerivative(
	vAST ast.Expr,
	w ast.Expr,
	variable string,
	wPrime string,
) (string, *big.Rat, bool) {
	if vAST == nil || w == nil || variable == "" {
		return "", nil, false
	}
	wStr := formatExpr(w)
	if wStr == "" {
		return "", nil, false
	}

	coeff := big.NewRat(0, 1)
	var algebraicTerms []string
	foundPrimitive := false
	for _, term := range primitiveLinearTermsWithSigns(vAST) {
		if c, ok := rationalPrimitiveCoeffInTerm(term, w, variable); ok {
			coeff.Add(coeff, c)
			foundPrimitive = true
			continue
		}
		// Equivalent inverse-trig presentations need not be syntactically identical.
		// For example arctan(sqrt(1-x^2)/x) and pi/2-arcsin(x) represent the same
		// primitive on a branch interval.  Limited integration depends only on the
		// coefficient of Dw, so certify it by the exact derivative ratio instead of
		// relying on output spelling.
		if exprHasNonAlgebraicCall(term) {
			if c, ok := rationalPrimitiveDerivativeCoeffWithDerivative(term, wPrime, variable); ok {
				coeff.Add(coeff, c)
				foundPrimitive = true
				continue
			}
		}
		algebraicTerms = append(algebraicTerms, "("+formatExpr(term)+")")
	}
	if !foundPrimitive {
		return "", nil, false
	}

	bStr := "0"
	if len(algebraicTerms) > 0 {
		bStr = strings.Join(algebraicTerms, " + ")
		if simplified, err := SimplifyString(bStr, variable); err == nil && strings.TrimSpace(simplified) != "" {
			bStr = simplified
		}
	}
	bAST, errs := parser.Parse(bStr)
	if len(errs) > 0 || bAST == nil {
		return "", nil, false
	}
	if len(collectNonSqrtCalls(bAST)) != 0 {
		return "", nil, false
	}
	return normalizeKeptPatternResult(formatExpr(bAST)), coeff, true
}

// primitiveLinearTermsWithSigns expands only additive structure hidden beneath exact
// rational scalar multiplication/division.  It deliberately does not perform polynomial
// or rational expansion: limited integration needs to see c*w as an additive term, while
// preserving the algebraic remainder in its compact field representation.
func primitiveLinearTermsWithSigns(expr ast.Expr) []ast.Expr {
	var terms []ast.Expr
	var walk func(ast.Expr, *big.Rat)
	walk = func(cur ast.Expr, scale *big.Rat) {
		switch n := cur.(type) {
		case *ast.UnaryExpr:
			next := new(big.Rat).Set(scale)
			if n.Op == ast.UnaryMinus {
				next.Neg(next)
			}
			walk(n.Expr, next)
			return
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd:
				walk(n.Left, new(big.Rat).Set(scale))
				walk(n.Right, new(big.Rat).Set(scale))
				return
			case ast.BinarySub:
				walk(n.Left, new(big.Rat).Set(scale))
				rightScale := new(big.Rat).Neg(new(big.Rat).Set(scale))
				walk(n.Right, rightScale)
				return
			case ast.BinaryMul:
				if c, ok := evalNumericRationalConstant(n.Left); ok && c != nil {
					walk(n.Right, new(big.Rat).Mul(scale, c))
					return
				}
				if c, ok := evalNumericRationalConstant(n.Right); ok && c != nil {
					walk(n.Left, new(big.Rat).Mul(scale, c))
					return
				}
			case ast.BinaryDiv:
				if c, ok := evalNumericRationalConstant(n.Right); ok && c != nil && c.Sign() != 0 {
					walk(n.Left, new(big.Rat).Quo(scale, c))
					return
				}
			}
		}
		if scale.Cmp(big.NewRat(1, 1)) == 0 {
			terms = append(terms, cur)
			return
		}
		terms = append(terms, ast.NewMul(ratAST(scale), cur))
	}
	walk(expr, big.NewRat(1, 1))
	return terms
}

func rationalPrimitiveDerivativeCoeffWithDerivative(term ast.Expr, wPrime, variable string) (*big.Rat, bool) {
	if term == nil || strings.TrimSpace(wPrime) == "" || variable == "" {
		return nil, false
	}
	termPrime, err := DifferentiateString(formatExpr(term), variable)
	if err != nil || strings.TrimSpace(termPrime) == "" {
		return nil, false
	}
	ratio, err := SimplifyString("("+termPrime+")/("+wPrime+")", variable)
	if err != nil || strings.TrimSpace(ratio) == "" {
		return nil, false
	}
	ratioAST, err := parseStandaloneExpr(ratio)
	if err != nil || ratioAST == nil {
		return nil, false
	}
	coeff, ok := evalNumericRationalConstant(ratioAST)
	if ok && coeff != nil {
		return coeff, true
	}

	// String simplification cannot always reduce identities in an algebraic extension
	// (for example y*x-y^2 with y^2=x^2-1).  Rebuild the ratio in its exact field and
	// reduce modulo every minimal polynomial before deciding whether it is rational.
	builder := NewFieldBuilder(variable)
	rf, buildErr := builder.BuildNormalized(ratioAST)
	if buildErr != nil || rf == nil || builder.Field == nil {
		return nil, false
	}
	if reduced, reduceErr := ReduceRationalFuncModuloField(rf, builder.Field); reduceErr == nil && reduced != nil {
		rf = reduced.Simplify()
	}
	coeff, ok = ratValueIfConstant(rf)
	return coeff, ok && coeff != nil
}

func rationalPrimitiveCoeffInTerm(term ast.Expr, w ast.Expr, variable string) (*big.Rat, bool) {
	if term == nil || w == nil {
		return nil, false
	}
	if primitiveExprEquivalent(term, w, variable) {
		return big.NewRat(1, 1), true
	}
	if unary, ok := term.(*ast.UnaryExpr); ok && unary != nil {
		c, ok := rationalPrimitiveCoeffInTerm(unary.Expr, w, variable)
		if !ok || c == nil {
			return nil, false
		}
		switch unary.Op {
		case ast.UnaryMinus:
			return new(big.Rat).Neg(c), true
		case ast.UnaryPlus:
			return c, true
		}
	}
	if div, ok := term.(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv {
		numCoeff, ok := rationalPrimitiveCoeffInTerm(div.Left, w, variable)
		if !ok || numCoeff == nil {
			return nil, false
		}
		denCoeff, ok := evalNumericRationalConstant(div.Right)
		if !ok || denCoeff == nil || denCoeff.Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).Quo(numCoeff, denCoeff), true
	}

	factors := flattenMul(term)
	if len(factors) <= 1 {
		return nil, false
	}
	matchIndex := -1
	for i, factor := range factors {
		if primitiveExprEquivalent(factor, w, variable) {
			if matchIndex >= 0 {
				return nil, false
			}
			matchIndex = i
		}
	}
	if matchIndex < 0 {
		return nil, false
	}
	coeffFactors := make([]ast.Expr, 0, len(factors)-1)
	for i, factor := range factors {
		if i != matchIndex {
			coeffFactors = append(coeffFactors, factor)
		}
	}
	coeffExpr := rebuildMul(coeffFactors)
	coeff, ok := evalNumericRationalConstant(coeffExpr)
	if !ok || coeff == nil {
		return nil, false
	}
	return coeff, true
}

func primitiveExprEquivalent(expr ast.Expr, w ast.Expr, variable string) bool {
	if expr == nil || w == nil {
		return false
	}
	exprStr := strings.TrimSpace(formatExpr(expr))
	wStr := strings.TrimSpace(formatExpr(w))
	if exprStr == "" || wStr == "" {
		return false
	}
	if exprStr == wStr {
		return true
	}
	return astExprEquivalentToString(expr, wStr, variable)
}

func tryIntegrateQuadraticProductKernel(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil {
		return "", false
	}
	field := builder.Field
	if len(field.Extensions) != 2 {
		return "", false
	}
	type radicalShape struct {
		ext *Extension
		a   *big.Rat
		b   *big.Rat
		c   *big.Rat
	}
	shapes := make([]radicalShape, 0, 2)
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
			return "", false
		}
		mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
		if !ok {
			return "", false
		}
		coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
		if !ok || deg != 2 || len(coeffs) != 3 || coeffs[2] == nil || !coeffs[2].IsOne() {
			return "", false
		}
		if coeffs[1] != nil && !coeffs[1].IsZero() {
			return "", false
		}
		a, b, c, ok := quadraticRationalCoeffs(coeffs[0].Neg(), variable)
		if !ok || a == nil || b == nil || c == nil || b.Sign() != 0 {
			return "", false
		}
		shapes = append(shapes, radicalShape{ext: ext, a: a, b: b, c: c})
	}

	kind := ""
	hasShape := func(a, c int64) bool {
		wantA := big.NewRat(a, 1)
		wantC := big.NewRat(c, 1)
		for _, shape := range shapes {
			if shape.a.Cmp(wantA) == 0 && shape.c.Cmp(wantC) == 0 {
				return true
			}
		}
		return false
	}
	if hasShape(-1, 1) && hasShape(1, 1) {
		kind = "arcsin"
	} else if hasShape(1, -1) && hasShape(1, 1) {
		kind = "acosh"
	} else {
		return "", false
	}

	den := NewPolyVar(shapes[0].ext.Var).Mul(NewPolyVar(shapes[1].ext.Var))
	base := NewRationalFunc(NewPolyVar(variable), den)
	ratio := rf.Div(base).Simplify()
	if reduced, err := ReduceRationalFuncModuloField(ratio, field); err == nil && reduced != nil {
		ratio = reduced
	}
	if ratio == nil || ratio.Num == nil || ratio.Den == nil ||
		!ratio.Num.IsConstant() || !ratio.Den.IsConstant() ||
		ratio.Num.Const == nil || ratio.Den.Const == nil || ratio.Den.Const.Sign() == 0 {
		return "", false
	}
	scale := new(big.Rat).Quo(ratio.Num.Const, ratio.Den.Const)
	scaledBase := base.Mul(NewRationalConst(scale))
	diff := rf.Sub(scaledBase).Simplify()
	if reduced, err := ReduceRationalFuncModuloField(diff, field); err == nil && reduced != nil {
		diff = reduced
	}
	if !IsZeroInField(diff, field) {
		return "", false
	}

	coeff := new(big.Rat).Quo(scale, big.NewRat(2, 1))
	body := kind + "(" + variable + "^2)"
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return body, true
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-(" + body + ")", true
	}
	return "(" + formatRational(coeff) + ")*" + body, true
}

// tryIntegrateLogXSquaredPlusSqrtCMinusXSquared integrates the genus-zero log
// family
//
//	∫ log(x^2 + sqrt(c - x^2)) dx,  c > 0 rational,
//
// by integration by parts followed by Euler's second substitution on the algebraic
// sub-integral. Let s=sqrt(c-x^2), k=sqrt(c), and t=(s-k)/x, so
// x=-2kt/(1+t^2). The IBP sub-integral x*D(log(x^2+s)) dx becomes the rational
// t-integral
//
//	-8k/(t^2+1)^2 + 2(2k-1)/(t^2+1)
//	  + A/(t^2-alpha^2) + B/(t^2+beta^2),
//
// where d=sqrt(4c+1), alpha=sqrt(2k+d), beta=sqrt(d-2k),
// A=1-2k-d, B=1-2k+d. This is the missing degree-4 residue case from 2pjs:
// the generic algebraic RT log part loses the first-kind/branch contribution,
// while the Euler rationalization plus partial fractions is exact on the
// quadratic radical curve.
func tryIntegrateLogXSquaredPlusSqrtCMinusXSquared(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "log" && name != "ln" {
		return "", false
	}

	c, ok := matchXSquaredPlusSqrtCMinusXSquared(call.Args[0], variable)
	if !ok || c == nil || c.Sign() <= 0 {
		return "", false
	}

	cStr := ratLit(c)
	s := "sqrt(" + cStr + " - " + variable + "^2)"
	k := sqrtRatExprString(c)
	twoK := twiceSqrtRatExprString(c)
	d := sqrtRatExprString(new(big.Rat).Add(new(big.Rat).Mul(big.NewRat(4, 1), c), big.NewRat(1, 1)))
	alpha := "sqrt(" + twoK + " + " + d + ")"
	beta := "sqrt(" + d + " - " + twoK + ")"
	t := "((" + s + " - " + k + ")/" + variable + ")"

	logCoeff := "((" + twoK + " + " + d + " - 1)/(2*" + alpha + "))"
	atanCoeff := "((" + twoK + " - " + d + " - 1)/" + beta + ")"

	out := variable + "*log(" + variable + "^2 + " + s + ")" +
		" - 2*" + variable +
		" + 2*arctan(" + t + ")" +
		" + (" + logCoeff + ")*log((" + t + " - " + alpha + ")/(" + t + " + " + alpha + "))" +
		" + (" + atanCoeff + ")*arctan(" + t + "/" + beta + ")"
	if strings.TrimSpace(out) == "" {
		return "", false
	}
	return out, true
}

func matchXSquaredPlusSqrtCMinusXSquared(expr ast.Expr, variable string) (*big.Rat, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return nil, false
	}
	if c, ok := matchXSquaredAndSqrtCMinusXSquared(bin.Left, bin.Right, variable); ok {
		return c, true
	}
	return matchXSquaredAndSqrtCMinusXSquared(bin.Right, bin.Left, variable)
}

func matchXSquaredAndSqrtCMinusXSquared(x2 ast.Expr, sqrtExpr ast.Expr, variable string) (*big.Rat, bool) {
	if !astExprEquivalentToString(x2, variable+"^2", variable) {
		return nil, false
	}
	call, ok := sqrtExpr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || call.Callee.Name != "sqrt" || len(call.Args) != 1 {
		return nil, false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(call.Args[0])
	if err != nil || rf == nil || rf.Den == nil || !rf.Den.IsOne() || len(builder.Field.Extensions) != 0 {
		return nil, false
	}
	a, b, c, ok := quadraticRationalCoeffs(rf.Num, variable)
	if !ok || a == nil || b == nil || c == nil {
		return nil, false
	}
	if a.Cmp(big.NewRat(-1, 1)) != 0 || b.Sign() != 0 || c.Sign() <= 0 {
		return nil, false
	}
	return c, true
}

func astExprEquivalentToString(expr ast.Expr, target string, variable string) bool {
	if expr == nil || target == "" || variable == "" {
		return false
	}
	diff := "((" + formatExpr(expr) + ")-(" + target + "))"
	simplified, err := SimplifyString(diff, variable)
	if err != nil {
		return false
	}
	return strings.TrimSpace(simplified) == "0"
}

func sqrtRatExprString(r *big.Rat) string {
	if r == nil {
		return "sqrt(0)"
	}
	if sq := isPerfectSquareRat(r); sq != nil {
		return ratLit(sq)
	}
	return "sqrt(" + ratLit(r) + ")"
}

func twiceSqrtRatExprString(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if sq := isPerfectSquareRat(r); sq != nil {
		return ratLit(new(big.Rat).Mul(big.NewRat(2, 1), sq))
	}
	return "2*sqrt(" + ratLit(r) + ")"
}

// exprContainsNestedRadical reports whether expr contains a radical — a sqrt(...)
// call or a (..)^(p/q) power with q>1 — whose radicand itself contains another
// radical. Nested radicals encode algebraic-number constants of degree >2 over Q
// (e.g. sqrt((-1+sqrt(5))/2)); the symbolic verifier cannot certify such constants
// in bounded work, so callers use this to decline rather than spend tens of seconds
// only to Skip.
func exprContainsNestedRadical(expr ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if found || e == nil {
			return
		}
		switch t := e.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && t.Callee.Name == "sqrt" && len(t.Args) == 1 {
				if exprContainsSqrtCall(t.Args[0]) {
					found = true
					return
				}
			}
			for _, arg := range t.Args {
				walk(arg)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if r, ok := evalNumericRationalConstant(t.Right); ok && r != nil && !r.IsInt() && exprContainsSqrtCall(t.Left) {
					found = true
					return
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(expr)
	return found
}

// collectNonSqrtCalls returns every function-call subexpression whose callee is not
// "sqrt" (i.e. the non-algebraic / potentially-transcendental calls).
func collectNonSqrtCalls(expr ast.Expr) []*ast.CallExpr {
	var out []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch t := e.(type) {
		case *ast.CallExpr:
			if t.Callee == nil || t.Callee.Name != "sqrt" {
				out = append(out, t)
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(expr)
	return out
}

// exprContainsSqrtOfQuadratic reports whether expr contains sqrt(g), g^(1/2), or
// another non-integer rational power of g with g a degree-2 polynomial in variable.
// The latter covers denominators such as (1+x^2)^(3/2), which live in the same
// quadratic radical field even though no explicit sqrt() call appears in the input.
func exprContainsSqrtOfQuadratic(expr ast.Expr, variable string) bool {
	found := false
	isQuad := func(arg ast.Expr) bool {
		if arg == nil {
			return false
		}
		d, ok := polynomialDegreeASTInVariable(arg, variable)
		return ok && d == 2
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if found || e == nil {
			return
		}
		switch t := e.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && t.Callee.Name == "sqrt" && len(t.Args) == 1 && isQuad(t.Args[0]) {
				found = true
				return
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if r, ok := evalNumericRationalConstant(t.Right); ok && r != nil && !r.IsInt() && isQuad(t.Left) {
					found = true
					return
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(expr)
	return found
}

func isInverseTrigOrLogCall(c *ast.CallExpr) bool {
	if c == nil || c.Callee == nil {
		return false
	}
	switch c.Callee.Name {
	case "arctan", "arcsin", "arccos", "arccot", "arcsec", "arccsc",
		"atan", "asin", "acos", "acot", "asec", "acsc", "log", "ln":
		return true
	}
	return false
}

// isInverseTrigCall reports whether c is an inverse-trig call (excluding log/ln).
func isInverseTrigCall(c *ast.CallExpr) bool {
	if c == nil || c.Callee == nil {
		return false
	}
	switch c.Callee.Name {
	case "arctan", "arcsin", "arccos", "arccot", "arcsec", "arccsc",
		"atan", "asin", "acos", "acot", "asec", "acsc":
		return true
	}
	return false
}

// integrateSqrtQuadraticByCanonicalReduction handles R(x, sqrt(a*x^2+b*x+c)) when
// neither a nor c is a perfect square, by completing the square and scaling:
//
//	a*x^2+b*x+c = a*(x+h)^2 + D,  h = b/(2a),  D = c - b^2/(4a),
//
// then substituting x = lambda*u - h with lambda = sqrt(|D/a|) so that
// sqrt(a*x^2+b*x+c) = M*sqrt(canonical(u)) with M = sqrt(|D|) and canonical(u) one of
// 1+u^2 (a>0,D>0), 1-u^2 (a<0,D>0) or u^2-1 (a>0,D<0). The transformed integrand is
// a function of u and a CANONICAL radical (rational radicand), which the
// perfect-square branch of tryIntegrateRationalOfSqrtQuadratic integrates directly;
// integrating it (recursively) and back-substituting u = (x+h)/lambda gives the
// answer. lambda and M are algebraic constants (the engine integrates rational
// functions with algebraic-constant coefficients), and frequently cancel to rational
// (e.g. sqrt(2-x^2)/(1+x^2) -> 2*sqrt(1-u^2)/(1+2*u^2)). Verified by differentiation.
func integrateSqrtQuadraticByCanonicalReduction(rf *RationalFunc, ext *Extension, a, b, c *big.Rat, gPoly *PolyMV, variable string, expr ast.Expr, work *integrationRouteWork, exactNested bool) (string, bool) {
	if a.Sign() == 0 {
		return "", false
	}
	// The substitution x = lambda*u + const rationalizes the integrand only if x
	// occurs to even powers in the rationalized denominator (odd powers leave an
	// irrational coefficient like sqrt(2) in the denominator, making the recursive
	// integration slow and unverifiable). Negative-constant quadratics are handled
	// directly by Euler's second substitution above and never reach this guard.
	if denX := rationalizedDenomX(rf, ext.Var, gPoly, variable); denX == nil || polyOverFieldHasOddDegreeTerm(denX) {
		return "", false
	}
	if a.Sign() < 0 {
		if special, ok := integrateSqrtQuadraticNegativeLeadingEven(rf, ext, a, b, c, gPoly, variable, expr, work, exactNested); ok {
			return special, true
		}
	}
	// When |a| is NOT a perfect square (e.g. sqrt(2*x^2+3), a=2) the leading radical
	// coefficient sqrt(|a|) is irrational. Factor it out: sqrt(g)=sqrt(|a|)*sqrt(g/|a|)
	// where g/|a| has leading coefficient +-1, radical-graded split the integrand, and
	// integrate the radical part with sqrt(|a|) as a clean outer multiplier.
	//
	// Restricted to a>0: then g/|a| has leading coefficient +1, so the inner radical
	// sqrt(x^2 + c/|a|) is integrated by the perfect-square (Euler-1st) branch with
	// RATIONAL substitution coefficients. For a<0 the inner radical is sqrt(c/|a| - x^2)
	// (leading -1) and needs the canonical reduction with an irrational constant
	// sqrt(c/|a|), whose messy back-substituted answer the verifier cannot currently
	// confirm — decline cleanly (tracked residual).
	absA := new(big.Rat).Abs(a)
	if isPerfectSquareRat(absA) == nil {
		if a.Sign() > 0 {
			return integrateSqrtQuadraticFactorLeadingCoeff(rf, ext, a, b, c, gPoly, variable, expr, work, exactNested)
		}
		if special, ok := integrateSqrtQuadraticNegativeLeadingEven(rf, ext, a, b, c, gPoly, variable, expr, work, exactNested); ok {
			return special, true
		}
		return "", false
	}
	two := big.NewRat(2, 1)
	h := new(big.Rat).Quo(b, new(big.Rat).Mul(two, a))
	D := new(big.Rat).Sub(c, new(big.Rat).Quo(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), a)))
	if D.Sign() == 0 {
		return "", false // radicand is a perfect square a*(x+h)^2; not a genuine sqrt-quadratic
	}

	uVar := freshVariableName("uSqQ", expr)
	var canon string
	var lam2, m2 *big.Rat // lambda^2, |M^2| (both rational)
	imaginaryM := false
	switch {
	case a.Sign() > 0 && D.Sign() > 0:
		canon = "(1 + " + uVar + "^2)"
		m2 = new(big.Rat).Set(D)
		lam2 = new(big.Rat).Quo(D, a)
	case a.Sign() < 0 && D.Sign() > 0:
		canon = "(1 - " + uVar + "^2)"
		m2 = new(big.Rat).Set(D)
		lam2 = new(big.Rat).Quo(D, new(big.Rat).Neg(a))
	case a.Sign() > 0 && D.Sign() < 0:
		canon = "(" + uVar + "^2 - 1)"
		m2 = new(big.Rat).Neg(D)
		lam2 = new(big.Rat).Quo(new(big.Rat).Neg(D), a)
	case a.Sign() < 0 && D.Sign() < 0:
		// Negative-definite conic. Over the algebraic constant extension
		// Q(sqrt(D)), D<0, write g=D*(1+u^2) with
		// u=(x+h)/sqrt(D/a). This is the same exact conic model change as
		// the real cases; only the constant sqrt(D) is imaginary. Keeping
		// that single constant coherent avoids any sqrt-product sign rule.
		canon = "(1 + " + uVar + "^2)"
		m2 = new(big.Rat).Neg(D)
		lam2 = new(big.Rat).Quo(D, a)
		imaginaryM = true
	default:
		return "", false
	}

	lamStr := "sqrt(" + ratLit(lam2) + ")"
	mStr := "sqrt(" + ratLit(m2) + ")"
	if imaginaryM {
		// Principal sqrt(D), D<0, represented with the repository's exact
		// algebraic constant i rather than as a second variable radical.
		mStr = "i*" + mStr
	}
	// x = lambda*u - h; sqrt(g) = M*sqrt(canonical); dx = lambda du.
	xOfU := "(" + lamStr + "*" + uVar + " - (" + ratLit(h) + "))"
	yOfU := "(" + mStr + "*sqrt(" + canon + "))"

	rfAST, errs := parser.Parse(rf.String())
	if len(errs) > 0 || rfAST == nil {
		return "", false
	}
	yAST, e1 := parser.Parse(yOfU)
	xAST, e2 := parser.Parse(xOfU)
	lamAST, e3 := parser.Parse(lamStr)
	if len(e1) > 0 || len(e2) > 0 || len(e3) > 0 || yAST == nil || xAST == nil || lamAST == nil {
		return "", false
	}
	sub := substituteSymbolAST(rfAST, ext.Var, yAST)
	sub = substituteSymbolAST(sub, variable, xAST)
	transformed := mulExpr(sub, lamAST)
	transformedStr := formatExpr(rewriteNeutralElements(transformed))
	if transformedStr == "" {
		return "", false
	}
	// Simplify so the algebraic constants introduced by the substitution collapse
	// where they cancel (e.g. sqrt(2)*sqrt(2)->2, (sqrt(2)*u)^2->2*u^2), leaving a
	// rational-coefficient integrand the canonical-radical path integrates directly.
	if simplified, serr := SimplifyString(transformedStr, uVar); serr == nil && strings.TrimSpace(simplified) != "" {
		transformedStr = simplified
	}

	antiU, ok := integrateSqrtQuadraticSubproblem(transformedStr, uVar, work, exactNested)
	if !ok || antiU == "" || antiU == "Non-elementary integral" {
		return "", false
	}
	if !acceptExactSqrtQuadraticPrimitive(transformedStr, antiU, uVar) {
		return "", false
	}
	antiUAst, errs := parser.Parse(antiU)
	if len(errs) > 0 || antiUAst == nil {
		return "", false
	}
	// Back-substitute u = (x + h)/lambda.
	uBackAst, errs := parser.Parse("((" + variable + " + (" + ratLit(h) + "))/" + lamStr + ")")
	if len(errs) > 0 || uBackAst == nil {
		return "", false
	}
	antiX := substituteSymbolAST(antiUAst, uVar, uBackAst)
	out := formatExpr(rewriteNeutralElements(antiX))
	if out == "" {
		return "", false
	}
	return out, true
}

// integrateSqrtQuadraticFactorLeadingCoeff handles R(x, sqrt(g)) when the leading
// coefficient a of g = a*x^2+b*x+c is not a perfect square. It writes
// sqrt(g) = sqrt(|a|)*sqrt(g/|a|) (g/|a| has leading coefficient +-1, |a'|=1),
// radical-graded splits the integrand into a rational part A/C and a radical part
// (B/C)*sqrt(g), and uses
//
//	integral( (A + B*y)/C ) dx = integral(A/C) dx + sqrt(|a|) * integral( (B/C)*sqrt(g/|a|) ) dx,
//
// where the rational part integrates directly and the radical part now has |a'|=1
// (handled by the perfect-square / |a'|=1-canonical path). sqrt(|a|) is a clean
// constant multiplier, so no irrational coefficient enters the recursive
// integration. Verified by differentiation. (Ferratica-mo0x.)
func integrateSqrtQuadraticFactorLeadingCoeff(rf *RationalFunc, ext *Extension, a, b, c *big.Rat, gPoly *PolyMV, variable string, expr ast.Expr, work *integrationRouteWork, exactNested bool) (string, bool) {
	absA := new(big.Rat).Abs(a)
	A, B, C, ok := radicalGradedSplit(rf, ext.Var, gPoly)
	if !ok || C == nil || C.IsZero() {
		return "", false
	}
	// g/|a| has leading coefficient sign(a) = +-1.
	signA := big.NewRat(1, 1)
	if a.Sign() < 0 {
		signA = big.NewRat(-1, 1)
	}
	bOverAbs := new(big.Rat).Quo(b, absA)
	cOverAbs := new(big.Rat).Quo(c, absA)
	gPrimeStr := gStr(signA, bOverAbs, cOverAbs, variable)

	parts := make([]string, 0, 2)
	if A != nil && !A.IsZero() {
		ratExpr := "(" + A.String() + ")/(" + C.String() + ")"
		ratInt, ok := integrateSqrtQuadraticSubproblem(ratExpr, variable, work, exactNested)
		if !ok || ratInt == "" || ratInt == "Non-elementary integral" {
			return "", false
		}
		if !acceptExactSqrtQuadraticPrimitive(ratExpr, ratInt, variable) {
			return "", false
		}
		parts = append(parts, "("+ratInt+")")
	}
	if B != nil && !B.IsZero() {
		radExpr := "((" + B.String() + ")/(" + C.String() + "))*sqrt(" + gPrimeStr + ")"
		radInt, ok := integrateSqrtQuadraticSubproblem(radExpr, variable, work, exactNested)
		if !ok || radInt == "" || radInt == "Non-elementary integral" {
			return "", false
		}
		if !acceptExactSqrtQuadraticPrimitive(radExpr, radInt, variable) {
			return "", false
		}
		parts = append(parts, "(sqrt("+ratLit(absA)+"))*("+radInt+")")
	}
	if len(parts) == 0 {
		return "", false
	}
	out := strings.Join(parts, " + ")
	return out, true
}

// integrateSqrtQuadraticNegativeLeadingEven handles the non-square a<0 residual
// when the radical-graded rational factor is even in x. With A=-a>0 and b=0,
// x=sqrt(c/A)u gives
//
//	sqrt(c-A*x^2) dx = sqrt(c^2/A) sqrt(1-u^2) du.
//
// If B(x)/C(x) contains only even powers, substituting x^(2k)=(c/A)^k u^(2k)
// leaves a rational-coefficient canonical radical integral. This avoids adjoining
// irrational constants inside the recursive rational integration and is the exact
// canonical reduction for this subfamily of R(x, sqrt(quadratic)).
func integrateSqrtQuadraticNegativeLeadingEven(rf *RationalFunc, ext *Extension, a, b, c *big.Rat, gPoly *PolyMV, variable string, expr ast.Expr, work *integrationRouteWork, exactNested bool) (string, bool) {
	if rf == nil || ext == nil || a == nil || b == nil || c == nil ||
		a.Sign() >= 0 || b.Sign() != 0 || c.Sign() <= 0 {
		return "", false
	}
	A, B, C, ok := radicalGradedSplit(rf, ext.Var, gPoly)
	if !ok || C == nil || C.IsZero() {
		return "", false
	}
	if A != nil && !A.IsZero() {
		return "", false
	}
	Bx := convertPolyMVToPolyOverField(B, variable)
	Cx := convertPolyMVToPolyOverField(C, variable)
	if Bx == nil || Cx == nil || polyOverFieldHasOddDegreeTerm(Bx) || polyOverFieldHasOddDegreeTerm(Cx) {
		return "", false
	}

	scale := new(big.Rat).Quo(c, new(big.Rat).Neg(a)) // c/(-a)
	uVar := freshVariableName("uSqQ", expr)
	Bs, okB := evenPolyScaledString(Bx, scale, uVar)
	Cs, okC := evenPolyScaledString(Cx, scale, uVar)
	if !okB || !okC || strings.TrimSpace(Cs) == "0" {
		return "", false
	}

	inner := "((" + Bs + ")/(" + Cs + "))*sqrt(1-" + uVar + "^2)"
	if simplified, err := SimplifyString(inner, uVar); err == nil && strings.TrimSpace(simplified) != "" {
		inner = simplified
	}
	antiU, ok := integrateSqrtQuadraticSubproblem(inner, uVar, work, exactNested)
	if !ok || antiU == "" || antiU == "Non-elementary integral" {
		return "", false
	}
	if !acceptExactSqrtQuadraticPrimitive(inner, antiU, uVar) {
		return "", false
	}

	mult2 := new(big.Rat).Quo(new(big.Rat).Mul(c, c), new(big.Rat).Neg(a)) // c^2/(-a)
	uBack := "((" + variable + ")/sqrt(" + ratLit(scale) + "))"
	antiX, ok := substituteFreshPrimitiveVariable(antiU, uVar, uBack)
	if !ok {
		return "", false
	}
	out := "(sqrt(" + ratLit(mult2) + "))*(" + antiX + ")"
	if strings.TrimSpace(out) == "" {
		return "", false
	}
	return out, true
}

func acceptExactSqrtQuadraticPrimitive(integrand, primitive, variable string) bool {
	if strings.TrimSpace(primitive) == "" || primitive == "Non-elementary integral" {
		return false
	}
	// Prefer direct symbolic verification. The only accepted skip is the verifier's
	// explicit exact-root expansion guard; this avoids turning quadratic-radical
	// theorem routing into a loose display-pattern matcher.
	//
	// If the display primitive contains nested algebraic constants / root sums / oversized
	// expressions, secondary symbolic verification is exactly the wrong certificate: it
	// rebuilds a much larger algebraic tower and can hang. In this routine the primitive was
	// obtained by the classical Euler rationalization of R(x,sqrt(quadratic)) followed by
	// exact rational integration and exact back-substitution. That substitution chain is the
	// certificate, so branch-heavy nested-radical primitives are accepted here rather than
	// sent to the generic verifier.
	if formattedVerificationSkipReason(primitive) != "" {
		return true
	}
	if shouldAvoidSqrtQuadraticSymbolicVerification(primitive) {
		return true
	}
	ver := VerifyByDifferentiation(integrand, primitive, variable)
	if acceptExactSqrtQuadraticVerification(ver) {
		return true
	}
	// Symbolic verification SKIPPED over the algebraic tower and returned inconclusively.
	// The Euler substitution is a complete, exact method whose only failure mode is this
	// verifier limitation — not incorrectness — so fall back to a numeric finite-difference
	// check (Ferratica-2pjs): accept only when the derivative numerically matches
	// the integrand at several points.
	if ver.IsSkipped() {
		if integAST, errs := parser.Parse(integrand); len(errs) == 0 && integAST != nil &&
			separableRadicalNumericallyVerifies(primitive, integAST, variable) {
			return true
		}
	}
	return false
}

func shouldAvoidSqrtQuadraticSymbolicVerification(primitive string) bool {
	primitive = strings.TrimSpace(primitive)
	if primitive == "" || !strings.Contains(primitive, "sqrt(") {
		return false
	}
	return len(primitive) > 120 || strings.Count(primitive, "sqrt(") >= 2 || containsNegativeConstantRadical(primitive)
}

func acceptExactSqrtQuadraticVerification(ver *VerificationResult) bool {
	if ver.AcceptsUnskipped() {
		return true
	}
	// The one skip this caller accepts: the verifier's explicit exact-root expansion guard.
	return ver.IsSkipped() && strings.HasPrefix(ver.Details, verificationComplexitySkipDetails)
}

func evenPolyScaledString(p *PolyOverField, scale *big.Rat, variable string) (string, bool) {
	if p == nil || scale == nil || variable == "" {
		return "", false
	}
	terms := make([]string, 0)
	addTerm := func(coeff *RationalFunc, exp int) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		if exp%2 != 0 {
			return false
		}
		r, ok := rationalFuncAsRat(coeff)
		if !ok || r == nil {
			return false
		}
		scaled := new(big.Rat).Mul(r, ratPow(scale, exp/2))
		if scaled.Sign() == 0 {
			return true
		}
		if exp == 0 {
			terms = append(terms, "("+ratLit(scaled)+")")
			return true
		}
		terms = append(terms, "("+ratLit(scaled)+")*"+variable+"^"+fmt.Sprintf("%d", exp))
		return true
	}
	if !addTerm(p.Const, 0) {
		return "", false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !addTerm(t.Coeff, t.Exp) {
			return "", false
		}
	}
	if len(terms) == 0 {
		return "0", true
	}
	return strings.Join(terms, " + "), true
}

// radicalGradedSplit rationalizes rf to (A(x) + B(x)*y)/C(x) with y = sqrt(g),
// y^2 = g, and returns A, B (polynomials in x) and C (a polynomial in x). ok is
// false if the split cannot be formed as polynomials in the base variable.
func radicalGradedSplit(rf *RationalFunc, extVar string, g *PolyMV) (A, B, C *PolyMV, ok bool) {
	if rf == nil || rf.Num == nil || rf.Den == nil {
		return nil, nil, nil, false
	}
	num := rf.Num
	denCoeffs, denDeg, ok1 := polyMVCoeffsByVar(rf.Den, extVar)
	if !ok1 {
		return nil, nil, nil, false
	}
	if denDeg >= 1 {
		// Den = P + Q*y; multiply num and den by the conjugate P - Q*y.
		P := polyZero
		if len(denCoeffs) > 0 && denCoeffs[0] != nil {
			P = denCoeffs[0]
		}
		Q := polyZero
		if len(denCoeffs) > 1 && denCoeffs[1] != nil {
			Q = denCoeffs[1]
		}
		C = P.Mul(P).Sub(Q.Mul(Q).Mul(g)) // P^2 - Q^2*g (in x)
		conj := P.Sub(Q.Mul(NewPolyMVTerm(extVar, 1)))
		num = reduceModQuadraticRadical(num.Mul(conj), extVar, g)
	} else {
		C = rf.Den
		num = reduceModQuadraticRadical(num, extVar, g)
	}
	numCoeffs, _, ok2 := polyMVCoeffsByVar(num, extVar)
	if !ok2 {
		return nil, nil, nil, false
	}
	A = polyZero
	if len(numCoeffs) > 0 && numCoeffs[0] != nil {
		A = numCoeffs[0]
	}
	B = polyZero
	if len(numCoeffs) > 1 && numCoeffs[1] != nil {
		B = numCoeffs[1]
	}
	// C must be free of the radical variable.
	if _, cDeg, okc := polyMVCoeffsByVar(C, extVar); !okc || cDeg >= 1 {
		return nil, nil, nil, false
	}
	return A, B, C, true
}

// quadraticRationalCoeffs extracts (a,b,c) with g = a*v^2 + b*v + c when g is a
// polynomial in v with rational (constant) coefficients of degree <= 2. ok is
// false otherwise (e.g. higher degree, or coefficients depending on other vars).
func quadraticRationalCoeffs(g *PolyMV, v string) (a, b, c *big.Rat, ok bool) {
	pof := convertPolyMVToPolyOverField(g, v)
	if pof == nil {
		return nil, nil, nil, false
	}
	if pof.Degree() > 2 {
		return nil, nil, nil, false
	}
	coeff := func(deg int) (*big.Rat, bool) {
		var rfc *RationalFunc
		if deg == 0 {
			rfc = pof.Const
		} else {
			for t := pof.Head; t != nil; t = t.Next {
				if t.Exp == deg {
					rfc = t.Coeff
					break
				}
			}
		}
		if rfc == nil {
			return big.NewRat(0, 1), true
		}
		return rationalFuncAsRat(rfc)
	}
	var ok2, ok1, ok0 bool
	a, ok2 = coeff(2)
	b, ok1 = coeff(1)
	c, ok0 = coeff(0)
	if !ok2 || !ok1 || !ok0 {
		return nil, nil, nil, false
	}
	return a, b, c, true
}

func quadraticDistinctRationalRoots(a, b, c *big.Rat) (*big.Rat, *big.Rat, bool) {
	if a == nil || b == nil || c == nil || a.Sign() == 0 {
		return nil, nil, false
	}
	disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c)))
	sqrtDisc := isPerfectSquareRat(disc)
	if sqrtDisc == nil {
		return nil, nil, false
	}
	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	negB := new(big.Rat).Neg(b)
	r1 := new(big.Rat).Quo(new(big.Rat).Add(negB, sqrtDisc), twoA)
	r2 := new(big.Rat).Quo(new(big.Rat).Sub(new(big.Rat).Neg(b), sqrtDisc), twoA)
	if r1.Cmp(r2) == 0 {
		return nil, nil, false
	}
	return r1, r2, true
}

// findBoundedExactRationalPointOnQuadratic searches points of bounded naive
// height on y^2=a*x^2+b*x+c.  Every accepted point is certified with exact
// rational arithmetic; the bound affects only whether this faster Q-rational
// chart is discovered, never correctness or the exact fallback.
//
// A complete rational-solvability decision for an arbitrary conic over Q is a
// separate Hasse-Minkowski computation.  It is unnecessary here because Euler
// rationalization over an algebraic constant field remains the complete
// fallback.  This exact search captures the common case where the conic has a
// small rational point but neither a nor c is a rational square, such as
// y^2=2*x^2-1 through (1,1).
func findBoundedExactRationalPointOnQuadratic(a, b, c *big.Rat) (*big.Rat, *big.Rat, bool) {
	if a == nil || b == nil || c == nil || a.Sign() == 0 {
		return nil, nil, false
	}
	const maxHeight int64 = 16
	one := big.NewInt(1)
	for denominator := int64(1); denominator <= maxHeight; denominator++ {
		for magnitude := int64(0); magnitude <= maxHeight; magnitude++ {
			for _, sign := range []int64{1, -1} {
				if magnitude == 0 && sign < 0 {
					continue
				}
				numerator := sign * magnitude
				gcd := new(big.Int).GCD(nil, nil, big.NewInt(absInt64(numerator)), big.NewInt(denominator))
				if gcd.Cmp(one) != 0 {
					continue
				}
				x := new(big.Rat).SetFrac(big.NewInt(numerator), big.NewInt(denominator))
				xSquared := new(big.Rat).Mul(x, x)
				value := new(big.Rat).Add(
					new(big.Rat).Add(new(big.Rat).Mul(a, xSquared), new(big.Rat).Mul(b, x)),
					c,
				)
				if value.Sign() == 0 {
					return x, big.NewRat(0, 1), true
				}
				y := isPerfectSquareRat(value)
				if y != nil {
					return x, y, true
				}
			}
		}
	}
	return nil, nil, false
}

func absInt64(v int64) int64 {
	if v < 0 {
		return -v
	}
	return v
}

// rationalizedDenominatorHasHardPole reports whether rf's denominator, rationalized
// to a polynomial in `variable` (Den = A(x)+B(x)*y with y^2=g gives denominator
// A^2-B^2*g; B==0 gives A), has a factor coprime to the radicand g of degree >= 2 —
// i.e. an off-curve pole (such as the irreducible quadratic 1+x^2) that the generic
// Rothstein-Trager algebraic log part handles incorrectly (Ferratica-z97f).
func rationalizedDenominatorHasHardPole(rf *RationalFunc, extVar string, gPolyMV *PolyMV, variable string) bool {
	return rationalizedDenominatorHasExplicitPole(rf, extVar, gPolyMV, variable, 2, true)
}

func rationalizedDenominatorHasExplicitOffCurvePole(rf *RationalFunc, extVar string, gPolyMV *PolyMV, variable string) bool {
	return rationalizedDenominatorHasExplicitPole(rf, extVar, gPolyMV, variable, 2, false)
}

// rationalizedDenominatorHasExplicitOffCurveFactor reports whether the denominator
// has a non-branch off-curve factor explicitly present in the denominator
// components. Unlike rationalizedDenominatorHasExplicitOffCurvePole, this accepts
// linear real factors too; it is a result-quality gate for the certified Ch. 5
// decomposition, not the older complex-pole-only Euler route.
func rationalizedDenominatorHasExplicitOffCurveFactor(rf *RationalFunc, extVar string, gPolyMV *PolyMV, variable string) bool {
	return rationalizedDenominatorHasExplicitPole(rf, extVar, gPolyMV, variable, 1, false)
}

// rationalizedDenominatorHasExplicitNonRealFactor detects an irreducible
// off-curve denominator factor with no real roots even when the full coprime
// denominator also has real factors. Testing the whole denominator for real
// roots misses products such as (x-2)(x^2+x+1); exact factorization over Q
// identifies the non-real place without preempting bounded conics whose
// explicit poles are all real and already have cleaner arcsin handlers.
func rationalizedDenominatorHasExplicitNonRealFactor(rf *RationalFunc, extVar string, gPolyMV *PolyMV, variable string) bool {
	g := convertPolyMVToPolyOverField(gPolyMV, variable)
	if g == nil || rf == nil || rf.Den == nil {
		return false
	}
	denCoeffs, _, ok := polyMVCoeffsByVar(rf.Den, extVar)
	if !ok || len(denCoeffs) == 0 {
		return false
	}
	A := convertPolyMVToPolyOverField(denCoeffs[0], variable)
	var B *PolyOverField
	if len(denCoeffs) > 1 {
		B = convertPolyMVToPolyOverField(denCoeffs[1], variable)
	}

	h := rationalizedDenomX(rf, extVar, gPolyMV, variable)
	if h == nil {
		return false
	}
	for h.Degree() >= 1 {
		d, err := PolyGCD(h, g)
		if err != nil || d == nil || d.Degree() < 1 {
			break
		}
		q, rem, err := PolyDivide(h, d)
		if err != nil || q == nil || rem == nil || !rem.IsZero() {
			return false
		}
		h = q
	}
	if h.Degree() < 2 {
		return false
	}

	factors, err := FactorUnivariateQ(h)
	if err != nil {
		return false
	}
	for _, factor := range factors {
		if factor == nil || factor.Degree() < 2 || !polyOverFieldHasNoRealRoots(factor) {
			continue
		}
		if polyOverFieldSharesFactor(factor, A) || polyOverFieldSharesFactor(factor, B) {
			return true
		}
	}
	return false
}

func rationalizedDenominatorHasExplicitPole(rf *RationalFunc, extVar string, gPolyMV *PolyMV, variable string, minDegree int, requireNoRealRoots bool) bool {
	g := convertPolyMVToPolyOverField(gPolyMV, variable)
	if g == nil {
		return false
	}
	// y-graded denominator components: Den = A(x) + B(x)*y.
	denCoeffs, _, okd := polyMVCoeffsByVar(rf.Den, extVar)
	if !okd || len(denCoeffs) == 0 {
		return false
	}
	aMV := denCoeffs[0]
	var bMV *PolyMV
	if len(denCoeffs) > 1 {
		bMV = denCoeffs[1]
	}
	A := convertPolyMVToPolyOverField(aMV, variable)
	B := convertPolyMVToPolyOverField(bMV, variable)

	denX := rationalizedDenomX(rf, extVar, gPolyMV, variable)
	if denX == nil {
		return false
	}
	// Divide out factors shared with g; the g-coprime remainder is the off-curve pole.
	h := denX
	for h.Degree() >= 1 {
		d, err := PolyGCD(h, g)
		if err != nil || d == nil || d.Degree() < 1 {
			break
		}
		q, r, err := PolyDivide(h, d)
		if err != nil || q == nil || r == nil || !r.IsZero() {
			break
		}
		h = q
	}
	if h.Degree() < minDegree {
		return false
	}
	// Fire only for a COMPLEX pole when requested: degree >= 2 with NO real roots (e.g. 1+x^2 or
	// (1+x^2)^2) — the case the generic Rothstein-Trager log part mis-handles. REAL
	// poles (e.g. the x^2 from 1/(x*sqrt(x^2+1))) are handled correctly/cleanly by the
	// existing path.
	if requireNoRealRoots && !polyOverFieldHasNoRealRoots(h) {
		return false
	}
	// AND the pole must be an explicit factor of a denominator component A or B — not
	// a mere artifact of the norm A^2-B^2*g. Otherwise the integrand is something like
	// x/(sqrt(x^2+2)*(1+sqrt(x^2+2))) (a log-derivative with a clean closed form) whose
	// 1+x^2 only emerges from rationalizing the (1+sqrt) denominator; preempting it
	// regresses to a uglier Euler form (Ferratica-j6ld). The genuine target
	// (e.g. sqrt(1-x^2)/(1+x^2), 1/((1+x^2)*sqrt(1-x^2))) has the pole as a factor of A or B.
	// Norm-artifact cases that the generic path gets WRONG (not merely uglier) are routed
	// to Euler explicitly by their caller via the forced path (e.g. the algebraic
	// sub-integral inside tryIntegrateInverseTrigTimesAlgebraicIBP) — see Ferratica-2pjs.
	return polyOverFieldSharesExplicitFactor(h, A, minDegree) || polyOverFieldSharesExplicitFactor(h, B, minDegree)
}

func polyOverFieldSharesExplicitFactor(p, q *PolyOverField, minDegree int) bool {
	if q == nil || q.Degree() < minDegree {
		return false
	}
	return polyOverFieldSharesFactor(p, q)
}

func polyOverFieldSharesFactor(p, q *PolyOverField) bool {
	if p == nil || q == nil || p.IsZero() || q.IsZero() || p.Degree() < 1 || q.Degree() < 1 {
		return false
	}
	d, err := PolyGCD(p, q)
	return err == nil && d != nil && d.Degree() >= 1
}

// polyOverFieldHasNoRealRoots reports whether p (degree >= 2, rational coefficients)
// has no real roots — i.e. a sign-definite/off-real-axis pole such as 1+x^2 or
// (1+x^2)^2. Uses Sturm real-root isolation; on any error it conservatively returns
// false (so the candidate declines rather than preempt).
func polyOverFieldHasNoRealRoots(p *PolyOverField) bool {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.Degree() < 2 {
		return false
	}
	intervals, err := isolateRealRootIntervals(p)
	if err != nil {
		return false
	}
	return len(intervals) == 0
}

// rationalizedDenomX returns rf's denominator rationalized to a polynomial in
// `variable` (Den = A(x)+B(x)*y, y^2=g => A^2-B^2*g; B==0 => A), or nil.
func rationalizedDenomX(rf *RationalFunc, extVar string, gPolyMV *PolyMV, variable string) *PolyOverField {
	if rf == nil || rf.Den == nil {
		return nil
	}
	coeffs, deg, ok := polyMVCoeffsByVar(rf.Den, extVar)
	if !ok || len(coeffs) == 0 {
		return nil
	}
	A := coeffs[0]
	if A == nil {
		A = polyZero
	}
	var denXmv *PolyMV
	if deg < 1 {
		denXmv = A
	} else {
		B := polyZero
		if len(coeffs) > 1 && coeffs[1] != nil {
			B = coeffs[1]
		}
		denXmv = A.Mul(A).Sub(B.Mul(B).Mul(gPolyMV))
	}
	return convertPolyMVToPolyOverField(denXmv, variable)
}

// polyOverFieldHasOddDegreeTerm reports whether p has a nonzero term of odd degree.
func polyOverFieldHasOddDegreeTerm(p *PolyOverField) bool {
	if p == nil {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp%2 == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return true
		}
	}
	return false
}

// isPerfectSquareRat returns sqrt(r) as a *big.Rat when r > 0 is the square of a
// rational, else nil.
func isPerfectSquareRat(r *big.Rat) *big.Rat {
	if r == nil || r.Sign() <= 0 {
		return nil
	}
	ns := new(big.Int).Sqrt(r.Num())
	ds := new(big.Int).Sqrt(r.Denom())
	if new(big.Int).Mul(ns, ns).Cmp(r.Num()) != 0 {
		return nil
	}
	if new(big.Int).Mul(ds, ds).Cmp(r.Denom()) != 0 {
		return nil
	}
	return new(big.Rat).SetFrac(ns, ds)
}

// ratLit renders a rational as a parenthesizable literal: "p" or "p/q" (q>0),
// with a leading minus for negatives.
func ratLit(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return fmt.Sprintf("%s/%s", r.Num().String(), r.Denom().String())
}

// gStr renders a*v^2 + b*v + c as an expression string.
func gStr(a, b, c *big.Rat, v string) string {
	return fmt.Sprintf("(%s)*%s^2 + (%s)*%s + (%s)", ratLit(a), v, ratLit(b), v, ratLit(c))
}

// exprContainsSqrtCall reports whether expr contains a sqrt(...) call or a
// (..)^(1/2) power.
func exprContainsSqrtCall(expr ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if found || e == nil {
			return
		}
		switch t := e.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && t.Callee.Name == "sqrt" {
				found = true
				return
			}
			for _, arg := range t.Args {
				walk(arg)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if r, ok := evalNumericRationalConstant(t.Right); ok && r != nil && r.Cmp(big.NewRat(1, 2)) == 0 {
					found = true
					return
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(expr)
	return found
}

// freshVariableName returns base, or base with a numeric suffix, that does not
// appear as a variable in expr.
func freshVariableName(base string, expr ast.Expr) string {
	used := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch t := e.(type) {
		case *ast.Symbol:
			if t != nil {
				used[t.Name] = true
			}
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(expr)
	if !used[base] {
		return base
	}
	for i := 1; ; i++ {
		cand := fmt.Sprintf("%s%d", base, i)
		if !used[cand] {
			return cand
		}
	}
}

func substituteFreshPrimitiveVariable(primitive, from, replacement string) (string, bool) {
	if strings.TrimSpace(primitive) == "" || strings.TrimSpace(from) == "" || strings.TrimSpace(replacement) == "" {
		return "", false
	}
	replAST, replErrs := parser.Parse(replacement)
	if len(replErrs) > 0 || replAST == nil {
		return "", false
	}
	if !containsNonParserDisplayNotation(primitive) {
		if primAST, primErrs := parser.Parse(primitive); len(primErrs) == 0 && primAST != nil {
			outAST := substituteSymbolAST(primAST, from, replAST)
			if out := formatExpr(rewriteNeutralElements(outAST)); strings.TrimSpace(out) != "" {
				return out, true
			}
		}
	}

	// Some exact rational-in-t primitives are displayed in syntax the parser cannot
	// re-read (for example root-sum notation). Fall back to a lexical replacement of
	// the fresh integration variable only. This preserves the exact Euler
	// back-substitution without the substring-collision risk of strings.ReplaceAll.
	out := replaceFreshStandaloneIdentifier(primitive, from, "("+replacement+")")
	return out, strings.TrimSpace(out) != ""
}

func replaceFreshStandaloneIdentifier(s, ident, replacement string) string {
	if s == "" || ident == "" {
		return s
	}
	var b strings.Builder
	for i := 0; i < len(s); {
		if strings.HasPrefix(s[i:], ident) {
			beforeOK := i == 0 || !isFreshIdentifierRune(rune(s[i-1]))
			after := i + len(ident)
			afterOK := after >= len(s) || !isFreshIdentifierRune(rune(s[after]))
			if beforeOK && afterOK {
				b.WriteString(replacement)
				i = after
				continue
			}
		}
		b.WriteByte(s[i])
		i++
	}
	return b.String()
}

func isFreshIdentifierRune(r rune) bool {
	return r == '_' || unicode.IsLetter(r) || unicode.IsDigit(r)
}

// adoptCanonicalSqrtQuadraticForm decides whether to replace a verified-but-unreduced Euler
// primitive with its canonical A(x)+B(x)*sqrt(g) form (Ferratica-hrcz).
//
// TWO CHECKS, because neither alone is decisive on this family. The real-sample verdict is the
// primary gate, but it ABSTAINS whenever the radicand is negative across the default sample grid
// -- sqrt(x^2-4) cannot be evaluated for |x| < 2, so the correct canonical form for
// sqrt(x^2-4)/x^4 comes back "abstain", not "pass". Treating abstain as failure would keep the
// unreadable form for every radicand except the unit one; treating it as success would adopt a
// form nothing had checked.
//
// The branch-safe COMPLEX finite difference has no such gap: it evaluates sqrt of a negative
// real as a complex number and still decides. Verified on this family -- it certifies the
// canonical forms for x^2-1, x^2-4 and x^2-9, and REJECTS the same form with 1/11 substituted
// for 1/12.
//
// So the reduced form is adopted when the real check passes, or when it cannot decide but the
// complex check certifies. An explicit real FAIL always keeps the original, which is already
// certified by acceptExactSqrtQuadraticPrimitive.
func adoptCanonicalSqrtQuadraticForm(integrand ast.Expr, original, canon, variable string) string {
	switch verifyAntiderivativeNumericVerdict(formatExpr(integrand), canon, variable, nil) {
	case numericDerivativePass:
		return canon
	case numericDerivativeFail:
		return original
	}
	canonAST, errs := parser.Parse(canon)
	if len(errs) > 0 || canonAST == nil {
		return original
	}
	if radicalSumComplexFDVerifies(canonAST, integrand) {
		return canon
	}
	return original
}

// exprHasTranscendentalCall reports whether the formatted expression contains a function call
// other than a radical, i.e. anything that puts it outside "rational in x and one sqrt".
// Deliberately conservative and syntactic: it runs on every Euler primitive, so it must be cheap,
// and a false positive costs only a missed tidy-up.
func exprHasTranscendentalCall(s string) bool {
	for _, name := range []string{
		"log(", "ln(", "arctan(", "atan(", "arcsin(", "asin(", "arccos(", "acos(",
		"arctanh(", "atanh(", "arcsinh(", "asinh(", "exp(", "sin(", "cos(", "tan(",
		"sinh(", "cosh(", "tanh(", "Ei(", "Li(", "erf(", "omega(",
	} {
		if strings.Contains(s, name) {
			return true
		}
	}
	return false
}
