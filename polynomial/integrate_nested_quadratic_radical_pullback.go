package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateNestedQuadraticRadicalPullback integrates
//
//	∫ R(x, s, u) dx,    s = sqrt(c + d·x⁴),    u = sqrt(a·x² + σ·s),    σ = ±1,
//
// for rational R, by changing the integration variable to u. It applies exactly when
//
//	d = a²                                                              (*)
//
// and that condition is not a filter chosen to fit examples — it is what makes the change of
// variable a rationalization at all. Eliminating s from u² = a·x² + σ·s gives the defining
// relation of the tower,
//
//	(u² − a·x²)² = c + d·x⁴,   i.e.   u⁴ − 2a·x²·u² + (a² − d)·x⁴ − c = 0,
//
// and (*) is precisely the statement that the x⁴ term cancels, leaving a relation LINEAR in x²:
//
//	x² = (u⁴ − c)/(2a·u²),    s = σ·(u⁴ + c)/(2u²),    dx = (u⁴ + c)/(2a·u³·x)·du.
//
// So x is a square root of a rational function of u, and the degree-4 tower K(x)(s)(u) — which
// the algebraic core declines — is re-presented as K(u) with a SINGLE quadratic extension. That
// is the whole content of the route: it is a birational change of base variable, not a pattern
// substitution, and the answer is produced by the ordinary integrator working in the smaller
// tower.
//
// WHAT THIS DOES AND DOES NOT REACH. Writing v = u² and w = x·u the new curve is w² = (v²−c)/(2a),
// so members whose transformed integrand involves only x through 1/x descend to genus 0 and come
// out in closed form (∫sqrt(x²+sqrt(1+x⁴))/sqrt(1+x⁴) dx and its −x² sibling). Members carrying a
// further rational factor in x, such as the 1/(1+x)^k of the Welz family, keep x itself and so sit
// on w² = 2v³ − 2v, an elliptic curve; those still decline here, honestly, rather than being
// forced. See Ferratica-l8fi.
//
// The result is back-substituted and must pass the branch-safe numeric derivative gate before it
// is returned, exactly as the companion Chebyshev pullback does.
func tryIntegrateNestedQuadraticRadicalPullback(expr ast.Expr, variable string) (string, bool) {
	return nestedQuadraticRadicalPullback(expr, expr, variable, true)
}

// nestedQuadraticRadicalPullback carries the ORIGINAL integrand alongside the (possibly
// normalized) working one, so the final numeric gate always checks against what the caller asked
// for rather than against a rewritten equivalent.
func nestedQuadraticRadicalPullback(expr, original ast.Expr, variable string, allowNormalize bool) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	outer, a, c, sigma, ok := findNestedQuadraticRadical(expr, variable)
	if !ok {
		return "", false
	}

	// NORMALIZE THE NEGATIVE-a COMPANION THROUGH THE TOWER'S NORM IDENTITY.
	//
	// With d = a^2 the two nested radicals are not independent:
	//
	//	(s - a*x^2)(s + a*x^2) = s^2 - a^2*x^4 = c,   a CONSTANT,
	//
	// so sqrt(sigma*s - |a|*x^2) = sqrt(c)/sqrt(sigma*s + |a|*x^2). The a < 0 member is therefore
	// the reciprocal of the a > 0 one, and rewriting it that way is an exact identity, not an
	// approximation.
	//
	// It is also what makes that member come out AT ALL. On the a > 0 branch the u-primitive is a
	// log/arctan whose argument contains W = sqrt((u^4-c)/(2a)) = x*u, so the back-substitution
	// below can restore x's sign. Integrated directly, the a < 0 member instead returns
	// arcsin(u^2) — correct up to a constant, but EVEN in x, while these integrands are even and
	// their primitives must be odd. Such a form carries no W, the sign cannot be restored, and the
	// numeric gate rightly rejects it. Normalizing first avoids producing it.
	if a.Sign() < 0 {
		if !allowNormalize {
			return "", false
		}
		normalized, okN := normalizeNegativeNestedRadical(expr, outer, a, c, sigma, variable)
		if !okN {
			return "", false
		}
		return nestedQuadraticRadicalPullback(normalized, original, variable, false)
	}
	inner, innerOK := nestedRadicalInnerQuartic(outer, variable)
	if !innerOK {
		return "", false
	}

	uVar := freshPullbackVar(expr, variable)

	// x, s and dx/du as expressions in u, from the relations in the doc comment above.
	xOfU := "(sqrt(((" + uVar + ")^4 - (" + ratLit(c) + "))/(2*(" + ratLit(a) + ")))/(" + uVar + "))"
	sOfU := "((" + ratLit(sigma) + ")*((" + uVar + ")^4 + (" + ratLit(c) + "))/(2*(" + uVar + ")^2))"
	dxOfU := "(((" + uVar + ")^4 + (" + ratLit(c) + "))/(2*(" + ratLit(a) + ")*(" + uVar + ")^3*" + xOfU + "))"

	// Rewrite the integrand in u. ORDER MATTERS: the outer radical subtree contains both x and
	// the inner radical, so it must be replaced first, or substituting x would corrupt it.
	uAST, uErrs := parser.Parse(uVar)
	if len(uErrs) > 0 || uAST == nil {
		return "", false
	}
	sAST, sErrs := parser.Parse(sOfU)
	if len(sErrs) > 0 || sAST == nil {
		return "", false
	}
	xAST, xErrs := parser.Parse(xOfU)
	if len(xErrs) > 0 || xAST == nil {
		return "", false
	}

	rewritten := replaceSubtreeAST(expr, outer, uAST)
	rewritten = replaceSubtreeAST(rewritten, inner, sAST)
	rewritten = substituteSymbolAST(rewritten, variable, xAST)
	if rewritten == nil {
		return "", false
	}

	uIntegrand := "(" + formatExpr(rewritten) + ")*" + dxOfU
	anti, err := integrateStringSentinel(uIntegrand, uVar)
	if err != nil || strings.TrimSpace(anti) == "" || strings.Contains(anti, "Non-elementary") {
		// A pole of the outer integrand in x is a radical sum in the image's denominator:
		// 1/(1+x) becomes u/(u + sqrt((u^4-1)/2)). Rationalized, its pieces are ordinary
		// (sqrt(x^2+sqrt(1+x^4))/((1+x)*sqrt(1+x^4)), RUBI Welz).
		got, ok := postFailureRewriteRun(postFailurePlain(radicalConjugateNormalFormAnswer), uIntegrand, uVar, nil, nil)
		if !ok {
			return "", false
		}
		anti = got.formula
	}

	// Back-substitute u = sqrt(a*x^2 + sigma*sqrt(c + d*x^4)).
	antiAST, aErrs := parser.Parse(anti)
	if len(aErrs) > 0 || antiAST == nil {
		return "", false
	}
	// BACK-SUBSTITUTION MUST CARRY THE BRANCH, NOT JUST THE VARIABLE.
	//
	// u = sqrt(a*x^2 + sigma*s) is EVEN in x, so any primitive written in u alone is even and its
	// derivative is odd — while these integrands are even and their primitives are therefore odd.
	// Mapping only u back is what loses that: the result then differentiates to the integrand for
	// x > 0 and to MINUS it for x < 0.
	//
	// The sign is carried by the radical the change of variable introduces. From
	// x^2 = (u^4-c)/(2a*u^2),
	//
	//	W := sqrt((u^4 - c)/(2a))  =  x*u   exactly,
	//
	// so W is where x's sign lives, and the inverse map must send W to x*u rather than let it be
	// re-derived as a positive root. Substituting BOTH gives back Rubi's odd form (for the base
	// member, (1/sqrt2)*log(u^2 + sqrt2*x*u), i.e. atanh(sqrt2*x/u)/sqrt2).
	//
	// The radical is identified by an EXACT identity test on its radicand as a rational function of
	// u, not by matching printed forms, so it is found however the integrator chose to spell it.
	wTarget, wOK := rationalFuncOfString("(("+uVar+"^4)-("+ratLit(c)+"))/(2*("+ratLit(a)+"))", uVar)
	if !wOK {
		return "", false
	}
	xuAST, xuErrs := parser.Parse("(" + variable + ")*(" + formatExpr(outer) + ")")
	if len(xuErrs) > 0 || xuAST == nil {
		return "", false
	}
	antiAST = replaceRadicalWithRadicand(antiAST, uVar, wTarget, xuAST)

	// u is exactly the matched outer radical, so back-substitution reuses that subtree verbatim.
	backAST := outer
	out := strings.TrimSpace(formatExpr(substituteSymbolAST(antiAST, uVar, backAST)))
	if out == "" {
		return "", false
	}

	integrandStr := strings.TrimSpace(formatExpr(original))
	if !verifyAntiderivativeNumeric(integrandStr, out, variable, collectFreeParams(original, variable)) {
		return "", false
	}
	return out, true
}

// normalizeNegativeNestedRadical replaces sqrt(a*x^2 + sigma*s) for a < 0 by the equivalent
// sqrt(c)/sqrt(|a|*x^2 + sigma*s), using (s - a*x^2)(s + a*x^2) = c. See the caller for why.
func normalizeNegativeNestedRadical(expr ast.Expr, outer ast.Expr, a, c, sigma *big.Rat, variable string) (ast.Expr, bool) {
	inner, ok := nestedRadicalInnerQuartic(outer, variable)
	if !ok {
		return nil, false
	}
	posA := new(big.Rat).Neg(a)
	sign := " + "
	if sigma.Sign() < 0 {
		sign = " - "
	}
	replacement := sqrtLit(c) + "/sqrt((" + ratLit(posA) + ")*(" + variable + ")^2" + sign +
		formatExpr(inner) + ")"
	repAST, errs := parser.Parse(replacement)
	if len(errs) > 0 || repAST == nil {
		return nil, false
	}
	return replaceSubtreeAST(expr, outer, repAST), true
}

// sqrtRadicand returns the radicand when e denotes a square root, accepting BOTH surface forms
// the parser produces: the call sqrt(R) and the power R^(1/2).
func sqrtRadicand(e ast.Expr) (ast.Expr, bool) {
	switch t := e.(type) {
	case *ast.CallExpr:
		if t.Callee != nil && strings.EqualFold(t.Callee.Name, "sqrt") && len(t.Args) == 1 {
			return t.Args[0], true
		}
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow {
			if exp, ok := extractSimpleRationalLiteral(t.Right); ok && exp != nil &&
				exp.Cmp(big.NewRat(1, 2)) == 0 {
				return t.Left, true
			}
		}
	}
	return nil, false
}

// findNestedQuadraticRadical locates a subexpression sqrt(a*x^2 + sigma*sqrt(c + d*x^4)) with
// d = a^2, and returns it together with a, c and sigma. It walks the whole tree so the radical is
// found wherever it sits in the integrand.
func findNestedQuadraticRadical(e ast.Expr, variable string) (ast.Expr, *big.Rat, *big.Rat, *big.Rat, bool) {
	var found ast.Expr
	var fa, fc, fsigma *big.Rat

	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || found != nil {
			return
		}
		if a, c, sigma, ok := matchNestedQuadraticRadical(n, variable); ok {
			found, fa, fc, fsigma = n, a, c, sigma
			return
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.CallExpr:
			for _, arg := range t.Args {
				walk(arg)
			}
		}
	}
	walk(e)
	if found == nil {
		return nil, nil, nil, nil, false
	}
	return found, fa, fc, fsigma, true
}

// matchNestedQuadraticRadical tests one node for sqrt(a*x^2 + sigma*sqrt(c + d*x^4)) with d = a^2.
func matchNestedQuadraticRadical(node ast.Expr, variable string) (*big.Rat, *big.Rat, *big.Rat, bool) {
	radicand, isSqrt := sqrtRadicand(node)
	if !isSqrt {
		return nil, nil, nil, false
	}

	// Split the radicand additively and find the single inner sqrt(quartic) term.
	terms := flattenSignedAddTerms(radicand)
	if len(terms) < 2 {
		return nil, nil, nil, false
	}
	var innerC, innerD, sigma *big.Rat
	var polyTerms []ast.Expr
	innerCount := 0
	for _, t := range terms {
		body, sign := stripLeadingSign(t)
		if inner, unit, okU := stripUnitFactor(body); okU {
			body, sign = inner, sign*unit
		}
		if cc, dd, okQ := matchQuarticRadicalExpr(body, variable); okQ {
			innerCount++
			innerC, innerD = cc, dd
			sigma = big.NewRat(int64(sign), 1)
			continue
		}
		polyTerms = append(polyTerms, t)
	}
	if innerCount != 1 || innerC == nil || len(polyTerms) == 0 {
		return nil, nil, nil, false
	}

	// The remaining terms must be exactly a*x^2.
	coeffs, okC := polyExprToCoeffs(sumTerms(polyTerms), variable)
	if !okC || len(coeffs) != 3 {
		return nil, nil, nil, false
	}
	if coeffs[0].Sign() != 0 || coeffs[1].Sign() != 0 {
		return nil, nil, nil, false
	}
	a := coeffs[2]
	if a.Sign() == 0 || innerD.Sign() == 0 || innerC.Sign() == 0 {
		return nil, nil, nil, false
	}
	// The rationalization condition d = a^2 (see the route's doc comment).
	if new(big.Rat).Mul(a, a).Cmp(innerD) != 0 {
		return nil, nil, nil, false
	}
	return a, innerC, sigma, true
}

// matchQuarticRadicalExpr tests for sqrt(c + d*x^4) and returns c, d.
func matchQuarticRadicalExpr(e ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	radicand, isSqrt := sqrtRadicand(e)
	if !isSqrt {
		return nil, nil, false
	}
	coeffs, okC := polyExprToCoeffs(radicand, variable)
	if !okC || len(coeffs) != 5 {
		return nil, nil, false
	}
	for _, i := range []int{1, 2, 3} {
		if coeffs[i].Sign() != 0 {
			return nil, nil, false
		}
	}
	return coeffs[0], coeffs[4], true
}

// nestedRadicalInnerQuartic returns the inner sqrt(c + d*x^4) subtree of a matched outer radical.
func nestedRadicalInnerQuartic(outer ast.Expr, variable string) (ast.Expr, bool) {
	radicand, isSqrt := sqrtRadicand(outer)
	if !isSqrt {
		return nil, false
	}
	for _, t := range flattenSignedAddTerms(radicand) {
		body, _ := stripLeadingSign(t)
		if inner, _, okU := stripUnitFactor(body); okU {
			body = inner
		}
		if _, _, ok := matchQuarticRadicalExpr(body, variable); ok {
			return body, true
		}
	}
	return nil, false
}

// flattenSignedAddTerms splits nested +/- into a list of signed terms.
func flattenSignedAddTerms(e ast.Expr) []ast.Expr {
	if be, ok := e.(*ast.BinaryExpr); ok {
		switch be.Op {
		case ast.BinaryAdd:
			return append(flattenSignedAddTerms(be.Left), flattenSignedAddTerms(be.Right)...)
		case ast.BinarySub:
			right := flattenSignedAddTerms(be.Right)
			negated := make([]ast.Expr, 0, len(right))
			for _, r := range right {
				negated = append(negated, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: r})
			}
			return append(flattenSignedAddTerms(be.Left), negated...)
		}
	}
	return []ast.Expr{e}
}

// stripLeadingSign peels unary minus signs, returning the body and the overall sign.
func stripLeadingSign(e ast.Expr) (ast.Expr, int) {
	sign := 1
	for {
		ue, ok := e.(*ast.UnaryExpr)
		if !ok || ue.Op != ast.UnaryMinus {
			return e, sign
		}
		sign = -sign
		e = ue.Expr
	}
}

// sumTerms rebuilds a sum from a term list.
func sumTerms(terms []ast.Expr) ast.Expr {
	if len(terms) == 0 {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	out := terms[0]
	for _, t := range terms[1:] {
		out = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: out, Right: t}
	}
	return out
}

// replaceSubtreeAST replaces every occurrence of target by replacement, comparing subtrees by
// their canonical printed form.
func replaceSubtreeAST(e, target, replacement ast.Expr) ast.Expr {
	if e == nil || target == nil {
		return e
	}
	targetKey := formatExpr(target)
	var rec func(ast.Expr) ast.Expr
	rec = func(n ast.Expr) ast.Expr {
		if n == nil {
			return nil
		}
		if formatExpr(n) == targetKey {
			return replacement
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: rec(t.Left), Right: rec(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: rec(t.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = rec(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		}
		return n
	}
	return rec(e)
}

// freshPullbackVar picks a variable name not already used by the integrand.
func freshPullbackVar(e ast.Expr, variable string) string {
	used := formatExpr(e)
	for _, cand := range []string{"u", "w", "q", "uu", "uuu"} {
		if cand != variable && !strings.Contains(used, cand) {
			return cand
		}
	}
	return "u_pb"
}

// rationalFuncOfString parses src and builds it as an exact rational function of v, so radicands
// can be compared by identity rather than by printed form.
func rationalFuncOfString(src, v string) (*RationalFunc, bool) {
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		return nil, false
	}
	fb := NewFieldBuilder(v)
	rf, err := fb.Build(e)
	if err != nil || rf == nil {
		return nil, false
	}
	return rf.Simplify(), true
}

// replaceRadicalWithRadicand replaces every sqrt(R) whose radicand R is IDENTICALLY target (as a
// rational function of v) by replacement. The identity test is exact: both sides are built as
// rational functions and their difference must simplify to zero, so a radicand the integrator
// printed in a rearranged form is still recognised, and an unrelated radical never is.
func replaceRadicalWithRadicand(e ast.Expr, v string, target *RationalFunc, replacement ast.Expr) ast.Expr {
	if e == nil || target == nil {
		return e
	}
	var rec func(ast.Expr) ast.Expr
	rec = func(n ast.Expr) ast.Expr {
		if n == nil {
			return nil
		}
		if radicand, isSqrt := sqrtRadicand(n); isSqrt {
			if got, ok := rationalFuncOfString(formatExpr(radicand), v); ok {
				if diff := got.Sub(target).Simplify(); diff != nil && diff.IsZero() {
					return replacement
				}
			}
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: rec(t.Left), Right: rec(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: rec(t.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = rec(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		}
		return n
	}
	return rec(e)
}

// stripUnitFactor peels a numeric factor of +-1 from a product, so an inner radical written as
// 1*sqrt(...) or (-1)*sqrt(...) is still recognised as the radical itself.
func stripUnitFactor(e ast.Expr) (ast.Expr, int, bool) {
	be, ok := e.(*ast.BinaryExpr)
	if !ok || be.Op != ast.BinaryMul {
		return nil, 0, false
	}
	try := func(coeff, other ast.Expr) (ast.Expr, int, bool) {
		r, okR := extractSimpleRationalLiteral(coeff)
		if !okR || r == nil {
			return nil, 0, false
		}
		switch {
		case r.Cmp(big.NewRat(1, 1)) == 0:
			return other, 1, true
		case r.Cmp(big.NewRat(-1, 1)) == 0:
			return other, -1, true
		}
		return nil, 0, false
	}
	if inner, sign, okL := try(be.Left, be.Right); okL {
		return inner, sign, true
	}
	if inner, sign, okR := try(be.Right, be.Left); okR {
		return inner, sign, true
	}
	return nil, 0, false
}

// sqrtLit renders sqrt(r) exactly, using the rational root when r is a perfect square so the
// normalization does not introduce a spurious radical.
func sqrtLit(r *big.Rat) string {
	if r.Sign() >= 0 {
		num := new(big.Int).Sqrt(r.Num())
		den := new(big.Int).Sqrt(r.Denom())
		if new(big.Int).Mul(num, num).Cmp(r.Num()) == 0 && new(big.Int).Mul(den, den).Cmp(r.Denom()) == 0 {
			return "(" + ratLit(new(big.Rat).SetFrac(num, den)) + ")"
		}
	}
	return "sqrt(" + ratLit(r) + ")"
}
