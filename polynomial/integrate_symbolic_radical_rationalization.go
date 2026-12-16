package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateRationalOfSqrtLinearSymbolic integrates R(x, y) where
// y^2 = a + b*x by the rationalizing substitution y = u,
// x = (u^2-a)/b. This is the genus-zero linear-radical case, and it
// avoids sending reducible/singular symbolic radical towers into Hermite
// reduction.
func tryIntegrateRationalOfSqrtLinearSymbolic(expr ast.Expr, variable string) (string, bool) {
	// g^(k+1/2)=g^k*sqrt(g) is an identity on the original branch for
	// integer k. The rationalization applies to the whole quadratic field,
	// not only to expressions already printed with an explicit sqrt call.
	expr, _ = normalizeOddHalfIntegerPowers(expr, variable)
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) || hasNonSqrtCallOfVar(expr, variable) {
		return "", false
	}
	if astMentionsImaginaryUnit(expr) {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 1 {
		return "", false
	}
	ext := builder.Field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 ||
		!coeffAtPolyOverField(ext.MinimalPoly, 2).IsOne() || !coeffAtPolyOverField(ext.MinimalPoly, 1).IsZero() {
		return "", false
	}
	// Read the radicand over K=Q(parameters), not by converting the
	// minimal polynomial to a polynomial with no parameter denominators.
	g := coeffAtPolyOverField(ext.MinimalPoly, 0).Neg()
	gAST, errs := parser.Parse(builder.FormatWithSubstitution(g.String()))
	if len(errs) != 0 || gAST == nil {
		return "", false
	}
	aStr, bStr, ok := affineCoeffStringsFromExpr(gAST, variable)
	if !ok || radicalStringIsZero(bStr) {
		return "", false
	}

	uVar := freshVariableName("__u", expr)
	xOfU := fmt.Sprintf("((%s^2 - (%s))/(%s))", uVar, aStr, bStr)
	dxdu := fmt.Sprintf("(2*%s/(%s))", uVar, bStr)
	uBack := fmt.Sprintf("sqrt(%s)", firstSqrtArgOrFallback(expr, fmt.Sprintf("(%s)+(%s)*%s", aStr, bStr, variable)))

	return integrateRFByFreshRationalSubstitution(
		formatExpr(expr),
		variable,
		builder,
		rf,
		[]symbolReplacement{
			{name: ext.Var, replacement: uVar},
			{name: variable, replacement: xOfU},
		},
		dxdu,
		uVar,
		uBack,
	)
}

// tryIntegrateLinearRadicalOverImaginaryUnit integrates R(x, y) with y^n = alpha + beta*x (n >= 2, one
// radical of an affine radicand) when the coefficients involve the imaginary unit, by the rationalizing
// substitution u = y, x = (u^n - alpha)/beta, dx = n*u^(n-1)/beta du (Ferratica-klwpd).
//
// WHY A SEPARATE ROUTE. Over K = Q(i)(params) the exact core's algebraic Hermite step misses a branch
// point that lies on a pole only modulo i^2+1 ((a+i*a*x)^(-1/3)/(1+x^2): the radicand vanishes at x = i,
// a root of 1+x^2 = (1+i*x)(1-i*x)) and declines ("repeated-pole reduction did not decrease the
// multiplicity measure"). The rationalized image is a rational function of u over K, which the base
// case integrates with squarefree partial fractions taken modulo i^2+1
// (integrate_imaginary_partial_fractions.go). tryIntegrateRationalOfSqrtLinearSymbolic, the n = 2
// route for parameter-only coefficients, declines on i.
//
// THEOREM. u = (alpha + beta*x)^(1/n) (principal root) satisfies u^n = alpha + beta*x, so x is rational
// in u and dx = (n/beta) u^(n-1) du; every power (alpha+beta*x)^(k/n) of the integrand equals u^k for the
// principal branch (exp((k/n) Log z) = exp((1/n) Log z)^k), which is how the builder presents it as y^k.
// So F(x) dx = R(x(u), u) x'(u) du is an identity of values, and the chain rule (Bronstein, Symbolic
// Integration I, section 3.2, Lemma 3.2.2) gives integral F dx = H((alpha+beta*x)^(1/n)) for any
// antiderivative H of the image. No branch is chosen: the back-substituted radical is the integrand's own.
func tryIntegrateLinearRadicalOverImaginaryUnit(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !astMentionsImaginaryUnit(expr) || hasNonSqrtCallOfVar(expr, variable) {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 1 {
		return "", false
	}
	ext := builder.Field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return "", false
	}
	n := ext.MinimalPoly.Degree()
	if n < 2 || n > 12 || !coeffAtPolyOverField(ext.MinimalPoly, n).IsOne() {
		return "", false
	}
	for k := 1; k < n; k++ {
		if !coeffAtPolyOverField(ext.MinimalPoly, k).IsZero() {
			return "", false // not a pure radical y^n - g
		}
	}
	g := coeffAtPolyOverField(ext.MinimalPoly, 0).Neg()
	gAST, errs := parser.Parse(builder.FormatWithSubstitution(g.String()))
	if len(errs) != 0 || gAST == nil {
		return "", false
	}
	aStr, bStr, ok := affineCoeffStringsFromExpr(gAST, variable)
	if !ok || radicalStringIsZero(bStr) {
		return "", false
	}
	uVar := freshVariableName("__u", expr)
	xOfU := fmt.Sprintf("((%s^%d - (%s))/(%s))", uVar, n, aStr, bStr)
	dxdu := fmt.Sprintf("(%d*%s^%d/(%s))", n, uVar, n-1, bStr)
	uBack := fmt.Sprintf("((%s)+(%s)*%s)^(1/%d)", aStr, bStr, variable, n)
	return integrateRFByFreshRationalSubstitutionWith(
		formatExpr(expr),
		variable,
		builder,
		rf,
		[]symbolReplacement{
			{name: ext.Var, replacement: uVar},
			{name: variable, replacement: xOfU},
		},
		dxdu,
		uVar,
		uBack,
		integrateRationalImageOverConstantField,
	)
}

// integrateRationalImageOverConstantField integrates a rational function of u given as text by the
// exact core directly on the field the builder makes for it (the imaginary unit an algebraic constant,
// so the base case takes lowest terms and squarefree partial fractions modulo i^2+1), certifies the
// result by exact differentiation in that field, and formats it. It does not go through the string
// cascade, whose rational shortcuts treat i as a free symbol: the image of (a+i*a*x)^(-1/3)/(1+x^2)
// came back as a root sum over z*((z^3-a)/(i*a))^2 + z, which has a fourfold root 0 modulo i^2+1
// where its coefficient is 0/0 (Ferratica-klwpd).
//
// An image with the imaginary unit is first split by linearity in the parameters that enter it
// linearly (tangentChartLinearParameterSplit: int (A*f + B*g) = A*int f + B*int g, checked on values):
// the cost over Q(i)(params) is the parametric gcds modulo i^2+1 of the base case and of
// VerifyIntegrationResult, and the image of sqrt(tan)*(a+i*a*tan)^(3/2)*(A+B*tan) took more than a minute
// whole. Each piece is integrated and certified on its own; any failure falls back to the whole image.
func integrateRationalImageOverConstantField(image, uVar string) (string, bool) {
	parsed, errs := parser.Parse(image)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	if astMentionsImaginaryUnit(parsed) {
		if pieces, coeffs, ok := tangentChartLinearParameterSplit(parsed, uVar); ok {
			terms := make([]string, 0, len(pieces))
			for j := range pieces {
				ans, pieceOK := integrateRationalImageWholeOverConstantField(pieces[j], uVar)
				if !pieceOK {
					terms = nil
					break
				}
				terms = append(terms, "("+formatExpr(coeffs[j])+")*("+ans+")")
			}
			if len(terms) > 0 {
				return strings.Join(terms, " + "), true
			}
		}
	}
	return integrateRationalImageWholeOverConstantField(parsed, uVar)
}

// integrateRationalImageWholeOverConstantField is integrateRationalImageOverConstantField without the
// parameter split.
func integrateRationalImageWholeOverConstantField(parsed ast.Expr, uVar string) (string, bool) {
	params := collectFreeParams(parsed, uVar)
	builder := NewFieldBuilderWithParams(uVar, params)
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil || fNum == nil || fDen == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return "", false
	}
	// The builder's fraction is not reduced modulo i^2+1 (its denominator carried -i^3-i and
	// (3*i^2+1)*d terms) and has a parametric leading coefficient. The same rational function written
	// canonically with a monic denominator over K = Q(i)(params) keeps the residue polynomial small: the
	// Mobius image of sqrt(1+i*x)*sqrt(c+d*x)/(1+x^2) was certified in 2 s instead of not within 90 s (the
	// trace check of a degree-4 residue polynomial with degree-13 coefficients in c, d).
	if k := newKArith(builder.Field, uVar); k != nil {
		if num, den, ok := k.monicFraction(fNum, fDen); ok {
			fNum, fDen = num, den
		}
	}
	// With parameters, the image first goes to the compressed constant field: the non-rational
	// coefficients of its squarefree layers become fresh constants, proved algebraically independent,
	// so the answer certified there transports exactly (integrate_image_constant_compression.go). Row
	// 1148 of RUBI 4.3.2.1 took 52 s here and takes under a second there (Ferratica-9x6lw).
	if out, ok := integrateRationalImageByConstantCompression(fNum, fDen, builder.Field, uVar); ok {
		return applyConstantDisplaySubs(out, builderConstantDisplaySubs(builder)), true
	}
	res, err := Integrate(fNum, fDen, builder.Field)
	if err != nil || res == nil || !res.IsElementary {
		return "", false
	}
	vNum, vDen, vField := verificationInputsFor(res, fNum, fDen, builder.Field) // Ferratica-4u8xt
	// CLAUDE.md section 7 override (RUBI batch 16): a parametric log part whose residue polynomial has
	// degree >= 2 is verified by the trace-based root substitution, whose intermediate products swell
	// without bound over Q(params) (the y1od cross-variable gcd gap). On 1/(a+b*sinh(x)^8) the degree-16
	// residue polynomial (8 residues, quadratic log arguments) over Q(a,b) kept this check running for
	// hours at 2 GB/s, while 1/(a-b*cosh(x)^5) (10 residues, linear arguments) verifies in 51 s. Above
	// rationalImageTraceVerificationMaxNormDegree the route declines instead: it certifies only by that exact check, so without it the answer is
	// not handled, never shipped uncertified and never a verdict. The correct version verifies the log
	// part over the parameter field with a cross-variable gcd (bead y1od) or by a cheaper exact check.
	if rationalImageLogPartExceedsTraceBudget(res, len(params) > 0) {
		return "", false
	}
	if vr := VerifyIntegrationResult(res, vNum, vDen, vField, nil); vr == nil || !vr.Certifies() {
		return "", false
	}
	out := strings.TrimSpace(FormatIntegrationResult(res, uVar))
	if out == "" || isNonElementaryOutputString(out) {
		return "", false
	}
	return applyConstantDisplaySubs(out, builderConstantDisplaySubs(builder)), true
}

// tryIntegrateAffineSqrtProductSymbolic integrates
// sqrt(a+b*x)*sqrt(c+d*x) by the classical Euler quotient substitution
// u^2=(a+b*x)/(c+d*x). This is a parametric formula for the whole
// affine-square-root product family, not a numeric special case.
func tryIntegrateAffineSqrtProductSymbolic(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) || hasNonSqrtCallOfVar(expr, variable) ||
		astMentionsImaginaryUnit(expr) {
		// The rationalized image is integrated with i as a free symbol, which gave the degenerate root
		// sum of sqrt(x)*sqrt(a+i*a*x)/(1+x^2) (constant term -i^3-i = 0 at i^2 = -1); see
		// astMentionsImaginaryUnit (Ferratica-klwpd).
		return "", false
	}
	a1, a2, ok := extractTwoAffineSqrtProduct(expr, variable)
	if !ok || radicalStringIsZero(a1.b) || radicalStringIsZero(a2.b) {
		return "", false
	}
	delta := fmt.Sprintf("((%s)*(%s)-(%s)*(%s))", a1.b, a2.a, a1.a, a2.b)
	if radicalStringIsZero(delta) {
		return "", false
	}
	f1 := a1.expr
	f2 := a2.expr
	out := strings.Join([]string{
		fmt.Sprintf("(-1/4)*(%s)^2*atanh(sqrt(%s)*sqrt(%s)/(sqrt(%s)*sqrt(%s)))/((%s)^(3/2)*(%s)^(3/2))", delta, a2.b, f1, a1.b, f2, a1.b, a2.b),
		fmt.Sprintf("(1/2)*(%s)^(3/2)*sqrt(%s)/(%s)", f1, f2, a1.b),
		fmt.Sprintf("(1/4)*(%s)*sqrt(%s)*sqrt(%s)/((%s)*(%s))", delta, f1, f2, a1.b, a2.b),
	}, " + ")
	if parsed, errs := parser.Parse(out); len(errs) == 0 && parsed != nil {
		out = formatExpr(rewriteNeutralElements(parsed))
	}
	return normalizeKeptPatternResult(out), true
}

// tryIntegrateTwoAffinePowerMobiusSymbolic integrates the genus-zero two-branch-point
// family R(x)*(a+b*x)^alpha*(c+d*x)^beta when alpha+beta is an integer.
// With u=(a+b*x)/(c+d*x), and then u=v^q clearing alpha's denominator,
// the whole integrand becomes rational in v. This covers products,
// quotients, reciprocals, and rational prefactors involving two affine
// square-root branches without constructing the algebraic compositum.
func tryIntegrateTwoAffinePowerMobiusSymbolic(expr ast.Expr, variable string) (string, bool) {
	return tryIntegrateTwoAffinePowerMobius(expr, variable, true)
}

// tryIntegrateTwoAffinePowerMobius is the coefficient-domain-neutral implementation of
// the two-branch-point Mobius reduction. requireSymbolic preserves the historical public
// candidate's routing policy; exact transformed-field callers may set it false for numeric
// affine radicands without changing global output precedence.
func tryIntegrateTwoAffinePowerMobius(expr ast.Expr, variable string, requireSymbolic bool) (string, bool) {
	if expr == nil || variable == "" || hasNonSqrtCallOfVar(expr, variable) {
		return "", false
	}
	// With the imaginary unit in the coefficients the rational image in v must be integrated over Q(i):
	// through the string cascade (integrateEvenRationalSplit, IntegrateString) i was treated as a free
	// symbol and sqrt(x)*sqrt(a+i*a*x)/(1+x^2) shipped a root sum whose constant term -i^3-i vanishes at
	// i^2 = -1. Such images go to integrateRationalImageOverConstantField (exact core with i an algebraic
	// constant, certified in that field) instead (Ferratica-klwpd).
	overImaginaryUnit := astMentionsImaginaryUnit(expr)
	rest, powers, ok := decomposeTwoAffinePowerIntegrand(expr, variable)
	if !ok || len(powers) != 2 {
		return "", false
	}
	if requireSymbolic && !affinePowerTermsHaveSymbolicCoefficient(powers, variable) {
		return "", false
	}
	if requireSymbolic && twoAffinePowerCofactorIsAlgebraic(rest, variable) {
		return "", false
	}
	alpha := new(big.Rat).Set(powers[0].exp)
	beta := new(big.Rat).Set(powers[1].exp)
	sum := new(big.Rat).Add(alpha, beta)
	if !sum.IsInt() || !sum.Num().IsInt64() {
		return "", false
	}
	if len(rest) == 0 && isPureTwoAffineSqrtProduct(alpha, beta) {
		// The product sqrt(l1)*sqrt(l2) has a dedicated quotient-Euler
		// handler that returns the compact real atanh form. Keep this more
		// general Mobius-power route for quotient/reciprocal/prefactor cases
		// that the product handler cannot cover.
		return "", false
	}
	q := new(big.Int).Set(alpha.Denom())
	if q.Sign() <= 0 || !q.IsInt64() {
		return "", false
	}
	qInt := q.Int64()
	alphaScaled := new(big.Rat).Mul(alpha, new(big.Rat).SetInt(q))
	if !alphaScaled.IsInt() || !alphaScaled.Num().IsInt64() {
		return "", false
	}
	alphaPower := alphaScaled.Num().Int64()
	sumPower := sum.Num().Int64()

	l1 := powers[0].aff
	l2 := powers[1].aff
	delta := fmt.Sprintf("((%s)*(%s)-(%s)*(%s))", l1.b, l2.a, l1.a, l2.b)
	if radicalStringIsZero(delta) {
		return "", false
	}

	vVar := freshVariableName("__v", expr)
	deltaVar := freshVariableName("__Delta", expr)
	vPowQ := formatIntegerPower(vVar, qInt)
	den := fmt.Sprintf("((%s)*%s-(%s))", l2.b, vPowQ, l1.b)
	xOfV := fmt.Sprintf("((%s-(%s)*%s)/%s)", l1.a, l2.a, vPowQ, den)
	// Keep the Mobius determinant as a fresh coefficient-field parameter while
	// integrating in v. Expanding (b*c-a*d) inside the rational integrator causes
	// avoidable coefficient swell and can push display simplification into unsafe
	// parenthesis-dropping forms. The final lexical substitution restores the
	// exact determinant expression.
	l2OfV := fmt.Sprintf("(-(%s)/%s)", deltaVar, den)
	dxdv := fmt.Sprintf("((%d)*%s*(%s)/(%s)^2)", qInt, formatIntegerPower(vVar, qInt-1), deltaVar, den)

	restAST := productAST(rest)
	xAST, xErrs := parser.Parse(xOfV)
	if len(xErrs) > 0 || xAST == nil {
		return "", false
	}
	restSub := substituteSymbolAST(restAST, variable, xAST)
	restStr := formatExpr(rewriteNeutralElements(restSub))
	if strings.TrimSpace(restStr) == "" {
		restStr = "1"
	}

	transformed := strings.Join([]string{
		parenthesizeSymbolicProductFactor(restStr),
		formatIntegerPower(vVar, alphaPower),
		formatIntegerPower(l2OfV, sumPower),
		parenthesizeSymbolicProductFactor(dxdv),
	}, "*")
	if parsed, errs := parser.Parse(transformed); len(errs) == 0 && parsed != nil {
		transformed = formatExpr(rewriteNeutralElements(parsed))
	}
	if strings.TrimSpace(transformed) == "" || transformed == formatExpr(expr) {
		return "", false
	}

	var antiV string
	var err error
	if overImaginaryUnit {
		if anti, ok := integrateRationalImageOverConstantField(transformed, vVar); ok {
			antiV = anti
		} else {
			return "", false
		}
	} else {
		if image, errs := parser.Parse(transformed); len(errs) == 0 {
			antiV, _ = integrateEvenRationalSplit(image, vVar)
		}
		if antiV == "" {
			antiV, err = integrateStringSentinel(transformed, vVar)
		}
	}
	if err != nil || strings.TrimSpace(antiV) == "" || antiV == "Non-elementary integral" {
		return "", false
	}
	if !requireSymbolic {
		verification := VerifyByDifferentiation(transformed, antiV, vVar)
		if !verification.AcceptsUnskipped() {
			return "", false
		}
	}
	l1Display := l1.expr
	l2Display := l2.expr
	// Transport the quotient of the original roots. Taking the principal
	// root of the quotient can choose a different sheet at complex/negative
	// parameter values. All subsequent powers are integers.
	vBack := fmt.Sprintf("((%s)^(1/%d)/(%s)^(1/%d))", l1Display, qInt, l2Display, qInt)
	if qInt == 2 {
		vBack = fmt.Sprintf("(sqrt(%s)/sqrt(%s))", l1Display, l2Display)
	}
	out, ok := substituteFreshPrimitiveVariable(antiV, vVar, vBack)
	if !ok || strings.TrimSpace(out) == "" {
		return "", false
	}
	out, ok = substituteFreshPrimitiveVariable(out, deltaVar, delta)
	if !ok || strings.TrimSpace(out) == "" {
		return "", false
	}
	if !containsNonParserDisplayNotation(out) {
		if parsed, errs := parser.Parse(out); len(errs) == 0 && parsed != nil {
			if s := formatExpr(rewriteNeutralElements(parsed)); strings.TrimSpace(s) != "" {
				out = s
			}
		}
	}
	return normalizeKeptPatternResult(out), true
}

// astMentionsImaginaryUnit reports whether the expression contains sqrt(-1), as the symbol i/I or
// as a complex literal with a non-zero imaginary part.
//
// The field-building rationalization routes of this file integrate the rationalized image with
// rational-function arithmetic that does not apply the constant field's relation i^2 + 1 = 0, so
// over Q(i) they produced the degenerate shape of Ferratica-7fec: on 1/(sqrt(a+i*a*x)*
// (1+x^2)^2) a root sum indexed by 65536*(i^2+1)^3*z^4 + ..., whose leading coefficient vanishes
// under i^2 = -1, and a (4*i^2+4) denominator (Ferratica-klwpd). Those routes decline on
// such integrands, which then reach the exact core, whose arithmetic reduces modulo i^2 + 1.
func astMentionsImaginaryUnit(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n != nil && (n.Name == "i" || n.Name == "I")
	case *ast.ComplexLiteral:
		return n != nil && n.Imag != nil && n.Imag.Sign() != 0
	case *ast.UnaryExpr:
		return n != nil && astMentionsImaginaryUnit(n.Expr)
	case *ast.BinaryExpr:
		return n != nil && (astMentionsImaginaryUnit(n.Left) || astMentionsImaginaryUnit(n.Right))
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, a := range n.Args {
			if astMentionsImaginaryUnit(a) {
				return true
			}
		}
	}
	return false
}

func containsNonParserDisplayNotation(s string) bool {
	return strings.Contains(s, "Σ_") || strings.Contains(s, "Σ{") || strings.Contains(s, "RootSum")
}

// tryIntegrateNestedAsinhRadicalSymbolic integrates rational functions in the
// tower s^2 = a^2+x^2, u^2 = x+s by the rational parametrization
// x=(u^4-a^2)/(2u^2), s=(u^4+a^2)/(2u^2).
func tryIntegrateNestedAsinhRadicalSymbolic(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) || hasNonSqrtCallOfVar(expr, variable) ||
		astMentionsImaginaryUnit(expr) {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 2 {
		return "", false
	}
	inner := builder.Field.Extensions[0]
	outer := builder.Field.Extensions[1]
	innerRad, ok := monicSqrtRadicandFromExtension(inner)
	if !ok || outer == nil || outer.Type != ExtensionAlgebraic || outer.Var == "" {
		return "", false
	}
	aStr, bStr, cStr, ok := quadraticCoeffStrings(innerRad, variable)
	if !ok || !radicalStringIsOne(aStr) || !radicalStringIsZero(bStr) || radicalStringIsZero(cStr) {
		return "", false
	}
	outerRad, ok := monicSqrtRadicandFromExtension(outer)
	if !ok {
		return "", false
	}
	// quadraticCoeffStrings prints the builder's internal constant names; the image and uBack built
	// from cStr must spell them as the source does (see integrateRFByFreshRationalSubstitution).
	cStr = applyConstantDisplaySubs(cStr, builderConstantDisplaySubs(builder))
	// The parametrization below is valid specifically for u²=x+s, s²=x²+c.
	// Merely mentioning x and s is not enough: for example
	// u²=(1+x²)(1+s)=s²(1+s) was previously accepted and reconstructed as
	// sqrt(x+s), producing a wrong antiderivative. Prove the defining equation
	// exactly before applying the model change.
	expectedOuterRad := NewPolyVar(variable).Add(NewPolyVar(inner.Var))
	if !outerRad.Sub(expectedOuterRad).IsZero() {
		return "", false
	}

	uVar := freshVariableName("__u", expr)
	xOfU := fmt.Sprintf("((%s^4 - (%s))/(2*%s^2))", uVar, cStr, uVar)
	innerOfU := fmt.Sprintf("((%s^4 + (%s))/(2*%s^2))", uVar, cStr, uVar)
	dxdu := fmt.Sprintf("(%s + (%s)/%s^3)", uVar, cStr, uVar)
	uBack := fmt.Sprintf("sqrt(%s + sqrt((%s)+%s^2))", variable, cStr, variable)

	return integrateRFByFreshRationalSubstitution(
		formatExpr(expr),
		variable,
		builder,
		rf,
		[]symbolReplacement{
			{name: outer.Var, replacement: uVar},
			{name: inner.Var, replacement: innerOfU},
			{name: variable, replacement: xOfU},
		},
		dxdu,
		uVar,
		uBack,
	)
}

// tryIntegrateSymmetricSymbolicQuadraticInverseSqrt handles
// ∫ dx/sqrt(A*x^2+C). The identity
// D[atanh(x*sqrt(A)/sqrt(A*x^2+C))/sqrt(A)] = 1/sqrt(A*x^2+C)
// is algebraic and remains valid over the symbolic coefficient field.
func tryIntegrateSymmetricSymbolicQuadraticInverseSqrt(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) || hasNonSqrtCallOfVar(expr, variable) ||
		astMentionsImaginaryUnit(expr) {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 1 {
		return "", false
	}
	ext := builder.Field.Extensions[0]
	gPoly, ok := monicSqrtRadicandFromExtension(ext)
	if !ok || !rationalFuncIsInverseOfExtension(rf, ext.Var) {
		return "", false
	}
	aStr, bStr, cStr, ok := quadraticCoeffStrings(gPoly, variable)
	if !ok || radicalStringIsZero(aStr) || !radicalStringIsZero(bStr) || radicalStringIsZero(cStr) {
		return "", false
	}
	radicand := firstSqrtArgOrFallback(expr, fmt.Sprintf("(%s)*%s^2+(%s)", aStr, variable, cStr))
	out := fmt.Sprintf("atanh((%s)*sqrt(%s)/sqrt(%s))/sqrt(%s)", variable, aStr, radicand, aStr)
	// Keep the original radical in the primitive. asin(x/sqrt(C)) would
	// introduce sqrt(1-x^2/C) and may select the opposite sheet (C=a^2
	// does not imply sqrt(C)=a). The atan identity needs no sign of C.
	if strings.HasPrefix(strings.TrimSpace(aStr), "-") {
		negA := "-(" + aStr + ")"
		out = fmt.Sprintf("arctan((%s)*sqrt(%s)/sqrt(%s))/sqrt(%s)", variable, negA, radicand, negA)
	}
	if parsed, errs := parser.Parse(out); len(errs) == 0 && parsed != nil {
		out = formatExpr(rewriteNeutralElements(simplifyKnownConstantCallsAST(parsed)))
	}
	return normalizeKeptPatternResult(out), true
}

type symbolReplacement struct {
	name        string
	replacement string
}

func integrateRFByFreshRationalSubstitution(original, variable string, builder *FieldBuilder, rf *RationalFunc, reps []symbolReplacement, dxdu, uVar, uBack string) (string, bool) {
	return integrateRFByFreshRationalSubstitutionWith(original, variable, builder, rf, reps, dxdu, uVar, uBack,
		func(image, u string) (string, bool) {
			anti, err := integrateStringSentinel(image, u)
			if err != nil || strings.TrimSpace(anti) == "" || anti == "Non-elementary integral" {
				return "", false
			}
			return anti, true
		})
}

// integrateRFByFreshRationalSubstitutionWith is integrateRFByFreshRationalSubstitution with the
// integration of the rational image in uVar supplied by the caller.
func integrateRFByFreshRationalSubstitutionWith(original, variable string, builder *FieldBuilder, rf *RationalFunc, reps []symbolReplacement, dxdu, uVar, uBack string, integrate func(image, u string) (string, bool)) (string, bool) {
	if rf == nil || strings.TrimSpace(dxdu) == "" || strings.TrimSpace(uVar) == "" || strings.TrimSpace(uBack) == "" {
		return "", false
	}
	// rf.String() spells the builder's symbolic constants by their INTERNAL names (buildSymbol
	// registers the user symbol e as the constant c1, likewise pi), while the callers' xOfU, dxdu
	// and uBack strings come from FormatWithSubstitution output and spell them e and pi. Parsed as
	// is, the image carried both c1 and e as independent parameters whenever the constant occurs
	// OUTSIDE the radical ((d+e*x)^(7/2) = (d+e*x)^3*sqrt(d+e*x) keeps three e's in the rational
	// part): (d+e*x)^3 never collapsed against x = (u^2-d)/e, the u-image had a degree-15
	// denominator over Q(b,c,d,e,c1) instead of degree 10 over Q(b,c,d,e), and the nested core
	// overran its residue budget into unbounded pole-root coefficient swell (RUBI 1.2.1.2 row
	// 1/((d+e*x)^(7/2)*(b*x+c*x^2)^2), 10+ minutes at 1 GB/s), or shipped c1 as a free symbol
	// (1/((d+e*x)^(3/2)*x)). Restore the source spellings of the constants only; the extension
	// variables stay internal because reps targets them (Ferratica-egohk).
	rfAST, errs := parser.Parse(applyConstantDisplaySubs(rf.String(), builderConstantDisplaySubs(builder)))
	if len(errs) > 0 || rfAST == nil {
		return "", false
	}
	sub := rfAST
	for _, rep := range reps {
		if strings.TrimSpace(rep.name) == "" || strings.TrimSpace(rep.replacement) == "" {
			return "", false
		}
		replAST, replErrs := parser.Parse(rep.replacement)
		if len(replErrs) > 0 || replAST == nil {
			return "", false
		}
		sub = substituteSymbolAST(sub, rep.name, replAST)
	}
	dxAST, dxErrs := parser.Parse(dxdu)
	if len(dxErrs) > 0 || dxAST == nil {
		return "", false
	}
	transformed := mulExpr(sub, dxAST)
	transformedStr := formatExpr(rewriteNeutralElements(transformed))
	if strings.TrimSpace(transformedStr) == "" || transformedStr == original {
		return "", false
	}
	// The image is a rational function of u over K = Q(parameters, builder constants), and the
	// nested integration needs nothing about those constants beyond D = 0. Written as e and pi,
	// the nested builder reads them as Euler's number and pi again (e^3 = exp(3), log e = 1):
	// relations that are true, that cannot change an antiderivative of a rational function of u
	// by more than a constant, and that route the image through the exponential and
	// special-function machinery, where a constant exp(k) factor is not a carrier. On the
	// 1.2.1.2 row above that meant a false Ei candidate whose verification swelled, then a
	// residue polynomial over Q(b,c,d,exp(2)) printed as a degree-8 root sum after 81 s, where
	// the same image with the parameter named f integrates in 4 s. Alias each constant to a
	// fresh parameter for the nested call and restore its spelling in the answer; the answer
	// is an identity in a constant symbol, so it holds at the constant's value.
	type constantAlias struct{ display, fresh string }
	var aliases []constantAlias
	for _, cs := range builderConstantDisplaySubs(builder) {
		// The imaginary unit is NOT aliased: it is algebraic (i^2 + 1 = 0), and the nested builder must
		// read it as the imaginary unit. Aliased to a fresh parameter it became a transcendental
		// constant, the nested integration ignored i^2 = -1, and the answer was a root sum degenerate at
		// i = sqrt(-1) ((a+i*a*x)^(-1/3)/(1+x^2): leading coefficient 64*a^2*(i^2+1)); see
		// astMentionsImaginaryUnit (Ferratica-klwpd).
		if r := strings.TrimSpace(cs.replacement); r == "i" || r == "I" {
			continue
		}
		fresh := freshVariableName("__const_"+cs.name, transformed)
		aliased := replaceTokenPowerAware(transformedStr, cs.replacement, fresh)
		if aliased == transformedStr {
			continue
		}
		transformedStr = aliased
		aliases = append(aliases, constantAlias{display: cs.replacement, fresh: fresh})
	}
	antiU, ok := integrate(transformedStr, uVar)
	if !ok || strings.TrimSpace(antiU) == "" {
		return "", false
	}
	for _, a := range aliases {
		antiU = replaceTokenPowerAware(antiU, a.fresh, a.display)
	}
	out, ok := substituteFreshPrimitiveVariable(antiU, uVar, uBack)
	if !ok || strings.TrimSpace(out) == "" {
		return "", false
	}
	if parsed, errs := parser.Parse(out); len(errs) == 0 && parsed != nil {
		if s := formatExpr(rewriteNeutralElements(parsed)); strings.TrimSpace(s) != "" {
			out = s
		}
	}
	return normalizeKeptPatternResult(out), true
}

func monicSqrtRadicandFromExtension(ext *Extension) (*PolyMV, bool) {
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return nil, false
	}
	mpMV, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok {
		return nil, false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || deg != 2 || len(coeffs) != 3 || coeffs[2] == nil || !coeffs[2].IsOne() {
		return nil, false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return nil, false
	}
	return coeffs[0].Neg(), true
}

func rationalFuncIsInverseOfExtension(rf *RationalFunc, extVar string) bool {
	if rf == nil || rf.Num == nil || rf.Den == nil || extVar == "" || !rf.Num.IsOne() {
		return false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(rf.Den, extVar)
	if !ok || deg != 1 || len(coeffs) < 2 {
		return false
	}
	return (coeffs[0] == nil || coeffs[0].IsZero()) && coeffs[1] != nil && coeffs[1].IsOne()
}

type symbolicAffineRadicand struct {
	a    string
	b    string
	expr string
}

type affinePowerTerm struct {
	aff symbolicAffineRadicand
	exp *big.Rat
}

// twoAffinePowerCofactorIsAlgebraic reports whether a cofactor left over by
// decomposeTwoAffinePowerIntegrand carries a radical of the integration variable (a sqrt or cbrt of an
// x-dependent expression, or an x-dependent base raised to a numeric non-integer power).
//
// The Mobius route rationalizes exactly the two affine powers it collected. Its theorem, which is what
// the pre-exact registration cites ("theorem-certified by u=(a+b*x)/(c+d*x) ... and u=v^D"), needs the
// rest R(x) of R(x)*(a+b*x)^alpha*(c+d*x)^beta to be RATIONAL in x. Then the image in v is rational. A
// cofactor such as sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2) adds a generator that the substitution leaves
// alone. The image in v is then still an algebraic function, now of a larger degree, and the nested
// integrateStringSentinel request becomes a full algebraic integration of the transformed integrand.
// For the pre-exact caller that request can only duplicate the exact core: when the route declines,
// the core still integrates the ORIGINAL integrand on its own curve, and Trager's algorithm there is
// complete. So the decline gives up no answer the exact core cannot find.
//
// The cost was measured in RUBI 1.2.1.4. Lines 711-759 are (d+e*x)^(m/2)*(f+g*x)^(n/2)*Q^(p/2) with
// Q = a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2 = (d+e*x)*(a*e+c*d*x). The two affine powers the route collects
// are (d+e*x) and (f+g*x), and the power of Q is left in the cofactor. The futile nested request took
// 17 of the 21 s on line 735 at 8a7868fa0. Its residue interpolations, which used to stop at the
// subresultant correction's work cap, ran to completion after baf03f395 and declined later, in the
// factorization of R(z). Lines 741, 750 and 751 had spent 29-77 s there already at a7536647e. The
// route was accepting some of these rows outside its theorem (it is pending review under bead
// Ferratica-4wco). With this decline they get the exact core's answers, and no 1.2.1.4 verdict
// changes.
//
// Only the pre-exact caller (requireSymbolic) applies this check. The callers that run the route inside
// another transformation (integrate_string_modern_patterns.go, integrate_trig_carrier_algebraic.go)
// have no exact-core fallback on their transformed integrand. A symbolic exponent (e+f*x)^n is not a
// radical, so this check does not reject it: its image is no algebraic function the core would take
// over.
func twoAffinePowerCofactorIsAlgebraic(rest []ast.Expr, variable string) bool {
	for _, r := range rest {
		if mentionsVariableRadical(r, variable) {
			return true
		}
	}
	return false
}

func decomposeTwoAffinePowerIntegrand(expr ast.Expr, variable string) ([]ast.Expr, []affinePowerTerm, bool) {
	if expr == nil {
		return nil, nil, false
	}
	terms := map[string]*affinePowerTerm{}
	order := []string{}
	rest := []ast.Expr{}
	var collect func(ast.Expr, *big.Rat) bool
	collect = func(e ast.Expr, sign *big.Rat) bool {
		if e == nil || sign == nil {
			return false
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return collect(n.Left, sign) && collect(n.Right, sign)
			case ast.BinaryDiv:
				neg := new(big.Rat).Neg(sign)
				return collect(n.Left, sign) && collect(n.Right, neg)
			}
		}
		if sqrtCall, ok := isSqrtCall(e); ok {
			// sqrt(l1/l2) = l1^(1/2)·l2^(-1/2): descend into a sqrt of an affine QUOTIENT
			// (only), scaling the exponent by 1/2, so the Mobius reduction can see the two
			// mixed-exponent affine powers it targets. A sqrt of an affine PRODUCT is
			// deliberately NOT descended here: matchSqrtOfSymbolicAffine / the explicit
			// product-of-sqrts path already handle products and reciprocals correctly and
			// compactly, and routing sqrt(l1*l2) through the Mobius parameterization yields
			// a branch-incorrect form. (Ferratica-v06o.)
			if inner, ok := sqrtCall.Args[0].(*ast.BinaryExpr); ok && inner != nil && inner.Op == ast.BinaryDiv {
				return collect(sqrtCall.Args[0], new(big.Rat).Mul(sign, big.NewRat(1, 2)))
			}
		}
		if aff, exp, ok := matchNonIntegerAffinePower(e, variable); ok {
			exp = new(big.Rat).Mul(exp, sign)
			key := aff.a + "\x00" + aff.b
			if existing := terms[key]; existing != nil {
				existing.exp.Add(existing.exp, exp)
			} else {
				terms[key] = &affinePowerTerm{aff: aff, exp: exp}
				order = append(order, key)
			}
			return true
		}
		// A BARE affine linear form reached under a radical (non-integer accumulated
		// sign) contributes l^sign — e.g. the (x-a) and (b-x) leaves of the descent
		// above. An INTEGER power of an affine linear is an ordinary polynomial factor
		// (like the x prefactor of x·sqrt((x-a)/(b-x))) and stays in `rest`.
		if !sign.IsInt() {
			if aff, ok := matchSymbolicAffine(e, variable); ok {
				key := aff.a + "\x00" + aff.b
				expv := new(big.Rat).Set(sign)
				if existing := terms[key]; existing != nil {
					existing.exp.Add(existing.exp, expv)
				} else {
					terms[key] = &affinePowerTerm{aff: aff, exp: expv}
					order = append(order, key)
				}
				return true
			}
		}
		if sign.Sign() < 0 {
			rest = append(rest, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), e))
		} else {
			rest = append(rest, e)
		}
		return true
	}
	if !collect(expr, big.NewRat(1, 1)) {
		return nil, nil, false
	}
	powers := make([]affinePowerTerm, 0, len(order))
	for _, key := range order {
		term := terms[key]
		if term == nil || term.exp == nil || term.exp.Sign() == 0 {
			continue
		}
		powers = append(powers, *term)
	}
	return rest, powers, true
}

func affinePowerTermsHaveSymbolicCoefficient(powers []affinePowerTerm, variable string) bool {
	for _, p := range powers {
		if coefficientStringHasSymbolicParameter(p.aff.a, variable) ||
			coefficientStringHasSymbolicParameter(p.aff.b, variable) {
			return true
		}
	}
	return false
}

func isPureTwoAffineSqrtProduct(alpha, beta *big.Rat) bool {
	if alpha == nil || beta == nil {
		return false
	}
	return alpha.Cmp(big.NewRat(1, 2)) == 0 && beta.Cmp(big.NewRat(1, 2)) == 0
}

func coefficientStringHasSymbolicParameter(s, variable string) bool {
	parsed, errs := parser.Parse(strings.TrimSpace(s))
	if len(errs) > 0 || parsed == nil {
		return false
	}
	used := map[string]bool{}
	collectSymbolNames(parsed, used)
	for name := range used {
		if name != variable {
			return true
		}
	}
	return false
}

func matchNonIntegerAffinePower(expr ast.Expr, variable string) (symbolicAffineRadicand, *big.Rat, bool) {
	if aff, ok := matchSqrtOfSymbolicAffine(expr, variable); ok {
		return aff, big.NewRat(1, 2), true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return symbolicAffineRadicand{}, nil, false
	}
	exp, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || exp == nil || exp.IsInt() {
		return symbolicAffineRadicand{}, nil, false
	}
	aff, ok := matchSymbolicAffine(pow.Left, variable)
	if !ok {
		return symbolicAffineRadicand{}, nil, false
	}
	return aff, new(big.Rat).Set(exp), true
}

func productAST(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	out := factors[0]
	for _, f := range factors[1:] {
		out = ast.NewMul(out, f)
	}
	return out
}

func formatIntegerPower(base string, exp int64) string {
	base = strings.TrimSpace(base)
	if base == "" {
		base = "1"
	}
	switch exp {
	case 0:
		return "1"
	case 1:
		return base
	case -1:
		return fmt.Sprintf("1/(%s)", base)
	}
	if exp < 0 {
		return fmt.Sprintf("1/((%s)^%d)", base, -exp)
	}
	return fmt.Sprintf("(%s)^%d", base, exp)
}

func parenthesizeSymbolicProductFactor(s string) string {
	s = strings.TrimSpace(s)
	if s == "" || s == "1" {
		return "1"
	}
	return "(" + s + ")"
}

func extractTwoAffineSqrtProduct(expr ast.Expr, variable string) (symbolicAffineRadicand, symbolicAffineRadicand, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 2 {
		first, ok1 := matchSqrtOfSymbolicAffine(factors[0], variable)
		second, ok2 := matchSqrtOfSymbolicAffine(factors[1], variable)
		if ok1 && ok2 {
			return first, second, true
		}
	}
	if rad, ok := sqrtRadicandExpr(expr); ok {
		factors = nil
		collectMulFactorsSimple(rad, &factors)
		if len(factors) == 2 {
			first, ok1 := matchSymbolicAffine(factors[0], variable)
			second, ok2 := matchSymbolicAffine(factors[1], variable)
			if ok1 && ok2 {
				return first, second, true
			}
		}
	}
	return symbolicAffineRadicand{}, symbolicAffineRadicand{}, false
}

func matchSqrtOfSymbolicAffine(expr ast.Expr, variable string) (symbolicAffineRadicand, bool) {
	rad, ok := sqrtRadicandExpr(expr)
	if !ok {
		return symbolicAffineRadicand{}, false
	}
	return matchSymbolicAffine(rad, variable)
}

func matchSymbolicAffine(expr ast.Expr, variable string) (symbolicAffineRadicand, bool) {
	a, b, ok := affineCoeffStringsFromExpr(expr, variable)
	if !ok || radicalStringIsZero(b) {
		return symbolicAffineRadicand{}, false
	}
	return symbolicAffineRadicand{a: a, b: b, expr: fmt.Sprintf("((%s)+(%s)*%s)", a, b, variable)}, true
}

func affineCoeffStringsFromExpr(expr ast.Expr, variable string) (string, string, bool) {
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || rf.Num == nil || rf.Den == nil ||
		affineCoefficientDependsOnVariable(rf.Den, variable, builder.Field) {
		return "", "", false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(rf.Num, variable)
	if !ok || deg > 1 || len(coeffs) < 2 {
		return "", "", false
	}
	if affineCoefficientDependsOnVariable(coeffs[0], variable, builder.Field) ||
		affineCoefficientDependsOnVariable(coeffs[1], variable, builder.Field) {
		return "", "", false
	}
	// Affine means degree one in the integration variable over the constant
	// field K, which includes rational functions of the symbolic parameters.
	// A parameter denominator is a coefficient, not a pole in x.
	coefficient := func(p *PolyMV) string {
		if p == nil || p.IsZero() {
			return "0"
		}
		return builder.FormatWithSubstitution(NewRationalFunc(p, rf.Den).String())
	}
	c0, c1 := coefficient(coeffs[0]), coefficient(coeffs[1])
	// The builder reads a call it has no extension for (tanh(x), cosh(x), sech(x), ...) as an opaque
	// CONSTANT symbol named by its text, so x*tanh(x) arrived here as "slope tanh(x), intercept 0"
	// and the hyperbolic-RDE route shipped tanh(x)*x*cosh(x) - tanh(x)*sinh(x) for
	// x*sinh(x)*tanh(x) (Ferratica-23vv review of affine-polynomial-hyperbolic-rde). The
	// contract is "coefficients free of the variable"; check it on the text that is returned.
	for _, c := range []string{c0, c1} {
		parsed, errs := parser.Parse(c)
		if len(errs) > 0 || parsed == nil || exprDependsOnVariable(parsed, variable) {
			return "", "", false
		}
	}
	return c0, c1, true
}

func affineCoefficientDependsOnVariable(coeff *PolyMV, variable string, field *DifferentialField) bool {
	if coeff == nil || coeff.IsZero() {
		return false
	}
	if polyMVDependsOnVar(coeff, variable) {
		return true
	}
	if field == nil {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" || !polyMVDependsOnVar(coeff, ext.Var) {
			continue
		}
		if ext.Deriv == nil || !ext.Deriv.IsZero() {
			return true
		}
	}
	return false
}

func sqrtRadicandExpr(expr ast.Expr) (ast.Expr, bool) {
	if call, ok := isSqrtCall(expr); ok && call != nil && len(call.Args) == 1 {
		return call.Args[0], true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return nil, false
	}
	if lit, ok := bin.Right.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil && lit.Value.Cmp(big.NewRat(1, 2)) == 0 {
		return bin.Left, true
	}
	return nil, false
}

func firstSqrtArgOrFallback(expr ast.Expr, fallback string) string {
	if s := firstSqrtArgString(expr); strings.TrimSpace(s) != "" {
		return s
	}
	return fallback
}

// radicalStringIsZero reports whether a coefficient string denotes 0. The strings are
// assembled textually -- a Mobius determinant is "((b1)*(a2)-(a1)*(b2))" -- so a literal
// comparison with "0" misses every zero that is not already spelled "0": with l1 = a*x and
// l2 = x the determinant ((a)*(0)-(0)*(1)) passed as nonzero, and the degenerate
// substitution u = l1/l2 = a returned 0 for the integral of sqrt(a*x)*sqrt(x)/(1+x).
// A string that is not literally 0 is built as an element of Q(symbols), with algebraic
// extensions for its radicals, and reported zero only when that is certified exactly.
func radicalStringIsZero(s string) bool {
	t := strings.TrimSpace(s)
	if t == "" || t == "0" {
		return true
	}
	return radicalStringProvablyZero(t)
}

func radicalStringProvablyZero(s string) bool {
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	syms := map[string]bool{}
	collectSymbolNames(parsed, syms)
	params := make([]string, 0, len(syms))
	for name := range syms {
		params = append(params, name)
	}
	sort.Strings(params)
	baseVar := freshVariableName("__zt", parsed)
	builder := NewFieldBuilderWithParams(baseVar, params)
	rf, err := builder.BuildNormalized(parsed)
	if err != nil || rf == nil {
		return false
	}
	if rf.IsZero() {
		return true
	}
	if builder.Field == nil || len(builder.Field.Extensions) == 0 {
		return false
	}
	return CertifyZeroInField(rf, builder.Field).Status == ZeroInFieldZero
}

func radicalStringIsOne(s string) bool {
	return strings.TrimSpace(s) == "1"
}

// rationalImageTraceVerificationMaxNormDegree bounds the parametric log parts this route verifies by
// the trace-based root substitution (CLAUDE.md section 7 override, RUBI batch 16). For a log part
// sum_{s(z)=0} z*log(g(u,z)) the trace of z*D(g)/g has the norm Res_z(s, g) as its denominator, of
// degree deg(s)*deg_u(g) in u, and the products forming it swell over Q(params) without the y1od
// cross-variable gcd. Measured: 1/(a-b*cosh(x)^5) (deg(s)=10, deg_u(g)=1, norm degree 10) verifies
// in 51 s; 1/(a+b*sinh(x)^8) (deg(s)=8, deg_u(g)=2, norm degree 16) ran for hours at 2 GB/s.
const rationalImageTraceVerificationMaxNormDegree = 12

// rationalImageLogPartExceedsTraceBudget reports a log part that the exact verifier would differentiate
// by the trace-based root substitution (residue degree >= 2 with the residue variable in the argument)
// over a coefficient field with parameters, whose norm degree deg(s)*deg_u(g) exceeds
// rationalImageTraceVerificationMaxNormDegree. Parameter-free log parts are never declined.
func rationalImageLogPartExceedsTraceBudget(res *IntegrationResult, parametric bool) bool {
	if res == nil || !parametric {
		return false
	}
	for _, lp := range res.LogParts {
		if lp.IsArctan || lp.CoeffPoly == nil || lp.ArgPoly == nil {
			continue
		}
		residueDegree, argumentDegree := lp.CoeffPoly.Degree(), lp.ArgPoly.Degree()
		if residueDegree < 2 || findZVariable(lp.ArgPoly) == "" {
			continue
		}
		if residueDegree*argumentDegree > rationalImageTraceVerificationMaxNormDegree {
			return true
		}
	}
	return false
}
