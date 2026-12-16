package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateRationalOfSqrtQuadraticSymbolic integrates a rational function of x and
// y = sqrt(g(x)), where g(x) = A·x² + B·x + C is a quadratic whose coefficients may contain
// SYMBOLIC parameters (e.g. sqrt(x²-a²)/x⁴, with `a` an algebraically independent constant).
//
// The numeric companion tryIntegrateRationalOfSqrtQuadratic handles rational A,B,C; this routine
// covers the parametric case. A squarefree split quadratic still defines a smooth
// conic: factoring g does NOT make y²-g reducible. Its rational branch points give
// a rational parametrization over the coefficient field without adjoining sqrt(A).
//
// First Euler substitution (A a perfect square, √A = sA):  √g = sA·x + t
// Constant-term Euler substitution (C a perfect square, √C = sC):  √g = x·t + sC
// Either yields a rational function of t (with the same symbolic parameters), which the rational
// integrator handles over the parameter field; we then back-substitute t and verify by
// differentiation (mandatory, since the coefficients are symbolic).
func tryIntegrateRationalOfSqrtQuadraticSymbolic(expr ast.Expr, variable string) (string, bool) {
	// The Euler image's constant-field reductions over Q(params)(sqrt c) are where PolyMVGCD's
	// Brown fallback is decisive for this route (Ferratica-47d15).
	defer BrownFallbackScope()()
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}
	// Cheap gate before the costly field build: this candidate only handles algebraic
	// R(x, sqrt(quadratic-in-x)). Decline instantly if the integrand applies any non-sqrt function
	// to the variable (e.g. sqrt(4+9*sin(x)^2)/sin(x)); otherwise, as a non-elementary fallback, it
	// would pay a full BuildNormalized on every transcendental integrand the core leaves unsolved.
	if hasNonSqrtCallOfVar(expr, variable) {
		return "", false
	}
	// The parameters are algebraically independent constants here; sqrt(-1) is not one, and the
	// rational integrator of the Euler image does not apply i^2 + 1 = 0 (see astMentionsImaginaryUnit,
	// Ferratica-klwpd).
	if astMentionsImaginaryUnit(expr) {
		return "", false
	}

	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil {
		return "", false
	}
	field := builder.Field
	if len(field.Extensions) != 1 {
		return "", false
	}
	ext := field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return "", false
	}
	mpMV, okMP := ext.MinimalPoly.ToPolyMVOK()
	if !okMP {
		return "", false
	}
	coeffs, deg, ok := polyMVCoeffsByVar(mpMV, ext.Var)
	if !ok || deg != 2 || len(coeffs) != 3 {
		return "", false
	}
	// y² - g: monic, no linear term in y.
	if coeffs[2] == nil || !coeffs[2].IsOne() {
		return "", false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return "", false
	}
	gPoly := coeffs[0].Neg() // g = -(constant term)

	// Extract g's coefficients in `variable` as expression strings over the parameter field.
	aStr, bStr, cStr, okc := quadraticCoeffStrings(gPoly, variable)
	if !okc {
		return "", false
	}
	// The field builder renames source constants to internal constant-field variables
	// (e.g. e → c1, pi → c2 via ensureSymbolicConstant). Those names must not leak into
	// the emitted primitive or the verification vocabulary — map them back to their
	// source spellings in every string this route builds (Ferratica-uv3l:
	// r/sqrt(-alpha^2-2*k*r+2*e*r^2) reached the Euler transform but the candidate
	// carried sqrt(2*c1) and could not verify against the e-integrand).
	constSubs := builderConstantDisplaySubs(builder)
	aStr = applyConstantDisplaySubs(aStr, constSubs)
	bStr = applyConstantDisplaySubs(bStr, constSubs)
	cStr = applyConstantDisplaySubs(cStr, constSubs)
	// Euler substitution rationalizes sqrt(g) only for deg_x(g) ∈ {1,2}. A radicand FREE of the
	// integration variable (e.g. sqrt(a) in 1/(a+x*sqrt(a))) is an algebraic CONSTANT — the
	// extension is of the parameter field, not of K(x) — and the transform below degenerates
	// (sA²=A=0 carried as a free symbol) into a spurious two-parameter t-integral that spins in
	// the recursive integration's log-part verification. Not this handler's scope.
	if gpof := convertPolyMVToPolyOverField(gPoly, variable); gpof == nil || gpof.Degree() < 1 {
		return "", false
	}
	// Genuinely symbolic only: if A,B,C are all rational, the numeric companion handles it (with
	// its cleaner arcsin/log forms and hard-pole gating), so decline here to avoid competing.
	if _, _, _, okRat := quadraticRationalCoeffs(gPoly, variable); okRat {
		return "", false
	}

	aAST, e1 := parser.Parse(aStr)
	cAST, e2 := parser.Parse(cStr)
	if len(e1) > 0 || len(e2) > 0 || aAST == nil || cAST == nil {
		return "", false
	}

	tVar := freshVariableName("tEuler", expr)
	gRad := fmt.Sprintf("((%s)*(%s)^2 + (%s)*(%s) + (%s))", aStr, variable, bStr, variable, cStr)
	// Drop *1/+0/^1 artifacts from the reconstructed radicand so the back-substitution reads, e.g.,
	// sqrt(x^2 - a^2) rather than sqrt((1)*x^2 + (0)*x + (-a^2)).
	if gAST, gErrs := parser.Parse(gRad); len(gErrs) == 0 && gAST != nil {
		if s := formatExpr(rewriteNeutralElements(gAST)); strings.TrimSpace(s) != "" {
			gRad = "(" + s + ")"
		}
	}
	// Prefer the integrand's own radicand spelling (e.g. a^2 - x^2 rather than the reconstructed
	// -x^2 + a^2) so the rendered sqrt(g) matches how the user wrote it.
	if origRad := firstSqrtArgString(expr); origRad != "" {
		gRad = "(" + origRad + ")"
	}

	// Discriminant-zero degenerate radicand: g(x) = A·x² exactly (B=C=0, e.g. sqrt(c*x^2)).
	// Euler's substitution √g = √A·x + t degenerates here (t collapses to a constant multiple of
	// x, not a genuine new coordinate) because the "conic" y²=A·x² is a reducible pair of lines
	// y=±√A·x, not the smooth/irreducible conic Euler's trick requires: the general branches below
	// build a candidate that assumes ONE fixed branch of √A and only differentiates correctly on
	// that branch, failing exact verification on the other (observed: RUBI 1.1.1
	// x^2*sqrt(c*x^2)/(a+b*x) — the general-first-Euler candidate failed exact parameter
	// instantiation). Handle it directly instead: y/x is itself a CONSTANT of the differential
	// field (D(y/x) = (D(y)·x - y)/x² = (A·x/y·x - y)/x² = 0, using D(y)=A·x/y from y²=A·x²), so
	// substitute y = sA·x directly (no fresh integration variable, no Jacobian factor needed) and
	// integrate the resulting rational function of x with sA as a coefficient-field parameter;
	// back-substitute sA = √g/x — branch-consistent with the integrand's OWN √g, unlike an
	// independently-invoked √A.
	if bStr == "0" && cStr == "0" {
		return tryEulerDegenerateMonomialRadicand(expr, variable, rf, ext.Var, gRad)
	}
	gp := convertPolyMVToPolyOverField(gPoly, variable)
	if out, ok := integrateEulerLinearOverRoot(rf, field, ext.Var, variable, gRad,
		coeffAtPolyOverField(gp, 2), coeffAtPolyOverField(gp, 1), coeffAtPolyOverField(gp, 0)); ok {
		out = applyConstantDisplaySubs(out, constSubs)
		return normalizeKeptPatternResult(out), true
	}

	var xOfT, yOfT, dxdt, tBack string
	var postBackSub []symbolReplacement
	// Keep the established charts when their constants already lie in K.
	// Otherwise look for a rational branch point before extending K.
	root, split := "", false
	if isPerfectSquareRootExpr(aAST) == "" && isPerfectSquareRootExpr(cAST) == "" {
		root, split = symbolicEulerRationalRoot(gPoly, variable)
		root = applyConstantDisplaySubs(root, constSubs)
	}
	switch {
	case split:
		// Root chart (often called Euler III): y=(x-r)t, g(r)=0.
		// Boyadzhiev §1.2.2, images Khristo-018/019, calls this Euler II.
		// x=r+(B+2Ar)/(t²-A), y=t(B+2Ar)/(t²-A).
		den := fmt.Sprintf("(%s^2-(%s))", tVar, aStr)
		slope := fmt.Sprintf("((%s)+2*(%s)*(%s))", bStr, aStr, root)
		xOfT = fmt.Sprintf("((%s)+%s/%s)", root, slope, den)
		yOfT = fmt.Sprintf("(%s*%s/%s)", tVar, slope, den)
		dxdt = fmt.Sprintf("(-2*%s*%s/%s^2)", tVar, slope, den)
		tBack = fmt.Sprintf("(sqrt(%s)/(%s-(%s)))", gRad, variable, root)
	case isPerfectSquareRootExpr(aAST) != "":
		// Euler 1st: √g = sA·x + t  ⇒  x = (t²-C)/(B-2·sA·t).
		sa := isPerfectSquareRootExpr(aAST)
		den := fmt.Sprintf("((%s) - 2*(%s)*%s)", bStr, sa, tVar)
		ynum := fmt.Sprintf("(-(%s)*%s^2 + (%s)*%s - (%s)*(%s))", sa, tVar, bStr, tVar, sa, cStr)
		xOfT = fmt.Sprintf("((%s^2 - (%s))/%s)", tVar, cStr, den)
		yOfT = fmt.Sprintf("(%s/%s)", ynum, den)
		dxdt = fmt.Sprintf("(2*%s/(%s)^2)", ynum, den)
		tBack = fmt.Sprintf("(sqrt(%s) - (%s)*(%s))", gRad, sa, variable)
	case isPerfectSquareRootExpr(cAST) != "":
		// Euler 2nd: √g = x·t + sC  ⇒  x = (2·sC·t - B)/(A - t²).
		sc := isPerfectSquareRootExpr(cAST)
		den := fmt.Sprintf("((%s) - %s^2)", aStr, tVar)
		ynum := fmt.Sprintf("((%s)*%s^2 - (%s)*%s + (%s)*(%s))", sc, tVar, bStr, tVar, sc, aStr)
		xOfT = fmt.Sprintf("((2*(%s)*%s - (%s))/%s)", sc, tVar, bStr, den)
		yOfT = fmt.Sprintf("(%s/%s)", ynum, den)
		dxdt = fmt.Sprintf("(2*%s/(%s)^2)", ynum, den)
		tBack = fmt.Sprintf("((sqrt(%s) - (%s))/(%s))", gRad, sc, variable)
	case coeffManifestSign(aStr) < 0 && coeffManifestSign(cStr) >= 0:
		// General second (constant-term) Euler substitution over K(sC), sC^2=C, for a BOUNDED
		// radical: the leading coefficient is manifestly negative (e.g. √(A²+B²-B²y²), √(c-y²)), so
		// √A is imaginary and the Euler-1st default below would build the rational t-integral over a
		// complex constant and blow up (the reported hang). The constant C is not manifestly negative,
		// so √C is the real root to use (for a genuine bounded radical C>0): √g = x·t + sC ⇒
		// x = (2·sC·t - B)/(A - t²). The temporary spelling sC is replaced
		// by sqrt(C) BEFORE integration, so its relation is registered in K.
		sc := freshVariableName("__sC", expr)
		den := fmt.Sprintf("((%s) - %s^2)", aStr, tVar)
		ynum := fmt.Sprintf("((%s)*%s^2 - (%s)*%s + (%s)*(%s))", sc, tVar, bStr, tVar, sc, aStr)
		xOfT = fmt.Sprintf("((2*(%s)*%s - (%s))/%s)", sc, tVar, bStr, den)
		yOfT = fmt.Sprintf("(%s/%s)", ynum, den)
		dxdt = fmt.Sprintf("(2*%s/(%s)^2)", ynum, den)
		tBack = fmt.Sprintf("((sqrt(%s) - sqrt(%s))/(%s))", gRad, cStr, variable)
		postBackSub = append(postBackSub, symbolReplacement{name: sc, replacement: fmt.Sprintf("sqrt(%s)", cStr)})
	default:
		// General first Euler substitution over the algebraic constant field
		// K(sA), sA^2=A.  This is the same Euler rationalization as the
		// perfect-square branch. Replace the temporary spelling by sqrt(A)
		// before integration, so it is never treated as transcendental.
		sa := freshVariableName("__sA", expr)
		den := fmt.Sprintf("((%s) - 2*(%s)*%s)", bStr, sa, tVar)
		ynum := fmt.Sprintf("(-(%s)*%s^2 + (%s)*%s - (%s)*(%s))", sa, tVar, bStr, tVar, sa, cStr)
		xOfT = fmt.Sprintf("((%s^2 - (%s))/%s)", tVar, cStr, den)
		yOfT = fmt.Sprintf("(%s/%s)", ynum, den)
		dxdt = fmt.Sprintf("(2*%s/(%s)^2)", ynum, den)
		tBack = fmt.Sprintf("(sqrt(%s) - sqrt(%s)*(%s))", gRad, aStr, variable)
		postBackSub = append(postBackSub, symbolReplacement{name: sa, replacement: fmt.Sprintf("sqrt(%s)", aStr)})
	}

	rfAST, errs := parser.Parse(rf.String())
	if len(errs) > 0 || rfAST == nil {
		return "", false
	}
	for _, cs := range constSubs {
		repAST, rerrs := parser.Parse(cs.replacement)
		if len(rerrs) > 0 || repAST == nil {
			return "", false
		}
		rfAST = substituteSymbolAST(rfAST, cs.name, repAST)
	}
	yAST, ey := parser.Parse(yOfT)
	xAST, ex := parser.Parse(xOfT)
	dxdtAST, ed := parser.Parse(dxdt)
	if len(ey) > 0 || len(ex) > 0 || len(ed) > 0 || yAST == nil || xAST == nil || dxdtAST == nil {
		return "", false
	}
	sub := substituteSymbolAST(rfAST, ext.Var, yAST)
	sub = substituteSymbolAST(sub, variable, xAST)
	transformed := mulExpr(sub, dxdtAST)
	transformedStr := formatExpr(rewriteNeutralElements(transformed))
	if transformedStr == "" {
		return "", false
	}
	// An algebraic constant must enter the recursive builder as a radical,
	// not a free symbol. The builder registers its minimal polynomial and
	// enables canonical constant-field arithmetic (Trager Ch.2, p.245).
	for _, rep := range postBackSub {
		var ok bool
		transformedStr, ok = substituteFreshPrimitiveVariable(transformedStr, rep.name, rep.replacement)
		if !ok {
			return "", false
		}
	}
	var antiT string
	if len(postBackSub) > 0 {
		var ok bool
		antiT, ok = integrateEulerConstantImage(transformedStr, tVar)
		if !ok {
			return "", false
		}
	}
	if image, errs := parser.Parse(transformedStr); len(errs) == 0 && split {
		antiT, _ = integrateEvenRationalSplit(image, tVar)
	}
	if antiT == "" {
		antiT, err = integrateStringSentinel(transformedStr, tVar)
	}
	if err != nil || antiT == "" || antiT == "Non-elementary integral" {
		return "", false
	}
	out, ok := substituteFreshPrimitiveVariable(antiT, tVar, tBack)
	if !ok || strings.TrimSpace(out) == "" {
		return "", false
	}
	for _, rep := range postBackSub {
		var okSub bool
		out, okSub = substituteFreshPrimitiveVariable(out, rep.name, rep.replacement)
		if !okSub || strings.TrimSpace(out) == "" {
			return "", false
		}
	}
	// Tidy *1/+0/^1 artifacts introduced by the string-built substitution.
	if oAST, oErrs := parser.Parse(out); len(oErrs) == 0 && oAST != nil {
		if s := formatExpr(rewriteNeutralElements(oAST)); strings.TrimSpace(s) != "" {
			out = s
		}
	}

	// The Euler back-substitution leaves the primitive as a rational function of x and sqrt(g) with
	// the radical to high powers in the denominator. Reduce it to the canonical A(x)+B(x)*sqrt(g)
	// form (radical cleared from the denominator); keep it only if it still differentiates to the
	// integrand (otherwise fall back to the unreduced-but-correct form).
	if canon, ok := canonicalizeSingleSqrtAlgebraic(out, variable, gRad); ok {
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if res := verifySymbolicEulerCandidate(formatExpr(expr), canon, variable); res.AcceptsUncertified() {
			out = canon
		}
	}

	// Mandatory verification: the parameters are symbolic, so confirm d/dx(out) = integrand.
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if res := verifySymbolicEulerCandidate(formatExpr(expr), out, variable); !res.AcceptsUncertified() {
		return "", false
	}
	// Parametric imaginary-coefficient logs (K·log(M²) with K = c/√(neg), neg manifestly
	// negative under the positive-parameter convention) canonicalize to the real arctan
	// form via the Euler norm identity (Ferratica-s8ki). Adopt only when the
	// rewritten primitive verifies exactly like the original; otherwise keep the
	// verified splitting-field form.
	if realOut, okR := canonicalizeParametricImaginaryEulerLog(out, variable); okR {
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if res := verifySymbolicEulerCandidate(formatExpr(expr), realOut, variable); res.AcceptsUncertified() {
			return realOut, true
		}
	}
	return out, true
}

// canonicalizeSingleSqrtAlgebraic rewrites an algebraic expression in x and a single sqrt(g(x)) into
// the canonical form A(x) + B(x)*sqrt(g), clearing the radical from the denominator: it reduces
// every power of the radical modulo sqrt(g)^2 = g to the form (N0+N1·s)/(D0+D1·s), then multiplies
// by the conjugate (D0-D1·s), whose denominator D0^2 - D1^2·g is rational in x. gDisplay is the
// (already tidied) radicand string used to render sqrt(g). Returns ("",false) if expr is not a
// rational function of x and a single degree-2 radical.
func canonicalizeSingleSqrtAlgebraic(exprStr, variable, gDisplay string) (string, bool) {
	parsed, errs := parser.Parse(exprStr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	// Decline BEFORE the field build when the shape rules the canonical form out. The build is
	// the whole cost of this function and its result is discarded whenever it yields anything but
	// one algebraic extension: the Euler image of (b*d+2*c*d*x)^4*sqrt(a+b*x+c*x^2) comes back as a
	// 15 KB sum whose terms carry sqrt(c), sqrt(-b^2/(4c)) and arctan of x, so the builder adjoined
	// three extra extensions and spent 37+ minutes at ~1 GB/s cross-multiplying denominators of the
	// form ((sqrt(g)-sqrt(c)*x)^2-b^2/(4c))^k before the length check could reject the result
	// (Ferratica-gulq3). The same input is accepted in 1.2 s once the futile build is skipped.
	if !singleSqrtAlgebraicShape(parsed, variable) {
		return "", false
	}
	b := NewFieldBuilder(variable)
	rf, err := b.BuildNormalized(parsed)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) != 1 {
		return "", false
	}
	ext := b.Field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return "", false
	}
	mpMV, okMP := ext.MinimalPoly.ToPolyMVOK()
	if !okMP {
		return "", false
	}
	mc, mdeg, okm := polyMVCoeffsByVar(mpMV, ext.Var)
	if !okm || mdeg != 2 || len(mc) != 3 || mc[2] == nil || !mc[2].IsOne() {
		return "", false
	}
	g := mc[0].Neg() // minimal poly y^2 - g (monic)
	if rf.Num == nil || rf.Den == nil {
		return "", false
	}

	numC, _, okn := polyMVCoeffsByVar(rf.Num, ext.Var)
	denC, _, okd := polyMVCoeffsByVar(rf.Den, ext.Var)
	if !okn || !okd {
		return "", false
	}
	n0, n1 := reduceCoeffsModSqrt(numC, g)
	d0, d1 := reduceCoeffsModSqrt(denC, g)

	// (n0 + n1 s)/(d0 + d1 s) · (d0 - d1 s)/(d0 - d1 s), using s^2 = g.
	denomR := d0.Mul(d0).Sub(d1.Mul(d1).Mul(g)) // d0^2 - d1^2 g  (rational in x)
	if denomR.IsZero() {
		return "", false
	}
	new0 := n0.Mul(d0).Sub(n1.Mul(d1).Mul(g)) // rational part
	new1 := n1.Mul(d0).Sub(n0.Mul(d1))        // sqrt(g) coefficient

	aPart := NewRationalFunc(new0, denomR).Simplify()
	bPart := NewRationalFunc(new1, denomR).Simplify()

	aZero := aPart == nil || aPart.Num == nil || aPart.Num.IsZero()
	bZero := bPart == nil || bPart.Num == nil || bPart.Num.IsZero()
	sqrtTerm := "(" + bPart.String() + ")*sqrt(" + gDisplay + ")"
	switch {
	case aZero && bZero:
		return "0", true
	case bZero:
		return aPart.String(), true
	case aZero:
		return sqrtTerm, true
	default:
		return "(" + aPart.String() + ") + " + sqrtTerm, true
	}
}

// reduceCoeffsModSqrt folds a polynomial Σ coeffs[k]·s^k (s = sqrt(g)) modulo s^2 = g into its
// even/odd parts p0 + p1·s, where p0 = Σ_{k even} coeffs[k]·g^(k/2) and p1 = Σ_{k odd} coeffs[k]·g^((k-1)/2).
func reduceCoeffsModSqrt(coeffs []*PolyMV, g *PolyMV) (p0, p1 *PolyMV) {
	p0, p1 = polyZero, polyZero
	gpow := []*PolyMV{polyOne} // gpow[j] = g^j, grown lazily
	for k, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		j := k / 2
		for len(gpow) <= j {
			gpow = append(gpow, gpow[len(gpow)-1].Mul(g))
		}
		term := c.Mul(gpow[j])
		if k%2 == 0 {
			p0 = p0.Add(term)
		} else {
			p1 = p1.Add(term)
		}
	}
	return p0, p1
}

// quadraticCoeffStrings returns the coefficients of g (degree ≤ 2 in v) as expression strings over
// the remaining (parameter) field, e.g. for g = x² - a² in x: "1", "0", "-a^2".
func quadraticCoeffStrings(g *PolyMV, v string) (a2, a1, a0 string, ok bool) {
	pof := convertPolyMVToPolyOverField(g, v)
	if pof == nil || pof.Degree() > 2 {
		return "", "", "", false
	}
	get := func(d int) string {
		var rfc *RationalFunc
		if d == 0 {
			rfc = pof.Const
		} else {
			for t := pof.Head; t != nil; t = t.Next {
				if t.Exp == d {
					rfc = t.Coeff
					break
				}
			}
		}
		if rfc == nil {
			return "0"
		}
		return rfc.String()
	}
	return get(2), get(1), get(0), true
}

// isPerfectSquareRootExpr returns a string for √e when e is a recognizable perfect square — a
// numeric rational square, an even power base^(2k) → base^k, or a product of such — and "" otherwise.
// (A negative leading sign disqualifies it, since √ of a negative symbolic square is not real-valued
// in the Euler coefficient.)
// builderConstantDisplaySubs returns the field builder's internal constant-field
// variable names (D(c)=0 registrations for source constants such as e and pi) mapped
// back to their source spellings, longest name first so token replacement never
// clobbers a prefix (c10 before c1).
func builderConstantDisplaySubs(fb *FieldBuilder) []symbolReplacement {
	if fb == nil || fb.VarToExpr == nil {
		return nil
	}
	var subs []symbolReplacement
	for name, info := range fb.VarToExpr {
		if info.FuncName == "const" && strings.TrimSpace(info.ArgStr) != "" {
			subs = append(subs, symbolReplacement{name: name, replacement: info.ArgStr})
		}
	}
	sort.Slice(subs, func(i, j int) bool {
		if len(subs[i].name) != len(subs[j].name) {
			return len(subs[i].name) > len(subs[j].name)
		}
		return subs[i].name < subs[j].name
	})
	return subs
}

// applyConstantDisplaySubs replaces internal constant-field variable tokens with their
// source spellings in a route-built expression string.
func applyConstantDisplaySubs(s string, subs []symbolReplacement) string {
	for _, cs := range subs {
		s = replaceTokenPowerAware(s, cs.name, cs.replacement)
	}
	return s
}

func isPerfectSquareRootExpr(e ast.Expr) string {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return ""
		}
		if r := isPerfectSquareRat(n.Value); r != nil {
			return ratLit(r)
		}
		return ""
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryPow:
			exp, ok := extractSimpleRationalLiteral(n.Right)
			if ok && exp != nil && exp.IsInt() && exp.Sign() > 0 && exp.Num().Int64()%2 == 0 {
				h := exp.Num().Int64() / 2
				if h == 1 {
					return "(" + formatExpr(n.Left) + ")"
				}
				return "(" + formatExpr(n.Left) + ")^(" + big.NewRat(h, 1).RatString() + ")"
			}
		case ast.BinaryMul:
			l := isPerfectSquareRootExpr(n.Left)
			r := isPerfectSquareRootExpr(n.Right)
			if l != "" && r != "" {
				return "(" + l + ")*(" + r + ")"
			}
		}
	}
	return ""
}

// singleSqrtAlgebraicShape reports whether expr can be a rational function of variable and a
// SINGLE degree-2 radical in variable, the only shape canonicalizeSingleSqrtAlgebraic can reduce to
// A(x)+B(x)*sqrt(g). It is a necessary condition decided on the AST, so that the field build, which
// is the expensive step, is never run on an expression it is certain to reject:
//
//   - a non-sqrt function applied to variable (arctan, log, atanh, ...) becomes a transcendental
//     extension, so the field has more than one extension;
//   - a square root of a VARIABLE-FREE radicand that is not a perfect square (sqrt(c), sqrt(2),
//     sqrt(-b^2/(4c))) is an algebraic constant, which the default builder adjoins as a
//     zero-derivative tower extension of its own, again leaving more than one extension once the
//     radical in variable is present.
//
// Anything else is left to the builder: a perfect-square constant radicand simplifies away, and
// two spellings of the same radicand in variable are unified by the builder, which this syntactic
// check could not judge. Declining here is never a verdict about the primitive, only about whether
// this canonical form applies.
func singleSqrtAlgebraicShape(e ast.Expr, variable string) bool {
	if hasNonSqrtCallOfVar(e, variable) {
		return false
	}
	variableRadical, constantRadical := false, false
	classify := func(radicand ast.Expr) {
		if containsVariable(radicand, variable) {
			variableRadical = true
		} else if !variableFreePerfectSquare(radicand) {
			constantRadical = true
		}
	}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && strings.EqualFold(strings.TrimSpace(t.Callee.Name), "sqrt") && len(t.Args) == 1 {
				classify(t.Args[0])
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if exp, ok := extractSimpleRationalLiteral(t.Right); ok && exp != nil && !exp.IsInt() && exp.Denom().Cmp(big.NewInt(2)) == 0 {
					classify(t.Left)
				}
			}
			walk(t.Left)
			walk(t.Right)
		}
	}
	walk(e)
	return !(variableRadical && constantRadical)
}

// variableFreePerfectSquare extends isPerfectSquareRootExpr to quotients, so that a constant
// radicand such as c^2/d^2 is not mistaken for a new algebraic constant.
func variableFreePerfectSquare(e ast.Expr) bool {
	if isPerfectSquareRootExpr(e) != "" {
		return true
	}
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryDiv {
		return variableFreePerfectSquare(b.Left) && variableFreePerfectSquare(b.Right)
	}
	return false
}

// hasNonSqrtCallOfVar reports whether expr applies any function OTHER than sqrt to a sub-expression
// that involves variable (e.g. sin(x), exp(x), log(x)) — i.e. the integrand is not purely algebraic
// in the variable. Used as a cheap decline before the costly field build.
func hasNonSqrtCallOfVar(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.ToLower(strings.TrimSpace(n.Callee.Name)) != "sqrt" {
			for _, a := range n.Args {
				if containsVariable(a, variable) {
					return true
				}
			}
		}
		for _, a := range n.Args {
			if hasNonSqrtCallOfVar(a, variable) {
				return true
			}
		}
		return false
	case *ast.UnaryExpr:
		return hasNonSqrtCallOfVar(n.Expr, variable)
	case *ast.BinaryExpr:
		return hasNonSqrtCallOfVar(n.Left, variable) || hasNonSqrtCallOfVar(n.Right, variable)
	}
	return false
}

// firstSqrtArgString returns the formatted argument of the first sqrt(...) call (or (..)^(1/2)
// power) found in expr, or "" if none. Used to render the radicand the way the user wrote it.
func firstSqrtArgString(expr ast.Expr) string {
	var found ast.Expr
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if found != nil || e == nil {
			return
		}
		switch t := e.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && t.Callee.Name == "sqrt" && len(t.Args) == 1 {
				found = t.Args[0]
				return
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if r, ok := extractSimpleRationalLiteral(t.Right); ok && r != nil && r.Cmp(big.NewRat(1, 2)) == 0 {
					found = t.Left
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
	if found == nil {
		return ""
	}
	return strings.TrimSpace(formatExpr(found))
}

// coeffManifestSign returns +1 if the expression string s is a manifestly nonnegative constant
// (a nonnegative rational, an even power, or a sum/product/quotient thereof), -1 if manifestly
// nonpositive, and 0 if the sign cannot be determined structurally (e.g. a bare symbol of unknown
// sign). It is used to pick a real Euler root for a bounded symbolic radical √(a·y²+b·y+c): a
// manifestly-negative leading coefficient a with a manifestly-positive constant c routes through
// the constant-term substitution (√C real) instead of the imaginary √A.
func coeffManifestSign(s string) int {
	a, errs := parser.Parse(s)
	if len(errs) > 0 || a == nil {
		return 0
	}
	return astManifestSign(a)
}

func astManifestSign(e ast.Expr) int {
	if c, ok := extractNumericConstant(e); ok && c != nil {
		return c.Sign()
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		switch n.Op {
		case ast.UnaryMinus:
			return -astManifestSign(n.Expr)
		case ast.UnaryPlus:
			return astManifestSign(n.Expr)
		}
	case *ast.BinaryExpr:
		l := astManifestSign(n.Left)
		r := astManifestSign(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			if l == r {
				return l // both nonneg, both nonpos, or both unknown
			}
			if l == 0 || r == 0 {
				return 0
			}
			return 0 // opposite signs: indeterminate
		case ast.BinarySub:
			// l - r: r's contribution flips.
			if l > 0 && r < 0 {
				return 1
			}
			if l < 0 && r > 0 {
				return -1
			}
			return 0
		case ast.BinaryMul, ast.BinaryDiv:
			if l == 0 || r == 0 {
				return 0
			}
			return l * r
		case ast.BinaryPow:
			if c, ok := extractNumericConstant(n.Right); ok && c != nil && c.IsInt() {
				k := c.Num().Int64()
				if k >= 0 && k%2 == 0 {
					return 1 // even power of a real base is nonnegative
				}
				if k%2 != 0 {
					return l // odd power preserves the base sign
				}
			}
			return 0
		}
	}
	return 0
}

// verifySymbolicEulerCandidate confirms d/dx(candidate) = integrand for the symbolic-parameter
// Euler results. Parametric pairs are verified by exact prime instantiation FIRST (the
// instantiated pairs carry only numeric radicals, so the exact in-field check is fast), because
// the direct symbolic verification over Q(params)(x, sqrt(g)) can spin in multivariate GCD
// (observed: RUBI 1.1.1 x^2*sqrt(c*x^2)/(a+b*x), >54min). Only an inconclusive instantiation
// falls back to the direct symbolic check.
func verifySymbolicEulerCandidate(integrand, candidate, variable string) *VerificationResult {
	iAST, ierrs := parser.Parse(integrand)
	cAST, cerrs := parser.Parse(candidate)
	if len(ierrs) == 0 && len(cerrs) == 0 && iAST != nil && cAST != nil &&
		(exprHasFreeParameters(iAST, variable) || exprHasFreeParameters(cAST, variable)) {
		if ver, applicable := verifyByParameterInstantiation(integrand, candidate, variable); applicable {
			return ver
		}
	}
	return VerifyByDifferentiation(integrand, candidate, variable)
}

// tryEulerDegenerateMonomialRadicand handles the discriminant-zero degenerate quadratic radicand
// g(x) = A·x² (B=C=0): see the call site in tryIntegrateRationalOfSqrtQuadraticSymbolic for why
// Euler's substitution cannot be used here. rf is the original integrand as a rational function of
// `variable` and the algebraic extension variable extVar (extVar² = g(x) = A·x² in the field).
// gRad is the (already-tidied) radicand display string, i.e. sqrt(gRad) renders the integrand's own
// √g. Substitutes extVar = sA·variable (sA a fresh coefficient-field parameter), integrates the
// resulting plain rational function of `variable` directly (no Jacobian, since this is not a change
// of integration variable), and back-substitutes sA = sqrt(gRad)/variable — the branch-consistent
// value of √A relative to the integrand's own √g.
func tryEulerDegenerateMonomialRadicand(expr ast.Expr, variable string, rf *RationalFunc, extVar, gRad string) (string, bool) {
	if rf == nil {
		return "", false
	}
	rfAST, errs := parser.Parse(rf.String())
	if len(errs) > 0 || rfAST == nil {
		return "", false
	}
	sa := freshVariableName("__sA", expr)
	saAST, eSA := parser.Parse(fmt.Sprintf("%s*%s", sa, variable))
	if len(eSA) > 0 || saAST == nil {
		return "", false
	}
	sub := substituteSymbolAST(rfAST, extVar, saAST)
	transformedStr := formatExpr(rewriteNeutralElements(sub))
	if transformedStr == "" {
		return "", false
	}

	anti, err := integrateStringSentinel(transformedStr, variable)
	if err != nil || anti == "" || anti == "Non-elementary integral" {
		return "", false
	}
	out, ok := substituteFreshPrimitiveVariable(anti, sa, fmt.Sprintf("(sqrt(%s)/(%s))", gRad, variable))
	if !ok || strings.TrimSpace(out) == "" {
		return "", false
	}
	// Tidy *1/+0/^1 artifacts introduced by the string-built substitution.
	if oAST, oErrs := parser.Parse(out); len(oErrs) == 0 && oAST != nil {
		if s := formatExpr(rewriteNeutralElements(oAST)); strings.TrimSpace(s) != "" {
			out = s
		}
	}

	// The substitution leaves the primitive as a rational function of x and sqrt(g) with the
	// radical to high powers in the denominator. Reduce it to the canonical A(x)+B(x)*sqrt(g)
	// form; keep it only if it still differentiates to the integrand (otherwise fall back to the
	// unreduced-but-correct form).
	if canon, ok := canonicalizeSingleSqrtAlgebraic(out, variable, gRad); ok {
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if res := verifySymbolicEulerCandidate(formatExpr(expr), canon, variable); res.AcceptsUncertified() {
			out = canon
		}
	}
	// Mandatory verification: the parameters are symbolic, so confirm d/dx(out) = integrand.
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if res := verifySymbolicEulerCandidate(formatExpr(expr), out, variable); !res.AcceptsUncertified() {
		return "", false
	}
	return out, true
}
