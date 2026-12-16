package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateTwoLinearRadicandQuotient integrates F(x)·w1^(r)·w2^(s) where F is rational in x,
// w1=α+β·x and w2=γ+δ·x are DISTINCT linear radicands (α,β,γ,δ free of x, possibly parametric;
// β,δ ≠ 0), r and s are non-integer rationals appearing as fractional powers of w1 and w2, and
// EVERY monomial's fractional exponents sum to an integer (single-term integrands: r+s ∈ ℤ).
// Substituting t = (w1/w2)^(1/Q), Q = LCD of all fractional exponents:
//
//	x = (α − γ·t^Q)/(δ·t^Q − β),  w2 = Δ/(δ·t^Q − β) with Δ = α·δ − β·γ,  w1 = t^Q·w2,
//	dx = −Δ·Q·t^(Q−1)/(δ·t^Q − β)² dt,
//
// and each w1^(p1/Q)·w2^(p2/Q) becomes t^(p1)·w2^((p1+p2)/Q) with (p1+p2)/Q ∈ ℤ — everything is
// RATIONAL in t over the parameter field (genus 0). The antiderivative identity is verified
// EXACTLY in t-space before back-substitution (chain rule + the exact mutual-inverse identity
// x(t(x)) = x make F(t(x)) an exact antiderivative).
func tryIntegrateTwoLinearRadicandQuotient(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	groups := map[string]*linearRadicandGroup{}
	collectLinearRadicandGroups(expr, variable, groups)
	if len(groups) != 2 {
		return "", false
	}

	// Deterministic w1/w2 assignment so reruns are stable.
	keys := make([]string, 0, 2)
	for k := range groups {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	key1, key2 := keys[0], keys[1]

	// Scope guard: the integrand must be algebraic in x apart from the matched radical
	// occurrences of these two radicands (no sin(x), log(x), a third distinct sqrt/cbrt base, ...).
	if hasCallOfVarOutsideRadicandSet(expr, variable, map[string]bool{key1: true, key2: true}) {
		return "", false
	}

	// Try both t=(w1/w2)^(1/Q) orientations: swapping which radicand plays the "t" role inverts
	// t -> 1/t, which flips the sign of the net w2-exponent bookkeeping and can move the
	// genuinely-hard irreducible factor of the t-space denominator between the numerator and
	// denominator of the transformed rational function (mirrors the analogous dual-orientation
	// attempt in tryIntegrateAffineRadicalQuotientLCM). One orientation landing the hard factor
	// in the numerator needs no partial fractions at all, while the other may force an abstract
	// parametric root-sum; trying both maximizes the chance of a cleanly verifiable result without
	// weakening either the transform or the verification.
	if out, ok := tryIntegrateTwoLinearRadicandQuotientOriented(expr, variable, key1, key2, groups[key1], groups[key2]); ok {
		return out, true
	}
	return tryIntegrateTwoLinearRadicandQuotientOriented(expr, variable, key2, key1, groups[key2], groups[key1])
}

// tryIntegrateTwoLinearRadicandQuotientOriented performs the substitution t=(w1/w2)^(1/Q) for a
// FIXED assignment of key1 (the w1/"t" role) and key2 (the w2/back-substituted-factor role); see
// tryIntegrateTwoLinearRadicandQuotient for the caller that tries both assignments.
func tryIntegrateTwoLinearRadicandQuotientOriented(expr ast.Expr, variable, key1, key2 string, group1, group2 *linearRadicandGroup) (string, bool) {
	if expr == nil || variable == "" || group1 == nil || group2 == nil {
		return "", false
	}

	// Each radicand must be linear in x with x-free coefficients (β, δ ≠ 0), and itself
	// radical-free (no nested extensions).
	alphaStr, betaStr, ok1 := linearRadicandAffineCoeffs(group1.base, variable)
	if !ok1 {
		return "", false
	}
	gammaStr, deltaStr, ok2 := linearRadicandAffineCoeffs(group2.base, variable)
	if !ok2 {
		return "", false
	}

	q := lcmInt(group1.q, group2.q)
	tVar := freshVariableName("tQuot", expr)

	// Single-multiplicative-term structural walk: rewrites every matched w1/w2 occurrence
	// (w1 -> t^e, w2 -> 1) while accumulating the SIGNED total (in units of 1/q) of the w2 exponent
	// that must be reinstated globally. Declines if the integrand is not a single product/quotient
	// chain of x-rational factors and radical occurrences of exactly these two radicands.
	rewritten, totalUnits, rok := twoRadicandRewriteWalk(expr, variable, key1, key2, q, tVar, 1)
	if !rok || rewritten == nil {
		return "", false
	}
	if totalUnits%q != 0 {
		// The fractional exponents of this monomial do not sum to an integer: the transform is
		// not rational in t (this is the r+s ∉ ℤ family the separable-radical-sum candidate must
		// handle instead, or a genuinely non-elementary curve).
		return "", false
	}
	m := totalUnits / q

	// x = (α − γ·t^q)/(δ·t^q − β); w2 = Δ/(δ·t^q − β), Δ = α·δ − β·γ;
	// dx = −Δ·q·t^(q−1)/(δ·t^q − β)² dt.
	den := fmt.Sprintf("((%s)*%s^%d - (%s))", deltaStr, tVar, q, betaStr)
	xOfTStr := fmt.Sprintf("(((%s) - (%s)*%s^%d)/%s)", alphaStr, gammaStr, tVar, q, den)
	deltaNum := fmt.Sprintf("((%s)*(%s) - (%s)*(%s))", alphaStr, deltaStr, betaStr, gammaStr)
	var dxdtStr string
	if q-1 == 0 {
		dxdtStr = fmt.Sprintf("(-((%s)*(%s) - (%s)*(%s))*%d/(%s)^2)", alphaStr, deltaStr, betaStr, gammaStr, q, den)
	} else {
		dxdtStr = fmt.Sprintf("(-((%s)*(%s) - (%s)*(%s))*%d*%s^%d/(%s)^2)", alphaStr, deltaStr, betaStr, gammaStr, q, tVar, q-1, den)
	}

	xOfTAST, e1 := parser.Parse(xOfTStr)
	dxdtAST, e2 := parser.Parse(dxdtStr)
	if len(e1) > 0 || len(e2) > 0 || xOfTAST == nil || dxdtAST == nil {
		return "", false
	}

	withW2Factor := rewritten
	if m != 0 {
		// Build w2^m directly as a ratio of two positive-integer powers (deltaNum^|m| over den^|m|,
		// or vice versa for negative m). A previous core-normalization bug around raw
		// "(deltaNum/den)^m" chains is pinned by TestIntegrateString_NegativeFractionPowerChain;
		// this spelling is still preferred because it keeps the transformed rational function
		// smaller before the explicit FieldBuilder canonicalization below.
		var w2FactorStr string
		if m > 0 {
			w2FactorStr = fmt.Sprintf("((%s)^%d)/((%s)^%d)", deltaNum, m, den, m)
		} else {
			absM := -m
			w2FactorStr = fmt.Sprintf("((%s)^%d)/((%s)^%d)", den, absM, deltaNum, absM)
		}
		w2FactorAST, eErr := parser.Parse(w2FactorStr)
		if len(eErr) > 0 || w2FactorAST == nil {
			return "", false
		}
		withW2Factor = mulExpr(rewritten, w2FactorAST)
	}

	sub := substituteSymbolAST(withW2Factor, variable, xOfTAST)
	transformed := mulExpr(sub, dxdtAST)

	// Canonicalize through the FieldBuilder before handing the string to IntegrateString, rather
	// than passing the raw un-reduced Mul/Div chain (rewriteNeutralElements only strips *1/+0/^1,
	// it does not combine repeated same-base factors). This is a compactness/performance step, not
	// a correctness crutch: the previously unsafe raw chain is covered by the wstt regression.
	transformedStr := formatExpr(rewriteNeutralElements(transformed))
	if canonBuilder := NewFieldBuilder(tVar); canonBuilder != nil {
		if rf, cErr := canonBuilder.BuildNormalized(transformed); cErr == nil && rf != nil {
			if canonStr := strings.TrimSpace(rf.String()); canonStr != "" {
				transformedStr = canonStr
			}
		}
	}
	if strings.TrimSpace(transformedStr) == "" {
		return "", false
	}

	antiT, err := integrateStringSentinel(transformedStr, tVar)
	if err != nil || antiT == "" || strings.Contains(antiT, "Non-elementary") {
		return "", false
	}

	// Use the instantiation-first guarded verifier: transformedStr/antiT are a t-space rational/log
	// pair that may still carry free parameters from the original radicands, and the direct
	// symbolic differentiation check can spin in multivariate GCD over that parameter field
	// (see shouldSkipParametricHighDegreeLogPartTraceVerification in
	// integrate_string_verification_guard.go for the matching in-core symptom). This handler
	// routinely produces genuinely-complex splitting-field candidates too (quarter-power quotients
	// with n=4k+/-1, e.g. the RUBI run 8 hang case below), so verifySymbolicCandidateGuarded checks
	// the complex-splitting-field/symbolic-radical fast-skip guards FIRST — instantiating the free
	// parameters does not remove an embedded sqrt(-1)/(-1)^(1/4) structure, so skipping those guards
	// and calling parameter instantiation unconditionally first would trade the multivariate-GCD
	// spin for an equally-bad spin in the instantiated tuple's own differentiation check — and only
	// then tries exact parameter instantiation, falling back to the guarded direct symbolic check
	// when instantiation is inconclusive.
	ver := verifySymbolicCandidateGuarded(transformedStr, antiT, tVar)
	if !ver.AcceptsUnskipped() {
		return "", false
	}

	w1Str := formatExpr(group1.base)
	w2Str := formatExpr(group2.base)
	var tBack string
	if q == 2 {
		tBack = fmt.Sprintf("sqrt((%s)/(%s))", w1Str, w2Str)
	} else {
		tBack = fmt.Sprintf("((%s)/(%s))^(1/%d)", w1Str, w2Str, q)
	}

	// Prefer an AST-level back-substitution: antiT routinely contains tVar raised to several
	// different INTEGER powers (e.g. tVar^8, tVar^4, tVar^1 from the exponent bookkeeping above),
	// and naively substituting tVar -> tBack = (w1/w2)^(1/q) leaves ((w1/w2)^(1/q))^8 etc.
	// unsimplified. That nested form is an exact identity, but it defeats the secondary exact
	// differentiation/parameter-instantiation verifiers (they do not recognize that
	// ((w1/w2)^(1/q))^(k*q) is RATIONAL — no radical at all) and reports a false failure even
	// though the candidate is correct. Combining nested rational powers first (mirroring
	// tryIntegrateAffineRadicalQuotientLCM's own back-substitution) collapses those to integer
	// powers of (w1/w2) directly, leaving only the genuinely fractional residual power.
	var out string
	if antiAST, aErrs := parser.Parse(antiT); len(aErrs) == 0 && antiAST != nil {
		if tBackAST, tErrs := parser.Parse(tBack); len(tErrs) == 0 && tBackAST != nil {
			antiX := substituteSymbolAST(antiAST, tVar, tBackAST)
			antiX = rewriteNestedRationalPowers(antiX)
			antiX = rewriteSameBaseRationalPowerProducts(antiX)
			antiX = rewriteHalfPowersToSqrtAST(antiX)
			antiX = rewriteThirdPowersToCbrtAST(antiX)
			out = formatExpr(rewriteNeutralElements(antiX))
		}
	}
	if strings.TrimSpace(out) == "" {
		// Fall back to the string-level substitution for exact display forms the parser cannot
		// round-trip (e.g. root-sum notation).
		subOut, subOK := substituteFreshPrimitiveVariable(antiT, tVar, tBack)
		if !subOK || strings.TrimSpace(subOut) == "" {
			return "", false
		}
		out = subOut
		// Tidy *1/+0/^1 artifacts introduced by the string-built substitution.
		if oAST, oErrs := parser.Parse(out); len(oErrs) == 0 && oAST != nil {
			if s := formatExpr(rewriteNeutralElements(oAST)); strings.TrimSpace(s) != "" {
				out = s
			}
		}
	}

	// Final x-space safety net (skipped when the integrand carries a literal imaginary unit — see
	// below). The t-space identity above is an exact symbolic proof, and the chain rule plus the
	// exact mutual-inverse identity x(t(x))=x make F(t(x)) an exact antiderivative in x by
	// construction; this extra check catches any residual back-substitution mistake beyond what
	// the t-space proof covers.
	//
	// RUBI's parametric quarter-power family (e.g. (a-i*a*x)^(5/4)/(a+i*a*x)^(9/4)) spells "i" as
	// the literal imaginary unit (this parser has no "i"-as-plain-symbol mode: bare "i" always
	// parses to ast.ComplexLiteral, independent of any --params list). Direct complex128
	// evaluation (principal branch, matching cmplx.Pow) confirms the substitution above is
	// correct for these cases, but both x-space checkers have gaps unrelated to that correctness:
	// verifyAntiderivativeNumeric's evaluator does not support ast.ComplexLiteral at all (hard
	// "unsupported expression type" error on every sample), and VerifyByDifferentiation's exact
	// engine reports a false mismatch for fractional powers of a complex quotient (a pre-existing
	// complex-branch subtlety in the exact core, orthogonal to this substitution). Forcing the
	// x-space check for those integrands would discard verified-correct candidates, so for that
	// family this handler falls back to trusting the t-space proof alone, exactly like
	// tryIntegrateLinearRadicandRationalize already does.
	if !exprContainsComplexLiteral(expr) {
		origStr := formatExpr(expr)
		paramSet := map[string]bool{}
		collectFreeSymbols(expr, paramSet)
		delete(paramSet, variable)
		delete(paramSet, "pi")
		delete(paramSet, "e")
		params := make([]string, 0, len(paramSet))
		for p := range paramSet {
			params = append(params, p)
		}

		verified := false
		// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
		if ver, applicable := verifyByParameterInstantiation(origStr, out, variable); applicable && ver.AcceptsUncertified() {
			verified = true
		}
		if !verified && verifyAntiderivativeNumeric(origStr, out, variable, params) {
			verified = true
		}
		if !verified {
			return "", false
		}
	}

	return out, true
}

// exprContainsComplexLiteral reports whether expr contains a literal imaginary-unit/complex
// constant anywhere (parsed from a bare "i" or an explicit imaginary numeral).
func exprContainsComplexLiteral(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		return true
	case *ast.UnaryExpr:
		return exprContainsComplexLiteral(n.Expr)
	case *ast.BinaryExpr:
		return exprContainsComplexLiteral(n.Left) || exprContainsComplexLiteral(n.Right)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if exprContainsComplexLiteral(a) {
				return true
			}
		}
	}
	return false
}

// linearRadicandAffineCoeffs verifies that base is linear in variable with x-free coefficients
// (α + β·x, β ≠ 0) and itself radical-free (no nested extensions), returning the coefficient
// strings (αStr, βStr) on success. Mirrors the FieldBuilder + quadraticCoeffStrings validation in
// tryIntegrateLinearRadicandRationalize.
func linearRadicandAffineCoeffs(base ast.Expr, variable string) (alphaStr, betaStr string, ok bool) {
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(base)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 0 {
		return "", "", false
	}
	if rf.Den == nil || !rf.Den.IsConstant() || rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
		return "", "", false
	}
	denInv := new(big.Rat).Inv(new(big.Rat).Set(rf.Den.Const))
	gPoly := rf.Num.Mul(NewPolyConst(denInv))

	deg2Str, betaOut, alphaOut, ok2 := quadraticCoeffStrings(gPoly, variable)
	if !ok2 || deg2Str != "0" || betaOut == "0" {
		return "", "", false
	}
	return alphaOut, betaOut, true
}

// hasCallOfVarOutsideRadicandSet reports whether expr applies any function to a sub-expression
// depending on variable OTHER than a matched sqrt/cbrt occurrence of one of the radicands this
// handler targets (formatted keys in radicandKeys) — i.e. the integrand is not purely algebraic in
// x apart from the two radical towers. Mirrors hasNonMatchingRadicalCallOfVar, generalized to a set
// of whitelisted radicand keys.
func hasCallOfVarOutsideRadicandSet(e ast.Expr, variable string, radicandKeys map[string]bool) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil {
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			if (name == "sqrt" || name == "cbrt") && len(n.Args) == 1 && radicandKeys[formatExpr(n.Args[0])] {
				return false
			}
		}
		for _, a := range n.Args {
			if containsVariable(a, variable) {
				return true
			}
		}
		for _, a := range n.Args {
			if hasCallOfVarOutsideRadicandSet(a, variable, radicandKeys) {
				return true
			}
		}
		return false
	case *ast.UnaryExpr:
		return hasCallOfVarOutsideRadicandSet(n.Expr, variable, radicandKeys)
	case *ast.BinaryExpr:
		return hasCallOfVarOutsideRadicandSet(n.Left, variable, radicandKeys) || hasCallOfVarOutsideRadicandSet(n.Right, variable, radicandKeys)
	}
	return false
}

// exprContainsRadicandKey reports whether expr contains, anywhere in its tree, a matched linear
// radicand occurrence whose formatted base equals key1 or key2.
func exprContainsRadicandKey(e ast.Expr, variable, key1, key2 string) bool {
	if e == nil {
		return false
	}
	if base, _, _, ok := linearRadicandOccurrenceFraction(e, variable); ok {
		k := formatExpr(base)
		if k == key1 || k == key2 {
			return true
		}
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		for _, a := range n.Args {
			if exprContainsRadicandKey(a, variable, key1, key2) {
				return true
			}
		}
		return false
	case *ast.BinaryExpr:
		return exprContainsRadicandKey(n.Left, variable, key1, key2) || exprContainsRadicandKey(n.Right, variable, key1, key2)
	case *ast.UnaryExpr:
		return exprContainsRadicandKey(n.Expr, variable, key1, key2)
	}
	return false
}

// twoRadicandRewriteWalk validates that node's structure (relative to the two grouped radicand
// keys) is limited to Mul/Div/UnaryPlus/UnaryMinus around matched radical occurrences and
// x-rational factors free of both radicands, and simultaneously rewrites each matched occurrence:
//
//	w1^(p/occQ) -> t^(p*q/occQ)   (an exact integer power of the fresh symbol tVar)
//	w2^(p/occQ) -> 1
//
// while threading a signed exponent accumulator in units of 1/q (negated under a Div's right
// child, since a/b = a·b^(−1)); the accumulator's final value divided by q is the integer power of
// w2 (possibly negative) that the caller must reinstate as a single global factor. Declines
// (ok=false) on Add/Sub containing either radicand, a radical occurrence sitting under an outer
// integer power, or any other structure that would make the transform non-rational in t.
func twoRadicandRewriteWalk(node ast.Expr, variable, key1, key2 string, q int, tVar string, sign int) (ast.Expr, int, bool) {
	if node == nil {
		return nil, 0, false
	}
	if base, p, occQ, ok := linearRadicandOccurrenceFraction(node, variable); ok {
		key := formatExpr(base)
		if occQ == 0 || q%occQ != 0 {
			return nil, 0, false
		}
		e := p * (q / occQ)
		switch key {
		case key1:
			return constantRadicalPowerNode(tVar, e), sign * e, true
		case key2:
			return ast.NewNumberLiteral(bigRatFromInt(1)), sign * e, true
		default:
			// A third distinct radicand should already have been excluded by the len(groups)==2
			// gate in the caller; decline defensively rather than mis-transform.
			return nil, 0, false
		}
	}

	if !exprContainsRadicandKey(node, variable, key1, key2) {
		// An x-rational factor (or a constant): left untouched here; x itself is substituted by
		// the caller after this walk completes.
		return node, 0, true
	}

	switch n := node.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			l, cl, okL := twoRadicandRewriteWalk(n.Left, variable, key1, key2, q, tVar, sign)
			if !okL {
				return nil, 0, false
			}
			r, cr, okR := twoRadicandRewriteWalk(n.Right, variable, key1, key2, q, tVar, sign)
			if !okR {
				return nil, 0, false
			}
			return &ast.BinaryExpr{Op: ast.BinaryMul, Left: l, Right: r}, cl + cr, true
		case ast.BinaryDiv:
			l, cl, okL := twoRadicandRewriteWalk(n.Left, variable, key1, key2, q, tVar, sign)
			if !okL {
				return nil, 0, false
			}
			r, cr, okR := twoRadicandRewriteWalk(n.Right, variable, key1, key2, q, tVar, -sign)
			if !okR {
				return nil, 0, false
			}
			return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: l, Right: r}, cl + cr, true
		default:
			// Add/Sub of terms containing a radicand, or a radical occurrence under an outer
			// integer Pow: outside the single-multiplicative-term scope this handler targets.
			return nil, 0, false
		}
	case *ast.UnaryExpr:
		inner, c, okI := twoRadicandRewriteWalk(n.Expr, variable, key1, key2, q, tVar, sign)
		if !okI {
			return nil, 0, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, c, true
	default:
		return nil, 0, false
	}
}
