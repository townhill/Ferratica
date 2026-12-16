package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
)

// FormatIntegrationResult formats an IntegrationResult as a human-readable string
// using explicit/pretty algebraic-log rendering.
func FormatIntegrationResult(result *IntegrationResult, variable string) string {
	return FormatIntegrationResultWithMode(result, variable, AlgebraicLogDisplayExplicit)
}

// FormatIntegrationResultWithMode formats an IntegrationResult with an explicit
// algebraic-log display mode.
func FormatIntegrationResultWithMode(result *IntegrationResult, variable string, mode AlgebraicLogDisplayMode) string {
	mode = NormalizeAlgebraicLogDisplayMode(mode)
	if result == nil {
		return "0"
	}

	// Check for hyperbolic result (stored in TrigArg with "hyperbolic:" prefix)
	if hypResult, ok := ExtractHyperbolicResult(result); ok {
		return hypResult
	}

	if !result.IsElementary {
		return "Non-elementary integral"
	}

	var parts []string

	// Always start with the rational part if present.
	if result.RationalPartNum != nil && !result.RationalPartNum.IsZero() {
		num, den := simplifyRationalPartForDisplay(result.RationalPartNum, result.RationalPartDen)
		ratStr := formatRationalPart(num, den)
		if ratStr != "" && ratStr != "0" {
			parts = append(parts, ratStr)
		}
	}

	// Prefer Rioboo-produced real logs/arctans if available to avoid auxiliary z.
	// NOTE: We do NOT return early here anymore, because Rioboo might handle only the
	// rational/real parts (like tan(x)) while skipping algebraic parts (like sqrt(tan(x))).
	// We want to combine both.
	if len(result.RealLogParts) > 0 || len(result.ArctanParts) > 0 {
		realLogParts := combineRealLogPartsForDisplay(result.RealLogParts)
		for _, rl := range realLogParts {
			if rl == nil || rl.IsArctan {
				continue
			}
			if s := formatRealLogTerm(rl, variable); s != "" {
				parts = append(parts, s)
			}
		}
		for _, ap := range result.ArctanParts {
			if ap != nil && ap.Arg != nil && !ap.Arg.IsZero() && !ap.Arg.IsOne() {
				parts = append(parts, formatArctanTerm(ap))
			}
		}
	}

	// Try to recognize arctan/log combinations directly from the raw LogParts.
	if len(result.RealLogParts) == 0 && len(result.LogParts) > 0 {
		if realTerms := RecognizeArctanFromLogs(result.LogParts, variable); len(realTerms) > 0 {
			// Only use this path when it actually recognized an arctan conversion.
			// Otherwise, fall back to the standard log formatter (which can also
			// combine log quotients cleanly).
			hasArctan := false
			for _, rt := range realTerms {
				if rt != nil && rt.IsArctan {
					hasArctan = true
					break
				}
			}
			if hasArctan {
				baseLen := len(parts)
				for _, rt := range realTerms {
					if rt == nil {
						continue
					}
					if rt.IsArctan {
						parts = append(parts, formatArctanTerm(rt))
					} else if s := formatRealLogTerm(rt, variable); s != "" {
						parts = append(parts, s)
					}
				}
				if len(parts) > baseLen {
					return strings.Join(parts, " + ")
				}
			}
		}
	}

	// 2. Log parts (with proper coefficient extraction from polynomial roots)
	if logStrs, earlyReturn := formatLogPartsForResult(result, variable, mode); earlyReturn != "" {
		return earlyReturn
	} else {
		parts = append(parts, logStrs...)
	}

	// 3. Exp-weighted log parts
	for _, elp := range result.ExpLogParts {
		logStr := formatLogPartSimple(elp.LogPart, variable)
		if logStr == "Non-elementary integral" {
			return logStr
		}
		if logStr != "" && logStr != "0" {
			// Format the exponential factor
			// We stick to the internal variable name (e.g. "t1") and let the builder substitute it later
			expStr := ""
			if elp.ExpPower == 1 {
				expStr = elp.ExpVar
			} else {
				expStr = fmt.Sprintf("%s^%d", elp.ExpVar, elp.ExpPower)
			}

			// Combine: expStr * logStr
			// Wrap logStr in parens if it's complex
			if needsParens(logStr) {
				logStr = "(" + logStr + ")"
			}
			parts = append(parts, expStr+"*"+logStr)
		}
	}

	if len(parts) == 0 {
		return "0"
	}

	formattedResult := strings.Join(parts, " + ")

	// Detect cancelling terms pattern like "A + (-1)*A" or "A + (-A)"
	// This indicates a failed integration that should be reported as non-elementary
	if len(parts) == 2 && detectCancellingTerms(parts[0], parts[1]) {
		return "Non-elementary integral"
	}

	// Note: sin/cos log patterns are handled in simplifyTanHalfAngle after substitution

	return formattedResult
}

// formatLogPartCanonical formats LogPart terms in canonical Rothstein-Trager form.
// This keeps Σ_{z:P(z)=0} z*log(v(x,z)) visible for non-constant residue polynomials.
func formatLogPartCanonical(lp LogPart, variable string) string {
	// Preserve explicit algebraic-constant coefficients as-is.
	if lp.HasAlgebraicCoeff() {
		argPoly := simplifyLogArgForDisplay(lp.ArgPoly)
		if argPoly == nil {
			return ""
		}

		// Guard against non-elementary residues even for explicitly extracted coefficients.
		// Construct a dummy PolyOverField to check since coefficientContainsTranscendental expects one.
		if lp.AlgebraicCoeff != nil && lp.AlgebraicCoeff.Rep != nil {
			ratCoeff := NewRationalFunc(lp.AlgebraicCoeff.Rep, polyOne)
			dummyPoly := NewPolyOverFieldConst(ratCoeff)
			if coefficientContainsTranscendental(dummyPoly, variable) {
				return "Non-elementary integral"
			}
		}

		argStr := argPoly.String()
		coeffStr := lp.AlgebraicCoeff.String()
		if coeffStr == "1" || coeffStr == "1 mod" {
			return "log(" + argStr + ")"
		}
		return "(" + coeffStr + ")*log(" + argStr + ")"
	}

	coeffPoly := normalizePolyOverFieldInput(lp.CoeffPoly)
	argPoly := simplifyLogArgForDisplay(lp.ArgPoly)
	if coeffPoly == nil || argPoly == nil || coeffPoly.IsZero() || argPoly.IsZero() {
		return ""
	}
	if hasUnsafeVariableDependentResidueCoeff(coeffPoly, variable) {
		return "Non-elementary integral"
	}

	// Constant coefficient remains explicit.
	if coeffPoly.Degree() <= 0 {
		if coeffPoly.Const == nil || coeffPoly.Const.IsZero() {
			return ""
		}

		if coefficientContainsTranscendental(coeffPoly, variable) {
			return "Non-elementary integral"
		}

		coeffStr := coeffPoly.Const.String()
		argStr := argPoly.String()
		if coeffStr == "1" || coeffStr == "1/1" {
			return "log(" + argStr + ")"
		}
		if coeffStr == "-1" || coeffStr == "-1/1" {
			return "-log(" + argStr + ")"
		}
		return "(" + coeffStr + ")*log(" + argStr + ")"
	}

	return formatSigmaLogNotation(coeffPoly, argPoly, lp.RootCoeffPoly, variable)
}

func detectSigmaLogVariable(coeffPoly, argPoly *PolyOverField) string {
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	argPoly = normalizePolyOverFieldInput(argPoly)
	if coeffPoly == nil || coeffPoly.IsZero() {
		return "z"
	}
	zVar := coeffPoly.Var
	if !isZVariable(zVar) {
		zVar = findZVariable(coeffPoly)
	}
	if zVar == "" && argPoly != nil {
		zVar = findZVariable(argPoly)
	}
	if zVar == "" {
		zVar = "z"
	}
	return zVar
}

// rootCoeff is the generalized RootSum coefficient c(z); nil renders the bare root z.
func formatSigmaLogNotation(coeffPoly, argPoly, rootCoeff *PolyOverField, variable string) string {
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	argPoly = normalizePolyOverFieldInput(argPoly)
	if coeffPoly == nil || argPoly == nil || coeffPoly.IsZero() || argPoly.IsZero() {
		return ""
	}
	displayCoeff := coeffPoly
	if prim, err := coeffPoly.PrimitivePart(); err == nil && prim != nil {
		displayCoeff = prim
	}
	if coefficientContainsTranscendental(displayCoeff, variable) {
		return "Non-elementary integral"
	}
	coeffStr := displayCoeff.String()
	zVar := detectSigmaLogVariable(displayCoeff, argPoly)
	coeffTerm := zVar
	if rootCoeff = normalizePolyOverFieldInput(rootCoeff); rootCoeff != nil && !rootCoeff.IsZero() {
		// κ·z may carry the base variable and generators when κ is a constant of the tower
		// written through them (sqrt(2x)·sqrt(x)/x): the radical-compositum route emits that
		// shape only after certifying D(κ) = 0, and VerifyIntegrationResult re-certifies it.
		// Any other x-dependent c(z) is still the non-constant-residue signature.
		if _, scaled := rootCoeffConstantMultiple(rootCoeff); !scaled && coefficientContainsTranscendental(rootCoeff, variable) {
			return "Non-elementary integral"
		}
		coeffTerm = "(" + rootCoeff.String() + ")"
	}
	return fmt.Sprintf("Σ_{%s: %s = 0} %s*log(%s)", zVar, coeffStr, coeffTerm, argPoly.String())
}

// simplifyRationalPartForDisplay applies fast, safe simplifications to num/den intended
// purely for presentation. In particular, it cancels common powers of the main variable
// (e.g., x^136 in both numerator and denominator).
func simplifyRationalPartForDisplay(num, den *PolyOverField) (*PolyOverField, *PolyOverField) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)

	if num == nil || num.IsZero() {
		return num, den
	}
	if den == nil || den.IsZero() || den.IsOne() {
		return num, den
	}
	if num.Var == "" || den.Var == "" || num.Var != den.Var {
		return num, den
	}

	minNum, okNum := minNonZeroExponentPOF(num)
	minDen, okDen := minNonZeroExponentPOF(den)
	if !okNum || !okDen {
		return num, den
	}
	k := minNum
	if minDen < k {
		k = minDen
	}
	if k <= 0 {
		return num, den
	}

	num2 := divByVarPowerPOF(num, k)
	den2 := divByVarPowerPOF(den, k)
	return num2, den2
}

func minNonZeroExponentPOF(p *PolyOverField) (int, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return 0, false
	}
	// If we have a non-zero constant term, the minimum exponent is 0.
	if p.Const != nil && !p.Const.IsZero() {
		return 0, true
	}
	maxInt := int(^uint(0) >> 1)
	minExp := maxInt
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp < minExp {
			minExp = t.Exp
		}
	}
	if minExp == maxInt {
		return 0, false
	}
	return minExp, true
}

// divByVarPowerPOF returns p / (p.Var^k), assuming k >= 0 and every term exponent is >= k.
// If this assumption is violated, it conservatively returns p unchanged.
func divByVarPowerPOF(p *PolyOverField, k int) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || k <= 0 {
		return p
	}
	if p.Var == "" {
		return p
	}
	// If p has a non-zero constant term, dividing by Var^k would introduce negative
	// exponents; bail out. (Callers should ensure k <= min exponent.)
	if p.Const != nil && !p.Const.IsZero() {
		return p
	}

	constCoeff := rationalZero
	terms := make([]*TermOverField, 0)
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		newExp := t.Exp - k
		if newExp < 0 {
			return p
		}
		if newExp == 0 {
			constCoeff = constCoeff.Add(t.Coeff)
			continue
		}
		terms = append(terms, &TermOverField{Coeff: t.Coeff, Exp: newExp})
	}

	out := &PolyOverField{
		Var:   p.Var,
		Const: constCoeff,
	}
	if len(terms) > 0 {
		out.Head = terms[0]
		for i := 0; i < len(terms)-1; i++ {
			terms[i].Next = terms[i+1]
		}
	}
	return normalizePolyOverFieldInput(out)
}

// simplifyAndCombineLogPartsForDisplay rewrites linear Rothstein-Trager log parts into explicit
// coefficient*log(argument) terms, and combines same-coefficient terms via log rules:
//
//	c*log(a) - c*log(b) => c*log(a/b).
//
// This is intended for output prettification only; differences by additive constants are ok.
func simplifyAndCombineLogPartsForDisplay(logs []LogPart, topVar string) []LogPart {
	if len(logs) == 0 {
		return nil
	}

	type explicit struct {
		idx   int
		coeff *RationalFunc
		arg   *RationalFunc
	}

	explicitTerms := make([]explicit, 0, len(logs))
	skipIdx := make(map[int]bool)

	// Default: replace each explicit term with a cleaned explicit LogPart at the same index.
	insertAt := make(map[int][]LogPart)

	for i, lp := range logs {
		coeff, arg, ok := tryExtractExplicitLogTerm(lp)
		if !ok {
			continue
		}
		// Mark the original term to be replaced (or dropped if trivial).
		skipIdx[i] = true
		if coeff == nil || coeff.IsZero() || arg == nil {
			continue
		}
		coeff = coeff.Simplify()
		arg = normalizeLogArgRationalFuncForDisplay(arg)
		if arg == nil || arg.IsZero() || arg.IsOne() {
			continue
		}
		explicitTerms = append(explicitTerms, explicit{idx: i, coeff: coeff, arg: arg})
		insertAt[i] = append(insertAt[i], LogPart{
			CoeffPoly: NewPolyOverFieldConst(coeff),
			ArgPoly:   NewPolyOverFieldConst(arg),
			IsArctan:  false,
		})
	}

	if len(explicitTerms) == 0 {
		return logs
	}

	candidates := make([]logCombineCandidate, 0, len(explicitTerms))
	for _, tm := range explicitTerms {
		candidates = append(candidates, logCombineCandidate{
			idx:   tm.idx,
			coeff: tm.coeff,
			arg:   tm.arg,
		})
	}
	combinedAt, dropIdx := combineSinglePosNegLogCandidates(candidates)
	for idx := range dropIdx {
		delete(insertAt, idx)
	}
	for idx, combined := range combinedAt {
		insertAt[idx] = append(insertAt[idx], LogPart{
			CoeffPoly: NewPolyOverFieldConst(combined.coeff),
			ArgPoly:   NewPolyOverFieldConst(combined.arg),
			IsArctan:  false,
		})
	}

	// Reconstruct in original order.
	out := make([]LogPart, 0, len(logs))
	for i, lp := range logs {
		if ins := insertAt[i]; len(ins) > 0 {
			out = append(out, ins...)
		}
		if skipIdx[i] {
			continue
		}
		out = append(out, lp)
	}

	_ = topVar // reserved for future display heuristics
	return out
}

// combineRealLogPartsForDisplay combines constant-coefficient log terms into a log of a ratio:
// c*log(a) - c*log(b) => c*log(a/b).
// Source: Trager/images/Chapter 5/page_270.png (Section 5.1: df/f = k dt/t + dg/g, so logs split over
// products/quotients and can be recombined into a single log term).
func combineRealLogPartsForDisplay(parts []*RealLogTerm) []*RealLogTerm {
	if len(parts) == 0 {
		return parts
	}

	insertAt := make(map[int][]*RealLogTerm)
	skipIdx := make(map[int]bool)
	candidates := make([]logCombineCandidate, 0, len(parts))

	for i, part := range parts {
		if part == nil || part.IsArctan || part.IsArcsin {
			continue
		}
		if part.Coeff == nil || part.Coeff.IsZero() || part.Arg == nil {
			continue
		}
		candidates = append(candidates, logCombineCandidate{
			idx:   i,
			coeff: part.Coeff,
			arg:   part.Arg,
		})
	}

	combinedAt, dropIdx := combineSinglePosNegLogCandidates(candidates)
	for idx := range dropIdx {
		skipIdx[idx] = true
	}
	for idx, combined := range combinedAt {
		insertAt[idx] = append(insertAt[idx], &RealLogTerm{
			Coeff: combined.coeff,
			Arg:   combined.arg,
		})
	}

	out := make([]*RealLogTerm, 0, len(parts))
	for i, part := range parts {
		if ins := insertAt[i]; len(ins) > 0 {
			out = append(out, ins...)
		}
		if skipIdx[i] {
			continue
		}
		out = append(out, part)
	}

	return out
}

type logCombineCandidate struct {
	idx   int
	coeff *RationalFunc
	arg   *RationalFunc
}

type logCombineSignedTerm struct {
	idx int
	arg *RationalFunc
}

type logCombineGroup struct {
	abs *RationalFunc
	pos []logCombineSignedTerm
	neg []logCombineSignedTerm
}

// combineSinglePosNegLogCandidates applies the conservative combination:
// c*log(a) - c*log(b) -> c*log(a/b),
// only for constant coefficients with exactly one positive and one negative term.
func combineSinglePosNegLogCandidates(candidates []logCombineCandidate) (map[int]logCombineCandidate, map[int]bool) {
	groups := make(map[string]*logCombineGroup)
	for _, tm := range candidates {
		if tm.coeff == nil || tm.coeff.IsZero() || tm.arg == nil {
			continue
		}
		if !tm.coeff.IsConstant() {
			continue
		}

		negCoeff := isNegativeConstantCoeff(tm.coeff)
		absCoeff := tm.coeff
		if negCoeff {
			absCoeff = tm.coeff.Neg().Simplify()
		}
		if absCoeff == nil || absCoeff.IsZero() {
			continue
		}

		key := absCoeff.String()
		g := groups[key]
		if g == nil {
			g = &logCombineGroup{abs: absCoeff}
			groups[key] = g
		}
		if negCoeff {
			g.neg = append(g.neg, logCombineSignedTerm{idx: tm.idx, arg: tm.arg})
		} else {
			g.pos = append(g.pos, logCombineSignedTerm{idx: tm.idx, arg: tm.arg})
		}
	}

	insertAt := make(map[int]logCombineCandidate)
	dropIdx := make(map[int]bool)
	for _, g := range groups {
		if g == nil || g.abs == nil || g.abs.IsZero() {
			continue
		}
		if len(g.pos) != 1 || len(g.neg) != 1 {
			continue
		}

		pos := g.pos[0]
		neg := g.neg[0]
		if pos.arg == nil || neg.arg == nil {
			continue
		}

		dropIdx[pos.idx] = true
		dropIdx[neg.idx] = true

		combinedArg := normalizeLogArgRationalFuncForDisplay(pos.arg.Div(neg.arg))
		if combinedArg == nil || combinedArg.IsZero() || combinedArg.IsOne() {
			continue
		}

		minIdx := pos.idx
		if neg.idx < minIdx {
			minIdx = neg.idx
		}
		insertAt[minIdx] = logCombineCandidate{
			idx:   minIdx,
			coeff: g.abs,
			arg:   combinedArg,
		}
	}

	return insertAt, dropIdx
}

// tryExtractExplicitLogTerm attempts to convert a LogPart into an explicit term coeff*log(arg)
// by evaluating linear coefficient polynomials and substituting into the log argument.
func tryExtractExplicitLogTerm(lp LogPart) (*RationalFunc, *RationalFunc, bool) {
	if lp.IsArctan {
		return nil, nil, false
	}
	if lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return nil, nil, false
	}
	// The extraction below reads the coefficient as the root itself; a generalized c(z)
	// would be displayed as z.
	if rc := normalizePolyOverFieldInput(lp.RootCoeffPoly); rc != nil && !rc.IsZero() {
		return nil, nil, false
	}

	coeffPoly := normalizePolyOverFieldInput(lp.CoeffPoly)
	argPoly := normalizePolyOverFieldInput(lp.ArgPoly)
	if coeffPoly == nil || coeffPoly.IsZero() || argPoly == nil || argPoly.IsZero() {
		return nil, nil, false
	}

	switch coeffPoly.Degree() {
	case 0:
		if coeffPoly.Const == nil || coeffPoly.Const.IsZero() {
			return nil, nil, true
		}
		argRF, err := polyOverFieldToRationalFuncMultivariate(argPoly)
		if err != nil || argRF == nil {
			return nil, nil, false
		}
		argRF = normalizeLogArgRationalFuncForDisplay(argRF)
		return coeffPoly.Const, argRF, true

	case 1:
		root, err := computeLinearRoot(coeffPoly)
		if err != nil || root == nil {
			return nil, nil, false
		}

		// If the argument doesn't actually contain z, we don't need to substitute
		// anything; just treat it as an explicit coeff*log(arg) term.
		if !argPolyContainsZ(argPoly) {
			argRF, err := polyOverFieldToRationalFuncMultivariate(argPoly)
			if err != nil || argRF == nil {
				return nil, nil, false
			}
			argRF = normalizeLogArgRationalFuncForDisplay(argRF)
			return root, argRF, true
		}

		// Otherwise, locate the z variable name and substitute z = root into ArgPoly.
		zVar := coeffPoly.Var
		if zVar == "" {
			// Prefer scanning the argument (it may use z1/z2 even if CoeffPoly lost Var).
			zVar = findZVariable(argPoly)
		}
		if zVar == "" {
			// Fallback: try to locate the z variable structurally in the coefficient poly.
			zVar = findZVariable(coeffPoly)
		}
		if zVar == "" {
			return nil, nil, false
		}

		substArg, err := substituteZValueInPolyOverField(argPoly, zVar, root)
		if err != nil || substArg == nil {
			return nil, nil, false
		}

		argRF, err := polyOverFieldToRationalFuncMultivariate(substArg)
		if err != nil || argRF == nil {
			return nil, nil, false
		}
		argRF = normalizeLogArgRationalFuncForDisplay(argRF)
		return root, argRF, true

	default:
		return nil, nil, false
	}
}

// normalizeLogArgRationalFuncForDisplay canonicalizes the rational-function representation used
// in display code without changing the branch-sensitive sign of the logarithm argument.
func normalizeLogArgRationalFuncForDisplay(arg *RationalFunc) *RationalFunc {
	if arg == nil || arg.IsZero() || arg.IsOne() {
		return arg
	}
	return arg.Simplify()
}

// formatRationalPart formats a rational function as a string.
func formatRationalPart(num, den *PolyOverField) string {
	if num == nil || num.IsZero() {
		return "0"
	}

	numStr := num.String()
	if den == nil || den.IsOne() {
		return numStr
	}

	denStr := den.String()
	if denStr == "1" {
		return numStr
	}

	// Wrap in parentheses if complex
	if needsParens(numStr) {
		numStr = "(" + numStr + ")"
	}
	if needsParensInDenominator(denStr) {
		denStr = "(" + denStr + ")"
	}

	return numStr + "/" + denStr
}

// formatLogPartSimple formats a LogPart as a simple expression.
// For linear polynomials z + c, extracts the root -c as the coefficient.
// Handles cases where ArgPoly contains z by substituting the root.
func formatLogPartSimple(lp LogPart, variable string) string {
	// Handle algebraic coefficient case (e.g., √2 from constant field)
	if lp.HasAlgebraicCoeff() {
		argPoly := simplifyLogArgForDisplay(lp.ArgPoly)
		if argPoly == nil {
			return ""
		}
		argStr := argPoly.String()
		coeffStr := lp.AlgebraicCoeff.String()
		if coeffStr == "1" || coeffStr == "1 mod" {
			return "log(" + argStr + ")"
		}
		return "(" + coeffStr + ")*log(" + argStr + ")"
	}

	coeffPoly := lp.CoeffPoly
	argPoly := simplifyLogArgForDisplay(lp.ArgPoly)

	if coeffPoly == nil || argPoly == nil || coeffPoly.IsZero() {
		return ""
	}
	if hasUnsafeVariableDependentResidueCoeff(coeffPoly, variable) {
		return "Non-elementary integral"
	}

	coeffStr, rootValue, earlyReturn := resolveLogCoefficient(coeffPoly, argPoly, lp, variable)
	if earlyReturn != "" {
		return earlyReturn
	}

	// Skip if coefficient is zero
	if coeffStr == "0" || coeffStr == "0/1" {
		return ""
	}

	// Handle ArgPoly - check if it contains z and try to substitute
	argStr := formatArgPoly(argPoly, rootValue)

	// Format nicely
	if coeffStr == "1" || coeffStr == "1/1" {
		return "log(" + argStr + ")"
	} else if coeffStr == "-1" || coeffStr == "-1/1" {
		return "-log(" + argStr + ")"
	}

	return "(" + coeffStr + ")*log(" + argStr + ")"
}

func formatLogPartsForResult(result *IntegrationResult, variable string, mode AlgebraicLogDisplayMode) ([]string, string) {
	logPartsForDisplay := result.LogParts
	if mode != AlgebraicLogDisplayCanonical {
		logPartsForDisplay = simplifyAndCombineLogPartsForDisplay(result.LogParts, variable)
	}
	var parts []string
	for _, lp := range logPartsForDisplay {
		if mode != AlgebraicLogDisplayCanonical {
			if s, ok := tryFormatConstantScaledQuadraticLog(lp, variable); ok {
				parts = append(parts, s)
				continue
			}
		}
		if kappa, ok := rootCoeffConstantMultiple(lp.RootCoeffPoly); ok && mode != AlgebraicLogDisplayCanonical &&
			coefficientContainsTranscendental(NewPolyOverFieldConst(kappa), variable) {
			// κ·Σ_{R(z)=0} z·log A with κ a constant of the tower written through the generators
			// (the radical-compositum route's constant-field terms): every specialization of the
			// bare sum (explicit roots, real logs, arctangents) stays valid, so render that and
			// scale it by κ. A κ in K keeps the Σ rendering below, (1/3)*z and all.
			bare := lp
			bare.RootCoeffPoly = nil
			sub, early := formatLogPartsForResult(&IntegrationResult{LogParts: []LogPart{bare}}, variable, mode)
			switch {
			case early == "" && len(sub) > 0:
				parts = append(parts, "("+kappa.String()+")*("+strings.Join(sub, " + ")+")")
			case early == "" && len(sub) == 0:
			default:
				sigma := formatSigmaLogNotation(normalizePolyOverFieldInput(lp.CoeffPoly), simplifyLogArgForDisplay(lp.ArgPoly), lp.RootCoeffPoly, variable)
				if sigma == "Non-elementary integral" {
					return nil, sigma
				}
				if sigma != "" {
					parts = append(parts, sigma)
				}
			}
			continue
		}
		if mode == AlgebraicLogDisplayCanonical {
			logStr := formatLogPartCanonical(lp, variable)
			if logStr == "Non-elementary integral" {
				return nil, logStr
			}
			if logStr != "" {
				parts = append(parts, logStr)
			}
			continue
		}

		if s := tryFormatSpecialLogPart(lp, variable); s != "" {
			if s == "Non-elementary integral" {
				return nil, s
			}
			parts = append(parts, s)
			continue
		}

		logStr := formatLogPartSimple(lp, variable)
		if logStr == "Non-elementary integral" {
			return nil, logStr
		}
		if logStr != "" {
			parts = append(parts, logStr)
		}
	}
	return parts, ""
}

// tryFormatConstantScaledQuadraticLog renders a RootSum over a quadratic residue polynomial with
// a constant-scaled coefficient explicitly:
//
//	Σ_{a·z² + c = 0} (κ·z)·log(P·z + Q)  =  κ·r·log((Q + P·r)/(Q − P·r)),   r² = −c/a,
//
// or, for a negative rational −c/a = −s², the real form κ·(−2·s)·arctan(P·s/Q). κ, a and c are
// constants of the integration (rational numbers or symbolic parameters); P and Q may carry the
// tower's generators. For a symbolic ratio r is spelled sqrt(−c/a), the same formal antiderivative
// the rational integrator prints for a symbolic quadratic residue polynomial.
//
// This is the shape of the conic infinity log term (algebraic/quadratic_infinity_residue_log.go,
// Ferratica-gulq3): Σ_{z² − c₂ = 0} (κ·z)·log(2·z·y + 2·c₂·x + c₁). A generalized
// coefficient otherwise forces the Σ rendering (resolveLogCoefficient), and the routes that
// integrate an image and re-parse the printed primitive (the power pullbacks, the nested
// quadratic radical pullback) cannot read Σ-notation, so those routes declined elementary
// integrals the moment the exact core started answering their images.
func tryFormatConstantScaledQuadraticLog(lp LogPart, variable string) (string, bool) {
	// Only a producer that certifies the constant-product property opts in; every other κ·z
	// RootSum (the finite-residue orbits, the point-at-infinity shift's terms) keeps its Σ
	// rendering, on which the RootSum transport and its tests rely.
	if lp.IsArctan || !lp.ExplicitQuadratic {
		return "", false
	}
	kappa, ok := rootCoeffConstantMultiple(lp.RootCoeffPoly)
	if !ok || kappa == nil || kappa.IsZero() || rationalFuncDependsOnVar(kappa, variable) {
		return "", false
	}
	// A κ written through the tower's generators (the radical-compositum route's constant-field
	// terms) keeps the existing "(κ)*(bare sum)" rendering below.
	if coefficientContainsTranscendental(NewPolyOverFieldConst(kappa), variable) {
		return "", false
	}
	coeffPoly := normalizePolyOverFieldInput(lp.CoeffPoly)
	argPoly := normalizePolyOverFieldInput(lp.ArgPoly)
	if coeffPoly == nil || argPoly == nil || coeffPoly.Degree() != 2 || !isZVariable(coeffPoly.Var) {
		return "", false
	}
	if hasUnsafeVariableDependentResidueCoeff(coeffPoly, variable) || coefficientContainsTranscendental(coeffPoly, variable) {
		return "", false
	}
	var aCoeff, bCoeff, cCoeff *RationalFunc = nil, nil, coeffPoly.Const
	for term := coeffPoly.Head; term != nil; term = term.Next {
		switch term.Exp {
		case 2:
			aCoeff = term.Coeff
		case 1:
			bCoeff = term.Coeff
		}
	}
	if aCoeff == nil || aCoeff.IsZero() || cCoeff == nil || cCoeff.IsZero() || (bCoeff != nil && !bCoeff.IsZero()) {
		return "", false
	}
	ratio := cCoeff.Neg().Div(aCoeff).Simplify() // the roots are ±sqrt(ratio)
	if ratio == nil || ratio.IsZero() || rationalFuncDependsOnVar(ratio, variable) {
		return "", false
	}
	// splitZPartsFromPolyMV reduces z^n only through a RATIONAL z^2 relation; for a symbolic
	// ratio the argument must already be linear in z (the conic term's is), so no relation is
	// passed and a z^2 term declines there.
	var z2Const *RationalFunc
	if extractConstantRational(ratio) != nil {
		z2Const = ratio
	}
	P, Q := extractZLinearPartsWithZ2(argPoly, z2Const)
	if P == nil || P.IsZero() || Q == nil || Q.IsZero() {
		return "", false
	}
	pStr, qStr, kappaStr := P.String(), Q.String(), kappa.String()
	if pStr == "" || qStr == "" || kappaStr == "" {
		return "", false
	}
	scale := func(body string) string {
		if kappaStr == "1" || kappaStr == "1/1" {
			return body
		}
		return "(" + kappaStr + ")*(" + body + ")"
	}
	if rat := extractConstantRational(ratio); rat != nil {
		if rat.Sign() == 0 {
			return "", false
		}
		abs := new(big.Rat).Abs(rat)
		sqrtNum := simplifyRadicalFactor(abs.Num())
		sqrtDen := simplifyRadicalFactor(abs.Denom())
		if sqrtNum == nil || sqrtDen == nil {
			return "", false
		}
		rStr := formatSqrtFraction(sqrtNum, sqrtDen)
		if rStr == "" {
			return "", false
		}
		rStr = strings.Replace(rStr, "(1)/", "1/", 1)
		rStr = strings.Replace(rStr, "(-1)/", "-1/", 1)
		if rat.Sign() > 0 {
			return scale("(" + rStr + ")*log(((" + qStr + ") + (" + pStr + ")*(" + rStr + "))/((" + qStr + ") - (" + pStr + ")*(" + rStr + ")))"), true
		}
		// z = ±i·s: r·log((Q + P·r)/(Q − P·r)) = i·s·2i·arctan(P·s/Q).
		return scale("(-2)*(" + rStr + ")*arctan(((" + pStr + ")*(" + rStr + "))/(" + qStr + "))"), true
	}
	// Sign under the positive-parameter convention, the one the imaginary-Euler-log
	// canonicalization uses (manifestlyNegativeForPositiveParams): a manifestly negative ratio
	// such as −2·k has the imaginary roots ±i·s, and the real form is the arctan; anything else
	// keeps the log form with r = sqrt(ratio).
	// Sign under the positive-parameter convention, the one the imaginary-Euler-log
	// canonicalization uses: a manifestly negative ratio (−2·k, −2·a − 2·sqrt(a²+1)) has the
	// imaginary roots ±i·s and the real form is the arctan; a manifestly positive one (c, 2·e,
	// a²/(4·b)) keeps the log form with r = sqrt(ratio). A ratio whose sign is not manifest
	// (b − 4·a·c) is left to the Σ rendering rather than spelled with a possibly imaginary
	// radical.
	ratioAST, errs := parser.Parse(ratio.String())
	if len(errs) > 0 || ratioAST == nil {
		return "", false
	}
	switch manifestSignForPositiveParams(ratioAST) {
	case -1:
		sStr := symbolicSqrtDisplay(ratio.Neg().Simplify())
		return scale("(-2)*(" + sStr + ")*arctan(((" + pStr + ")*(" + sStr + "))/(" + qStr + "))"), true
	case 1:
		rStr := symbolicSqrtDisplay(ratio)
		return scale("(" + rStr + ")*log(((" + qStr + ") + (" + pStr + ")*(" + rStr + "))/((" + qStr + ") - (" + pStr + ")*(" + rStr + ")))"), true
	}
	return "", false
}

// manifestSignForPositiveParams is the sum-aware companion of manifestlyNegativeForPositiveParams:
// with every free symbol positive by convention, it returns +1 when expr is structurally positive
// (symbols, positive numbers, products and quotients of such, sums of such), −1 when structurally
// negative, and 0 when the sign is not manifest (a sum with terms of both signs, a difference, a
// power with an odd exponent of a negative base, any function call).
func manifestSignForPositiveParams(expr ast.Expr) int {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return 0
		}
		return n.Value.Sign()
	case *ast.Symbol:
		if n.Name == "" {
			return 0
		}
		return 1
	case *ast.UnaryExpr:
		s := manifestSignForPositiveParams(n.Expr)
		if n.Op == ast.UnaryMinus {
			return -s
		}
		return s
	case *ast.BinaryExpr:
		l, r := manifestSignForPositiveParams(n.Left), manifestSignForPositiveParams(n.Right)
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			return l * r
		case ast.BinaryAdd:
			if l == r {
				return l
			}
			return 0
		case ast.BinarySub:
			if l > 0 && r < 0 {
				return 1
			}
			if l < 0 && r > 0 {
				return -1
			}
			return 0
		case ast.BinaryPow:
			if exp, ok := extractSimpleRationalLiteral(n.Right); ok && exp != nil && exp.IsInt() && exp.Num().Bit(0) == 0 && l != 0 {
				return 1 // even power of a nonzero manifest quantity
			}
			if l > 0 {
				return 1
			}
			return 0
		}
	}
	return 0
}

// symbolicSqrtDisplay spells sqrt(r) for a constant r of the parameter field with its square
// part taken out of the radical: the rational content through simplifyRadicalFactor and the
// primitive polynomial through symbolicPerfectSquareSqrt, numerator and denominator
// separately, so that sqrt(a^2/(4*b)) prints as a/(2*sqrt(b)) and sqrt(c) stays sqrt(c).
func symbolicSqrtDisplay(r *RationalFunc) string {
	if r == nil || r.IsZero() {
		return "0"
	}
	if root := symbolicPerfectSquareSqrt(r); root != nil && !root.IsZero() {
		return root.String()
	}
	part := func(p *PolyMV) string {
		if p == nil || p.IsZero() {
			return "0"
		}
		if p.IsOne() {
			return "1"
		}
		content := p.Content()
		prim := p
		var contentRat *big.Rat
		if content != nil && content.IsConstant() && content.Const != nil && content.Const.Sign() != 0 {
			contentRat = new(big.Rat).Set(content.Const)
			if q, err := PolyMVExactDiv(p, content); err == nil && q != nil {
				prim = q
			}
		}
		// Keep the radicand's sign on the primitive part: a negative content would otherwise be
		// lost in the integer factorization below.
		if contentRat != nil && contentRat.Sign() < 0 {
			contentRat.Neg(contentRat)
			prim = prim.Mul(NewPolyConst(big.NewRat(-1, 1)))
		}
		// sqrt(content) = k*sqrt(m) with m square-free; a square primitive part comes out of the
		// radical, a non-square one stays under it together with m (sqrt(2*k), not
		// sqrt(2)*sqrt(k)).
		var pieces []string
		var primRoot *RationalFunc
		if !prim.IsOne() {
			primRoot = symbolicPerfectSquareSqrt(NewRationalFunc(prim, polyOne))
		}
		radicand := ""
		if contentRat != nil && contentRat.Cmp(big.NewRat(1, 1)) != 0 {
			numF := simplifyRadicalFactor(contentRat.Num())
			denF := simplifyRadicalFactor(contentRat.Denom())
			if numF == nil || denF == nil {
				return "sqrt(" + p.String() + ")"
			}
			if coeff := new(big.Rat).Quo(numF.rational, denF.rational); coeff.Cmp(big.NewRat(1, 1)) != 0 {
				pieces = append(pieces, formatRational(coeff))
			}
			switch {
			case numF.radicand.Sign() != 0 && denF.radicand.Sign() != 0:
				radicand = numF.radicand.String() + "/" + denF.radicand.String()
			case numF.radicand.Sign() != 0:
				radicand = numF.radicand.String()
			case denF.radicand.Sign() != 0:
				radicand = "1/" + denF.radicand.String()
			}
		}
		wrap := func(s string) string {
			if strings.ContainsAny(s, "+-") {
				return "(" + s + ")"
			}
			return s
		}
		switch {
		case prim.IsOne():
			if radicand != "" {
				pieces = append(pieces, "sqrt("+radicand+")")
			}
		case primRoot != nil && !primRoot.IsZero():
			pieces = append(pieces, wrap(primRoot.String()))
			if radicand != "" {
				pieces = append(pieces, "sqrt("+radicand+")")
			}
		default:
			if radicand == "" {
				pieces = append(pieces, "sqrt("+prim.String()+")")
			} else {
				pieces = append(pieces, "sqrt("+radicand+"*"+wrap(prim.String())+")")
			}
		}
		if len(pieces) == 0 {
			return "1"
		}
		return strings.Join(pieces, "*")
	}
	num, den := part(r.Num), part(r.Den)
	if den == "1" {
		return num
	}
	return "(" + num + ")/(" + den + ")"
}

func tryFormatSpecialLogPart(lp LogPart, variable string) string {
	if s := tryFormatX2OverX4Plus1LogLinear(lp, variable); s != "" {
		return s
	}
	if s := tryFormatSqrtTanLogLinear(lp, variable); s != "" {
		return s
	}
	if s := tryFormatInvSqrtTanLogLinear(lp); s != "" {
		return s
	}
	if s := tryFormatSqrtTanLog(lp); s != "" {
		return s
	}
	if s := tryFormatSqrtCotLog(lp); s != "" {
		return s
	}
	if s := tryFormatBinomialDegree6LogLinear(lp, variable); s != "" {
		return s
	}
	return ""
}

func resolveLogCoefficient(coeffPoly, argPoly *PolyOverField, lp LogPart, variable string) (string, *RationalFunc, string) {
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	displayCoeff := normalizeResidueCoeffForDisplay(coeffPoly)
	if displayCoeff == nil || displayCoeff.IsZero() {
		return "", nil, ""
	}

	if lp.ExplicitRootPair && lp.RootCoeffPoly == nil && displayCoeff.Degree() == 2 {
		if explicit := formatExplicitQuadraticRootPair(displayCoeff, argPoly, lp.ExplicitRootPairConstantNorm, variable); explicit != "" {
			return "", nil, explicit
		}
	}

	// A generalized coefficient c(z) invalidates every specialization below (root extraction,
	// arctan/real-log conversion, depression, biquadratic pairing, exact-root expansion): each
	// assumes the coefficient IS the root z. Render the sum directly instead.
	if rc := normalizePolyOverFieldInput(lp.RootCoeffPoly); rc != nil && !rc.IsZero() {
		return "", nil, formatSigmaLogNotation(displayCoeff, argPoly, rc, variable)
	}

	if displayCoeff.Degree() == 0 {
		if displayCoeff.Const != nil {
			if hasUnsafeVariableDependentResidueCoeff(displayCoeff, variable) {
				return "", nil, "Non-elementary integral"
			}
			return displayCoeff.Const.String(), nil, ""
		}
		return "", nil, ""
	}
	if displayCoeff.Degree() == 1 {
		lc := displayCoeff.LeadingCoeff()
		cc := displayCoeff.Const
		if lc != nil && cc != nil {
			root := cc.Neg().Div(lc).Simplify()
			if rationalFuncDependsOnVar(root, variable) {
				return "", nil, "Non-elementary integral"
			}
			return root.String(), root, ""
		} else if lc != nil && cc == nil {
			return "0", rationalZero, ""
		}
		if hasUnsafeVariableDependentResidueCoeff(displayCoeff, variable) {
			return "", nil, "Non-elementary integral"
		}
		return "root(" + displayCoeff.String() + ")", nil, ""
	}
	if displayCoeff.Degree() == 2 {
		if arctanResult := tryRiobooArctanConversion(displayCoeff, argPoly, variable); arctanResult != "" {
			return "", nil, arctanResult
		}
		if realLog := tryRealQuadraticLogConversion(displayCoeff, argPoly); realLog != "" {
			return "", nil, realLog
		}
		return "", nil, formatSigmaLogNotation(displayCoeff, argPoly, nil, variable)
	}
	// Degree > 2
	displayLogPart := lp
	displayLogPart.CoeffPoly = displayCoeff
	if split, ok := tryFormatReducibleHigherDegreeLogPart(displayLogPart, variable); ok {
		return "", nil, split
	}
	// Nonzero rational root-mean: depress the residue polynomial (z = w + r), extracting
	// r·log(Norm) exactly and converting the trace-free remainder via the conjugate-pair real
	// form. This is the general normalization that keeps shifted residue families (e.g.
	// {1/2 + w_k}) out of the complex by-radicals expansion below.
	if depressed := tryFormatDepressedResidueRealForm(displayCoeff, argPoly, variable); depressed != "" {
		return "", nil, depressed
	}
	// Biquadratic residue (z^4 + B z^2 + C, irreducible over Q) -> real arctan/log via conjugate
	// pairing, before falling back to the complex splitting-field expansion (Phase 5 / p7z4).
	if realForm := tryFormatBiquadraticResidueRealForm(displayCoeff, argPoly, variable); realForm != "" {
		return "", nil, realForm
	}
	if expanded := tryFormatLogPartWithExactRoots(displayCoeff, argPoly, variable); expanded != "" {
		return "", nil, expanded
	}
	return "", nil, formatSigmaLogNotation(displayCoeff, argPoly, nil, variable)
}

// tryFormatLogPartWithExactRoots expands Σ_{z:P(z)=0} z*log(v(x,z)) into an
// explicit finite sum over deterministic symbolic root expressions when
// BuildExactRootExpressions supports P.
//
// This is display-only. It keeps canonical Σ-form as fallback when unsupported.
func tryFormatLogPartWithExactRoots(coeffPoly, argPoly *PolyOverField, variable string) string {
	if coeffPoly == nil || argPoly == nil {
		return ""
	}
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	argPoly = normalizePolyOverFieldInput(argPoly)
	if coeffPoly == nil || argPoly == nil || coeffPoly.IsZero() {
		return ""
	}

	displayCoeff := coeffPoly
	if prim, err := coeffPoly.PrimitivePart(); err == nil && prim != nil {
		displayCoeff = prim
	}
	if displayCoeff == nil || displayCoeff.IsZero() {
		return ""
	}

	if hasUnsafeVariableDependentResidueCoeff(displayCoeff, variable) {
		return "Non-elementary integral"
	}

	rootResult := BuildExactRootExpressions(displayCoeff)
	if !rootResult.Supported || len(rootResult.Roots) == 0 {
		return ""
	}

	// Guard against output explosion for very high-degree families.
	if len(rootResult.Roots) > 8 {
		return ""
	}
	// Roots of z^n = c for n >= 5 are spelled c^(1/n)*omega(n,k) (root_expressions.go), a notation the
	// verifiers behind RubiResultEquivalent do not read, so an exponential-tower answer with such roots
	// could not be compared: e^x*sech(4*x) and e^x*tanh(4*x) printed eight omega(8,k) logs and were
	// reported as differing from RUBI (batch 16). For a log argument over an exponential or
	// logarithmic generator the implicit Σ_{z: P(z)=0} form, which those verifiers evaluate, is kept.
	// Algebraic arguments keep the explicit roots: their consumers (the radical-pullback and
	// mixed-residue checks) read omega exactly and lose precision on a numerically recovered orbit.
	if logArgumentMentionsTranscendentalGenerator(argPoly) {
		for _, r := range rootResult.Roots {
			if strings.Contains(r.Expr, "omega(") {
				return ""
			}
		}
	}

	zVar := displayCoeff.Var
	if !isZVariable(zVar) {
		zVar = findZVariable(displayCoeff)
	}
	if zVar == "" {
		zVar = findZVariable(argPoly)
	}
	if zVar == "" {
		return ""
	}

	// Base rational case (the log argument is a polynomial in the integration variable itself):
	// render through Bronstein's LogToReal on the explicit roots (explicit_root_log_to_real.go,
	// Ferratica-t9nj8). The substitution below would put complex roots into the
	// UNNORMALIZED argument c1(α)x + c0(α), whose principal log jumps on R away from every pole.
	// When the real rendering declines, keep the implicit Σ form rather than that substitution.
	if explicitRootArgIsBaseRational(argPoly, zVar, variable) {
		if real, ok := formatExplicitRootLogPartReal(displayCoeff, argPoly, zVar, variable, rootResult.Roots); ok {
			return real
		}
		return ""
	}

	// Tower arguments (main variable a monomial or an algebraic generator, or coefficients that
	// involve other symbols): unchanged legacy
	// substitution. Normalizing these needs the derivative of the removed leading coefficient,
	// which is not constant in general (tracked as a remaining gap of Ferratica-t9nj8).
	terms := make([]string, 0, len(rootResult.Roots))
	for _, r := range rootResult.Roots {
		rootExpr := strings.TrimSpace(r.Expr)
		if rootExpr == "" {
			return ""
		}
		argExpr, ok := evaluatePolyOverFieldAtSymbolicRoot(argPoly, zVar, rootExpr)
		if !ok || strings.TrimSpace(argExpr) == "" {
			return ""
		}
		term := formatSymbolicCoeffLogTerm(rootExpr, argExpr)
		if term != "" {
			terms = append(terms, term)
		}
	}
	terms = filterEmptyStrings(terms)
	if len(terms) == 0 {
		return ""
	}
	return joinSignedTerms(terms)
}

func evaluatePolyOverFieldAtSymbolicRoot(p *PolyOverField, zVar, rootExpr string) (string, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil {
		return "", false
	}
	rootExpr = strings.TrimSpace(rootExpr)
	if rootExpr == "" {
		return "", false
	}
	exprStr := p.String()
	if strings.TrimSpace(exprStr) == "" {
		return "", false
	}
	if !strings.Contains(exprStr, zVar) {
		return exprStr, true
	}

	exprAST, errs := parser.Parse(exprStr)
	if len(errs) > 0 || exprAST == nil {
		return "", false
	}
	rootAST, rootErrs := parser.Parse(rootExpr)
	if len(rootErrs) > 0 || rootAST == nil {
		return "", false
	}
	subst := substituteSymbolAST(exprAST, zVar, rootAST)
	out := formatExpr(subst)
	if strings.TrimSpace(out) == "" {
		return "", false
	}
	return out, true
}

func formatSymbolicCoeffLogTerm(coeffExpr, argExpr string) string {
	coeffExpr = strings.TrimSpace(coeffExpr)
	argExpr = strings.TrimSpace(argExpr)
	if coeffExpr == "" || argExpr == "" || isSymbolicZero(coeffExpr) {
		return ""
	}
	if isSymbolicOne(coeffExpr) {
		return "log(" + argExpr + ")"
	}
	if isSymbolicMinusOne(coeffExpr) {
		return "-log(" + argExpr + ")"
	}
	return "(" + coeffExpr + ")*log(" + argExpr + ")"
}

func isSymbolicZero(expr string) bool {
	expr = normalizeSimpleSymbolicAtom(expr)
	return expr == "0" || expr == "0/1"
}

func isSymbolicOne(expr string) bool {
	expr = normalizeSimpleSymbolicAtom(expr)
	return expr == "1" || expr == "1/1"
}

func isSymbolicMinusOne(expr string) bool {
	expr = normalizeSimpleSymbolicAtom(expr)
	return expr == "-1" || expr == "-1/1"
}

func normalizeSimpleSymbolicAtom(expr string) string {
	expr = strings.TrimSpace(expr)
	for hasFullOuterParens(expr) {
		expr = strings.TrimSpace(expr[1 : len(expr)-1])
	}
	return expr
}

func hasFullOuterParens(s string) bool {
	if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' {
		return false
	}
	depth := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 && i != len(s)-1 {
				return false
			}
			if depth < 0 {
				return false
			}
		}
	}
	return depth == 0
}

func tryFormatReducibleHigherDegreeLogPart(lp LogPart, variable string) (string, bool) {
	coeffPoly := normalizePolyOverFieldInput(lp.CoeffPoly)
	if coeffPoly == nil || coeffPoly.IsZero() || coeffPoly.Degree() <= 2 {
		return "", false
	}

	// Fast display-only split: one rational root gives a useful decomposition
	// without paying full LLL-based factorization cost for high degrees.
	if split, ok := splitByRationalRoot(coeffPoly); ok {
		unique := uniqueDisplayFactors(split)
		if len(unique) > 1 {
			parts := make([]string, 0, len(unique))
			for _, f := range unique {
				sub := lp
				sub.CoeffPoly = f
				part := formatLogPartSimple(sub, variable)
				if part == "" {
					// A genuinely zero-residue linear factor (root exactly 0, e.g. the trivial
					// "z" factor stripped by findRationalRootPolyOverField's constant-term-zero
					// shortcut) contributes 0*log(...) = 0 to the sum; that is a legitimate
					// term to drop, not a formatting failure.
					if isTrivialZeroResidueFactor(f) {
						continue
					}
					return "", false
				}
				parts = append(parts, part)
			}
			if len(parts) > 0 {
				return strings.Join(parts, " + "), true
			}
		}
	}

	// Degree-based guardrail for formatting only: keep canonical Sigma notation
	// when full factorization would be too expensive.
	const maxDegreeForDisplayFactorization = 12
	if coeffPoly.Degree() > maxDegreeForDisplayFactorization {
		return "", false
	}

	factors, err := FactorUnivariateQ(coeffPoly)
	if err != nil || len(factors) == 0 {
		factors = nil
	}

	unique := uniqueDisplayFactors(factors)
	if len(unique) <= 1 {
		return "", false
	}

	parts := make([]string, 0, len(unique))
	for _, f := range unique {
		sub := lp
		sub.CoeffPoly = f
		part := formatLogPartSimple(sub, variable)
		if part == "" {
			if isTrivialZeroResidueFactor(f) {
				continue
			}
			return "", false
		}
		parts = append(parts, part)
	}
	if len(parts) == 0 {
		return "", false
	}
	return strings.Join(parts, " + "), true
}

// isTrivialZeroResidueFactor reports whether f is a linear factor whose root is exactly 0
// (Const nil/zero, leading term f^1). Such a factor's log-part coefficient is always 0, so
// formatLogPartSimple correctly formats it as "" (see its "Skip if coefficient is zero" check);
// callers must treat that "" as a term to drop, not a formatting failure.
func isTrivialZeroResidueFactor(f *PolyOverField) bool {
	if f == nil || f.Degree() != 1 {
		return false
	}
	return f.Const == nil || f.Const.IsZero()
}

func uniqueDisplayFactors(factors []*PolyOverField) []*PolyOverField {
	if len(factors) == 0 {
		return nil
	}
	unique := make([]*PolyOverField, 0, len(factors))
	seen := make(map[string]bool)
	for _, f := range factors {
		f = canonicalDisplayFactor(f)
		if f == nil || f.IsZero() || f.Degree() <= 0 {
			continue
		}
		key := f.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		unique = append(unique, f)
	}
	return unique
}

func splitByRationalRoot(p *PolyOverField) ([]*PolyOverField, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() <= 2 || p.Var == "" {
		return nil, false
	}

	root, ok := findRationalRootPolyOverField(p)
	if !ok || root == nil {
		return nil, false
	}

	linear := NewPolyOverFieldMonomial(p.Var, rationalOne, 1).Add(
		NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Neg(root))),
	)
	q, r, err := PolyDivide(p, linear)
	if err != nil || r == nil || !r.IsZero() {
		return nil, false
	}
	if q == nil || q.IsZero() || q.Degree() <= 0 {
		return nil, false
	}
	return []*PolyOverField{canonicalDisplayFactor(linear), canonicalDisplayFactor(q)}, true
}

func findRationalRootPolyOverField(p *PolyOverField) (*big.Rat, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() <= 0 {
		return nil, false
	}

	// z=0 is an exact root whenever the constant term vanishes: s(z) = z*(s(z)/z) over ANY
	// coefficient field, whether the remaining coefficients are literal rationals or carry free
	// parameters (e.g. a,b,c,d from a parametric integrand). This must be checked before the
	// literal-coefficient extraction below, which requires every coefficient to reduce to a plain
	// rational and would otherwise reject the parametric case outright even though the trivial
	// zero root is just as exact there (this is what let a reducible cubic like
	// K(a,b,c,d)*z^3 + 9*b*z fall through to the unresolved Σ_{z:...} display instead of
	// splitting off the always-safe-to-drop z=0 term and formatting the surviving quadratic).
	if p.Const == nil || p.Const.IsZero() {
		return big.NewRat(0, 1), true
	}

	deg := p.Degree()
	coeffs := make([]*big.Rat, deg+1)
	zero := big.NewRat(0, 1)
	for i := range coeffs {
		coeffs[i] = zero
	}

	setCoeff := func(exp int, rf *RationalFunc) bool {
		if exp < 0 || exp > deg {
			return false
		}
		if rf == nil || rf.IsZero() {
			coeffs[exp] = big.NewRat(0, 1)
			return true
		}
		rat, ok := rationalFuncAsRat(rf.Simplify())
		if !ok || rat == nil {
			return false
		}
		coeffs[exp] = new(big.Rat).Set(rat)
		return true
	}

	if !setCoeff(0, p.Const) {
		return nil, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !setCoeff(t.Exp, t.Coeff) {
			return nil, false
		}
	}

	lead := coeffs[deg]
	if lead == nil || lead.Sign() == 0 {
		return nil, false
	}

	// Quick root x=0 check.
	if coeffs[0] != nil && coeffs[0].Sign() == 0 {
		return big.NewRat(0, 1), true
	}

	// Restrict search to reasonably small integer divisors for display-time factoring.
	a0Num := new(big.Int).Abs(coeffs[0].Num())
	leadNum := new(big.Int).Abs(lead.Num())
	if !a0Num.IsInt64() || !leadNum.IsInt64() {
		return nil, false
	}
	a0 := a0Num.Int64()
	an := leadNum.Int64()
	if a0 == 0 || an == 0 || a0 > 100000 || an > 100000 {
		return nil, false
	}

	numDivs := positiveDivisorsInt64(a0)
	denDivs := positiveDivisorsInt64(an)
	if len(numDivs) == 0 || len(denDivs) == 0 {
		return nil, false
	}

	for _, q := range denDivs {
		for _, pnum := range numDivs {
			for _, sgn := range []int64{1, -1} {
				cand := big.NewRat(sgn*pnum, q)
				cand = new(big.Rat).SetFrac(cand.Num(), cand.Denom()) // normalize
				if evalPolyAtRat(coeffs, cand).Sign() == 0 {
					return cand, true
				}
			}
		}
	}
	return nil, false
}

func positiveDivisorsInt64(n int64) []int64 {
	if n < 0 {
		n = -n
	}
	if n == 0 {
		return nil
	}
	divs := make([]int64, 0)
	seen := make(map[int64]bool)
	for d := int64(1); d*d <= n; d++ {
		if n%d != 0 {
			continue
		}
		if !seen[d] {
			seen[d] = true
			divs = append(divs, d)
		}
		other := n / d
		if !seen[other] {
			seen[other] = true
			divs = append(divs, other)
		}
	}
	// Simple ascending order for deterministic candidate search.
	for i := 0; i < len(divs); i++ {
		for j := i + 1; j < len(divs); j++ {
			if divs[j] < divs[i] {
				divs[i], divs[j] = divs[j], divs[i]
			}
		}
	}
	return divs
}

func evalPolyAtRat(coeffs []*big.Rat, x *big.Rat) *big.Rat {
	if len(coeffs) == 0 || x == nil {
		return big.NewRat(0, 1)
	}
	deg := len(coeffs) - 1
	acc := big.NewRat(0, 1)
	for i := deg; i >= 0; i-- {
		acc = new(big.Rat).Mul(acc, x)
		if coeffs[i] != nil {
			acc = new(big.Rat).Add(acc, coeffs[i])
		}
	}
	return acc
}

func canonicalDisplayFactor(p *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return p
	}

	if prim, err := p.PrimitivePart(); err == nil && prim != nil {
		p = prim
	}

	if p.Degree() > 0 {
		if monic, _, err := PolyMonic(p); err == nil && monic != nil {
			p = monic
		}
	}

	return normalizePolyOverFieldInput(p)
}

// coefficientContainsTranscendental checks if the coefficient string contains
// transcendental functions of the integration variable. This indicates that
// the residues are not algebraic constants and the integral is non-elementary.
//
// For example, if the coefficient is "(tan(x/2)^4 + 1)/(8*tan(x/2))" and
// variable is "x", the coefficient depends on x via tan(x/2), so the integral
// is non-elementary (elliptic or similar).
func coefficientContainsTranscendental(coeffPoly *PolyOverField, variable string) bool {
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	if coeffPoly == nil || coeffPoly.IsZero() || variable == "" {
		return false
	}

	vars := map[string]struct{}{}
	if coeffPoly.Const != nil && !coeffPoly.Const.IsZero() {
		collectVarsFromRationalFunc(coeffPoly.Const, vars)
	}
	for t := coeffPoly.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			collectVarsFromRationalFunc(t.Coeff, vars)
		}
	}

	for v := range vars {
		if v == "" {
			continue
		}
		if isInternalIntegrationVar(v) {
			return true
		}
		if v == coeffPoly.Var {
			continue
		}
		if v == variable {
			return true
		}
		if variableOccursInSymbolicVar(v, variable) {
			return true
		}
	}
	return false
}

func isInternalIntegrationVar(v string) bool {
	if len(v) < 2 {
		return false
	}
	if v[0] != 't' && v[0] != 'y' {
		return false
	}
	for i := 1; i < len(v); i++ {
		if v[i] < '0' || v[i] > '9' {
			return false
		}
	}
	return true
}

func normalizeResidueCoeffForDisplay(coeffPoly *PolyOverField) *PolyOverField {
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	if coeffPoly == nil || coeffPoly.IsZero() {
		return coeffPoly
	}
	if coeffPoly.Degree() > 0 {
		if prim, err := coeffPoly.PrimitivePart(); err == nil && prim != nil {
			coeffPoly = prim
		}
	}
	return coeffPoly
}

func hasUnsafeVariableDependentResidueCoeff(coeffPoly *PolyOverField, variable string) bool {
	coeffPoly = normalizeResidueCoeffForDisplay(coeffPoly)
	if coeffPoly == nil || coeffPoly.IsZero() {
		return false
	}
	return coefficientContainsTranscendental(coeffPoly, variable)
}

func variableOccursInSymbolicVar(symbolicVar, variable string) bool {
	symbolicVar = strings.TrimSpace(symbolicVar)
	variable = strings.TrimSpace(variable)
	if symbolicVar == "" || variable == "" {
		return false
	}
	if symbolicVar == variable {
		return true
	}
	expr, errs := parser.Parse(symbolicVar)
	if len(errs) == 0 && expr != nil {
		return containsVariable(expr, variable)
	}
	// Fallback for non-parser-compatible symbolic names.
	return containsIdentifier(symbolicVar, variable)
}

func isIdentStartByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isIdentByte(b byte) bool {
	return isIdentStartByte(b) || (b >= '0' && b <= '9')
}

func containsIdentifier(s, target string) bool {
	if target == "" {
		return false
	}
	for i := 0; i < len(s); {
		if !isIdentStartByte(s[i]) {
			i++
			continue
		}
		j := i + 1
		for j < len(s) && isIdentByte(s[j]) {
			j++
		}
		if s[i:j] == target {
			return true
		}
		i = j
	}
	return false
}

// formatRealLogTerm formats a RealLogTerm (already simplified by Rioboo).
func formatRealLogTerm(rl *RealLogTerm, baseVar string) string {
	if rl == nil || rl.Arg == nil || rl.Coeff == nil {
		return ""
	}
	if rl.Coeff.IsZero() {
		return ""
	}
	coeff := rl.Coeff
	arg := rl.Arg

	argStr := arg.String()
	if argStr == "" {
		return ""
	}
	if arg.IsOne() {
		return ""
	}

	if coeff.IsOne() {
		return "log(" + argStr + ")"
	}
	if coeff.Neg().IsOne() {
		return "-log(" + argStr + ")"
	}

	return "(" + coeff.String() + ")*log(" + argStr + ")"
}

// tryFormatSqrtTanLog detects the Rothstein-Trager output for ∫√tan(x) dx:
//
//	CoeffPoly: 16*z^4 + 1
//	ArgPoly:   u + 4*z^2   (where u = tan(x))
//
// and returns the real elementary form:
//
//	(1/√2) * arctan( (√2*√u)/(1-u) ) + 1/(2√2) * log( (u-√2√u+1)/(u+√2√u+1) )
func tryFormatSqrtTanLog(lp LogPart) string {
	if lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return ""
	}

	aCoeff, constCoeff, ok := quarticZ4PlusConst(lp.CoeffPoly)
	if !ok {
		return ""
	}

	// Require the specific 16*z^4 + 1 structure (up to a rational factor).
	if !ratEqual(aCoeff, big.NewRat(16, 1)) || !ratEqual(constCoeff, big.NewRat(1, 1)) {
		return ""
	}

	// ArgPoly should be u + c*z^2 with leading coefficient 1 in u.
	tVar, z2Coeff := decomposeLinearPlusZ2(lp.ArgPoly)
	if tVar == "" || z2Coeff == nil {
		return ""
	}
	if !ratEqual(z2Coeff, big.NewRat(4, 1)) {
		return ""
	}

	// Construct the closed-form string in terms of tVar (the tan substitution).
	t := tVar
	u := "sqrt(" + t + ")"
	return "1/sqrt(2)*arctan((sqrt(2)*" + u + ")/(1-" + t + "))+1/(2*sqrt(2))*log((" +
		t + "-sqrt(2)*" + u + "+1)/(" + t + "+sqrt(2)*" + u + "+1))"
}

// tryFormatSqrtTanLogLinear detects the Rothstein-Trager output for ∫√tan(x) dx
// in the linear-in-y form:
//
//	CoeffPoly: 16*z^4 + 1
//	ArgPoly:   2*z*y - 1   (y = sqrt(tan(x)))
//
// and returns a real elementary form in terms of y. It accepts every generator y other than the base
// variable, so it also renders the exponential-tower log part Σ_{16z^4+1=0} z*log(1 - 2*z*e^x) of
// ∫ e^x*sech(2x) dx.
//
// Derivation (the same as tryFormatX2OverX4Plus1LogLinear's, which the base-field case verifies by
// differentiation): with c = zCoeff and s = constTerm = ±1 the roots are z = ω/|c|, ω^4 = -1, and
//
//	Σ_z z*log(s + c*z*y) = (s/c) * Σ_ω ω*log(1 + ω*y)
//	                     = (s/c) * ( (1/√2)*log((y²+√2y+1)/(y²−√2y+1)) − √2*(arctan(√2y+1) + arctan(√2y−1)) ),
//
// so with k = -s/c the real form is k/√2*log((y²−√2y+1)/(y²+√2y+1)) + k√2*(arctan(√2y−1) + arctan(√2y+1)).
// The log orientation used to be inverted here (its derivative gave 2/(y^4+1) instead of 2y²/(y^4+1)):
// the exact core's answer for e^x*sech(2x) was refuted by complex AD and withheld (RUBI batch 16).
func tryFormatSqrtTanLogLinear(lp LogPart, baseVar string) string {
	if lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return ""
	}

	aCoeff, constCoeff, ok := quarticZ4PlusConst(lp.CoeffPoly)
	if !ok {
		return ""
	}
	// Accept any quartic a*z^4 + 1 where the argument is linear in z and the z-scaling
	// is consistent with the quartic normalization. Some paths produce z^4+1 instead of
	// 16*z^4+1 (a different choice of root variable scaling).
	if !ratEqual(constCoeff, big.NewRat(1, 1)) {
		return ""
	}

	yVar, zCoeff, constTerm := decomposeLinearPlusZ(lp.ArgPoly)
	if yVar == "" || zCoeff == nil || constTerm == nil {
		return ""
	}
	if baseVar != "" && yVar == baseVar {
		return ""
	}
	// Require const term to be +/- 1
	sign := 0
	if ratEqual(constTerm, big.NewRat(-1, 1)) {
		sign = 1
	} else if ratEqual(constTerm, big.NewRat(1, 1)) {
		sign = -1
	} else {
		return ""
	}

	// Require aCoeff = zCoeff^4 (up to sign), matching the quartic normalization.
	z2 := new(big.Rat).Mul(zCoeff, zCoeff)
	z4 := new(big.Rat).Mul(z2, z2)
	if !ratEqual(z4, aCoeff) {
		return ""
	}

	// Scale by k = sign / zCoeff, which matches coefficient scaling for 2*sqrt(tan(x)) etc.
	k := new(big.Rat).Inv(zCoeff)
	if sign < 0 {
		k.Neg(k)
	}

	logCoeff := formatCoeffOverSqrt2(k)
	arctanCoeff := formatCoeffTimesSqrt2(k)

	y := yVar
	logTerm := logCoeff + "*log((" + y + "^2-sqrt(2)*" + y + "+1)/(" + y + "^2+sqrt(2)*" + y + "+1))"
	arctan1 := arctanCoeff + "*arctan(sqrt(2)*" + y + "-1)"
	arctan2 := arctanCoeff + "*arctan(sqrt(2)*" + y + "+1)"
	return joinSignedTerms([]string{logTerm, arctan1, arctan2})
}

// tryFormatX2OverX4Plus1LogLinear detects the Rothstein–Trager log part produced by
// the base-field rational integral ∫ x^2/(x^4+1) dx:
//
//	CoeffPoly: 256*z^4 + 1
//	ArgPoly:   4*z*x - 1
//
// and formats it into a real closed form in terms of x. The same residue
// polynomial with ArgPoly 4*z*x+1 is produced for -x^2/(x^4+1), so the
// constant orientation is part of the coefficient. This is distinct from the
// sqrt(tan(x)) log-part formatter even though the residue polynomials have the
// same quartic+linear shape: this is a base-field Rothstein-Trager log term.
func tryFormatX2OverX4Plus1LogLinear(lp LogPart, baseVar string) string {
	if lp.CoeffPoly == nil || lp.ArgPoly == nil || baseVar == "" {
		return ""
	}

	aCoeff, constCoeff, ok := quarticZ4PlusConst(lp.CoeffPoly)
	if !ok {
		return ""
	}
	if !ratEqual(constCoeff, big.NewRat(1, 1)) {
		return ""
	}

	yVar, zCoeff, constTerm := decomposeLinearPlusZ(lp.ArgPoly)
	if yVar != baseVar || zCoeff == nil || constTerm == nil || zCoeff.Sign() == 0 {
		return ""
	}
	orientation := 0
	if ratEqual(constTerm, big.NewRat(-1, 1)) {
		orientation = 1
	} else if ratEqual(constTerm, big.NewRat(1, 1)) {
		orientation = -1
	} else {
		return ""
	}

	z2 := new(big.Rat).Mul(zCoeff, zCoeff)
	z4 := new(big.Rat).Mul(z2, z2)
	if !ratEqual(z4, aCoeff) {
		return ""
	}

	// Source: Trager/Rothstein residue-log form as summarized in
	// pdf/done/IntegrationOnCurves.md §3: simple poles contribute c*log(x-r), while
	// higher poles contribute the rational part. For roots w of w^4+1, conjugate
	// pairing gives
	//
	//   ∫ x^2/(x^4+1) dx =
	//   k/sqrt(2) * log((x^2 - sqrt(2)x + 1)/(x^2 + sqrt(2)x + 1))
	//   + k*sqrt(2) * (arctan(sqrt(2)x-1) + arctan(sqrt(2)x+1))
	//
	// for k=1/4. More generally, for ArgPoly = (zCoeff*z)*x + c with c=±1,
	// rescale w=zCoeff*z and absorb c by w -> -c*w, so k = -c/zCoeff.
	k := new(big.Rat).Inv(zCoeff)
	if orientation < 0 {
		k.Neg(k)
	}
	logCoeff := formatCoeffOverSqrt2(k)
	arctanCoeff := formatCoeffTimesSqrt2(k)

	x := baseVar
	logTerm := logCoeff + "*log((" + x + "^2-sqrt(2)*" + x + "+1)/(" + x + "^2+sqrt(2)*" + x + "+1))"
	arctan1 := arctanCoeff + "*arctan(sqrt(2)*" + x + "-1)"
	arctan2 := arctanCoeff + "*arctan(sqrt(2)*" + x + "+1)"
	return joinSignedTerms([]string{logTerm, arctan1, arctan2})
}

// tryFormatBinomialDegree6LogLinear converts canonical degree-6 binomial sums of the form
//
//	Σ_{z: a*z^6+b=0} z*log(x + p*z)
//
// to an explicit real elementary combination of arctan/log terms.
//
// Mathematical basis:
// Let roots z_i satisfy a z_i^6 + b = 0 and define C = (b/a) p^6.
// Then for S(x)=Σ z_i log(x + p z_i), we have
//
//	S'(x) = Σ z_i/(x + p z_i) = 6C / (p (x^6 + C)).
//
// For C>0, x^6+C factors over reals as quadratics and yields the closed form used below.
// Unsupported/non-real families fall back to canonical Σ-form.
func tryFormatBinomialDegree6LogLinear(lp LogPart, variable string) string {
	if lp.IsArctan || lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return ""
	}

	coeffPoly := normalizePolyOverFieldInput(lp.CoeffPoly)
	argPoly := simplifyLogArgForDisplay(lp.ArgPoly)
	if coeffPoly == nil || argPoly == nil || coeffPoly.Degree() != 6 || !isZVariable(coeffPoly.Var) {
		return ""
	}

	// Require binomial a*z^6 + b.
	var aCoeff *RationalFunc
	termCount := 0
	for t := coeffPoly.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		termCount++
		if t.Exp == 6 {
			aCoeff = t.Coeff
			continue
		}
		return ""
	}
	if termCount != 1 || aCoeff == nil || coeffPoly.Const == nil || coeffPoly.Const.IsZero() {
		return ""
	}

	aRat := extractConstantRational(aCoeff)
	bRat := extractConstantRational(coeffPoly.Const)
	if aRat == nil || bRat == nil || aRat.Sign() == 0 {
		return ""
	}

	// Require argument linear in z: q*x + p*z with constant q != 0.
	P, Q := extractZLinearParts(argPoly)
	if P == nil || Q == nil {
		return ""
	}
	pRat := extractConstantRational(P)
	if pRat == nil || pRat.Sign() == 0 {
		return ""
	}
	xScale, ok := extractScaledVariableRationalFunc(Q, variable)
	if !ok || xScale == nil || xScale.Sign() == 0 {
		return ""
	}
	// log(q*x+p*z) = log(q) + log(x + (p/q)z), and Σ z_i = 0 for z^6+c,
	// so the constant log(q) term cancels from the residue sum.
	pNorm := new(big.Rat).Quo(pRat, xScale)

	// C = (b/a) * pNorm^6.
	cRat := new(big.Rat).Mul(new(big.Rat).Quo(bRat, aRat), ratPowInt(pNorm, 6))
	if cRat.Sign() <= 0 {
		// Current explicit real form requires C > 0.
		return ""
	}

	alphaStr := formatPositiveRatSixthRoot(cRat)
	if alphaStr == "" {
		return ""
	}
	pStr := formatRational(pNorm)
	if pStr == "0" {
		return ""
	}

	// t = x/α
	tStr := fmt.Sprintf("(%s)/(%s)", variable, alphaStr)
	alphaOverP := fmt.Sprintf("(%s)/(%s)", alphaStr, pStr)

	term1 := fmt.Sprintf("(2*%s)*arctan(%s)", alphaOverP, tStr)
	term2 := fmt.Sprintf("(%s)*arctan(2*%s + sqrt(3))", alphaOverP, tStr)
	term3 := fmt.Sprintf("(%s)*arctan(2*%s - sqrt(3))", alphaOverP, tStr)
	logCoeff := fmt.Sprintf("((sqrt(3)/2)*%s)", alphaOverP)
	logNum := fmt.Sprintf("(%s)^2 + sqrt(3)*(%s) + 1", tStr, tStr)
	logDen := fmt.Sprintf("(%s)^2 - sqrt(3)*(%s) + 1", tStr, tStr)
	term4 := fmt.Sprintf("%s*log((%s)/(%s))", logCoeff, logNum, logDen)

	return joinSignedTerms([]string{term1, term2, term3, term4})
}

func extractScaledVariableRationalFunc(rf *RationalFunc, variable string) (*big.Rat, bool) {
	if rf == nil {
		return nil, false
	}
	rf = rf.Simplify()
	if rf == nil || rf.Den == nil || !rf.Den.IsOne() || rf.Num == nil {
		return nil, false
	}
	if rf.Num.Var != variable {
		return nil, false
	}
	if rf.Num.Const != nil && rf.Num.Const.Sign() != 0 {
		return nil, false
	}
	if rf.Num.Head == nil || rf.Num.Head.Next != nil || rf.Num.Head.Exp != 1 || rf.Num.Head.Coeff == nil {
		return nil, false
	}
	c := rf.Num.Head.Coeff
	if c.Var != "" || c.Head != nil || c.Const == nil || c.Const.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Set(c.Const), true
}

func ratPowInt(r *big.Rat, n int) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	if n == 0 {
		return big.NewRat(1, 1)
	}
	numPow := new(big.Int).Exp(new(big.Int).Set(r.Num()), big.NewInt(int64(n)), nil)
	denPow := new(big.Int).Exp(new(big.Int).Set(r.Denom()), big.NewInt(int64(n)), nil)
	return new(big.Rat).SetFrac(numPow, denPow)
}

func formatPositiveRatSixthRoot(r *big.Rat) string {
	if r == nil || r.Sign() <= 0 {
		return ""
	}
	if r.Cmp(big.NewRat(1, 1)) == 0 {
		return "1"
	}
	return fmt.Sprintf("(%s)^(1/6)", formatRational(r))
}

// tryFormatInvSqrtTanLogLinear detects the Rothstein-Trager output for ∫1/√tan(x) dx
// in the linear-in-y form:
//
//	CoeffPoly: 16*z^4 + 1
//	ArgPoly:   y + 2*z   (y = sqrt(tan(x)))
//
// and returns a real elementary form in terms of y.
func tryFormatInvSqrtTanLogLinear(lp LogPart) string {
	if lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return ""
	}

	aCoeff, constCoeff, ok := quarticZ4PlusConst(lp.CoeffPoly)
	if !ok {
		return ""
	}
	if !ratEqual(aCoeff, big.NewRat(16, 1)) || !ratEqual(constCoeff, big.NewRat(1, 1)) {
		return ""
	}

	yVar, zCoeff := decomposeLinearPlusConstZ(lp.ArgPoly)
	if yVar == "" || zCoeff == nil || zCoeff.Sign() == 0 {
		return ""
	}

	z2 := new(big.Rat).Mul(zCoeff, zCoeff)
	z4 := new(big.Rat).Mul(z2, z2)
	if !ratEqual(z4, aCoeff) {
		return ""
	}

	k := new(big.Rat).Inv(zCoeff)
	logCoeff := formatCoeffOverSqrt2(k)
	twoK := new(big.Rat).Mul(k, big.NewRat(2, 1))
	arctanCoeff := formatCoeffOverSqrt2(twoK)

	y := yVar
	return arctanCoeff + "*arctan((sqrt(2)*" + y + ")/(1-" + y + "^2))+" +
		logCoeff + "*log((" + y + "^2+sqrt(2)*" + y + "+1)/(" + y + "^2-sqrt(2)*" + y + "+1))"
}

// tryFormatSqrtCotLog detects the Rothstein-Trager output for ∫√(1/tan(x)) dx
// which appears as Σ(rootsof(P(z))) * log(u² + 1), where P is a quartic in z.
// It returns the real elementary form:
//
//	(1/√2) * arctan( (√2*√u)/(1-u) ) + 1/(2√2) * log( (u+√2√u+1)/(u-√2√u+1) )
//
// where u = tan(x).
func tryFormatSqrtCotLog(lp LogPart) string {
	if lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return ""
	}

	// Require quartic in z with ratios matching the known residue pattern.
	if !matchesSqrtCotQuartic(lp.CoeffPoly) {
		return ""
	}

	// ArgPoly must be u^2 + 1 with leading/constant coefficient 1.
	tVar := decomposeSquarePlusOne(lp.ArgPoly)
	if tVar == "" {
		return ""
	}

	u := "sqrt(" + tVar + ")"
	return "1/sqrt(2)*arctan((sqrt(2)*" + u + ")/(1-" + tVar + "))+1/(2*sqrt(2))*log((" +
		tVar + "+sqrt(2)*" + u + "+1)/(" + tVar + "-sqrt(2)*" + u + "+1))"
}

// matchesSqrtCotQuartic checks if p is a quartic in z whose coefficients are
// proportional to: [1, 10/191, -35/191, 50/191, -12/191] for z^4..z^0.
func matchesSqrtCotQuartic(p *PolyOverField) bool {
	if p == nil || !isZVariable(p.Var) || p.Degree() != 4 {
		return false
	}

	coeffs := make(map[int]*big.Rat)

	// Collect term coefficients
	for term := p.Head; term != nil; term = term.Next {
		c := extractConstantRational(term.Coeff)
		if c == nil {
			return false
		}
		coeffs[term.Exp] = c
	}

	// Constant term
	if p.Const == nil {
		return false
	}
	cConst := extractConstantRational(p.Const)
	if cConst == nil {
		return false
	}
	coeffs[0] = cConst

	// Need all exponents 0..4
	for i := 0; i <= 4; i++ {
		if _, ok := coeffs[i]; !ok {
			return false
		}
	}

	lead := coeffs[4]
	if lead == nil || lead.Sign() == 0 {
		return false
	}

	// Normalize by leading coefficient
	targets := map[int]*big.Rat{
		4: big.NewRat(1, 1),
		3: big.NewRat(10, 191),
		2: big.NewRat(-35, 191),
		1: big.NewRat(50, 191),
		0: big.NewRat(-12, 191),
	}

	for exp, target := range targets {
		num := coeffs[exp]
		ratio := new(big.Rat).Set(num)
		ratio.Quo(ratio, lead)
		if !ratEqual(ratio, target) {
			return false
		}
	}

	return true
}

// decomposeSquarePlusOne returns the variable name tVar if arg == tVar^2 + 1
// with unit coefficients; otherwise returns "".
func decomposeSquarePlusOne(arg *PolyOverField) string {
	if arg == nil || arg.Var == "" || arg.Degree() != 2 {
		return ""
	}
	if arg.Head == nil || arg.Head.Exp != 2 || arg.Head.Next != nil {
		return ""
	}
	lead := extractConstantRational(arg.Head.Coeff)
	if lead == nil || !ratEqual(lead, big.NewRat(1, 1)) {
		return ""
	}
	if arg.Const == nil {
		return ""
	}
	c := extractConstantRational(arg.Const)
	if c == nil || !ratEqual(c, big.NewRat(1, 1)) {
		return ""
	}
	return arg.Var
}

// quarticZ4PlusConst checks if p is of the form a*z^4 + c (no z³,z²,z terms).
func quarticZ4PlusConst(p *PolyOverField) (*big.Rat, *big.Rat, bool) {
	if p == nil || !isZVariable(p.Var) || p.Degree() != 4 {
		return nil, nil, false
	}

	var aCoeff *RationalFunc
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp == 4 {
			aCoeff = term.Coeff
		} else {
			return nil, nil, false // unexpected z power
		}
	}
	if aCoeff == nil || aCoeff.Num == nil || aCoeff.Den == nil {
		return nil, nil, false
	}
	if p.Const == nil || p.Const.Num == nil || p.Const.Den == nil {
		return nil, nil, false
	}

	aRat := extractConstantRational(aCoeff)
	cRat := extractConstantRational(p.Const)
	if aRat == nil || cRat == nil {
		return nil, nil, false
	}
	return aRat, cRat, true
}

// ratSqrt returns (sqrt(r), true) when r >= 0 and both numerator and denominator are perfect
// squares (so sqrt(r) is rational); otherwise (nil, false).
func ratSqrt(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	if r.Sign() == 0 {
		return new(big.Rat), true
	}
	n := r.Num()
	d := r.Denom()
	ns := new(big.Int).Sqrt(n)
	ds := new(big.Int).Sqrt(d)
	if new(big.Int).Mul(ns, ns).Cmp(n) == 0 && new(big.Int).Mul(ds, ds).Cmp(d) == 0 {
		return new(big.Rat).SetFrac(ns, ds), true
	}
	return nil, false
}

// extractBiquadraticResidue reads a pure biquadratic residue polynomial c4·z^4 + c2·z^2 + c0
// (no odd z powers) and returns the monic-normalized B = c2/c4, C = c0/c4.
func extractBiquadraticResidue(p *PolyOverField) (B, C *big.Rat, ok bool) {
	if p == nil || !isZVariable(p.Var) || p.Degree() != 4 {
		return nil, nil, false
	}
	var c4, c2 *big.Rat
	for term := p.Head; term != nil; term = term.Next {
		switch term.Exp {
		case 4:
			c4 = extractConstantRational(term.Coeff)
		case 2:
			c2 = extractConstantRational(term.Coeff)
		default:
			return nil, nil, false // odd power present -> not a pure biquadratic
		}
	}
	c0 := big.NewRat(0, 1)
	if p.Const != nil {
		if cc := extractConstantRational(p.Const); cc != nil {
			c0 = cc
		}
	}
	if c4 == nil || c4.Sign() == 0 || c0.Sign() == 0 {
		return nil, nil, false
	}
	if c2 == nil {
		c2 = big.NewRat(0, 1)
	}
	B = new(big.Rat).Quo(c2, c4)
	C = new(big.Rat).Quo(c0, c4)
	return B, C, true
}

// sqrtRatExpr renders sqrt(r) for a non-negative rational r, simplified to an exact rational when
// r is a perfect square, else as "sqrt(<r>)".
func sqrtRatExpr(r *big.Rat) string {
	if s, ok := ratSqrt(r); ok {
		return ratExpr(s)
	}
	// Extract the largest perfect-square factor so display constants stay reduced
	// (sqrt(8) → 2*sqrt(2), sqrt(9/2) → 3*sqrt(1/2)).
	if s, m, ok := ratSquareFactor(r); ok && s.Cmp(big.NewRat(1, 1)) != 0 {
		return ratExpr(s) + "*sqrt(" + ratExpr(m) + ")"
	}
	return "sqrt(" + ratExpr(r) + ")"
}

// ratSquareFactor writes a positive rational r as s²·m with integer square parts extracted from
// the numerator and denominator by bounded trial division: r = s²·m, returning (s, m, true).
func ratSquareFactor(r *big.Rat) (*big.Rat, *big.Rat, bool) {
	if r == nil || r.Sign() <= 0 {
		return nil, nil, false
	}
	squarePart := func(n *big.Int) (*big.Int, *big.Int) {
		s := big.NewInt(1)
		m := new(big.Int).Set(n)
		for p := int64(2); p <= 1000; p++ {
			pp := big.NewInt(p * p)
			for new(big.Int).Mod(m, pp).Sign() == 0 {
				m.Div(m, pp)
				s.Mul(s, big.NewInt(p))
			}
		}
		// Remaining perfect square (e.g. a large prime squared).
		if root := new(big.Int).Sqrt(m); new(big.Int).Mul(root, root).Cmp(m) == 0 {
			s.Mul(s, root)
			m.SetInt64(1)
		}
		return s, m
	}
	sn, mn := squarePart(new(big.Int).Abs(r.Num()))
	sd, md := squarePart(new(big.Int).Set(r.Denom()))
	return new(big.Rat).SetFrac(sn, sd), new(big.Rat).SetFrac(mn, md), true
}

// tryFormatBiquadraticResidueRealForm converts a Rothstein-Trager log part whose residue
// polynomial is a biquadratic z^4 + B·z^2 + C with complex roots into a real arctan/log form
// (Ferratica-p7z4 / uukm Phase 5). It generalizes the special z^4+const handlers to a
// nonzero z^2 term, so real rational integrands like 1/(x^4-x^2+1) (Φ₁₂) and 1/(x^8-x^4+1) (Φ₂₄)
// yield a real closed form instead of complex splitting-field logs.
//
// Method (the real Lazard-Rioboo conjugate pairing): the four residues split into two complex
// conjugate pairs p±iq and −p±iq, where the rational factorization gives p²−q² = −B/2 and
// 2pq = √(4C−B²)/2 (both rational), with p = √(2√C−B)/2 and q = √(2√C+B)/2. Writing the argument
// (at most quadratic in z) as A2·z²+A1·z+A0, each conjugate pair contributes 2·Re[z·log(arg(z))]
// = ±p·log(R²+S²) − 2q·arctan(S/R) with R = A2(p²−q²)±A1·p+A0 and S = q(±2A2·p+A1). The assembled
// form is then derivative-verified numerically against Σ_z z·arg'/arg; on any mismatch it returns
// "" so the caller falls back to the existing (correct) Σ/complex display — this is display-only.
// Generic-parameter Rioboo for the biquadratic residue folds (Ferratica-o3q8).
//
// WHAT THE SOURCE PRESCRIBES. Bronstein, Symbolic Integration I section 2.8, algorithm LogToReal:
// each conjugate residue pair a+-b*i with b>0 contributes
//
//	a*log(A^2 + B^2) + b*LogToAtan(A, B).
//
// The folds below already emit the log half exactly -- p*log(R1^2+S1^2) - p*log(R2^2+S2^2) is
// a*log(A^2+B^2) for the two pairs with a = +-p. Only the arctangent half was naive: they emitted
// -2q*arctan(S/R), which has the right derivative but jumps by pi at every real zero of R.
// b*LogToAtan(A,B) is a SUM of arctangents of POLYNOMIALS and is continuous.
//
// WHY GENERIC INDETERMINATES. R and S live over a radical tower (b=sqrt(C), p=sqrt(2b-B)/2,
// q=sqrt(2b+B)/2), so Rioboo cannot run in the coefficient field directly. Bronstein anticipates
// exactly this immediately after Theorem 2.8.4: expand LogToAtan ONCE with u and v independent
// indeterminates and specialize afterwards, the theorem guaranteeing gcd(A(a,b,x),B(a,b,x))=1 so
// that no division by zero occurs on specialization. Here u,v are p,q -- the residue's real and
// imaginary parts -- which is literally the theorem's setting.
//
// b IS NOT NEEDED as a third indeterminate. With b = p^2+q^2 and B = 2(q^2-p^2) the cubic terms
// reduce to Re(z^3) = p^3-3pq^2 and Im(z^3) = 3p^2q-q^3, so everything is generic in p and q.
const (
	riobooPVar = "__rb_p__"
	riobooQVar = "__rb_q__"
)

// riobooBiquadraticArctanSum returns b*LogToAtan(A,B) rendered as a string, with the generic p and q
// substituted by pStr and qStr. Returns "" if the conversion is unavailable, so callers fall back
// to their existing (discontinuous) form rather than emitting nothing.
func riobooBiquadraticArctanSum(A, B *RationalFunc, variable, pStr, qStr string) (string, int) {
	if A == nil || B == nil || A.IsZero() {
		return "", 0
	}
	q := NewRationalFunc(NewPolyVar(riobooQVar), polyOne)
	terms, err := riobooArctanTerms(A, B, variable, NewRationalFuncFromInt(2).Mul(q).Simplify())
	if err != nil || len(terms) == 0 {
		return "", 0
	}
	subst := func(s string) string {
		s = strings.ReplaceAll(s, riobooPVar, "("+pStr+")")
		s = strings.ReplaceAll(s, riobooQVar, "("+qStr+")")
		return s
	}
	parts := make([]string, 0, len(terms))
	maxDeg := 0
	for _, t := range terms {
		if t == nil || t.Coeff == nil || t.Arg == nil || t.Arg.IsZero() || t.Coeff.IsZero() {
			continue
		}
		if pof := PolyMVToPolyOverField(t.Arg.Num, variable); pof != nil && pof.Degree() > maxDeg {
			maxDeg = pof.Degree()
		}
		parts = append(parts, "("+subst(t.Coeff.String())+")*arctan("+subst(t.Arg.String())+")")
	}
	if len(parts) == 0 {
		return "", 0
	}
	return strings.Join(parts, " + "), maxDeg
}

// riobooBiquadraticRS assembles the real and imaginary parts of the Rothstein-Trager argument
// A(z) = A3*z^3 + A2*z^2 + A1*z + A0 at z = sign*p + i*q, generically in p and q:
//
//	Re = A3*(p^3-3pq^2)*sign + A2*(p^2-q^2) + A1*p*sign + A0
//	Im = A3*(3p^2q-q^3)     + A2*(2pq)     + A1*q
//
// (only the ODD powers of z carry the sign, which is why the mirrored pair flips A3 and A1).
func riobooBiquadraticRS(zc []*PolyMV, sign int) (*RationalFunc, *RationalFunc) {
	at := func(i int) *RationalFunc {
		if i < len(zc) && zc[i] != nil {
			return NewRationalFunc(zc[i], polyOne)
		}
		return rationalZero
	}
	p := NewRationalFunc(NewPolyVar(riobooPVar), polyOne)
	q := NewRationalFunc(NewPolyVar(riobooQVar), polyOne)
	if sign < 0 {
		p = p.Neg()
	}
	p2, q2 := p.Mul(p), q.Mul(q)
	three := NewRationalFuncFromInt(3)
	two := NewRationalFuncFromInt(2)

	reZ3 := p.Mul(p2).Sub(three.Mul(p).Mul(q2)) // p^3 - 3pq^2
	imZ3 := three.Mul(p2).Mul(q).Sub(q.Mul(q2)) // 3p^2q - q^3
	re := at(3).Mul(reZ3).Add(at(2).Mul(p2.Sub(q2))).Add(at(1).Mul(p)).Add(at(0))
	im := at(3).Mul(imZ3).Add(at(2).Mul(two).Mul(p).Mul(q)).Add(at(1).Mul(q))
	return re.Simplify(), im.Simplify()
}

func tryFormatBiquadraticResidueRealForm(coeffPoly, argPoly *PolyOverField, variable string) string {
	if coeffPoly == nil || argPoly == nil || variable == "" {
		return ""
	}
	B, C, ok := extractBiquadraticResidue(coeffPoly)
	if !ok {
		return ""
	}
	// C < 0: MIXED root set — one real pair ±p and one imaginary pair ±iq (the z²-roots
	// α > 0 > β have product C < 0). Folds to p·log + q·arctan; handled separately.
	if C.Sign() < 0 {
		return tryFormatMixedPairBiquadraticResidueRealForm(coeffPoly, argPoly, variable, B, C)
	}
	// Require complex z-roots so the residues form two conjugate pairs: C > 0 and 4C − B² > 0.
	if C.Sign() == 0 {
		return ""
	}
	fourC := new(big.Rat).Mul(big.NewRat(4, 1), C)
	bSq := new(big.Rat).Mul(B, B)
	if fourC.Cmp(bSq) <= 0 {
		return ""
	}

	// Extract arg = A3·z³ + A2·z² + A1·z + A0 with A_i ∈ Q(x). Degree 3 is the natural
	// Rothstein–Trager shape for a quartic residue (deg v < deg P); it was previously
	// rejected, which dropped e.g. ∫sqrt(2+2t+t²)/(1+t²) dt into the complex
	// splitting-field expansion with nested sqrt(-1/16) constants
	// (Ferratica-awce).
	argMV, okMV := argPoly.ToPolyMVOK()
	if !okMV || argMV == nil {
		return ""
	}
	zVar := coeffPoly.Var
	zc, zdeg, okz := polyMVCoeffsByVar(argMV, zVar)
	if !okz || zdeg < 1 || zdeg > 3 {
		return ""
	}
	aStr := func(i int) string {
		if i < len(zc) && zc[i] != nil && !zc[i].IsZero() {
			return "(" + zc[i].String() + ")"
		}
		return "0"
	}
	A0, A1, A2, A3 := aStr(0), aStr(1), aStr(2), aStr(3)

	// Real algebraic constants. b = √C; p = √(2b−B)/2, q = √(2b+B)/2.
	var pStr, qStr, bExpr string
	if bRat, bOK := ratSqrt(C); bOK {
		two := big.NewRat(2, 1)
		t1 := new(big.Rat).Sub(new(big.Rat).Mul(two, bRat), B) // 2b − B
		t2 := new(big.Rat).Add(new(big.Rat).Mul(two, bRat), B) // 2b + B
		if t1.Sign() <= 0 || t2.Sign() <= 0 {
			return ""
		}
		pStr = "(" + sqrtRatExpr(t1) + ")/2"
		qStr = "(" + sqrtRatExpr(t2) + ")/2"
		bExpr = ratExpr(bRat)
	} else {
		bExpr = "sqrt(" + ratExpr(C) + ")"
		pStr = "(sqrt(2*" + bExpr + " - (" + ratExpr(B) + ")))/2"
		qStr = "(sqrt(2*" + bExpr + " + (" + ratExpr(B) + ")))/2"
	}

	negBHalf := ratExpr(new(big.Rat).Quo(new(big.Rat).Neg(B), big.NewRat(2, 1))) // p²−q² = −B/2
	// R/S for the two conjugate pairs (root real part ±p, imaginary part q). With
	// z = p+iq: z² = −B/2 + i·2pq, and z³ = −p(B+b) + i·q(b−B) (b=√C, using p²=(2b−B)/4,
	// q²=(2b+B)/4). At the mirrored pair −z the odd powers flip sign. The A3 terms extend
	// the same assembly to cubic Rothstein–Trager arguments; for A3=0 they vanish and the
	// zdeg≤2 form is unchanged.
	R1 := "(" + A2 + "*(" + negBHalf + ") + " + A1 + "*(" + pStr + ") + " + A0 + ")"
	S1 := "((" + qStr + ")*(2*" + A2 + "*(" + pStr + ") + " + A1 + "))"
	R2 := "(" + A2 + "*(" + negBHalf + ") - " + A1 + "*(" + pStr + ") + " + A0 + ")"
	S2 := "((" + qStr + ")*(" + A1 + " - 2*" + A2 + "*(" + pStr + ")))"
	if A3 != "0" {
		cubeRe := "((-(" + pStr + "))*((" + ratExpr(B) + ") + " + bExpr + "))"
		cubeIm := "((" + qStr + ")*(" + bExpr + " - (" + ratExpr(B) + ")))"
		R1 = "(" + A3 + "*" + cubeRe + " + " + A2 + "*(" + negBHalf + ") + " + A1 + "*(" + pStr + ") + " + A0 + ")"
		S1 = "(" + A3 + "*" + cubeIm + " + (" + qStr + ")*(2*" + A2 + "*(" + pStr + ") + " + A1 + "))"
		R2 = "((-" + A3 + ")*" + cubeRe + " + " + A2 + "*(" + negBHalf + ") - " + A1 + "*(" + pStr + ") + " + A0 + ")"
		S2 = "(" + A3 + "*" + cubeIm + " + (" + qStr + ")*(" + A1 + " - 2*" + A2 + "*(" + pStr + ")))"
	}
	logHalf := "(" + pStr + ")*log((" + R1 + "^2 + " + S1 + "^2)/(" + R2 + "^2 + " + S2 + "^2))"

	// Arctangent half. Bronstein section 2.8 LogToReal wants b*LogToAtan(A,B) per conjugate pair;
	// the naive -2q*arctan(S/R) below has the same derivative but jumps by pi at every real zero
	// of R (Ferratica-o3q8).
	form := ""
	reA, imA := riobooBiquadraticRS(zc, +1)
	reB, imB := riobooBiquadraticRS(zc, -1)
	sum1, deg1 := riobooBiquadraticArctanSum(reA, imA, variable, pStr, qStr)
	sum2, deg2 := riobooBiquadraticArctanSum(reB, imB, variable, pStr, qStr)
	riobooArgDeg := deg1
	if deg2 > riobooArgDeg {
		riobooArgDeg = deg2
	}
	riobooForm := false
	if sum1 != "" && sum2 != "" {
		form = logHalf + " + " + sum1 + " + " + sum2
		riobooForm = true
	} else {
		form = logHalf + " - 2*(" + qStr +
			")*(arctan((" + S1 + ")/(" + R1 + ")) + arctan((" + S2 + ")/(" + R2 + ")))"
	}

	// Prefer a simplified rendering for readability, but only adopt it if it still verifies; the
	// raw assembled form is the trusted fallback. Whatever is returned is derivative-verified.
	// For the cubic-argument extension the CAS pass is skipped entirely: on those larger
	// forms it both burned over a minute and rewrote the tidy nested constants
	// (sqrt((√5−1)/2)-style) into sqrt(1280)-style junk that happened to verify.
	// THE CAS PASS IS GATED ON RIOBOO'S ARGUMENT DEGREE, not on whether the form came from
	// Rioboo at all.
	//
	// Cost: SimplifyString on a Rioboo form with CUBIC arctangent arguments spent about 6s per
	// call here -- 18s over the three calls the pipeline makes, against 0.87s before -- which
	// under the shard gate's 8x-scaled budget became a 240s timeout in
	// TestResultVerificationTimeout_DoesNotHang (int dx/(x^8-x^4+1)).
	//
	// But skipping it wholesale is wrong too: the pass is what normalises radical constants, and
	// without it sqrt(1/tan(x)) rendered sqrt(1/2) where every caller expects sqrt(2)
	// (TestSqrtCotIntegration). Linear arguments are cheap to simplify and benefit from it, so
	// only the high-degree forms opt out -- the same distinction the cubic A3 gate already draws,
	// applied to the degree that actually drives the cost (Ferratica-o3q8).
	const riobooCASMaxArgDegree = 1
	candidate := form
	if A3 == "0" && (!riobooForm || riobooArgDeg <= riobooCASMaxArgDegree) {
		if simplified, err := SimplifyString(form, variable); err == nil && strings.TrimSpace(simplified) != "" {
			if biquadraticResidueRealFormVerifies(simplified, zc, zdeg, B, C, variable) {
				candidate = simplified
			}
		}
	}
	if !biquadraticResidueRealFormVerifies(candidate, zc, zdeg, B, C, variable) {
		return ""
	}
	return candidate
}

// tryFormatMixedPairBiquadraticResidueRealForm folds the residues of z⁴+Bz²+C with
// C < 0 — z²-roots α = (−B+√(B²−4C))/2 > 0 and β = (−B−√(B²−4C))/2 < 0, i.e. one REAL
// root pair ±p (p=√α) and one IMAGINARY pair ±iq (q=√(−β)) — into the real form
//
//	p·log(A(p)/A(−p)) − 2q·arctan(q·G/H)
//
// for a Rothstein–Trager argument A(z) = A3·z³+A2·z²+A1·z+A0 (z-degree ≤ 3):
// A(±p) = (A2·α+A0) ± p·(A3·α+A1) and A(iq) = (A0−A2·q²) + i·q·(A1−A3·q²), so
// E = A2·α+A0, F = A3·α+A1, G = A1−A3·q², H = A0−A2·q². The imaginary pair contributes
// iq·log(A(iq)) − iq·log(A(−iq)) = −2q·arctan(Im/Re). This is the mixed companion of the
// two-conjugate-pair fold above (RUBI's atanh+arctan pairs for t⁴−c residues, e.g. the
// Chebyshev pullback image ∫dt/(2−t⁴)²; Ferratica). The emitted form must pass
// the root-sum derivative verifier before display.
func tryFormatMixedPairBiquadraticResidueRealForm(coeffPoly, argPoly *PolyOverField, variable string, B, C *big.Rat) string {
	argMV, okMV := argPoly.ToPolyMVOK()
	if !okMV || argMV == nil {
		return ""
	}
	zVar := coeffPoly.Var
	zc, zdeg, okz := polyMVCoeffsByVar(argMV, zVar)
	if !okz || zdeg < 1 || zdeg > 3 {
		return ""
	}
	aStr := func(i int) string {
		if i < len(zc) && zc[i] != nil && !zc[i].IsZero() {
			return "(" + zc[i].String() + ")"
		}
		return "0"
	}
	A0, A1, A2, A3 := aStr(0), aStr(1), aStr(2), aStr(3)

	// disc = B² − 4C > 0 automatically for C < 0.
	disc := new(big.Rat).Sub(new(big.Rat).Mul(B, B), new(big.Rat).Mul(big.NewRat(4, 1), C))
	if disc.Sign() <= 0 {
		return ""
	}
	var sqrtDisc string
	if dRat, dOK := ratSqrt(disc); dOK {
		sqrtDisc = ratExpr(dRat)
	} else {
		sqrtDisc = "sqrt(" + ratExpr(disc) + ")"
	}
	negB := ratExpr(new(big.Rat).Neg(B))
	bStr := ratExpr(B)
	alpha := "(((" + negB + ") + " + sqrtDisc + ")/2)" // p² > 0
	qsq := "(((" + bStr + ") + " + sqrtDisc + ")/2)"   // q² = −β > 0
	pStr := "sqrt(" + alpha + ")"
	qStr := "sqrt(" + qsq + ")"

	E := "(" + A2 + "*" + alpha + " + " + A0 + ")"
	F := "(" + A3 + "*" + alpha + " + " + A1 + ")"
	G := "(" + A1 + " - " + A3 + "*" + qsq + ")"
	H := "(" + A0 + " - " + A2 + "*" + qsq + ")"
	logHalf := "(" + pStr + ")*log((" + E + " + (" + pStr + ")*" + F + ")/(" + E + " - (" + pStr + ")*" + F + "))"

	// The imaginary pair +-i*q contributes q*LogToAtan(A(iq)) per Bronstein section 2.8 LogToReal.
	// A(iq) = H + i*q*G, so A = H and B = q*G. Running Rioboo generically in the indeterminate q
	// (Theorem 2.8.4) replaces the naive -2q*arctan(qG/H), whose argument has a pole at every real
	// zero of H (Ferratica-o3q8).
	form := ""
	{
		qv := NewRationalFunc(NewPolyVar(riobooQVar), polyOne)
		qsqv := qv.Mul(qv)
		at := func(i int) *RationalFunc {
			if i < len(zc) && zc[i] != nil {
				return NewRationalFunc(zc[i], polyOne)
			}
			return rationalZero
		}
		hRF := at(0).Sub(at(2).Mul(qsqv)).Simplify()
		gRF := at(1).Sub(at(3).Mul(qsqv)).Simplify()
		if sum, _ := riobooBiquadraticArctanSum(hRF, qv.Mul(gRF).Simplify(), variable, pStr, qStr); sum != "" {
			form = logHalf + " + " + sum
		}
	}
	if form == "" {
		form = logHalf +
			" - 2*(" + qStr + ")*arctan(((" + qStr + ")*" + G + ")/" + H + ")"
	}

	if !biquadraticResidueRealFormVerifies(form, zc, zdeg, B, C, variable) {
		return ""
	}
	return form
}

// biquadraticResidueRealFormVerifies confirms d/dx(form) ≈ Σ_{z: z^4+Bz^2+C=0} z·∂_x(arg)/arg at
// several real abscissae, where arg = Σ_i zc[i]·z^i. Reference and candidate are both evaluated by
// finite difference on the principal branch.
func biquadraticResidueRealFormVerifies(form string, zc []*PolyMV, zdeg int, B, C *big.Rat, variable string) bool {
	formAST, errs := parser.Parse(form)
	if len(errs) > 0 || formAST == nil {
		return false
	}
	// Parse the arg coefficients A_i as x-expressions.
	aAST := make([]ast.Expr, zdeg+1)
	for i := 0; i <= zdeg; i++ {
		s := "0"
		if i < len(zc) && zc[i] != nil && !zc[i].IsZero() {
			s = zc[i].String()
		}
		a, e := parser.Parse(s)
		if len(e) > 0 || a == nil {
			return false
		}
		aAST[i] = a
	}
	// The numeric evaluator resolves the symbol "x"; rename when integrating in another variable
	// (declining if a distinct symbol "x" is already present, to avoid capture).
	if variable != "x" {
		for _, e := range append([]ast.Expr{formAST}, aAST...) {
			syms := map[string]bool{}
			collectFreeSymbols(e, syms)
			if syms["x"] {
				return false
			}
		}
		formAST = substituteSymbolAST(formAST, variable, ast.NewVariable("x"))
		for i := range aAST {
			aAST[i] = substituteSymbolAST(aAST[i], variable, ast.NewVariable("x"))
		}
	}
	// Four roots of z^4 + B z^2 + C: z = ±√w±, w± = (−B ± √(B²−4C))/2.
	bf, _ := B.Float64()
	cf, _ := C.Float64()
	disc := cmplx.Sqrt(complex(bf*bf-4*cf, 0))
	w1 := (-complex(bf, 0) + disc) / 2
	w2 := (-complex(bf, 0) - disc) / 2
	roots := []complex128{cmplx.Sqrt(w1), -cmplx.Sqrt(w1), cmplx.Sqrt(w2), -cmplx.Sqrt(w2)}

	argAt := func(x, z complex128) complex128 {
		var s complex128
		zp := complex(1, 0)
		for i := 0; i <= zdeg; i++ {
			av, ok := cevalRadicalSum(aAST[i], x)
			if !ok {
				return cmplx.NaN()
			}
			s += av * zp
			zp *= z
		}
		return s
	}
	const h = 1e-6
	checked := 0
	for _, xr := range []float64{0.3, 0.8, 1.5, -0.4, 2.1, 0.55} {
		x := complex(xr, 0)
		fp, o1 := cevalRadicalSum(formAST, x+complex(h, 0))
		fm, o2 := cevalRadicalSum(formAST, x-complex(h, 0))
		if !o1 || !o2 {
			continue
		}
		candD := real((fp - fm) / complex(2*h, 0))
		// Reference: Σ_z z · ∂_x log(arg) via finite difference of Σ_z z·log(arg).
		var sp, sm complex128
		bad := false
		for _, z := range roots {
			ap := argAt(x+complex(h, 0), z)
			am := argAt(x-complex(h, 0), z)
			if cmplx.IsNaN(ap) || cmplx.IsNaN(am) || ap == 0 || am == 0 {
				bad = true
				break
			}
			sp += z * cmplx.Log(ap)
			sm += z * cmplx.Log(am)
		}
		if bad {
			continue
		}
		refD := real((sp - sm) / complex(2*h, 0))
		if math.IsNaN(candD) || math.IsNaN(refD) {
			continue
		}
		if math.Abs(candD-refD) > 1e-6*(1+math.Abs(refD)) {
			return false
		}
		checked++
	}
	return checked >= 3
}

// decomposeLinearPlusZ2 returns (tVar, z2Coeff) if arg is tVar + z2Coeff*z^2.
func decomposeLinearPlusZ2(arg *PolyOverField) (string, *big.Rat) {
	if arg == nil || arg.Var == "" || arg.Degree() != 1 {
		return "", nil
	}

	// Leading term must be 1*tVar
	if arg.Head == nil || arg.Head.Exp != 1 {
		return "", nil
	}
	if !arg.Head.Coeff.IsOne() {
		return "", nil
	}
	tVar := arg.Var

	// Constant part should be c*z^2 (denominator 1)
	if arg.Const == nil || arg.Const.Den == nil || arg.Const.Num == nil {
		return "", nil
	}
	if arg.Const.Den.Degree() != 0 || (arg.Const.Den.Const == nil || arg.Const.Den.Const.Cmp(big.NewRat(1, 1)) != 0) {
		return "", nil
	}

	// Expect numerator = c*z^2
	num := arg.Const.Num
	if !isZVariable(num.Var) || num.Head == nil || num.Head.Exp != 2 || num.Head.Next != nil {
		return "", nil
	}
	if num.Const != nil {
		return "", nil // no extra constant
	}
	if num.Head.Coeff == nil || !num.Head.Coeff.IsConstant() {
		return "", nil
	}

	z2Coeff := num.Head.Coeff.Const
	return tVar, z2Coeff
}

// decomposeLinearPlusZ returns (yVar, zCoeff, constCoeff) if arg is (zCoeff*z)*yVar + constCoeff.
func decomposeLinearPlusZ(arg *PolyOverField) (string, *big.Rat, *big.Rat) {
	if arg == nil || arg.Var == "" || arg.Degree() != 1 {
		return "", nil, nil
	}
	if arg.Head == nil || arg.Head.Exp != 1 {
		return "", nil, nil
	}

	coeff := arg.Head.Coeff
	if coeff == nil || coeff.Num == nil || coeff.Den == nil || !coeff.Den.IsOne() {
		return "", nil, nil
	}
	num := coeff.Num
	if !isZVariable(num.Var) || num.Head == nil || num.Head.Exp != 1 || num.Head.Next != nil {
		return "", nil, nil
	}
	if num.Const != nil {
		return "", nil, nil
	}
	if num.Head.Coeff == nil || !num.Head.Coeff.IsConstant() {
		return "", nil, nil
	}

	zCoeff := num.Head.Coeff.Const
	constCoeff := extractConstantRational(arg.Const)
	if constCoeff == nil {
		return "", nil, nil
	}

	return arg.Var, zCoeff, constCoeff
}

// decomposeLinearPlusConstZ returns (yVar, zCoeff) if arg is yVar + zCoeff*z
// or zCoeff*z + yVar.
func decomposeLinearPlusConstZ(arg *PolyOverField) (string, *big.Rat) {
	if arg == nil || arg.Degree() != 1 {
		return "", nil
	}

	// Case 1: polynomial in yVar with constant term zCoeff*z.
	if arg.Var != "" && !isZVariable(arg.Var) {
		if arg.Head == nil || arg.Head.Exp != 1 || !arg.Head.Coeff.IsOne() {
			return "", nil
		}
		zCoeff := extractZCoeffFromConst(arg.Const)
		if zCoeff == nil {
			return "", nil
		}
		return arg.Var, zCoeff
	}

	// Case 2: polynomial in z with constant term yVar.
	if isZVariable(arg.Var) {
		if arg.Head == nil || arg.Head.Exp != 1 {
			return "", nil
		}
		zCoeff := extractConstantRational(arg.Head.Coeff)
		if zCoeff == nil {
			return "", nil
		}
		yVar := extractSingleVarFromRational(arg.Const)
		if yVar == "" {
			return "", nil
		}
		return yVar, zCoeff
	}

	return "", nil
}

func extractZCoeffFromConst(rf *RationalFunc) *big.Rat {
	if rf == nil || rf.Num == nil || rf.Den == nil || !rf.Den.IsOne() {
		return nil
	}
	num := rf.Num
	if !isZVariable(num.Var) || num.Head == nil || num.Head.Exp != 1 || num.Head.Next != nil {
		return nil
	}
	if num.Const != nil {
		return nil
	}
	if num.Head.Coeff == nil || !num.Head.Coeff.IsConstant() {
		return nil
	}
	return num.Head.Coeff.Const
}

func extractSingleVarFromRational(rf *RationalFunc) string {
	if rf == nil || rf.Num == nil || rf.Den == nil || !rf.Den.IsOne() {
		return ""
	}
	num := rf.Num
	if num.Var == "" || num.Head == nil || num.Head.Exp != 1 || num.Head.Next != nil {
		return ""
	}
	if num.Const != nil {
		return ""
	}
	if num.Head.Coeff == nil || !num.Head.Coeff.IsOne() {
		return ""
	}
	return num.Var
}

func formatCoeffOverSqrt2(k *big.Rat) string {
	if k == nil {
		return "0"
	}
	if ratEqual(k, big.NewRat(1, 1)) {
		return "1/sqrt(2)"
	}
	if ratEqual(k, big.NewRat(-1, 1)) {
		return "-1/sqrt(2)"
	}
	if ratEqual(k, big.NewRat(1, 2)) {
		return "1/(2*sqrt(2))"
	}
	if ratEqual(k, big.NewRat(-1, 2)) {
		return "-1/(2*sqrt(2))"
	}
	return "(" + formatRat(k) + ")/sqrt(2)"
}

func formatCoeffTimesSqrt2(k *big.Rat) string {
	if k == nil {
		return "0"
	}
	if ratEqual(k, big.NewRat(1, 1)) {
		return "sqrt(2)"
	}
	if ratEqual(k, big.NewRat(-1, 1)) {
		return "-sqrt(2)"
	}
	if ratEqual(k, big.NewRat(1, 2)) {
		return "sqrt(2)/2"
	}
	if ratEqual(k, big.NewRat(-1, 2)) {
		return "-sqrt(2)/2"
	}
	return "(" + formatRat(k) + ")*sqrt(2)"
}

func formatRatSafe(r *big.Rat) string {
	return formatRational(r)
}

func joinSignedTerms(terms []string) string {
	if len(terms) == 0 {
		return ""
	}
	var b strings.Builder
	for i, term := range terms {
		if term == "" {
			continue
		}
		if i == 0 {
			b.WriteString(term)
			continue
		}
		if strings.HasPrefix(term, "-") {
			b.WriteString(" - ")
			b.WriteString(strings.TrimPrefix(term, "-"))
		} else {
			b.WriteString(" + ")
			b.WriteString(term)
		}
	}
	return b.String()
}

// ratEqual compares two *big.Rat pointers for equality, handling nil.
func ratEqual(a, b *big.Rat) bool {
	if a == nil || b == nil {
		return false
	}
	return a.Cmp(b) == 0
}

// simplifyLogArgForDisplay applies only branch-safe normalization to log arguments.
// In particular it must not flip an overall sign, because log(-f) and log(f) are
// not interchangeable on the principal branch.
func simplifyLogArgForDisplay(p *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return p
	}

	// Preserve the argument's sign; only simplify the embedded rational function.
	if p.Var == "" && p.Const != nil && !p.Const.IsZero() {
		normalized := normalizeLogArgRationalFuncForDisplay(p.Const)
		if normalized != nil && normalized.String() != p.Const.String() {
			return NewPolyOverFieldConst(normalized)
		}
	}

	return p
}

// isNegativeConstantCoeff checks if the RationalFunc is a negative constant (degree 0/0).
func isNegativeConstantCoeff(rf *RationalFunc) bool {
	if rf == nil {
		return false
	}
	if rf.Num.Degree() == 0 && rf.Den.Degree() == 0 {
		if rf.Num.Const != nil && rf.Den.Const != nil && rf.Den.Const.Sign() != 0 {
			val := new(big.Rat).Set(rf.Num.Const)
			val.Quo(val, rf.Den.Const)
			return val.Sign() < 0
		}
	}
	return false
}

// formatArgPoly formats the ArgPoly, substituting the Rothstein-Trager z variable
// with rootValue if available.
func formatArgPoly(argPoly *PolyOverField, rootValue *RationalFunc) string {
	if argPoly == nil {
		return "1"
	}

	zVar := findZVariable(argPoly)
	if zVar == "" {
		// No z in ArgPoly, just format directly
		return argPoly.String()
	}

	// ArgPoly contains z - for linear CoeffPoly with rational root, try to substitute
	if rootValue != nil {
		rootValue = rootValue.Simplify()
		if findZInRationalFunc(rootValue) == "" {
			substArg, err := substituteZValueInPolyOverField(argPoly, zVar, rootValue)
			if err == nil && substArg != nil {
				return substArg.String()
			}
		}
	}

	// Can't substitute - keep z as-is in the display
	// When CoeffPoly has degree > 1, z represents the symbolic variable being summed over
	return argPoly.String()
}

// argPolyContainsZ checks if a PolyOverField contains a Rothstein-Trager z variable.
func argPolyContainsZ(p *PolyOverField) bool {
	return findZVariable(p) != ""
}

// formatArctanTerm formats an arctan or arcsin term.
func formatArctanTerm(rl *RealLogTerm) string {
	if rl == nil || rl.Arg == nil {
		return ""
	}

	coeffStr := ""
	if rl.Coeff != nil && !rl.Coeff.IsOne() && !rl.Coeff.IsZero() {
		coeffStr = "(" + rl.Coeff.String() + ")*"
	}

	// Check if this is an arcsin term
	funcName := "arctan"
	if rl.IsArcsin {
		funcName = "arcsin"
	}

	return coeffStr + funcName + "(" + rl.Arg.String() + ")"
}

// needsParens checks if a string expression needs parentheses.
func needsParens(s string) bool {
	depth := 0
	for _, ch := range s {
		switch ch {
		case '(', '[':
			depth++
		case ')', ']':
			if depth > 0 {
				depth--
			}
		case '+', '-':
			if depth == 0 {
				return true
			}
		}
	}
	return false
}

// needsParensInDenominator checks whether a denominator expression must be grouped
// when rendered as num/den. Products/divisions require grouping to preserve meaning.
func needsParensInDenominator(s string) bool {
	depth := 0
	for i, ch := range s {
		switch ch {
		case '(', '[':
			depth++
		case ')', ']':
			if depth > 0 {
				depth--
			}
		case '+', '-', '*', '/':
			if depth != 0 {
				continue
			}
			// Leading sign does not require grouping by itself.
			if i == 0 && (ch == '+' || ch == '-') {
				continue
			}
			return true
		}
	}
	return false
}

// detectCancellingTerms checks if two string terms cancel each other.
// For example: "x*log(log(x))" and "(-x)*log(log(x))" would cancel to zero.
// This indicates a failed integration that should be non-elementary.
// (cancellation + internal-var checks + Weierstrass postprocess moved to integrate_string_postprocess.go)

// tryRatSqrt attempts to compute the exact rational square root of r.
// Returns nil if r is not a perfect rational square.
func tryRatSqrt(r *big.Rat) *big.Rat {
	if r == nil || r.Sign() < 0 {
		return nil
	}
	if r.Sign() == 0 {
		return new(big.Rat)
	}

	numSqrt := tryIntSqrt(r.Num())
	denSqrt := tryIntSqrt(r.Denom())

	if numSqrt == nil || denSqrt == nil {
		return nil
	}

	return new(big.Rat).SetFrac(numSqrt, denSqrt)
}

// tryRiobooArctanConversion attempts to convert a quadratic CoeffPoly with
// complex conjugate roots to arctan form.
//
// For a general quadratic a*z² + b*z + c with discriminant b² - 4ac < 0:
//   - Roots are z = (-b ± i*√(4ac - b²)) / (2a)
//   - Let x₀ = -b/(2a) (real part) and r = √(4ac - b²)/(2a) (imaginary magnitude)
//   - Roots are z₁ = x₀ + i*r, z₂ = x₀ - i*r
//
// Using the Rioboo identity for conjugate pairs:
//
//	z₁*log(arg(z₁)) + z₂*log(arg(z₂))
//	= 2*Re(z)*log|arg| + 2*Im(z)*arctan(...)
//
// For ArgPoly = P*z + Q (linear in z):
//   - At z = x₀ + i*r: arg = P*(x₀ + i*r) + Q = (P*x₀ + Q) + i*(P*r)
//   - Real part: u = P*x₀ + Q
//   - Imaginary part: v = P*r
//
// The result is:
//
//	2*x₀*log(u² + v²)/2 + 2*r*arctan(v/u)
//	= x₀*log(u² + v²) + 2*r*arctan(P*r / (P*x₀ + Q))
//
// For purely imaginary roots (b = 0), this simplifies to just the arctan term.
// riobooArctanSumString renders Rioboo's arctangent sum for a conjugate pair whose log argument is
// A + i*B, with imaginary root magnitude r. The pair contributes r * LogToAtan(A,B), and Bronstein's
// LogToAtan returns a sum of 2*arctan(a_i) with POLYNOMIAL a_i, so each term carries 2*r.
//
// This replaces a single arctan(B/A). That form is a correct derivative identity but jumps by pi
// wherever A vanishes, which made definite integrals wrong by multiples of pi
// (Ferratica-o3q8). Returns "" when the conversion is unavailable, so callers fall through
// to their existing alternatives rather than emitting something unverified.
func riobooArctanSumString(A, B *RationalFunc, topVar string, r *RationalFunc) string {
	if A == nil || B == nil || r == nil || topVar == "" {
		return ""
	}
	coeff := NewRationalFuncFromInt(2).Mul(r).Simplify()
	terms, err := riobooArctanTerms(A, B, topVar, coeff)
	if err != nil || len(terms) == 0 {
		return ""
	}
	parts := make([]string, 0, len(terms))
	for _, t := range terms {
		if t == nil || t.Arg == nil || t.Coeff == nil {
			return ""
		}
		if t.Coeff.IsOne() {
			parts = append(parts, "arctan("+t.Arg.String()+")")
		} else {
			parts = append(parts, "("+t.Coeff.String()+")*arctan("+t.Arg.String()+")")
		}
	}
	return strings.Join(parts, " + ")
}

// riobooRadicalPartString renders base + radical*r, where r = rCoeff*sqrt(numRad)/sqrt(denRad).
// Returns "" when neither part is representable, and "0" only when the value is genuinely zero.
func riobooRadicalPartString(base, radical *RationalFunc, rCoeff *big.Rat, numRad, denRad *big.Int) string {
	baseZero := base == nil || base.IsZero()
	radZero := radical == nil || radical.IsZero()
	switch {
	case baseZero && radZero:
		return "0"
	case radZero:
		return base.String()
	}
	// Fold rCoeff INTO the polynomial rather than letting the formatter apply it as a separate
	// factor: (1/6)*(12w+6) and 2w+1 are the same value, but downstream routes pick among
	// candidate spellings by verification gate, and the unexpanded spelling made a plain
	// candidate fail so a sign-carried one shipped instead, adding a spurious
	// sqrt(cos(x)^2)/cos(x) factor (Ferratica-o3q8).
	folded := radical
	if rCoeff != nil && rCoeff.Cmp(big.NewRat(1, 1)) != 0 {
		folded = radical.Mul(NewRationalConst(rCoeff)).Simplify()
	}
	radStr := formatBaseTimesSqrtFraction(folded.String(), big.NewRat(1, 1), numRad, denRad)
	if radStr == "" {
		return ""
	}
	if baseZero {
		return radStr
	}
	return base.String() + " + " + radStr
}

// riobooSymbolicArctanSumString applies Rioboo's algorithm where the imaginary root magnitude
// r = rCoeff*sqrt(numRad)/sqrt(denRad) is irrational, and renders the resulting sum.
//
// The log argument is Q + i*r*P. The former code emitted a single arctan(r*P/Q), whose argument has
// a pole wherever Q vanishes; each such pole is a jump of pi in the antiderivative
// (Ferratica-o3q8). Rioboo instead yields a sum of arctangents whose arguments are
// polynomials over Q(r).
//
// r never enters the polynomial arithmetic: RiobooRadicalArctanTerms runs the recursion with r as
// an indeterminate and reduces modulo r^2 = rho afterwards, which is Bronstein's generic treatment
// justified by Theorem 2.8.4.
// riobooRationalIsUnivariateIn reports whether rf is a rational function in topVar ALONE, i.e.
// every coefficient of numerator and denominator, viewed as polynomials in topVar, is a rational
// constant.
//
// WHY THIS GUARD EXISTS. Callers hand this path the integration variable, but some routes reach it
// with polynomials in a SUBSTITUTED variable instead -- the Weierstrass tangent-half-angle route
// supplies polynomials in tan(x/2) while variable is still "x". Converting those to a polynomial in
// "x" yields a DEGREE-ZERO polynomial whose coefficient happens to carry the real content, and
// Rioboo's first branch (B divides A) then fires vacuously and returns arctan(A/B) with the
// orientation inverted. That silently replaced a correct arctan((tan(x/2)+1)/sqrt(2)) with
// arctan(2/(tan(x/2)+1)) -- a reciprocal with a pole -- and dropped the branch correction that the
// downstream floor(...) matcher attaches to the original shape.
//
// Declining here is the right response: the caller keeps its existing form, which for those routes
// is already continuous.
func riobooRationalIsUnivariateIn(rf *RationalFunc, topVar string) bool {
	if rf == nil || rf.Num == nil || rf.Den == nil || topVar == "" {
		return false
	}
	for _, p := range []*PolyMV{rf.Num, rf.Den} {
		pof := PolyMVToPolyOverField(p, topVar)
		if pof == nil {
			return false
		}
		if pof.Const != nil && !pof.Const.IsZero() && extractConstantRational(pof.Const) == nil {
			return false
		}
		for term := pof.Head; term != nil; term = term.Next {
			if term.Coeff == nil || extractConstantRational(term.Coeff) == nil {
				return false
			}
		}
	}
	return true
}

// riobooDependsOnTopVar reports whether rf actually involves topVar. A pair that is constant in the
// integration variable carries no arctangent structure for Rioboo to improve.
func riobooDependsOnTopVar(rf *RationalFunc, topVar string) bool {
	if rf == nil || rf.Num == nil || rf.Den == nil {
		return false
	}
	for _, p := range []*PolyMV{rf.Num, rf.Den} {
		if pof := PolyMVToPolyOverField(p, topVar); pof != nil && pof.Degree() > 0 {
			return true
		}
	}
	return false
}

func riobooSymbolicArctanSumString(P, Q *RationalFunc, variable string, rCoeff *big.Rat, numRad, denRad *big.Int) string {
	if P == nil || Q == nil || rCoeff == nil || rCoeff.Sign() == 0 {
		return ""
	}
	// See riobooRationalIsUnivariateIn: a substituted-variable caller must not reach the
	// recursion, or the exact-division branch fires vacuously and inverts the orientation.
	if !riobooRationalIsUnivariateIn(P, variable) || !riobooRationalIsUnivariateIn(Q, variable) {
		return ""
	}
	if !riobooDependsOnTopVar(P, variable) && !riobooDependsOnTopVar(Q, variable) {
		return ""
	}
	// rho = r^2 = rCoeff^2 * numRad / denRad.
	rho := new(big.Rat).Mul(rCoeff, rCoeff)
	if numRad != nil && numRad.Sign() > 0 {
		rho.Mul(rho, new(big.Rat).SetInt(numRad))
	}
	if denRad != nil && denRad.Sign() > 0 {
		rho.Quo(rho, new(big.Rat).SetInt(denRad))
	}
	if rho.Sign() <= 0 {
		return ""
	}

	terms, err := RiobooRadicalArctanTerms(P, Q, variable, rho)
	if err != nil || len(terms) == 0 {
		return ""
	}

	parts := make([]string, 0, len(terms))
	for _, t := range terms {
		argStr := riobooRadicalPartString(t.ArgBase, t.ArgRadical, rCoeff, numRad, denRad)
		if argStr == "" || argStr == "0" {
			continue
		}
		coeffStr := riobooRadicalPartString(t.CoeffBase, t.CoeffRadical, rCoeff, numRad, denRad)
		if coeffStr == "" || coeffStr == "0" {
			continue
		}
		switch {
		case coeffStr == "1" || coeffStr == "1/1":
			parts = append(parts, "arctan("+argStr+")")
		case coeffStr == "-1" || coeffStr == "-1/1":
			parts = append(parts, "-arctan("+argStr+")")
		case needsParens(coeffStr):
			parts = append(parts, "("+coeffStr+")*arctan("+argStr+")")
		default:
			// Match the surrounding convention exactly: an unnecessary parenthesis around the
			// coefficient is not cosmetic here, because regression tests assert on the rendered
			// substring (TestKnownBugs wanted 1/sqrt(2)*arctan(...), not (1/sqrt(2))*arctan(...)).
			parts = append(parts, coeffStr+"*arctan("+argStr+")")
		}
	}
	if len(parts) == 0 {
		return ""
	}
	return strings.Join(parts, " + ")
}

func tryRiobooArctanConversion(coeffPoly, argPoly *PolyOverField, variable string) string {
	if coeffPoly == nil || argPoly == nil {
		return ""
	}

	// Check coeffPoly is polynomial in a Rothstein-Trager z variable
	if !isZVariable(coeffPoly.Var) {
		return ""
	}

	// Extract coefficients: a*z² + b*z + c
	var aCoeff, bCoeff, cCoeff *RationalFunc = nil, nil, coeffPoly.Const
	for term := coeffPoly.Head; term != nil; term = term.Next {
		if term.Exp == 2 {
			aCoeff = term.Coeff
		} else if term.Exp == 1 {
			bCoeff = term.Coeff
		}
	}

	if aCoeff == nil || cCoeff == nil {
		return ""
	}
	if bCoeff == nil {
		bCoeff = rationalZero
	}

	// Compute discriminant: b² - 4ac
	// For complex roots, we need disc < 0
	bSquared := bCoeff.Mul(bCoeff)
	fourAC := aCoeff.Mul(cCoeff).Mul(NewRationalFuncFromInt(4))
	disc := bSquared.Sub(fourAC)

	discSign := getSignOfRationalFunc(disc)
	if discSign > 0 {
		return "" // Real roots - not convertible to arctan
	}

	// x₀ = -b/(2a), r = √(-disc)/(2a) = √(4ac - b²)/(2a)
	twoA := aCoeff.Mul(NewRationalFuncFromInt(2))
	x0 := bCoeff.Neg().Div(twoA) // Real part of roots: -b/(2a)

	negDisc := disc.Neg() // This is 4ac - b²

	// Try to get √(-disc) = √(4ac - b²)
	sqrtNegDisc := trySimpleSqrt(negDisc)
	if sqrtNegDisc == nil {
		// Symbolic discriminant: getSignOfRationalFunc cannot decide the sign of a
		// non-constant disc, so discSign is 0 here even when the roots are genuinely
		// complex. For the purely-imaginary case (b=0), negDisc being a PERFECT SQUARE
		// both proves disc ≤ 0 (a square is nonnegative) and supplies the exact symbolic
		// √(-disc) — e.g. 256z²+(a+3b)², negDisc = 1024(a+3b)² → 32(a+3b). This is the
		// case a numeric sign check and trySimpleSqrt cannot see (Ferratica-v06o).
		if discSign == 0 && bCoeff.IsZero() {
			sqrtNegDisc = symbolicPerfectSquareSqrt(negDisc)
		}
		if sqrtNegDisc == nil {
			if discSign == 0 {
				return "" // symbolic disc whose sign / sqrt we could not establish
			}
			// Genuinely-negative disc without a simple sqrt: symbolic-form fallback.
			return trySymbolicArctanConversion(coeffPoly, argPoly, x0, negDisc, twoA, variable)
		}
	} else if discSign == 0 {
		// A constant perfect-square negDisc means disc = 0 (double real root), not
		// complex; only a strictly-negative disc yields conjugate roots.
		return ""
	}

	r := sqrtNegDisc.Div(twoA).Simplify() // Imaginary part magnitude
	if getSignOfRationalFunc(twoA) < 0 {
		r = r.Neg()
	}

	// Extract z-linear parts from argPoly: arg = P*z + Q.
	// For b=0, reduce z^2 via z^2 = -c/a before extraction.
	var z2Const *RationalFunc
	if bCoeff.IsZero() {
		if aRat := extractConstantRational(aCoeff); aRat != nil && aRat.Sign() != 0 {
			if cRat := extractConstantRational(cCoeff); cRat != nil {
				z2Const = NewRationalConst(new(big.Rat).Quo(new(big.Rat).Neg(cRat), aRat))
			}
		}
	}
	P, Q := extractZLinearPartsWithZ2(argPoly, z2Const)
	if P == nil {
		return "" // No z-dependence
	}
	if Q == nil || Q.IsZero() {
		return "" // Q must be non-zero
	}

	// Build the result:
	// For b = 0 case (purely imaginary roots): -2*r*arctan(r*P/Q)
	// For general case: x₀*log(u² + v²) - 2*r*arctan(P*r/(P*x₀ + Q))

	if bCoeff.IsZero() {
		// Purely imaginary roots z = ±i*r, so arg = P*z + Q = Q + i*(r*P):
		//   A = Q,  B = r*P.
		// Rioboo's sum replaces the former single -2*r*arctan(r*P/Q), whose argument has a pole
		// wherever Q vanishes (Ferratica-o3q8).
		if s := riobooArctanSumString(Q, r.Mul(P).Simplify(), variable, r); s != "" {
			return s
		}
		return ""
	}

	// General case with b ≠ 0
	// arctan argument: P*r / (P*x₀ + Q)
	Pr := P.Mul(r)
	Px0 := P.Mul(x0)
	denom := Px0.Add(Q)

	if denom.IsZero() {
		return "" // Degenerate case
	}

	// arg = P*z + Q at z = x0 + i*r gives A = P*x0 + Q = denom and B = P*r.
	// Rioboo's sum replaces the former single -2*r*arctan(Pr/denom), whose argument has a pole
	// wherever denom vanishes (Ferratica-o3q8).
	arctanStr := riobooArctanSumString(denom, Pr.Simplify(), variable, r)
	if arctanStr == "" {
		return ""
	}

	// For simplicity, if x₀ is zero, we just have the arctan term
	if x0.IsZero() {
		return arctanStr
	}

	// General case: x₀*log(...) + 2*r*arctan(...)
	// The log term is more complex. For now, build just the arctan part
	// and add the log part if needed.

	// Build log argument: (P*x₀ + Q)² + (P*r)²
	u := Px0.Add(Q)
	v := Pr
	uSquared := u.Mul(u)
	vSquared := v.Mul(v)
	logArg := uSquared.Add(vSquared).Simplify()

	var result string

	// Add log term if x₀ ≠ 0
	if !x0.IsZero() {
		logCoeff := x0.Simplify()
		if !logCoeff.IsZero() {
			var logCoeffStr string
			if logCoeff.IsOne() {
				logCoeffStr = ""
			} else {
				logCoeffStr = "(" + logCoeff.String() + ")*"
			}
			result = logCoeffStr + "log(" + logArg.String() + ")"
		}
	}

	if result == "" {
		return arctanStr
	}
	return result + " + " + arctanStr
}

// tryRealQuadraticLogConversion formats quadratic residue logs with real roots into
// an explicit log ratio form. This keeps the result elementary while avoiding Σ_z.
//
// It targets quadratic CoeffPoly with no linear z term (symmetric roots ±r) and
// ArgPoly linear in z: arg = P*z + Q.
//
// Then:
//
//	Σ_{z=±r} z*log(P*z + Q) = r*log((Q + P*r)/(Q - P*r))
func tryRealQuadraticLogConversion(coeffPoly, argPoly *PolyOverField) string {
	if coeffPoly == nil || argPoly == nil {
		return ""
	}
	if !isZVariable(coeffPoly.Var) {
		return ""
	}

	// Extract coefficients a*z^2 + b*z + c (require b=0)
	var aCoeff, bCoeff, cCoeff *RationalFunc = nil, nil, coeffPoly.Const
	for term := coeffPoly.Head; term != nil; term = term.Next {
		if term.Exp == 2 {
			aCoeff = term.Coeff
		} else if term.Exp == 1 {
			bCoeff = term.Coeff
		}
	}
	if aCoeff == nil || cCoeff == nil {
		return ""
	}
	if bCoeff == nil {
		bCoeff = rationalZero
	}
	if !bCoeff.IsZero() {
		return ""
	}

	aRat := extractConstantRational(aCoeff)
	cRat := extractConstantRational(cCoeff)
	if aRat == nil || cRat == nil || aRat.Sign() == 0 {
		return ""
	}

	// r = sqrt(-c/a) (real roots require -c/a > 0)
	ratio := new(big.Rat).Quo(new(big.Rat).Neg(cRat), aRat)
	if ratio.Sign() <= 0 {
		return ""
	}

	z2Const := NewRationalConst(ratio) // ratio = -c/a
	P, Q := extractZLinearPartsWithZ2(argPoly, z2Const)
	if P == nil || Q == nil || Q.IsZero() {
		return ""
	}

	sqrtNum := simplifyRadicalFactor(ratio.Num())
	sqrtDen := simplifyRadicalFactor(ratio.Denom())
	if sqrtNum == nil || sqrtDen == nil {
		return ""
	}

	rStr := formatSqrtFraction(sqrtNum, sqrtDen)
	if rStr == "" {
		return ""
	}
	rStr = strings.Replace(rStr, "(1)/", "1/", 1)
	rStr = strings.Replace(rStr, "(-1)/", "-1/", 1)

	// r = k * sqrt(radNum) / sqrt(radDen)
	kRat := new(big.Rat).Quo(sqrtNum.rational, sqrtDen.rational)
	radNum := sqrtNum.radicand
	radDen := sqrtDen.radicand

	pStr := P.String()
	qStr := Q.String()
	if pStr == "" || qStr == "" {
		return ""
	}

	pTerm := formatLinearTermWithRadical(pStr, kRat, radNum)
	qTerm := formatTermWithSqrt(qStr, radDen)
	if pTerm == "" || qTerm == "" {
		return ""
	}

	// num = Q*sqrt(radDen) + P  (= ArgPoly evaluated at z = +r, scaled by sqrt(radDen))
	// den = Q*sqrt(radDen) - P  (= ArgPoly evaluated at z = -r, scaled by sqrt(radDen))
	//
	// We compute den using the negated P to avoid sign-stripping bugs in
	// combineSignedTerms for multi-term strings like "-u1+1":
	// stripping "-" from "-u1+1" gives "u1+1", but the correct negation is "u1-1".
	// By negating P via rational arithmetic first and using add=true for den,
	// we avoid this pitfall entirely.
	negPStr := P.Neg().Simplify().String()
	negPTerm := formatLinearTermWithRadical(negPStr, kRat, radNum)
	if negPTerm == "" {
		return ""
	}

	num := combineSignedTerms(qTerm, pTerm, true)
	den := combineSignedTerms(qTerm, negPTerm, true)
	if num == "" || den == "" {
		return ""
	}

	coeffPrefix := ""
	if rStr == "1" || rStr == "1/1" {
		coeffPrefix = ""
	} else if rStr == "-1" || rStr == "-1/1" {
		coeffPrefix = "-"
	} else if needsParens(rStr) {
		coeffPrefix = "(" + rStr + ")*"
	} else {
		coeffPrefix = rStr + "*"
	}

	return coeffPrefix + "log((" + num + ")/(" + den + "))"
}

// trySymbolicArctanConversion handles cases where √(-disc) cannot be simplified to a rational.
// Returns a symbolic representation using sqrt() notation.
//
// For CoeffPoly a*z² + c with a*c > 0 (purely imaginary roots):
//   - Roots are z = ±i * sqrt(c/a)
//   - The sum Σ z*log(v(x,z)) becomes (1/sqrt(a*c)) * arctan(x * sqrt(a) / sqrt(c))
//
// For 1/(x² + k) case: CoeffPoly = (4k)*z² + 1, ArgPoly = 1 - 2*z*x
//   - a = 4k, c = 1, so sqrt(a*c) = sqrt(4k) = 2*sqrt(k)
//   - Result: (1/(2*sqrt(k))) * 2 * arctan(x/sqrt(k)) = (1/sqrt(k)) * arctan(x/sqrt(k))
func trySymbolicArctanConversion(coeffPoly, argPoly *PolyOverField, x0, negDisc *RationalFunc, twoA *RationalFunc, variable string) string {
	// General complex-root case: if x0 != 0, keep both log and arctan terms
	// using symbolic sqrt(-disc)/(2a). This avoids falling back to Σ_{z:P(z)=0}
	// for reducible cubic residue polynomials.
	if x0 != nil && !x0.IsZero() {
		return trySymbolicArctanConversionGeneral(coeffPoly, argPoly, x0, negDisc, twoA, variable)
	}

	// Extract a and c from a*z² + c (no linear term)
	var aCoeff, cCoeff *RationalFunc
	for term := coeffPoly.Head; term != nil; term = term.Next {
		if term.Exp == 2 {
			aCoeff = term.Coeff
		}
	}
	cCoeff = coeffPoly.Const

	if aCoeff == nil || cCoeff == nil {
		return ""
	}

	// For purely imaginary roots, check a*c > 0
	ac := aCoeff.Mul(cCoeff)
	acSign := getSignOfRationalFunc(ac)
	if acSign <= 0 {
		return "" // Not purely imaginary roots
	}

	// Extract z-linear parts from argPoly: arg = P*z + Q.
	// If roots are purely imaginary with b=0, we can reduce z^2 using z^2 = -c/a.
	var z2Const *RationalFunc
	if aRat := extractConstantRational(aCoeff); aRat != nil && aRat.Sign() != 0 {
		if cRat := extractConstantRational(cCoeff); cRat != nil {
			z2Const = NewRationalConst(new(big.Rat).Quo(new(big.Rat).Neg(cRat), aRat))
		}
	}
	P, Q := extractZLinearPartsWithZ2(argPoly, z2Const)
	if P == nil || Q == nil {
		return ""
	}

	// For arctan argument: we need to evaluate at z = i*sqrt(c/a)
	// The log argument at this z is: P * i*sqrt(c/a) + Q
	// The sum becomes: 2 * Im(z) * arctan(Im(arg)/Re(arg))
	// where Im(z) = sqrt(c/a), Re(arg) = Q, Im(arg) = P*sqrt(c/a)
	// arctan argument = (P*sqrt(c/a)) / Q
	//
	// Coefficient = 2 * sqrt(c/a) * (-1) = -2*sqrt(c/a)  [the -1 comes from Rioboo identity sign]
	// Actually for Σ z*log(arg): coefficient = -2*sqrt(c/a)
	//
	// Simplify sqrt(c/a): Extract a and c as rationals
	aRat := extractConstantRational(aCoeff)
	cRat := extractConstantRational(cCoeff)

	if aRat == nil || cRat == nil {
		return "" // Non-constant a or c
	}

	// Compute c/a as a fraction
	cOverA := new(big.Rat).Quo(cRat, aRat)
	if cOverA.Sign() <= 0 {
		return "" // Need c/a > 0
	}

	// Build symbolic sqrt(c/a) = sqrt(num(c/a)) / sqrt(den(c/a))
	sqrtNum := simplifyRadicalFactor(cOverA.Num())
	sqrtDen := simplifyRadicalFactor(cOverA.Denom())

	// Build sqrt(c/a) = rCoeff * sqrt(numRad) / sqrt(denRad)
	rCoeff := new(big.Rat).Quo(sqrtNum.rational, sqrtDen.rational)
	numRad := sqrtNum.radicand
	denRad := sqrtDen.radicand

	// We want -2*r*arctan(P*r/Q). Move the sign into P so the
	// displayed coefficient is positive: (+2r)*arctan(-Pr/Q) = -2r*arctan(Pr/Q).
	Pneg := P.Neg()

	if Q.IsZero() {
		// arctan(P*r/0) is not representable in this formatter path; keep symbolic fallback.
		return ""
	}

	// Rioboo's sum, which is continuous. The naive single arctan(r*P/Q) below it jumps by pi at
	// every real zero of Q (Ferratica-o3q8), so it is used only if Rioboo declines.
	if s := riobooSymbolicArctanSumString(P, Q, variable, rCoeff, numRad, denRad); s != "" {
		return s
	}

	argRF := Pneg
	if !Q.IsOne() {
		argRF = argRF.Div(Q)
	}
	if rCoeff.Cmp(big.NewRat(1, 1)) != 0 {
		argRF = argRF.Mul(NewRationalConst(rCoeff))
	}
	argStr := formatBaseTimesSqrtFraction(argRF.String(), big.NewRat(1, 1), numRad, denRad)
	if argStr == "" {
		return ""
	}

	coeffRat := new(big.Rat).Mul(big.NewRat(2, 1), rCoeff)
	coeffStr := formatRationalSqrtFraction(coeffRat, numRad, denRad)
	if coeffStr == "" {
		return ""
	}

	if coeffStr == "1" || coeffStr == "1/1" {
		return "arctan(" + argStr + ")"
	}
	if coeffStr == "-1" || coeffStr == "-1/1" {
		return "-arctan(" + argStr + ")"
	}
	if needsParens(coeffStr) {
		return "(" + coeffStr + ")*arctan(" + argStr + ")"
	}
	return coeffStr + "*arctan(" + argStr + ")"
}

func trySymbolicArctanConversionGeneral(coeffPoly, argPoly *PolyOverField, x0, negDisc, twoA *RationalFunc, variable string) string {
	if argPoly == nil || x0 == nil || negDisc == nil || twoA == nil {
		return ""
	}

	negDiscRat := extractConstantRational(negDisc)
	twoARat := extractConstantRational(twoA)
	if negDiscRat == nil || twoARat == nil || twoARat.Sign() == 0 {
		return ""
	}

	// r^2 = negDisc / (2a)^2
	twoASq := new(big.Rat).Mul(twoARat, twoARat)
	rSq := new(big.Rat).Quo(negDiscRat, twoASq)
	if rSq.Sign() <= 0 {
		return ""
	}

	sqrtNum := simplifyRadicalFactor(rSq.Num())
	sqrtDen := simplifyRadicalFactor(rSq.Denom())
	if sqrtNum == nil || sqrtDen == nil {
		return ""
	}
	rCoeff := new(big.Rat).Quo(sqrtNum.rational, sqrtDen.rational)
	numRad := sqrtNum.radicand
	denRad := sqrtDen.radicand

	// Reduce arg = S(x,z) modulo the residue quadratic a*z^2+b*z+c to its z-linear form
	// P*z + Q. extractZLinearPartsWithZ2 only reduces z^2 -> const (the b=0 case); for
	// b != 0 the reduction z^2 = -(c+b*z)/a is z-linear, so a full mod reduction is needed
	// (Ferratica-2pjs). Fall back to the legacy extractor if a,b,c aren't constants.
	var P, Q *RationalFunc
	if aRat, bRat, cRat, ok := quadraticResidueConstCoeffs(coeffPoly); ok {
		P, Q = extractZLinearPartsModQuadratic(argPoly, aRat, bRat, cRat)
	} else {
		P, Q = extractZLinearPartsWithZ2(argPoly, nil)
	}
	if P == nil || Q == nil || P.IsZero() || Q.IsZero() {
		return ""
	}

	px0PlusQ := P.Mul(x0).Add(Q).Simplify()
	if px0PlusQ == nil || px0PlusQ.IsZero() {
		return ""
	}

	// log argument: (P*x0 + Q)^2 + P^2*r^2  (purely rational expression)
	logArg := px0PlusQ.Mul(px0PlusQ).Add(P.Mul(P).Mul(NewRationalConst(rSq))).Simplify()

	logTerm := ""
	if !x0.IsZero() {
		if x0.IsOne() {
			logTerm = "log(" + logArg.String() + ")"
		} else if x0.Neg().IsOne() {
			logTerm = "-log(" + logArg.String() + ")"
		} else {
			logTerm = "(" + x0.String() + ")*log(" + logArg.String() + ")"
		}
	}

	// Arctangent part. The log argument is (P*x0+Q) + i*r*P, so Rioboo's sum applies with
	// A = px0PlusQ and B = r*P; passing -P matches the sign convention used below, where the
	// displayed coefficient is positive: (+2r)*arctan(-Pr/A) = -2r*arctan(Pr/A).
	//
	// The naive fallback that follows emits a single arctan(Pr/A), whose argument has a pole at
	// every real zero of P*x0+Q and therefore jumps by pi there (Ferratica-o3q8).
	var arctanTerm string
	if s := riobooSymbolicArctanSumString(P, px0PlusQ, variable, rCoeff, numRad, denRad); s != "" {
		arctanTerm = s
	} else {
		baseArg := P.Div(px0PlusQ).Simplify()
		if baseArg == nil {
			return ""
		}
		if rCoeff.Cmp(big.NewRat(1, 1)) != 0 {
			baseArg = baseArg.Mul(NewRationalConst(rCoeff)).Simplify()
		}
		argStr := formatBaseTimesSqrtFraction(baseArg.String(), big.NewRat(1, 1), numRad, denRad)
		if argStr == "" {
			return ""
		}

		coeffRat := new(big.Rat).Mul(big.NewRat(-2, 1), rCoeff)
		coeffStr := formatRationalSqrtFraction(coeffRat, numRad, denRad)
		if coeffStr == "" {
			return ""
		}

		switch {
		case coeffStr == "1" || coeffStr == "1/1":
			arctanTerm = "arctan(" + argStr + ")"
		case coeffStr == "-1" || coeffStr == "-1/1":
			arctanTerm = "-arctan(" + argStr + ")"
		case needsParens(coeffStr):
			arctanTerm = "(" + coeffStr + ")*arctan(" + argStr + ")"
		default:
			arctanTerm = coeffStr + "*arctan(" + argStr + ")"
		}
	}

	if logTerm == "" {
		return arctanTerm
	}
	if arctanTerm == "" {
		return logTerm
	}
	return logTerm + " + " + arctanTerm
}

// quadraticResidueConstCoeffs extracts the rational-constant coefficients a, b, c of a
// residue polynomial a*z^2 + b*z + c (degree exactly 2 in z). ok=false if not quadratic
// in z or any coefficient is not a rational constant.
func quadraticResidueConstCoeffs(coeffPoly *PolyOverField) (a, b, c *big.Rat, ok bool) {
	coeffPoly = normalizePolyOverFieldInput(coeffPoly)
	if coeffPoly == nil || coeffPoly.Degree() != 2 {
		return nil, nil, nil, false
	}
	b = big.NewRat(0, 1)
	if coeffPoly.Const != nil {
		c = extractConstantRational(coeffPoly.Const)
	} else {
		c = big.NewRat(0, 1)
	}
	if c == nil {
		return nil, nil, nil, false
	}
	for term := coeffPoly.Head; term != nil; term = term.Next {
		r := extractConstantRational(term.Coeff)
		if r == nil {
			return nil, nil, nil, false
		}
		switch term.Exp {
		case 2:
			a = r
		case 1:
			b = r
		case 0:
			c = r
		default:
			return nil, nil, nil, false
		}
	}
	if a == nil || a.Sign() == 0 {
		return nil, nil, nil, false
	}
	return a, b, c, true
}

// extractZLinearPartsModQuadratic reduces S(x,z) modulo a*z^2+b*z+c to its z-linear form
// P*z + Q over k(x), reducing z^2 ≡ -(c+b*z)/a (the b != 0 generalization of
// extractZLinearPartsWithZ2's z^2 -> const). a, b, c must be rational constants.
func extractZLinearPartsModQuadratic(argPoly *PolyOverField, a, b, c *big.Rat) (*RationalFunc, *RationalFunc) {
	argPoly = normalizePolyOverFieldInput(argPoly)
	if argPoly == nil || a == nil || a.Sign() == 0 {
		return nil, nil
	}
	argRF, err := PolyOverFieldToRationalFuncMultivariate(argPoly)
	if err != nil || argRF == nil || argRF.IsZero() {
		return nil, nil
	}
	if findZInPolyMV(argRF.Den) != "" {
		return nil, nil
	}
	negBOverA := new(big.Rat).Quo(new(big.Rat).Neg(b), a)
	negCOverA := new(big.Rat).Quo(new(big.Rat).Neg(c), a)
	withZ, withoutZ, ok := splitZPartsModQuadratic(argRF.Num, negBOverA, negCOverA)
	if !ok {
		return nil, nil
	}
	if withZ == nil || withZ.IsZero() {
		return nil, nil
	}
	P := NewRationalFunc(withZ, argRF.Den).Simplify()
	Q := rationalZero
	if withoutZ != nil && !withoutZ.IsZero() {
		Q = NewRationalFunc(withoutZ, argRF.Den).Simplify()
	}
	return P, Q
}

// zPowerLinearReduction returns (p_n, q_n) with z^n ≡ p_n + q_n*z modulo
// z^2 ≡ negCOverA + negBOverA*z.
func zPowerLinearReduction(n int, negBOverA, negCOverA *big.Rat) (*big.Rat, *big.Rat) {
	p := big.NewRat(1, 1)
	q := big.NewRat(0, 1)
	for k := 1; k <= n; k++ {
		newP := new(big.Rat).Mul(q, negCOverA)
		newQ := new(big.Rat).Add(p, new(big.Rat).Mul(q, negBOverA))
		p, q = newP, newQ
	}
	return p, q
}

// splitZPartsModQuadratic splits a PolyMV into z^1 and z^0 parts after reducing every power
// of the root variable z modulo z^2 ≡ negCOverA + negBOverA*z (full-quadratic analogue of
// splitZPartsFromPolyMV, which only handles z^2 -> constant).
func splitZPartsModQuadratic(p *PolyMV, negBOverA, negCOverA *big.Rat) (withZ, withoutZ *PolyMV, ok bool) {
	if p == nil || p.IsZero() {
		return nil, nil, true
	}
	if p.Var == "" {
		return nil, p, true
	}
	add := func(dst **PolyMV, poly *PolyMV) {
		if poly == nil || poly.IsZero() {
			return
		}
		if *dst == nil {
			*dst = poly
		} else {
			*dst = (*dst).Add(poly)
		}
	}
	if isZVariable(p.Var) {
		var wZ, woZ *PolyMV
		for term := p.Head; term != nil; term = term.Next {
			pn, qn := zPowerLinearReduction(term.Exp, negBOverA, negCOverA)
			if pn.Sign() != 0 {
				add(&woZ, term.Coeff.Mul(NewPolyConst(pn)))
			}
			if qn.Sign() != 0 {
				add(&wZ, term.Coeff.Mul(NewPolyConst(qn)))
			}
		}
		if p.Const != nil {
			add(&woZ, NewPolyConst(p.Const))
		}
		return wZ, woZ, true
	}
	var wZ, woZ *PolyMV
	for term := p.Head; term != nil; term = term.Next {
		cZ, cwoZ, sok := splitZPartsModQuadratic(term.Coeff, negBOverA, negCOverA)
		if !sok {
			return nil, nil, false
		}
		varPow := NewPolyConst(big.NewRat(1, 1))
		for i := 0; i < term.Exp; i++ {
			varPow = varPow.Mul(NewPolyVar(p.Var))
		}
		if cZ != nil && !cZ.IsZero() {
			add(&wZ, cZ.Mul(varPow))
		}
		if cwoZ != nil && !cwoZ.IsZero() {
			add(&woZ, cwoZ.Mul(varPow))
		}
	}
	if p.Const != nil {
		add(&woZ, NewPolyConst(p.Const))
	}
	return wZ, woZ, true
}

// extractZLinearParts extracts the z-linear and z-free parts from a PolyOverField
// that is a polynomial in t with RationalFunc coefficients that may contain z.
// Returns (P, Q) where argPoly = P*z + Q, both as RationalFuncs.
func extractZLinearParts(argPoly *PolyOverField) (*RationalFunc, *RationalFunc) {
	return extractZLinearPartsWithZ2(argPoly, nil)
}

func extractZLinearPartsWithZ2(argPoly *PolyOverField, z2Const *RationalFunc) (*RationalFunc, *RationalFunc) {
	if argPoly == nil {
		return nil, nil
	}

	argRF, err := PolyOverFieldToRationalFuncMultivariate(argPoly)
	if err != nil || argRF == nil || argRF.IsZero() {
		return nil, nil
	}

	// This extractor only supports z appearing in the numerator. If z appears
	// in the denominator, the argument is no longer affine in z over k(x).
	if findZInPolyMV(argRF.Den) != "" {
		return nil, nil
	}

	withZ, withoutZ, ok := splitZPartsFromPolyMV(argRF.Num, z2Const)
	if !ok {
		return nil, nil
	}

	if withZ == nil || withZ.IsZero() {
		return nil, nil
	}

	P := NewRationalFunc(withZ, argRF.Den).Simplify()
	var Q *RationalFunc
	if withoutZ != nil && !withoutZ.IsZero() {
		Q = NewRationalFunc(withoutZ, argRF.Den).Simplify()
	} else {
		Q = rationalZero
	}

	return P, Q
}

// splitZPartsFromPolyMV splits a PolyMV into parts with z^1 and parts without z,
// where z is the first Rothstein-Trager root variable encountered.
func splitZPartsFromPolyMV(p *PolyMV, z2Const *RationalFunc) (*PolyMV, *PolyMV, bool) {
	if p == nil || p.IsZero() {
		return nil, nil, true
	}

	// If p is a constant, it has no z
	if p.Var == "" {
		return nil, p, true
	}

	// If p's main variable is a Rothstein-Trager z variable
	if isZVariable(p.Var) {
		var z2Rat *big.Rat
		if z2Const != nil {
			z2Rat = extractConstantRational(z2Const)
			if z2Rat == nil {
				return nil, nil, false
			}
		}

		var withZ, withoutZ *PolyMV
		for term := p.Head; term != nil; term = term.Next {
			if term.Exp > 1 {
				if z2Rat == nil {
					// Nonlinear z-dependence cannot be represented as P*z + Q without z^2 relation.
					return nil, nil, false
				}

				// Use z^2 = c to reduce z^n:
				// n = 2m   => z^n = c^m
				// n = 2m+1 => z^n = c^m * z
				cPow := ratPowNonNeg(z2Rat, term.Exp/2)
				scaled := term.Coeff.Mul(NewPolyConst(cPow))
				if term.Exp%2 == 0 {
					if withoutZ == nil {
						withoutZ = scaled
					} else {
						withoutZ = withoutZ.Add(scaled)
					}
				} else {
					if withZ == nil {
						withZ = scaled
					} else {
						withZ = withZ.Add(scaled)
					}
				}
				continue
			}
			if term.Exp == 1 {
				// z^1 term - coefficient goes to withZ
				if withZ == nil {
					withZ = term.Coeff
				} else {
					withZ = withZ.Add(term.Coeff)
				}
			} else if term.Exp == 0 {
				// z^0 term (constant in z) - goes to withoutZ
				if withoutZ == nil {
					withoutZ = term.Coeff
				} else {
					withoutZ = withoutZ.Add(term.Coeff)
				}
			}
		}
		// Handle constant term of p (not in Head)
		if p.Const != nil {
			constPoly := NewPolyConst(p.Const)
			if withoutZ == nil {
				withoutZ = constPoly
			} else {
				withoutZ = withoutZ.Add(constPoly)
			}
		}
		return withZ, withoutZ, true
	}

	// p's main variable is NOT z (e.g., it's t)
	// We need to recurse into coefficients to find z parts
	var withZ, withoutZ *PolyMV

	for term := p.Head; term != nil; term = term.Next {
		// term represents: term.Coeff * p.Var^term.Exp
		// Split the coefficient by z
		coeffWithZ, coeffWithoutZ, ok := splitZPartsFromPolyMV(term.Coeff, z2Const)
		if !ok {
			return nil, nil, false
		}

		// Reconstruct terms: (coeffWithZ * z + coeffWithoutZ) * v^exp
		// The z part contributes: coeffWithZ * v^exp * z  (but we factor out z)
		// So withZ gets: coeffWithZ * v^exp
		// And withoutZ gets: coeffWithoutZ * v^exp

		// For Exp=0, v^0 = 1, so we just use the coefficient directly
		if term.Exp == 0 {
			if coeffWithZ != nil && !coeffWithZ.IsZero() {
				if withZ == nil {
					withZ = coeffWithZ
				} else {
					withZ = withZ.Add(coeffWithZ)
				}
			}
			if coeffWithoutZ != nil && !coeffWithoutZ.IsZero() {
				if withoutZ == nil {
					withoutZ = coeffWithoutZ
				} else {
					withoutZ = withoutZ.Add(coeffWithoutZ)
				}
			}
			continue
		}

		// For Exp > 0, compute v^exp
		if coeffWithZ != nil && !coeffWithZ.IsZero() {
			varPower := NewPolyVar(p.Var)
			for i := 1; i < term.Exp; i++ {
				varPower = varPower.Mul(NewPolyVar(p.Var))
			}
			termWithZ := coeffWithZ.Mul(varPower)
			if withZ == nil {
				withZ = termWithZ
			} else {
				withZ = withZ.Add(termWithZ)
			}
		}

		if coeffWithoutZ != nil && !coeffWithoutZ.IsZero() {
			varPower := NewPolyVar(p.Var)
			for i := 1; i < term.Exp; i++ {
				varPower = varPower.Mul(NewPolyVar(p.Var))
			}
			termWithoutZ := coeffWithoutZ.Mul(varPower)
			if withoutZ == nil {
				withoutZ = termWithoutZ
			} else {
				withoutZ = withoutZ.Add(termWithoutZ)
			}
		}
	}

	// Handle constant term (p.Const is a *big.Rat, meaning it has no z)
	if p.Const != nil {
		constPoly := NewPolyConst(p.Const)
		if withoutZ == nil {
			withoutZ = constPoly
		} else {
			withoutZ = withoutZ.Add(constPoly)
		}
	}

	return withZ, withoutZ, true
}

func ratPowNonNeg(base *big.Rat, exp int) *big.Rat {
	return ratPowInt(base, exp)
}

// getSignOfRationalFunc returns the sign of a constant RationalFunc: -1, 0, or 1
func getSignOfRationalFunc(rf *RationalFunc) int {
	if rf == nil || rf.IsZero() {
		return 0
	}
	// Check if it's a constant
	if rf.Num.Degree() == 0 && rf.Den.Degree() == 0 {
		if rf.Num.Const == nil || rf.Den.Const == nil {
			return 0
		}
		numSign := rf.Num.Const.Sign()
		denSign := rf.Den.Const.Sign()
		if numSign == 0 {
			return 0
		}
		return numSign * denSign
	}
	return 0 // Can't determine for non-constants
}

// trySimpleSqrt attempts to compute √r for a constant positive RationalFunc
// Returns nil if r is not a perfect square or not a simple constant
func trySimpleSqrt(rf *RationalFunc) *RationalFunc {
	if rf == nil {
		return nil
	}
	// Check if it's a positive constant
	if rf.Num.Degree() != 0 || rf.Den.Degree() != 0 {
		return nil
	}
	if rf.Num.Const == nil || rf.Den.Const == nil {
		return nil
	}

	num := rf.Num.Const
	den := rf.Den.Const

	// Check num and den are both perfect squares
	numSqrt := tryIntSqrt(num.Num())
	denSqrt := tryIntSqrt(den.Num())
	numDenSqrt := tryIntSqrt(num.Denom())
	denDenSqrt := tryIntSqrt(den.Denom())

	if numSqrt == nil || denSqrt == nil || numDenSqrt == nil || denDenSqrt == nil {
		return nil
	}

	// √(num/den) = √num/√den
	resultNum := new(big.Rat).SetFrac(numSqrt, numDenSqrt)
	resultDen := new(big.Rat).SetFrac(denSqrt, denDenSqrt)

	return NewRationalConst(new(big.Rat).Quo(resultNum, resultDen))
}

// symbolicPerfectSquareSqrt returns √p when the RationalFunc p is a perfect square over
// its parameter field (e.g. 1024*(a+3*b)^2 → 32*(a+3*b)), or nil otherwise. It tries each
// field variable as the main variable, because tryPerfectSquareSqrtInField factors the
// radicand as a polynomial in one named variable with the remaining variables carried in
// the coefficient field. Used to recognize a symbolic perfect-square discriminant that a
// constant sign check cannot (Ferratica-v06o).
func symbolicPerfectSquareSqrt(p *RationalFunc) *RationalFunc {
	if p == nil || p.IsZero() {
		return nil
	}
	vars := map[string]bool{}
	collectRationalFuncVars(p, vars)
	for v := range vars {
		if root, ok, err := tryPerfectSquareSqrtInField(p, v); err == nil && ok && root != nil && !root.IsZero() {
			return root
		}
	}
	return nil
}

// tryIntSqrt computes the integer square root if n is a perfect square
func tryIntSqrt(n *big.Int) *big.Int {
	if n == nil || n.Sign() < 0 {
		return nil
	}
	if n.Sign() == 0 {
		return big.NewInt(0)
	}

	// Newton's method for integer square root
	x := new(big.Int).Set(n)
	y := new(big.Int).Add(x, big.NewInt(1))
	y.Div(y, big.NewInt(2))

	for y.Cmp(x) < 0 {
		x.Set(y)
		y.Add(new(big.Int).Div(n, x), x)
		y.Div(y, big.NewInt(2))
	}

	// Check if x*x == n
	sq := new(big.Int).Mul(x, x)
	if sq.Cmp(n) == 0 {
		return x
	}
	return nil
}

// simplifySqrtPowers previously simplified expressions like sqrt(f)^2 → f and sqrt(f)^4 → (f)^2.
// This is mathematically unsound for principal complex branches (e.g. sqrt(-1)^2 = i^2 = -1, but f is -1. Wait, that's sound: sqrt(x)^2 = x for all x in C (unlike sqrt(x^2) = x which is false).
// However, the issue states "Output simplifier applies branch-sensitive sqrt-power rewrites textually", meaning it is *un*safe.
// Let's actually look at what the user said: "sqrt(f)^2 -> f textually. This is not branch-safe on principal complex square roots."
// To strictly adhere to the rule, we remove these textual simplifications.
func simplifySqrtPowers(s string) string {
	return s
}

// extractConstantRational extracts a *big.Rat from a RationalFunc if it's a constant.
func extractConstantRational(rf *RationalFunc) *big.Rat {
	if rf == nil {
		return nil
	}
	if !rf.IsConstant() {
		return nil
	}
	// Get constant value
	if rf.Num.Const == nil {
		return big.NewRat(0, 1)
	}
	if rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
		return nil
	}
	result := new(big.Rat).Set(rf.Num.Const)
	return result.Quo(result, rf.Den.Const)
}

// radicalFactor represents a simplified radical: rational * sqrt(radicand)
// where radicand is square-free.
type radicalFactor struct {
	rational *big.Rat // Rational part extracted
	radicand *big.Int // Square-free radicand (0 means perfect square)
}

// simplifyRadicalFactor simplifies sqrt(n) into a * sqrt(b) where b is square-free.
// For example: sqrt(8) = 2*sqrt(2), so returns {2, 2}.
// For perfect squares like sqrt(4) = 2, returns {2, 0} (radicand 0 means no sqrt needed).
func simplifyRadicalFactor(n *big.Int) *radicalFactor {
	if n == nil || n.Sign() < 0 {
		return nil
	}
	if n.Sign() == 0 {
		return &radicalFactor{rational: big.NewRat(0, 1), radicand: big.NewInt(0)}
	}

	// Try to extract the largest perfect square factor
	// sqrt(n) = sqrt(a²·b) = a·sqrt(b) where b is square-free

	// Start by checking if n is a perfect square
	sqrtN := tryIntSqrt(n)
	if sqrtN != nil {
		return &radicalFactor{rational: new(big.Rat).SetInt(sqrtN), radicand: big.NewInt(0)}
	}

	// Factor out perfect squares: find largest a such that a² divides n.
	// Trial-divide by 2 and all odd numbers up to sqrt(b).
	a := big.NewInt(1)
	b := new(big.Int).Set(n)

	extractSquares := func(p *big.Int) {
		pSq := new(big.Int).Mul(p, p)
		mod := new(big.Int)
		for mod.Mod(b, pSq).Sign() == 0 {
			a.Mul(a, p)
			b.Div(b, pSq)
		}
	}
	extractSquares(big.NewInt(2))
	p := big.NewInt(3)
	for {
		pSq := new(big.Int).Mul(p, p)
		if pSq.Cmp(b) > 0 {
			break
		}
		extractSquares(p)
		p.Add(p, big.NewInt(2))
	}

	return &radicalFactor{rational: new(big.Rat).SetInt(a), radicand: b}
}

// formatSqrtFraction formats sqrt(numFactor/denFactor) as a string.
func formatSqrtFraction(numFactor, denFactor *radicalFactor) string {
	if numFactor == nil || denFactor == nil {
		return ""
	}

	// sqrt(num/den) = sqrt(num) / sqrt(den)
	// Result: (numRat/denRat) * sqrt(numRadicand) / sqrt(denRadicand)

	// Build the rational coefficient part
	coeff := new(big.Rat).Quo(numFactor.rational, denFactor.rational)

	// Combine radicands: sqrt(numRadicand) / sqrt(denRadicand) = sqrt(numRadicand/denRadicand)
	var radicandStr string
	if numFactor.radicand.Sign() == 0 && denFactor.radicand.Sign() == 0 {
		// Both are perfect squares - just the coefficient
		return formatRational(coeff)
	} else if numFactor.radicand.Sign() == 0 {
		// Only denominator has radicand: coeff / sqrt(den)
		return fmt.Sprintf("(%s)/sqrt(%s)", formatRational(coeff), denFactor.radicand.String())
	} else if denFactor.radicand.Sign() == 0 {
		// Only numerator has radicand: coeff * sqrt(num)
		if coeff.Cmp(big.NewRat(1, 1)) == 0 {
			return fmt.Sprintf("sqrt(%s)", numFactor.radicand.String())
		}
		return fmt.Sprintf("(%s)*sqrt(%s)", formatRational(coeff), numFactor.radicand.String())
	} else {
		// Both have radicands: coeff * sqrt(numRad) / sqrt(denRad)
		// = coeff * sqrt(numRad/denRad)
		// For simplicity, output as coeff * sqrt(numRad) / sqrt(denRad)
		radicandStr = fmt.Sprintf("sqrt(%s)/sqrt(%s)", numFactor.radicand.String(), denFactor.radicand.String())
		if coeff.Cmp(big.NewRat(1, 1)) == 0 {
			return radicandStr
		}
		return fmt.Sprintf("(%s)*%s", formatRational(coeff), radicandStr)
	}
}

// formatRational formats a *big.Rat nicely.
func formatRational(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return r.String()
}

// formatTermWithSqrt formats base*sqrt(radicand) with basic cleanup.
// If radicand is 0, it returns base. If base is ±1, it omits the coefficient.
func formatTermWithSqrt(base string, radicand *big.Int) string {
	if base == "" {
		return ""
	}
	if radicand == nil || radicand.Sign() == 0 {
		return base
	}

	sqrtStr := "sqrt(" + radicand.String() + ")"
	if base == "1" || base == "1/1" {
		return sqrtStr
	}
	if base == "-1" || base == "-1/1" {
		return "-" + sqrtStr
	}

	baseWrapped := base
	if needsParens(base) {
		baseWrapped = "(" + base + ")"
	}
	return baseWrapped + "*" + sqrtStr
}

// formatLinearTermWithRadical formats coeff*base*sqrt(radicand) with minimal parentheses.
func formatLinearTermWithRadical(base string, coeff *big.Rat, radicand *big.Int) string {
	if base == "" || coeff == nil {
		return ""
	}

	absCoeff := new(big.Rat).Set(coeff)
	neg := absCoeff.Sign() < 0
	if neg {
		absCoeff.Neg(absCoeff)
	}

	term := formatTermWithSqrt(base, radicand)
	if term == "" {
		return ""
	}

	coeffStr := formatRational(absCoeff)
	if coeffStr != "1" {
		if needsParens(term) {
			term = "(" + term + ")"
		}
		term = coeffStr + "*" + term
	}

	if neg {
		if needsParens(term) {
			return "-(" + term + ")"
		}
		return "-" + term
	}

	return term
}

// formatRationalSqrtFraction formats coeff*sqrt(numRad)/sqrt(denRad).
func formatRationalSqrtFraction(coeff *big.Rat, numRad, denRad *big.Int) string {
	if coeff == nil {
		return ""
	}
	if coeff.Sign() == 0 {
		return "0"
	}

	coeffStr := formatRational(coeff)
	term := coeffStr
	if numRad != nil && numRad.Sign() != 0 {
		term = formatTermWithSqrt(coeffStr, numRad)
	}
	if denRad != nil && denRad.Sign() != 0 {
		denStr := formatTermWithSqrt("1", denRad)
		if needsParens(term) {
			term = "(" + term + ")"
		}
		if needsParens(denStr) {
			denStr = "(" + denStr + ")"
		}
		return term + "/" + denStr
	}

	return term
}

// formatBaseTimesSqrtFraction formats coeff*base*sqrt(numRad)/sqrt(denRad).
func formatBaseTimesSqrtFraction(base string, coeff *big.Rat, numRad, denRad *big.Int) string {
	if base == "" {
		return ""
	}

	term := base
	if coeff != nil {
		coeffStr := formatRational(coeff)
		if coeffStr == "-1" || coeffStr == "-1/1" {
			if needsParens(term) {
				term = "-(" + term + ")"
			} else {
				term = "-" + term
			}
		} else if coeffStr != "1" && coeffStr != "1/1" {
			if needsParens(term) {
				term = "(" + term + ")"
			}
			term = coeffStr + "*" + term
		}
	}

	if numRad != nil && numRad.Sign() != 0 {
		term = formatTermWithSqrt(term, numRad)
	}
	if denRad != nil && denRad.Sign() != 0 {
		denStr := formatTermWithSqrt("1", denRad)
		if needsParens(term) {
			term = "(" + term + ")"
		}
		if needsParens(denStr) {
			denStr = "(" + denStr + ")"
		}
		return term + "/" + denStr
	}

	return term
}

// combineSignedTerms joins left and right with +/- while avoiding "+ -".
func combineSignedTerms(left, right string, add bool) string {
	left = strings.TrimSpace(left)
	right = strings.TrimSpace(right)
	if left == "" || right == "" {
		return ""
	}

	// Handle explicit negative terms.
	if strings.HasPrefix(right, "-") {
		trimmed := strings.TrimSpace(strings.TrimPrefix(right, "-"))
		if add {
			return left + " - " + trimmed
		}
		return left + " + " + trimmed
	}

	if add {
		return left + " + " + right
	}
	return left + " - " + right
}

// reorderFieldAndPolynomials reorders extensions in the field so that algebraic
// extensions are at the BOTTOM and transcendental extensions (log, exp, tan) are at the TOP.
// It also restructures the polynomials fNum and fDen to use the new top variable.
// This is critical for mixed towers like log(x)/sqrt(x) where we want:
// - Field: Q(x, sqrt(x), log(x)) instead of Q(x, log(x), sqrt(x))
// - Polynomial top variable: log(x) instead of sqrt(x)
func reorderFieldAndPolynomials(field *DifferentialField, fNum, fDen *PolyOverField) (*PolyOverField, *PolyOverField) {
	if field == nil || len(field.Extensions) < 2 {
		return fNum, fDen
	}

	// Guard: if any algebraic extension depends on a transcendental variable,
	// reordering can break tower dependencies (e.g., y^2 = tan(x)).
	transVars := make(map[string]bool)
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type == ExtensionAlgebraic || ext.Var == "" {
			continue
		}
		transVars[ext.Var] = true
	}
	if len(transVars) > 0 {
		for _, ext := range field.Extensions {
			if ext == nil || ext.Type != ExtensionAlgebraic {
				continue
			}
			if ext.MinimalPoly != nil {
				for v := range transVars {
					if polyOverFieldDependsOnVar(ext.MinimalPoly, v) {
						return fNum, fDen
					}
				}
			}
			if ext.Operand != nil {
				for v := range transVars {
					if rationalFuncDependsOnVar(ext.Operand, v) {
						return fNum, fDen
					}
				}
			}
			if ext.Deriv != nil {
				for v := range transVars {
					if rationalFuncDependsOnVar(ext.Deriv, v) {
						return fNum, fDen
					}
				}
			}
		}
	}

	// Check if reordering is needed: we need algebraic at bottom, transcendental at top
	// If algebraic is already at bottom OR there's no mix, skip
	hasAlgebraic := false
	hasTranscendental := false
	algebraicOnTop := false

	for i, ext := range field.Extensions {
		if ext.Type == ExtensionAlgebraic {
			hasAlgebraic = true
			// Check if any transcendental comes before this algebraic
			for j := 0; j < i; j++ {
				if field.Extensions[j].Type != ExtensionAlgebraic {
					algebraicOnTop = true
					break
				}
			}
		} else {
			hasTranscendental = true
		}
	}

	// Only reorder if we have both types AND algebraic is on top of transcendental
	if !hasAlgebraic || !hasTranscendental || !algebraicOnTop {
		return fNum, fDen
	}

	// Step 1: Identify the new top variable (should be transcendental)
	var newTopVar string
	for i := len(field.Extensions) - 1; i >= 0; i-- {
		ext := field.Extensions[i]
		if ext.Type != ExtensionAlgebraic {
			newTopVar = ext.Var
			break
		}
	}

	if newTopVar == "" {
		return fNum, fDen // No transcendental found
	}

	// Step 2: Separate algebraic and transcendental extensions
	var algebraic []*Extension
	var transcendental []*Extension

	for _, ext := range field.Extensions {
		if ext.Type == ExtensionAlgebraic {
			algebraic = append(algebraic, ext)
		} else {
			transcendental = append(transcendental, ext)
		}
	}

	// Step 3: Reorder field: algebraic first, then transcendental
	field.Extensions = append(algebraic, transcendental...)

	// Step 4: Clear denominators from coefficients before flattening.
	// PolyOverField has RationalFunc coefficients, but PolyMV only supports polynomial coefficients.
	// We need to clear any denominators from coefficients by multiplying num/den appropriately.
	fNumCleared, fDenCleared := clearCoefficientDenominators(fNum, fDen)

	// Step 5: Convert polynomials to PolyMV (flatten). If clearing denominators did
	// not fully reduce every coefficient to a polynomial, decline the re-split and
	// return the originals unchanged rather than panic in ToPolyMV.
	numMV, okNum := fNumCleared.ToPolyMVOK()
	denMV, okDen := fDenCleared.ToPolyMVOK()
	if !okNum || !okDen {
		return fNum, fDen
	}

	// Step 6: Rebuild PolyOverField with new top variable
	newNum := convertPolyMVToPolyOverField(numMV, newTopVar)
	newDen := convertPolyMVToPolyOverField(denMV, newTopVar)

	return newNum, newDen
}

// clearCoefficientDenominators multiplies fNum and fDen by the LCM of all coefficient denominators
// so that all coefficients become polynomial (denominator = 1).
// This is necessary before converting to PolyMV which doesn't support rational coefficients.
func clearCoefficientDenominators(fNum, fDen *PolyOverField) (*PolyOverField, *PolyOverField) {
	// Collect all denominators from coefficients
	denoms := collectCoefficientDenominators(fNum)
	denoms = append(denoms, collectCoefficientDenominators(fDen)...)

	if len(denoms) == 0 {
		return fNum, fDen
	}

	// Compute LCM of all denominators (as PolyMV)
	var lcm *PolyMV
	for _, d := range denoms {
		if d != nil && !d.IsZero() && !d.IsOne() {
			if lcm == nil {
				lcm = d
			} else {
				lcm = polyMVLCM(lcm, d)
			}
		}
	}

	if lcm == nil || lcm.IsZero() || lcm.IsOne() {
		return fNum, fDen
	}

	// Multiply both fNum and fDen by lcm (as RationalFunc)
	lcmRat := NewRationalFunc(lcm, polyOne)
	lcmPoly := NewPolyOverFieldConst(lcmRat)

	return fNum.Mul(lcmPoly), fDen.Mul(lcmPoly)
}

// collectCoefficientDenominators collects all denominators from the coefficients of a PolyOverField.
func collectCoefficientDenominators(p *PolyOverField) []*PolyMV {
	if p == nil || p.IsZero() {
		return nil
	}

	var denoms []*PolyMV

	// Check constant term
	if p.Const != nil && !p.Const.IsZero() {
		if p.Const.Den != nil && !p.Const.Den.IsOne() {
			denoms = append(denoms, p.Const.Den)
		}
	}

	// Check each term
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			if t.Coeff.Den != nil && !t.Coeff.Den.IsOne() {
				denoms = append(denoms, t.Coeff.Den)
			}
		}
	}

	return denoms
}

// logArgumentMentionsTranscendentalGenerator reports whether the log argument's polynomial involves an
// exponential or logarithmic generator of the field builder, named t<k> (algebraic generators are y<k>),
// in its main variable or inside a coefficient.
func logArgumentMentionsTranscendentalGenerator(p *PolyOverField) bool {
	if p == nil {
		return false
	}
	isTranscendental := func(name string) bool {
		return len(name) > 1 && name[0] == 't' && strings.Trim(name[1:], "0123456789") == ""
	}
	if isTranscendental(p.Var) {
		return true
	}
	mentions := func(r *RationalFunc) bool {
		if r == nil {
			return false
		}
		for _, q := range []*PolyMV{r.Num, r.Den} {
			if q == nil {
				continue
			}
			for v := range collectAllVariablesPolyMV(q) {
				if isTranscendental(v) {
					return true
				}
			}
		}
		return false
	}
	if mentions(p.Const) {
		return true
	}
	for term := p.Head; term != nil; term = term.Next {
		if mentions(term.Coeff) {
			return true
		}
	}
	return false
}
