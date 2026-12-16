package polynomial

import (
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// =============================================================================
// TRIGONOMETRIC OUTPUT POST-PROCESSING
// =============================================================================
// This file implements post-processing of integration results containing
// tan(x/2) patterns from Weierstrass substitution to produce user-friendly
// sin(x) and cos(x) output.

// TrigPostProcessor handles conversion of Weierstrass form to trig form.
//
// Every rewrite it makes is a rewrite of TEXT, and is accepted only when the result is certified
// equal to the input over the field the two expressions generate (acceptStringRewrite,
// rewrite_exactness.go); otherwise the input is kept. The patterns themselves apply only to whole
// terms or whole sums with their neighbours checked (hypReplaceContext), never glued to a
// coefficient, divisor or exponent (Ferratica-oxmgk).
type TrigPostProcessor struct {
	OriginalVar string // e.g., "x"
	TanHalfVar  string // e.g., "t" where t = tan(x/2)

	// antiderivativeDisplay says the string being processed is an antiderivative, whose additive
	// constant is arbitrary: only then may a rewrite that changes the value by a constant be kept
	// (log|sec(x)+tan(x)| for log(tan(x/2)+1)-log(tan(x/2)-1)). It is false for simplify and diff.
	antiderivativeDisplay bool
}

// NewTrigPostProcessor creates a new TrigPostProcessor.
func NewTrigPostProcessor(originalVar, tanHalfVar string) *TrigPostProcessor {
	return &TrigPostProcessor{
		OriginalVar: originalVar,
		TanHalfVar:  tanHalfVar,
	}
}

// accept keeps after only when it is certified to replace before (see acceptStringRewrite).
func (p *TrigPostProcessor) accept(before, after string) string {
	var bindings map[string]ast.Expr
	if p.TanHalfVar != "" && p.OriginalVar != "" {
		// A caller that names TanHalfVar asserts t = tan(x/2); the rewrite is checked under it.
		bindings = map[string]ast.Expr{
			p.TanHalfVar: ast.NewCall("tan", ast.NewDiv(ast.NewVariable(p.OriginalVar), ast.NewNumberLiteral(big.NewRat(2, 1)))),
		}
	}
	return acceptStringRewriteUnder(before, after, p.OriginalVar, p.antiderivativeDisplay, bindings)
}

// rewritePattern applies one regexp rewrite to the matches whose neighbours allow it (shape says
// whether a match is a whole multiplicative term or a whole additive run), then submits the result
// to the exactness check.
func (p *TrigPostProcessor) rewritePattern(s string, re *regexp.Regexp, repl string, shape hypMatchShape) string {
	return p.accept(s, rewriteHypRegexp(s, re, repl, shape, false))
}

// ProcessString applies all trigonometric simplifications to a result string.
// This is the main entry point for post-processing formatted output.
func (p *TrigPostProcessor) ProcessString(result string) string {
	if result == "" || result == "0" {
		return result
	}

	// Apply transformations in order
	result = p.simplifyTanHalfToSinCos(result)
	result = p.simplifyArctanTanHalfForIntegrals(result)
	result = p.simplifyArctanTanHalf(result)
	result = p.simplifyLogTanHalf(result)
	result = p.cleanupParentheses(result)

	return result
}

// simplifyTanHalfToSinCos converts tan(x/2) expressions to sin/cos form.
// Key identities:
//   - 2*tan(x/2)/(1+tan²(x/2)) = sin(x)
//   - (1-tan²(x/2))/(1+tan²(x/2)) = cos(x)
//   - tan(x/2) = sin(x)/(1+cos(x)) = (1-cos(x))/sin(x)
//
// Only whole quotients of the parsed expression are rewritten, with any rational coefficient
// carried across (tan_half_quotient.go): 22*tan(x/2)/(1+tan(x/2)^2) is 11*sin(x), and
// 2*tan(x/2)/(1+tan(x/2)^2)^2 is not sin(x)^2 and is left alone. With a TanHalfVar t, the symbol t
// is read as tan(x/2) (a caller that sets it asserts that), and the exactness check is run under
// that assertion.
func (p *TrigPostProcessor) simplifyTanHalfToSinCos(result string) string {
	x := p.OriginalVar
	if x == "" || !strings.Contains(result, "tan") && (p.TanHalfVar == "" || !strings.Contains(result, p.TanHalfVar)) {
		return result
	}
	parsed, errs := parser.Parse(strings.TrimSpace(result))
	if len(errs) > 0 || parsed == nil {
		return result
	}
	xSym := ast.NewVariable(x)
	rewritten, changed := rewriteWeierstrassQuotients(parsed, func(num, den ast.Expr) []tanGenerator {
		var gens []tanGenerator
		for _, gen := range collectTanCallGenerators(num, den) {
			// Only tan(x/2): the full angle must be the original variable.
			if sameExprAST(gen.angle, xSym) {
				gens = append(gens, gen)
			}
		}
		if t := p.TanHalfVar; t != "" {
			gens = append(gens, tanGenerator{
				match: func(e ast.Expr) bool {
					sym, ok := e.(*ast.Symbol)
					return ok && sym.Name == t
				},
				angle: xSym,
			})
		}
		return gens
	})
	if !changed {
		return result
	}
	return p.accept(result, formatExprRoundTrip(rewritten))
}

// simplifyArctanTanHalfForIntegrals collapses the exact half-angle primitives that
// arise from Weierstrass antiderivatives:
//
//	arctan(tan(x/2)) = x/2  up to branch constants.
//
// In the integration pipeline this replacement is preferable because the resulting
// polynomial/trigonometric antiderivatives differentiate everywhere on the real line,
// whereas keeping the principal-branch arctan(tan(.)) artifact introduces avoidable
// verification failures on otherwise elementary trig integrals.
//
// Disabled unless BL_UNSAFE_ARCTAN_TAN_COLLAPSE is set. Even then each rewrite is a whole-call
// replacement that must pass the exactness check, which is a value identity only where the branch
// constant vanishes, so it is kept for an antiderivative display only.
func (p *TrigPostProcessor) simplifyArctanTanHalfForIntegrals(result string) string {
	if !allowUnsafeArctanTanCollapse() {
		return result
	}
	x := regexp.QuoteMeta(p.OriginalVar)
	replacements := []struct {
		pattern string
		repl    string
	}{
		{`arctan\(tan\(` + x + `\)\)`, p.OriginalVar},
		{`arctan\(tan\(\(` + x + `\)\)\)`, p.OriginalVar},
		{`2\*arctan\(tan\(\(1/2\)\*` + x + `\)\)`, p.OriginalVar},
		{`2\*arctan\(tan\(` + x + `/2\)\)`, p.OriginalVar},
		{`2\*arctan\(tan\(\(` + x + `\)/2\)\)`, p.OriginalVar},
		{`arctan\(tan\(\(1/2\)\*` + x + `\)\)`, "(1/2)*" + p.OriginalVar},
		{`arctan\(tan\(` + x + `/2\)\)`, "(1/2)*" + p.OriginalVar},
		{`arctan\(tan\(\(` + x + `\)/2\)\)`, "(1/2)*" + p.OriginalVar},
	}
	for _, repl := range replacements {
		result = p.rewritePattern(result, regexp.MustCompile(repl.pattern), repl.repl, hypMatchTerm)
	}
	return result
}

// simplifyArctanTanHalf simplifies arctan expressions involving tan(x/2).
// Key identities:
//   - arctan(tan(x/2)) = x/2
//   - 2*arctan(tan(x/2)) = x
//   - arctan((a*tan(x/2)+b)/c) → can sometimes be simplified
//
// Disabled unless BL_UNSAFE_ARCTAN_TAN_COLLAPSE is set; see simplifyArctanTanHalfForIntegrals.
func (p *TrigPostProcessor) simplifyArctanTanHalf(result string) string {
	if !allowUnsafeArctanTanCollapse() {
		return result
	}

	x := p.OriginalVar

	// Pattern: 2*arctan(tan(x/2)) → x
	pattern1 := regexp.MustCompile(`2\*arctan\(tan\(` + regexp.QuoteMeta(x) + `/2\)\)`)
	result = p.rewritePattern(result, pattern1, x, hypMatchTerm)

	// Pattern: arctan(tan(x/2)) → x/2
	pattern2 := regexp.MustCompile(`arctan\(tan\(` + regexp.QuoteMeta(x) + `/2\)\)`)
	result = p.rewritePattern(result, pattern2, "("+x+"/2)", hypMatchTerm)

	// Pattern: arctan with Weierstrass variable
	if p.TanHalfVar != "" {
		t := p.TanHalfVar
		// arctan(t) where t = tan(x/2) → x/2
		pattern3 := regexp.MustCompile(`arctan\(` + regexp.QuoteMeta(t) + `\)`)
		result = p.rewritePattern(result, pattern3, "("+x+"/2)", hypMatchTerm)
	}

	return result
}

// simplifyLogTanHalf simplifies logarithms involving tan(x/2).
// Key identities used:
//   - log(tan(x/2)) → log|csc(x) - cot(x)| (integral of csc)
//   - -log(tan(x/2)-1)+log(tan(x/2)+1) → log|sec(x)+tan(x)| (integral of sec)
//   - log((tan(x/2)+1)/(tan(x/2)-1)) → log|sec(x)+tan(x)|
//
// log|u| and log(u) differ by a constant, so these are ANTIDERIVATIVE displays: each is kept only
// when the caller prints an antiderivative and the derivatives are certified equal. A sum pattern
// is a whole run of additive terms (hypMatchSum): 3*log(tan(x/2)+1) - log(tan(x/2)-1) is not
// 3*(log(...) - log(...)), and the old unanchored match returned 3*log|sec(x)+tan(x)| for it.
func (p *TrigPostProcessor) simplifyLogTanHalf(result string) string {
	x := p.OriginalVar
	qx := regexp.QuoteMeta(x)

	// Pattern 1: -log(tan(x/2)-1)+log(tan(x/2)+1) → log|sec(x)+tan(x)|
	// This is the integral of sec(x) = 1/cos(x)
	secPattern1 := regexp.MustCompile(`-log\(tan\(` + qx + `/2\)-1\)\s*\+\s*log\(tan\(` + qx + `/2\)\+1\)`)
	result = p.rewritePattern(result, secPattern1, "log|sec("+x+")+tan("+x+")|", hypMatchSum)

	// Pattern 1b: log(tan(x/2)+1)-log(tan(x/2)-1) → log|sec(x)+tan(x)|
	secPattern1b := regexp.MustCompile(`log\(tan\(` + qx + `/2\)\+1\)\s*-\s*log\(tan\(` + qx + `/2\)-1\)`)
	result = p.rewritePattern(result, secPattern1b, "log|sec("+x+")+tan("+x+")|", hypMatchSum)

	// Pattern 2: log(tan(x/2)+1)+-log(tan(x/2)-1) (with +-)
	secPattern2 := regexp.MustCompile(`log\(tan\(` + qx + `/2\)\+1\)\s*\+\s*-log\(tan\(` + qx + `/2\)-1\)`)
	result = p.rewritePattern(result, secPattern2, "log|sec("+x+")+tan("+x+")|", hypMatchSum)

	// Pattern 3: -log(tan(x/2)-1)+-log(tan(x/2)+1)+log(...) for tan(x) integral
	// tan(x) integrates to -log|cos(x)|
	// Detect: -log(tan(x/2)-1)+-log(tan(x/2)+1)+log(-tan(x/2)^2-1)
	tanPattern := regexp.MustCompile(`-log\(tan\(` + qx + `/2\)-1\)\s*\+\s*-log\(tan\(` + qx + `/2\)\+1\)\s*\+\s*log\(-tan\(` + qx + `/2\)\^2-1\)`)
	result = p.rewritePattern(result, tanPattern, "-log|cos("+x+")|", hypMatchSum)

	// Pattern 3b: tan(x) = sin(x)/cos(x) integral pattern
	// -log(tan(x/2)-1)-log(tan(x/2)+1)+log(tan(x/2)^2+1) = -log|cos(x)|
	// This is mathematically: log((t²+1)/((t-1)(t+1))) = log((t²+1)/(t²-1)) = -log(cos(x))
	tanPattern3b := regexp.MustCompile(`-log\(tan\(` + qx + `/2\)-1\)-log\(tan\(` + qx + `/2\)\+1\)\+log\(tan\(` + qx + `/2\)\^2\+1\)`)
	result = p.rewritePattern(result, tanPattern3b, "-log|cos("+x+")|", hypMatchSum)

	// Pattern 4: log(tan(x/2)) → log|tan(x/2)| (csc integral, keep simple)
	// This is actually log|csc(x)-cot(x)| but log(tan(x/2)) is equally valid
	// Just clean up double parentheses
	pattern := regexp.MustCompile(`log\(tan\(\(` + qx + `\)/2\)\)`)
	result = p.rewritePattern(result, pattern, "log|tan("+x+"/2)|", hypMatchTerm)

	// Pattern 5: log|tan(x/2)| with absolute value notation - clean up
	absPattern := regexp.MustCompile(`log\|tan\(\(` + qx + `\)/2\)\|`)
	result = p.rewritePattern(result, absPattern, "log|tan("+x+"/2)|", hypMatchTerm)

	// Pattern 6: Clean up remaining ugly patterns with +-
	// Replace +- with -
	result = p.accept(result, strings.ReplaceAll(result, "+-", "-"))

	return result
}

// cleanupParentheses removes unnecessary parentheses.
func (p *TrigPostProcessor) cleanupParentheses(result string) string {
	// NOTE: Avoid global "((" -> "(" and "))" -> ")" replacements.
	// Those are not structurally safe on general expressions and can corrupt valid
	// groupings like arctan((a*b)/(c)) or ((1/2)*x)*sqrt(...).
	//
	// We only strip ONE redundant outer layer when the entire string is wrapped,
	// e.g. "((x))" -> "(x)".
	trimmed := strings.TrimSpace(result)
	if strings.HasPrefix(trimmed, "((") && strings.HasSuffix(trimmed, "))") {
		stripped := stripParens(trimmed)
		if stripped != trimmed {
			result = p.accept(result, stripped)
		}
	}

	return result
}

// =============================================================================
// INTEGRATION RESULT POST-PROCESSING
// =============================================================================

// =============================================================================
// STRING-BASED POST-PROCESSING (for final output)
// =============================================================================

// ApplyTrigSimplification applies trig simplifications to a formatted result string.
// This is called after FormatIntegrationResult.
//
// It treats the string as a VALUE: every rewrite must leave it exactly equal. A caller that prints
// an antiderivative uses applyTrigSimplificationMode with antiderivativeDisplay set, which also
// admits the displays that differ from the input by an additive constant.
func ApplyTrigSimplification(result string, originalVar string) string {
	return applyTrigSimplificationMode(result, originalVar, false)
}

// applyTrigSimplificationMode is ApplyTrigSimplification with the caller's knowledge of what the
// string is. Each rewrite is checked on its own (acceptStringRewrite), so a rewrite that cannot be
// certified is dropped without losing the harmless cleanups around it.
func applyTrigSimplificationMode(result string, originalVar string, antiderivativeDisplay bool) string {
	if result == "" || result == "0" || result == "Non-elementary integral" {
		return result
	}

	processor := NewTrigPostProcessor(originalVar, "")
	processor.antiderivativeDisplay = antiderivativeDisplay

	// Apply string-based simplifications
	result = processor.ProcessString(result)

	// Additional pattern replacements specific to common outputs: clean up numeric formatting,
	// then simplify common fraction patterns.
	result = processor.accept(result, cleanNumericCoefficients(result))
	result = processor.accept(result, simplifyFractionPatterns(result))

	return result
}

// cleanNumericCoefficients cleans up numeric coefficient formatting.
func cleanNumericCoefficients(result string) string {
	// Remove unnecessary "*1" or "/1". Each pattern has the 1 as a whole token with an operator on
	// the left and an operator or ")" on the right, so only a factor 1 (or a divisor 1) goes.
	result = strings.ReplaceAll(result, "*1)", ")")
	result = strings.ReplaceAll(result, "/1)", ")")
	result = strings.ReplaceAll(result, "*1*", "*")
	result = strings.ReplaceAll(result, "/1*", "*")

	// Clean up (±1)* patterns, but only when (±1) is a standalone factor.
	// Naive global replacement breaks function arguments like exp(1)*x → expx.
	result = stripUnitMultipliers(result)

	return result
}

// unitFactorBefore reports whether the operand starting at idx is a factor of a product or a term of
// a sum (or the first thing in a group or argument list), and whether the previous significant
// character is a binary minus. It is not a factor after ^ or / (the operand is then an exponent or
// a divisor), nor after a sign that is itself an exponent or divisor sign (x^-(1)*y, x/-(1)*y).
func unitFactorBefore(str string, idx int) (ok bool, afterMinus bool) {
	j := idx - 1
	for j >= 0 && str[j] == ' ' {
		j--
	}
	if j < 0 {
		return true, false
	}
	switch str[j] {
	case '(', ',', '*':
		return true, false
	case '+', '-':
		k := j - 1
		for k >= 0 && str[k] == ' ' {
			k--
		}
		if k >= 0 && (str[k] == '^' || str[k] == '/') {
			return false, false
		}
		return true, str[j] == '-'
	default:
		return false, false
	}
}

// stripUnitMultipliers removes the unit factors "(1)*" and "(-1)*" (the latter leaving a minus
// sign), but only where the 1 is a multiplicative FACTOR: an operand of * (or a sign, argument or
// group start) on its left, and the * on its right.
//
// It is never a factor after ^ or /. In x^(-1)*sin(x) the (-1) is the exponent, and stripping it
// printed x^-sin(x); in x/(1)*y the (1) is a divisor, and stripping it printed x/y for x*y. A sign
// that is itself an exponent sign (x^-(1)*y) does not make the next 1 a factor either, and a
// "(-1)*" after a binary minus is left alone rather than printed as "--".
func stripUnitMultipliers(s string) string {
	if !strings.Contains(s, "(1)") && !strings.Contains(s, "(-1)") {
		return s
	}

	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); {
		if s[i] == '(' {
			// (1)*...
			if i+3 < len(s) && s[i:i+3] == "(1)" && s[i+3] == '*' {
				if ok, _ := unitFactorBefore(s, i); ok {
					i += 4
					continue
				}
			}
			// (-1)*...
			if i+4 < len(s) && s[i:i+4] == "(-1)" && s[i+4] == '*' {
				if ok, afterMinus := unitFactorBefore(s, i); ok && !afterMinus {
					b.WriteByte('-')
					i += 5
					continue
				}
			}
		}
		b.WriteByte(s[i])
		i++
	}

	out := b.String()
	// Minor cleanup: "+-" appears after replacing "(-1)*" in additive contexts.
	out = strings.ReplaceAll(out, "+-", "-")
	return out
}

// simplifyFractionPatterns simplifies common fraction expressions.
func simplifyFractionPatterns(result string) string {
	// Pattern: (a/b)*(c/d) → (a*c)/(b*d) simplification would be complex
	// For now, just clean up simple cases

	// Remove 1/1 coefficients. "(1/1)" is dropped to "1" only where its parenthesis is a group
	// (sin(1/1) is a call), and "1/1*" only where the 1 starts a factor (21/1*y is 21*y, and
	// x/1/1*y is x/y, not x*y).
	result = replaceUnitQuotientGroups(result)
	result = removeUnitQuotientFactors(result)

	return result
}

// replaceUnitQuotientGroups turns each group "(1/1)" into "1" unless the '(' opens a call or follows
// an identifier.
func replaceUnitQuotientGroups(s string) string {
	const pattern = "(1/1)"
	if !strings.Contains(s, pattern) {
		return s
	}
	var b strings.Builder
	for i := 0; i < len(s); {
		if strings.HasPrefix(s[i:], pattern) && (i == 0 || !(isHypIdentByte(s[i-1]) || s[i-1] == '.')) {
			b.WriteByte('1')
			i += len(pattern)
			continue
		}
		b.WriteByte(s[i])
		i++
	}
	return b.String()
}

// removeUnitQuotientFactors deletes each factor "1/1*" that starts a factor (unitFactorBefore): never
// inside a number or a name, and never as the right operand of / or ^.
func removeUnitQuotientFactors(s string) string {
	const pattern = "1/1*"
	if !strings.Contains(s, pattern) {
		return s
	}
	var b strings.Builder
	for i := 0; i < len(s); {
		if strings.HasPrefix(s[i:], pattern) {
			if ok, _ := unitFactorBefore(s, i); ok {
				i += len(pattern)
				continue
			}
		}
		b.WriteByte(s[i])
		i++
	}
	return b.String()
}

// =============================================================================
// HELPER FUNCTIONS FOR TRIG DETECTION
// =============================================================================

// IsTrigonometricField checks if a field involves trigonometric extensions.
func IsTrigonometricField(field *DifferentialField) bool {
	if field == nil {
		return false
	}

	for _, ext := range field.Extensions {
		switch ext.Type {
		case ExtensionTan, ExtensionArcsin, ExtensionArccos, ExtensionArctan,
			ExtensionArccot, ExtensionArcsec, ExtensionArccsc:
			return true
		}
	}

	return false
}

// matchesHalfAngle checks if an operand represents x/2.
func matchesHalfAngle(operand *RationalFunc, baseVar string) bool {
	if operand == nil {
		return false
	}

	num := operand.Num
	den := operand.Den

	if num == nil || den == nil {
		return false
	}

	// We need to check if operand = baseVar/2, which could be represented as either:
	// 1. num = x, den = 2 (unnormalized)
	// 2. num = (1/2)*x, den = 1 (normalized)

	// First, check that the expression is linear in baseVar
	if num.Var != baseVar {
		return false
	}
	if num.Degree() != 1 {
		return false
	}

	// Check there's no constant term in the numerator
	if num.Const != nil && num.Const.Sign() != 0 {
		return false
	}

	// Get the coefficient of the linear term
	lc := num.LeadingCoeff()
	if lc == nil || !lc.IsConstant() || lc.Const == nil {
		return false
	}
	numCoeff := lc.Const

	// Get the denominator constant
	if !den.IsConstant() {
		return false
	}
	denConst := den.Const
	if denConst == nil {
		// If den.Const is nil but den is constant, it might be encoded differently
		if den.IsOne() {
			denConst = big.NewRat(1, 1)
		} else {
			return false
		}
	}

	// The operand represents baseVar/2 iff numCoeff/denConst = 1/2
	ratio := new(big.Rat).Quo(numCoeff, denConst)
	expected := big.NewRat(1, 2)

	return ratio.Cmp(expected) == 0
}

// =============================================================================
// WEIERSTRASS IDENTITY HELPERS
// =============================================================================

// WeierstrassSinIdentity returns 2t/(1+t²) for sin(x) where t = tan(x/2).
func WeierstrassSinIdentity(tanHalfVar string) *RationalFunc {
	t := NewPolyVar(tanHalfVar)
	two := NewPolyConst(big.NewRat(2, 1))
	tSquared := t.Mul(t)
	onePlusTSquared := tSquared.Add(polyOne)

	return NewRationalFunc(two.Mul(t), onePlusTSquared)
}

// WeierstrassCosIdentity returns (1-t²)/(1+t²) for cos(x) where t = tan(x/2).
func WeierstrassCosIdentity(tanHalfVar string) *RationalFunc {
	t := NewPolyVar(tanHalfVar)
	tSquared := t.Mul(t)
	oneMinusTSquared := polyOne.Sub(tSquared)
	onePlusTSquared := polyOne.Add(tSquared)

	return NewRationalFunc(oneMinusTSquared, onePlusTSquared)
}

// MatchesSinPattern checks if expr matches k*2t/(1+t²) for t=tan(x/2).
// Returns (coefficient, true) if matched.
func MatchesSinPattern(expr *RationalFunc, tanHalfVar string) (*RationalFunc, bool) {
	if expr == nil {
		return nil, false
	}

	// Compare with sin identity
	sinId := WeierstrassSinIdentity(tanHalfVar)
	if sinId == nil {
		return nil, false
	}

	// Check if expr = k * sinId for some constant k
	// expr / sinId should be constant
	ratio := expr.Div(sinId)
	if ratio == nil {
		return nil, false
	}

	ratio = ratio.Simplify()
	if ratio.IsConstant() {
		return ratio, true
	}

	return nil, false
}

// MatchesCosPattern checks if expr matches k*(1-t²)/(1+t²) for t=tan(x/2).
func MatchesCosPattern(expr *RationalFunc, tanHalfVar string) (*RationalFunc, bool) {
	if expr == nil {
		return nil, false
	}

	// Compare with cos identity
	cosId := WeierstrassCosIdentity(tanHalfVar)
	if cosId == nil {
		return nil, false
	}

	// Check if expr = k * cosId for some constant k
	ratio := expr.Div(cosId)
	if ratio == nil {
		return nil, false
	}

	ratio = ratio.Simplify()
	if ratio.IsConstant() {
		return ratio, true
	}

	return nil, false
}
