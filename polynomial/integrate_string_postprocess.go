package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ApplyVarSubstitutions replaces internal variable names with display strings using
// token-aware matching to avoid partial replacements.
func ApplyVarSubstitutions(s string, subs map[string]string) string {
	if len(subs) == 0 {
		return s
	}
	for varName, display := range subs {
		if varName == "" || display == "" {
			continue
		}
		s = replaceToken(s, varName, display)
	}
	return s
}

func expArgumentFromSubstitutions(subs map[string]string) (string, bool) {
	if len(subs) == 0 {
		return "", false
	}
	for _, display := range subs {
		display = strings.TrimSpace(display)
		if strings.HasPrefix(display, "exp(") && strings.HasSuffix(display, ")") {
			arg := strings.TrimSpace(display[len("exp(") : len(display)-1])
			if arg != "" {
				return arg, true
			}
		}
	}
	return "", false
}

func replaceToken(s, token, repl string) string {
	if token == "" || s == "" {
		return s
	}
	var b strings.Builder
	for i := 0; i < len(s); {
		if strings.HasPrefix(s[i:], token) && isTokenBoundary(s, i-1) && isTokenBoundary(s, i+len(token)) {
			b.WriteString(repl)
			i += len(token)
			continue
		}
		b.WriteByte(s[i])
		i++
	}
	return b.String()
}

func isTokenBoundary(s string, idx int) bool {
	if idx < 0 || idx >= len(s) {
		return true
	}
	return !isAlphaNumeric(s[idx])
}

func detectCancellingTerms(a, b string) bool {
	a = strings.TrimSpace(a)
	b = strings.TrimSpace(b)

	if a == "" || b == "" {
		return false
	}

	if b == "-"+a || b == "(-1)*"+a || b == "(-"+a+")" {
		return true
	}
	if a == "-"+b || a == "(-1)*"+b || a == "(-"+b+")" {
		return true
	}

	partsA := strings.SplitN(a, "*", 2)
	partsB := strings.SplitN(b, "*", 2)
	if len(partsA) == 2 && len(partsB) == 2 && partsA[1] == partsB[1] {
		coeffA := strings.TrimSpace(partsA[0])
		coeffB := strings.TrimSpace(partsB[0])

		if coeffB == "(-"+coeffA+")" || coeffA == "(-"+coeffB+")" {
			return true
		}
		if coeffB == "-"+coeffA || coeffA == "-"+coeffB {
			return true
		}
	}

	return false
}

// sanitizeCancellingOutput checks if an output string has the form "A + (-A)"
// which simplifies to zero.
func sanitizeCancellingOutput(output string) string {
	parts := strings.Split(output, " + ")
	if len(parts) == 2 && detectCancellingTerms(parts[0], parts[1]) {
		return "0"
	}
	return output
}

// UndecidedIntegralText is what the public string APIs (IntegrateString, IntegrateStringWithParams,
// IntegrateStringWithDisplayMode, and through IntegrateStringWithRenderMode the CLI and REPL) print
// when no elementary antiderivative was found but non-elementarity was NOT proved
// (Ferratica-nx6h, -dru4). Internally the "Non-elementary integral" sentinel keeps meaning
// "no elementary answer here": dozens of routes compare against it (integrateStringSentinel), so
// the distinction is drawn only at the public boundary, from the outcome's semantics
// (publicIntegrationText).
const UndecidedIntegralText = "Undecided: no elementary antiderivative found"

// IsNoElementaryAnswerOutput reports whether a printed integration result (bare, or inside a
// REPL line) carries no elementary antiderivative: a proved "Non-elementary integral" verdict
// or the undecided text.
func IsNoElementaryAnswerOutput(output string) bool {
	return strings.Contains(output, UndecidedIntegralText) || isNonElementaryOutputString(output)
}

// publicIntegrationText is the text printed for an outcome. "Non-elementary integral" claims a
// proof, so it is kept only for outcomes whose semantics are a proved verdict: a certified
// non-elementary (or abelian-integral) result, or a partial result whose remainder carries a
// certified non-elementarity reason. Every other outcome printing the sentinel -- an unsupported
// decline, an uncertified partial residual, or an elementary result that could not be rendered
// -- is undecided.
//
// An antiderivative is printed with its Ei(u), Ei(-u) pairs folded into Shi(u) and Chi(u)
// (foldExponentialIntegralPairs). The fold is exact only up to a locally constant term, so it
// happens here, at the public boundary, and outcome.Formatted -- which routes inside the package
// exchange and re-parse -- keeps Ei.
func publicIntegrationText(outcome *IntegrationOutcome) string {
	if outcome == nil || strings.TrimSpace(outcome.Formatted) != "Non-elementary integral" {
		if outcome == nil {
			return ""
		}
		return foldExponentialIntegralPairs(outcome.Formatted, outcome.Variable)
	}
	switch outcome.Semantics {
	case IntegrationSemanticProvedNonElementary, IntegrationSemanticCertifiedAbelianIntegral:
		return outcome.Formatted
	case IntegrationSemanticPartialResidual:
		if outcome.ExactResult != nil && strings.TrimSpace(outcome.ExactResult.NonElementaryReason) != "" {
			return outcome.Formatted
		}
	}
	return UndecidedIntegralText
}

// isNonElementaryOutputString detects non-elementary sentinel outputs,
// including malformed string-combined variants such as
// "Non - sin(x) - elementary*integral".
func isNonElementaryOutputString(output string) bool {
	s := strings.TrimSpace(output)
	if s == "" {
		return false
	}
	if s == "Non-elementary integral" || s == UndecidedIntegralText {
		return true
	}
	lower := strings.ToLower(s)
	if strings.Contains(lower, "non-elementary integral") {
		return true
	}

	// Token-order fallback: detect "non ... elementary ... integral".
	words := make([]string, 0, 8)
	var cur strings.Builder
	flush := func() {
		if cur.Len() > 0 {
			words = append(words, cur.String())
			cur.Reset()
		}
	}
	for _, r := range lower {
		if (r >= 'a' && r <= 'z') || (r >= '0' && r <= '9') {
			cur.WriteRune(r)
		} else {
			flush()
		}
	}
	flush()

	seenNon := false
	seenElementary := false
	for _, w := range words {
		if !seenNon {
			if w == "non" || w == "nonelementary" || w == "nonelem" {
				seenNon = true
			}
			continue
		}
		if !seenElementary {
			if w == "elementary" {
				seenElementary = true
			} else if w == "nonelementary" {
				seenElementary = true
			}
			continue
		}
		if w == "integral" {
			return true
		}
	}
	return false
}

// containsExposedInternalVar checks if the output contains unsubstituted internal
// variables like y1, y2, t1, t2, etc. that should have been replaced with their
// human-readable expressions (sqrt(x), exp(x), etc.).
func containsExposedInternalVar(output, variable string) bool {
	// Check for the variable pattern yN or tN where N is a digit
	// But avoid false positives with function calls like arctan(x)
	for i := 0; i < len(output)-1; i++ {
		c := output[i]
		if c == 'y' || c == 't' {
			// Check if preceded by a letter (part of a word like "arctan")
			if i > 0 && ((output[i-1] >= 'a' && output[i-1] <= 'z') || (output[i-1] >= 'A' && output[i-1] <= 'Z')) {
				continue
			}
			// Check if followed by a digit
			if i+1 < len(output) && output[i+1] >= '0' && output[i+1] <= '9' {
				// But not if it's the integrations variable like "x1"
				varCandidate := string(c) + string(output[i+1])
				if varCandidate == variable {
					continue
				}
				// This is an internal variable like y1, y2, t1, t2
				return true
			}
		}
	}
	return false
}

// applyWeierstrassPostProcess converts rational parts of the integration result
// that are written in the Weierstrass variable t (tan(x/2)) into sin/cos form.
// It zeroes the rational part in the result when successful and returns the
// formatted trig string.
func applyWeierstrassPostProcess(result *IntegrationResult, originalVar string, builder *FieldBuilder) (string, bool) {
	if result == nil || result.RationalPartNum == nil || result.RationalPartDen == nil {
		return "", false
	}

	// Determine the Weierstrass variable name (typically "t").
	var tVar string
	if result.RationalPartDen.Var != "" {
		tVar = result.RationalPartDen.Var
	} else if result.RationalPartNum.Var != "" {
		tVar = result.RationalPartNum.Var
	}
	if tVar == "" {
		return "", false
	}

	// IMPORTANT: Do NOT apply Weierstrass conversion when the "tVar" is actually
	// the original integration variable.
	if tVar == originalVar {
		return "", false
	}

	// IMPORTANT: Do NOT apply Weierstrass conversion when tVar is an algebraic
	// extension variable (e.g., y1, y2 for sqrt).
	if len(tVar) >= 1 && tVar[0] == 'y' {
		return "", false
	}

	// IMPORTANT: Skip Weierstrass conversion when the rational part contains
	// algebraic extension variables (e.g., y1, y2 for sqrt(x)).
	numStr := result.RationalPartNum.String()
	denStr := result.RationalPartDen.String()
	for _, c := range numStr + denStr {
		if c == 'y' {
			return "", false
		}
	}

	// Use the actual trig argument if set (e.g., "3*x" for sin(3*x)).
	// Otherwise, derive it from the tan-extension operand (t = tan(arg/2)).
	trigArg := result.TrigArg
	if trigArg == "" && builder != nil {
		trigArg = deriveWeierstrassTrigArg(builder, tVar)
	}
	if trigArg == "" {
		return "", false
	}

	expr, ok := WeierstrassToTrig(result.RationalPartNum, result.RationalPartDen, tVar, trigArg)
	if !ok || expr == nil {
		return "", false
	}

	// Zero out the rational part so downstream formatting doesn't show the tan form.
	result.RationalPartNum = NewPolyOverFieldZero()
	result.RationalPartDen = NewPolyOverFieldConst(rationalOne)
	return expr.String(trigArg), true
}

func deriveWeierstrassTrigArg(builder *FieldBuilder, tVar string) string {
	if builder == nil || builder.Field == nil || tVar == "" {
		return ""
	}

	for _, ext := range builder.Field.Extensions {
		if ext == nil || ext.Var != tVar || ext.Type != ExtensionTan || ext.Operand == nil {
			continue
		}
		doubleOperand := ext.Operand.Mul(NewRationalConst(big.NewRat(2, 1)))
		return builder.FormatWithSubstitution(doubleOperand.String())
	}

	if info, ok := builder.VarToExpr[tVar]; ok && strings.ToLower(info.FuncName) == "tan" && info.ArgStr != "" {
		return "2*(" + info.ArgStr + ")"
	}

	return ""
}

// simplifyTanHalfAngleAnyArg rewrites the Weierstrass images of tan(u) as circular functions of the
// full angle 2u, for every tan(u) call in s (u need not be x/2):
//
//	2*t/(1+t^2) -> sin(2u)    (1-t^2)/(1+t^2) -> cos(2u)
//	2*t/(1-t^2) -> tan(2u)    (1+t^2)/(1-t^2) -> sec(2u)      with t = tan(u),
//
// each only as a WHOLE quotient of the parsed expression and with any rational coefficient carried
// across (22*t/(1+t^2) -> 11*sin(2u)); see tan_half_quotient.go. When the result has no sin or cos
// at all, the half-angle tangents of other angles are then spelled sin(a)/(1+cos(a)).
//
// The string is parsed and rewritten as an expression: no whitespace is deleted, and a string that
// does not parse, or in which nothing matches, is returned unchanged
// (Ferratica-oxmgk; the former version scanned the text with space-stripped substring
// replacements and so swallowed coefficients, exponents and divisors).
func simplifyTanHalfAngleAnyArg(s string, baseVar string) string {
	if !strings.Contains(s, "tan(") {
		return s
	}
	parsed, errs := parser.Parse(strings.TrimSpace(s))
	if len(errs) > 0 || parsed == nil {
		return s
	}
	text := s
	changed := false
	if rewritten, quotientChanged := rewriteWeierstrassQuotients(parsed, func(num, den ast.Expr) []tanGenerator {
		return collectTanCallGenerators(num, den)
	}); quotientChanged {
		text, changed = formatExprRoundTrip(rewritten), true
	}
	if baseVar != "" && !strings.Contains(text, "sin(") && !strings.Contains(text, "cos(") {
		if spliced := replaceHalfAngleTanCallsText(text, baseVar); spliced != text {
			text, changed = spliced, true
		}
	}
	if !changed {
		return s
	}
	return text
}

func expandInverseHyperbolicToLog(s string) string {
	if !strings.Contains(s, "arcsinh(") {
		return s
	}
	// Keep formatting stable by operating without whitespace.
	out := strings.ReplaceAll(s, " ", "")

	for {
		idx := strings.Index(out, "arcsinh(")
		if idx < 0 {
			break
		}
		start := idx + len("arcsinh(")
		depth := 1
		i := start
		for i < len(out) && depth > 0 {
			switch out[i] {
			case '(':
				depth++
			case ')':
				depth--
			}
			i++
		}
		if depth != 0 {
			break
		}
		arg := out[start : i-1]
		if arg == "" {
			break
		}

		// arcsinh(u) = log(u + sqrt(u^2+1))
		u := "(" + arg + ")"
		repl := "log(" + u + "+sqrt(" + u + "^2+1))"
		out = out[:idx] + repl + out[i:]
	}

	return out
}
