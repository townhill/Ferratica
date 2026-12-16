package polynomial

import (
	"regexp"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// OutputFinalizeOptions controls shared final string formatting.
type OutputFinalizeOptions struct {
	Variable                      string
	Builder                       *FieldBuilder
	VarSubstitutions              map[string]string
	TrigArg                       string
	TrigRational                  string
	ApplyLegacyTrigSimplification bool
	// PreserveAdditiveConstants keeps top-level additive constants intact.
	// Integrals usually strip additive constants; standalone simplify/diff should not.
	//
	// It also tells the trig string rewrites what the string IS: a caller that does not preserve
	// additive constants is printing an antiderivative (stripLeadingConstant below already drops
	// its constant), so a rewrite that changes the value by a constant (log|sec(x)+tan(x)| for the
	// Weierstrass logs, -cos(x) for -2/(1+tan(x/2)^2)) may be kept there, and only there.
	PreserveAdditiveConstants bool
	// TrigGenerator names the Weierstrass generator t = tan(TrigArg/2) when the string still carries
	// it as a bare symbol (Ferratica-oxmgk). Display substitutions normally replace the
	// generator already (ApplyVarSubstitutions); when it is empty nothing is substituted, so a user
	// parameter named t is never read as tan(x/2).
	TrigGenerator string
	// BranchSafe is set by the public simplifier, whose output is read as an identity on principal
	// branches: the output rewrites that take sqrt(1-sin(u)^2) to cos(u) and the like (an absolute
	// value on the real line) are skipped (Ferratica-64obz).
	BranchSafe bool
}

// FinalizeOutput runs the shared output-finalization pipeline for both IntegrateString
// and parallel Risch shortcut paths.
func FinalizeOutput(raw string, opts OutputFinalizeOptions) string {
	formatted := strings.TrimSpace(raw)
	if formatted == "" {
		formatted = "0"
	}

	if opts.Builder != nil {
		formatted = opts.Builder.FormatWithSubstitution(formatted)
		if allowLegacyStringSimplifiers() {
			formatted = simplifyExpPowers(formatted, opts.Builder)
		}
	}
	if allowLegacyStringSimplifiers() {
		formatted = simplifyFuncPowerParens(formatted)
		formatted = simplifySqrtPowers(formatted)
	}

	hyperbolicVar := opts.Variable
	if arg, ok := expArgumentFromSubstitutions(opts.VarSubstitutions); ok {
		hyperbolicVar = arg
	}
	// A bare E in the string is the hyperbolic tower's exponential generator ONLY when the result
	// says so (VarSubstitutions["E"] = exp(arg), applied just below). Otherwise E is the user's own
	// symbol and must never be read as exp(variable) (Ferratica-kopsa).
	bareEIsExp := false
	if arg, ok := expGeneratorArgumentNamedE(opts.VarSubstitutions); ok {
		hyperbolicVar = arg
		bareEIsExp = true
	}
	formatted = safeConvertExpToHyperbolic(formatted, hyperbolicVar, bareEIsExp)
	formatted = ApplyVarSubstitutions(formatted, opts.VarSubstitutions)

	if strings.TrimSpace(opts.TrigArg) != "" && strings.TrimSpace(opts.TrigGenerator) != "" {
		formatted = substituteTanHalfGenerator(formatted, opts.Variable, opts.TrigArg, opts.TrigGenerator)
	}
	// The tan-half-angle simplifiers remain active (they handle Weierstrass rational forms, nested
	// half-angle and sec/csc patterns the AST pipeline does not cover), but they are NOT behind
	// BL_LEGACY_STRING_SIMPLIFIERS, and each of their rewrites is accepted only when it is certified
	// equal to its input (acceptStringRewrite): exactly equal for simplify/diff and the like, equal
	// up to an additive constant for an antiderivative display.
	antiderivativeDisplay := !opts.PreserveAdditiveConstants
	formatted = acceptStringRewrite(formatted, simplifyTanHalfAngleAnyArg(formatted, opts.Variable), opts.Variable, antiderivativeDisplay)
	formatted = acceptStringRewrite(formatted, simplifyTanHalfAngle(formatted, opts.Variable), opts.Variable, antiderivativeDisplay)

	if opts.ApplyLegacyTrigSimplification && shouldUseLegacyTrigStringSimplification(formatted, opts.Variable) {
		formatted = applyTrigSimplificationMode(formatted, opts.Variable, antiderivativeDisplay)
	}

	formatted = expandInverseHyperbolicToLog(formatted)

	if trigRational := strings.TrimSpace(opts.TrigRational); trigRational != "" && trigRational != "0" {
		if opts.Builder != nil {
			trigRational = opts.Builder.FormatWithSubstitution(trigRational)
		}
		trigRational = applyOutputASTPipelineMode(trigRational, opts.Variable, opts.BranchSafe)
		if formatted == "0" || formatted == "" {
			formatted = trigRational
		} else {
			formatted = trigRational + " + " + formatted
		}
	}

	if !opts.PreserveAdditiveConstants {
		formatted = stripLeadingConstant(formatted)
	}
	formatted = simplifyRedundantMultDivMode(formatted, opts.Variable, opts.BranchSafe)
	formatted = sanitizeCancellingOutput(formatted)
	formatted = normalizeKeptPatternResult(formatted)
	formatted = canonicalizeSqrtTanClosedForms(formatted)
	formatted = applyOutputASTPipelineMode(formatted, opts.Variable, opts.BranchSafe)
	formatted = normalizeKeptPatternResult(formatted)
	formatted = normalizeRedundantSymbolParens(formatted)

	return formatted
}

func normalizeRedundantSymbolParens(s string) string {
	// Derivative(n)(f)(u) needs its parentheses; this pass reads them as grouping.
	if strings.Contains(s, "Derivative(") {
		return s
	}
	if !strings.Contains(s, "(") {
		return s
	}
	var b strings.Builder
	for i := 0; i < len(s); {
		if s[i] != '(' {
			b.WriteByte(s[i])
			i++
			continue
		}
		j := i + 1
		if j >= len(s) || !isOutputIdentStart(s[j]) {
			b.WriteByte(s[i])
			i++
			continue
		}
		j++
		for j < len(s) && isOutputIdentPart(s[j]) {
			j++
		}
		if j >= len(s) || s[j] != ')' || isFunctionCallParenContext(s, i) {
			b.WriteByte(s[i])
			i++
			continue
		}
		b.WriteString(s[i+1 : j])
		i = j + 1
	}
	return normalizeUnaryFunctionQuotient(b.String())
}

var unaryFunctionQuotientRE = regexp.MustCompile(`\(-([A-Za-z_][A-Za-z0-9_]*)\(([^()]*)\)\)/([0-9]+)`)

func normalizeUnaryFunctionQuotient(s string) string {
	if !strings.Contains(s, ")/") {
		return s
	}
	return unaryFunctionQuotientRE.ReplaceAllString(s, "(-1/$3)*$1($2)")
}

func isOutputIdentStart(ch byte) bool {
	return (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || ch == '_'
}

func isOutputIdentPart(ch byte) bool {
	return isOutputIdentStart(ch) || (ch >= '0' && ch <= '9')
}

func isFunctionCallParenContext(s string, paren int) bool {
	j := paren - 1
	for j >= 0 && s[j] == ' ' {
		j--
	}
	return j >= 0 && isOutputIdentPart(s[j])
}

func applyOutputASTPipeline(raw string, variable string) string {
	return applyOutputASTPipelineMode(raw, variable, false)
}

func applyOutputASTPipelineMode(raw string, variable string, branchSafe bool) string {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" || trimmed == "0" || isNonElementaryOutputString(trimmed) {
		return trimmed
	}
	if strings.Contains(trimmed, "|") {
		return trimmed
	}
	if !shouldApplyASTOutputSimplification(trimmed, variable) {
		return trimmed
	}

	parsed, errs := parser.Parse(trimmed)
	if len(errs) > 0 || parsed == nil {
		return trimmed
	}

	simplified := simplifyOutputASTMode(parsed, variable, branchSafe)
	if simplified == nil {
		return trimmed
	}
	if ast.FormatS(simplified) == ast.FormatS(parsed) {
		return trimmed
	}

	// Keep output style stable with existing formatting conventions.
	return formatExpr(simplified)
}

func shouldApplyASTOutputSimplification(_, _ string) bool {
	return true
}

func shouldUseLegacyTrigStringSimplification(expr, variable string) bool {
	return expr != "" || variable != ""
}

// expGeneratorArgumentNamedE returns arg when subs maps the generator named E to exp(arg).
func expGeneratorArgumentNamedE(subs map[string]string) (string, bool) {
	display, ok := subs["E"]
	if !ok {
		return "", false
	}
	display = strings.TrimSpace(display)
	if !strings.HasPrefix(display, "exp(") || !strings.HasSuffix(display, ")") {
		return "", false
	}
	arg := strings.TrimSpace(display[len("exp(") : len(display)-1])
	if arg == "" {
		return "", false
	}
	return arg, true
}

// safeConvertExpToHyperbolic runs convertExpToHyperbolic (every rewrite it returns is verified
// exactly equal to its input). bareEIsExp says the bare token E is the exponential generator
// exp(variable) rather than a user symbol.
func safeConvertExpToHyperbolic(s, variable string, bareEIsExp bool) string {
	if s == "" {
		return s
	}
	convert := convertExpToHyperbolic
	if bareEIsExp {
		convert = convertExpToHyperbolicGenerator
	}
	converted := convert(s, variable)
	if converted != s {
		return converted
	}

	compact := strings.ReplaceAll(s, " ", "")
	if compact == s {
		return converted
	}
	// Avoid a known compact-form false rewrite: sqrt(exp(...))/exp(...) -> sqrt1.
	if strings.Contains(compact, "sqrt(exp(") {
		return converted
	}
	compactConverted := convert(compact, variable)
	if compactConverted != compact {
		return compactConverted
	}
	return converted
}

func canonicalizeSqrtTanClosedForms(s string) string {
	if !strings.Contains(s, "sqrt(tan(") || !strings.Contains(s, "arctan(") || !strings.Contains(s, "log(") {
		return s
	}
	if strings.Contains(s, "|") {
		return s
	}

	expr, errs := parser.Parse(s)
	if len(errs) > 0 || expr == nil {
		return s
	}

	return ast.Format(expr)
}
