package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math"
	"math/big"
	"regexp"
	"strconv"
	"strings"
)

// verifyRationalPowerCandidate soundly and BOUNDEDLY checks a chain-rule candidate F
// (a radical-power form f(x)^r) against integrand. Symbolic VerifyByDifferentiation builds
// the radical function field and reduces modulo the minimal polynomial, which can swell
// without bound in the nil-context dense conversion — observed as an outright hang on
// ∫(a²−4cos²x)^(3/4)·sin(2x) dx. A numeric derivative check (with the free parameters bound)
// decides instantly wherever f has a real-positive branch — the common case, since these
// candidates come from an EXACT chain-rule construction (scale·f^(n+1) with the coefficient
// pinned by rest = coeff·f'). For a fully complex branch, the exact symbolic pass is
// admitted only when the verification AST/tower work score is structurally bounded; no
// wall clock or abandoned verification goroutine participates in result selection.
func verifyRationalPowerCandidate(integrand, candidate, variable string) bool {
	if parsedIntegrand, errs := parser.Parse(integrand); len(errs) == 0 && parsedIntegrand != nil {
		params := collectFreeParams(parsedIntegrand, variable)
		if verifyAntiderivativeNumeric(integrand, candidate, variable, params) {
			return true
		}
	}
	parsedIntegrand, integrandErrs := parser.Parse(integrand)
	parsedCandidate, candidateErrs := parser.Parse(candidate)
	if len(integrandErrs) > 0 || parsedIntegrand == nil || len(candidateErrs) > 0 || parsedCandidate == nil {
		return false
	}
	if tooLarge, _ := verificationASTFieldBuildTooLarge(parsedIntegrand, variable); tooLarge {
		return false
	}
	if tooLarge, _ := verificationASTFieldBuildTooLarge(parsedCandidate, variable); tooLarge {
		return false
	}
	return verifyRationalPowerCandidateExactly(integrand, candidate, variable)
}

func verifyRationalPowerCandidateExactly(integrand, candidate, variable string) (ok bool) {
	defer func() {
		if recover() != nil {
			ok = false
		}
	}()
	// Requires a non-skipped record; it read .Skipped directly and so missed the dependent-trig skip
	// until the typed verdict (Ferratica-m3xp8).
	ver := VerifyByDifferentiation(integrand, candidate, variable)
	return ver.AcceptsUnskipped()
}

// tryIntegrateChainRule detects general chain rule patterns: f(g(x)) * g'(x)
// and returns the antiderivative F(g(x)) where F'(u) = f(u).
// Examples:
//   - sin(exp(x)) * exp(x) → -cos(exp(x))
//   - cos(x^2) * x → (1/2)*sin(x^2)  [need coeff 2x, so x gives 1/2]
//   - arcsin(x) / sqrt(1-x^2) → (1/2)*arcsin(x)^2  [since D(arcsin(x)) = 1/sqrt(1-x^2)]
func tryIntegrateChainRule(expr ast.Expr, variable string) (string, bool) {
	if result, ok := tryIntegrateSpecialPrimitivePowerDerivative(expr, variable); ok {
		return result, true
	}
	if result, ok := tryIntegrateLogarithmicIntegralDerivative(expr, variable); ok {
		return result, true
	}

	// Handle multiplication: products where one factor is f(g(x)) and the remaining
	// product matches k*g'(x). Flatten so deep chain rules like
	// cos(sin(sin(x)))*cos(sin(x))*cos(x) are recognized without building towers.
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) >= 2 {
		for i, outer := range factors {
			rest := append([]ast.Expr{}, factors[:i]...)
			rest = append(rest, factors[i+1:]...)
			mult := buildRemainingExpr(rest, nil)
			if mult == nil {
				continue
			}
			if result, ok := tryChainRuleMulHelper(outer, mult, variable); ok {
				return result, true
			}
		}
	}

	// Handle division: f(g(x)) / h(x) where 1/h(x) matches g'(x)
	if binExpr, ok := expr.(*ast.BinaryExpr); ok && binExpr.Op == ast.BinaryDiv {
		return tryChainRuleDiv(binExpr, variable)
	}

	return "", false
}

// tryIntegrateLogarithmicIntegralDerivative detects the logarithmic-integral
// chain rule
//
//	c*g'(x)/log(g(x)) = D(c*li(g(x)))
//
// for constants c in the current differential field. NIST DLMF 6.2.8 gives
// li(x)=Ei(log(x)); differentiating that identity gives li'(x)=1/log(x).
func tryIntegrateLogarithmicIntegralDerivative(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv || variable == "" {
		return "", false
	}

	logCall, ok := bin.Right.(*ast.CallExpr)
	if !ok || logCall == nil || logCall.Callee == nil || len(logCall.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(strings.TrimSpace(logCall.Callee.Name))
	if name != "log" && name != "ln" {
		return "", false
	}

	inner := logCall.Args[0]
	if isSymbolNamed(inner, variable) {
		// Preserve the existing service-level li(x) candidate/certificate path.
		return "", false
	}
	innerDeriv := computeDerivative(inner, variable)
	if strings.TrimSpace(innerDeriv) == "" || innerDeriv == "0" {
		return "", false
	}

	coeff, builder, ok := matchDerivativeWithFieldCoeff(bin.Left, innerDeriv, variable)
	if !ok || coeff == nil || coeff.IsZero() {
		return "", false
	}

	innerStr := stripOuterParens(formatExpr(inner))
	if strings.TrimSpace(innerStr) == "" {
		return "", false
	}
	candidate := formatStructuralSpecialProduct(
		formatStructuralSpecialCoeff(coeff, builder, variable),
		"li("+innerStr+")",
	)
	candidate = strings.TrimSpace(candidate)
	if candidate == "" {
		return "", false
	}

	// matchDerivativeWithFieldCoeff has already certified bin.Left = c*D(inner)
	// in the constructed differential field; combined with li'(u)=1/log(u),
	// this is an exact chain-rule certificate. Do not call
	// VerifyByDifferentiation here: verifier theorem hooks call back into this
	// chain-rule recognizer.
	return candidate, true
}

func tryIntegrateSpecialPrimitivePowerDerivative(expr ast.Expr, variable string) (string, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}
	for i, factor := range factors {
		call, power, ok := specialPrimitiveCallPower(factor)
		if !ok || call == nil || power < 1 {
			continue
		}
		baseText := derivArgText(call)
		deriv := computeDerivative(call, variable)
		if strings.TrimSpace(deriv) == "" || deriv == "0" {
			continue
		}
		rest := append([]ast.Expr{}, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		restExpr := buildRemainingExpr(rest, nil)
		if restExpr == nil {
			continue
		}
		coeff, builder, ok := matchDerivativeWithFieldCoeff(restExpr, deriv, variable)
		if !ok || coeff == nil || coeff.IsZero() {
			continue
		}
		scale := NewRationalConst(big.NewRat(1, int64(power+1)))
		coeff = coeff.Mul(scale).Simplify()
		coeffText := formatStructuralSpecialCoeff(coeff, builder, variable)
		powered := baseText
		if power+1 != 1 {
			powered = baseText + "^" + strconv.Itoa(power+1)
		}
		return formatStructuralSpecialProduct(coeffText, powered), true
	}
	return "", false
}

func specialPrimitiveCallPower(expr ast.Expr) (*ast.CallExpr, int, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && isSpecialPrimitiveCall(call) {
		return call, 1, true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, 0, false
	}
	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || !isSpecialPrimitiveCall(call) {
		return nil, 0, false
	}
	exp, ok := evalNumericRationalConstant(pow.Right)
	if !ok || exp == nil || !exp.IsInt() || !exp.Num().IsInt64() {
		return nil, 0, false
	}
	n := int(exp.Num().Int64())
	if n < 1 {
		return nil, 0, false
	}
	return call, n, true
}

func isSpecialPrimitiveCall(call *ast.CallExpr) bool {
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "erf", "erfc", "ei", "li", "si", "ci", "fresnels", "fresnel_s", "fresnelc", "fresnel_c":
		return true
	default:
		return false
	}
}

func matchDerivativeWithFieldCoeff(expr ast.Expr, derivStr, variable string) (*RationalFunc, *FieldBuilder, bool) {
	derivAST, errs := parser.Parse(derivStr)
	if len(errs) > 0 || derivAST == nil {
		return nil, nil, false
	}
	ratioAST := ast.NewDiv(cloneExprAST(expr), derivAST)
	builder := NewFieldBuilder(variable)
	coeff, err := builder.BuildNormalized(ratioAST)
	if err != nil || coeff == nil || coeff.IsZero() {
		return nil, nil, false
	}
	// A coefficient over a hyperbolic placeholder has derivative 0 in this field and is not a
	// constant: with coeff = cosh(x) the chain rule below would integrate
	// cosh(x)*sin(pi*x^2/2)*FresnelS(x) to (1/2)*cosh(x)*FresnelS(x)^2 (Ferratica-ouwe9).
	if writtenOverHyperbolicPlaceholder(coeff, builder.Field) {
		return nil, nil, false
	}
	if !builder.Field.IsInConstantField(coeff) && !IsConstantWithDerivation(coeff, builder.Field.DerivOp) {
		return nil, nil, false
	}
	exprRF, err := builder.BuildNormalized(expr)
	if err != nil || exprRF == nil {
		return nil, nil, false
	}
	derivRF, err := builder.BuildNormalized(derivAST)
	if err != nil || derivRF == nil {
		return nil, nil, false
	}
	if CertifyZeroInField(exprRF.Sub(coeff.Mul(derivRF)).Simplify(), builder.Field).Status != ZeroInFieldZero {
		return nil, nil, false
	}
	return coeff, builder, true
}

func formatStructuralSpecialCoeff(coeff *RationalFunc, builder *FieldBuilder, variable string) string {
	if coeff == nil {
		return "0"
	}
	return strings.TrimSpace(FinalizeOutput(coeff.String(), OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
	}))
}

// formatStructuralSpecialProduct renders coeff*term, where coeffText is a
// finalized constant-field coefficient and term is a special-function carrier
// such as li(u), erf(u)^2 or x/(c+log(x)).
//
// Ferratica-gs7sa: parenthesization is decided from the parsed
// STRUCTURE of each operand, never from the characters it contains. The old
// test, Contains("+") || Contains("-") && !HasPrefix("-"), left a coefficient
// with a leading minus and a later binary minus ("-a - b") bare, so
// (-a-b)*2*x/log(x^2+1) shipped "-a - b*li(x^2 + 1)" = -a - b*li(...) instead
// of (-a - b)*li(...), and the "verified" label was a skipped check. A product
// operand needs parentheses exactly when its top-level operator is binary
// + or - (precedence lower than *). Other shapes already bind at least as
// tightly as *: a leading unary minus on a product, a quotient (left-to-right
// evaluation makes a/b*x/L equal (a/b)*(x/L)), a power, a call, an atom.
// The whole product is NOT reformatted through formatExpr: that prints a
// leading unary minus as "(-2)*li(u)" and "-1/2" as "(-1)/2*li(u)", which
// would churn every negative-coefficient answer for no mathematical reason.
func formatStructuralSpecialProduct(coeffText, term string) string {
	coeffText = strings.TrimSpace(coeffText)
	term = strings.TrimSpace(term)
	switch coeffText {
	case "", "1":
		return term
	case "-1":
		if structuralProductOperandNeedsParens(term) {
			return "-(" + term + ")"
		}
		return "-" + term
	}
	if structuralProductOperandNeedsParens(coeffText) {
		coeffText = "(" + coeffText + ")"
	}
	if structuralProductOperandNeedsParens(term) {
		term = "(" + term + ")"
	}
	return coeffText + "*" + term
}

// structuralProductOperandNeedsParens reports whether text must be wrapped in
// parentheses to be a factor of a product (or to be negated by a prefix "-").
// Text that is already wrapped by one matching pair of parentheses is a unit.
// Otherwise the text is parsed and the top-level operator decides; if it does
// not parse, a scan for a top-level binary +/- decides, so an operand that
// cannot be classified is wrapped rather than trusted.
func structuralProductOperandNeedsParens(text string) bool {
	text = strings.TrimSpace(text)
	if text == "" {
		return false
	}
	if text[0] == '(' && matchingParenIndex(text, 0) == len(text)-1 {
		return false
	}
	if parsed, errs := parser.Parse(text); len(errs) == 0 && parsed != nil {
		switch e := parsed.(type) {
		case *ast.BinaryExpr:
			return e.Op == ast.BinaryAdd || e.Op == ast.BinarySub
		case *ast.UnaryExpr, *ast.Symbol, *ast.NumberLiteral, *ast.CallExpr:
			// A unary minus is the leading sign of the text; its operand is
			// never an unparenthesized sum, because "-a - b" parses as the
			// binary difference (-a) - b, which the BinaryExpr case catches.
			return false
		}
	}
	return hasTopLevelBinaryAdditiveOperator(text)
}

// hasTopLevelBinaryAdditiveOperator scans text for a binary + or - outside all
// parentheses. A sign is binary when the preceding non-space character ends an
// operand; a sign at the start, or right after an operator or an opening
// parenthesis, is unary ("-a", "x^-2", "a*-b").
func hasTopLevelBinaryAdditiveOperator(text string) bool {
	depth := 0
	var prev byte
	for i := 0; i < len(text); i++ {
		c := text[i]
		if c == ' ' || c == '\t' {
			continue
		}
		switch c {
		case '(':
			depth++
		case ')':
			depth--
		case '+', '-':
			if depth == 0 && prev != 0 && prev != '(' && prev != '^' && prev != '*' && prev != '/' && prev != '+' && prev != '-' && prev != ',' {
				return true
			}
		}
		prev = c
	}
	return false
}

// tryIntegratePrimitiveLogSquare detects
//
//	c / (x*(1+log(x)^2)) -> c*arctan(log(x))
//	c / (x*(1-log(x)^2)) -> c*arctanh(log(x))
//	c / (x*(log(x)^2-1)) -> -c*arctanh(log(x))
//
// for constants c with D(c)=0.
func tryIntegratePrimitiveLogSquare(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	if !isConstantWrtVar(bin.Left, variable) {
		return "", false
	}

	denFactors := []ast.Expr{}
	collectMulFactorsSimple(bin.Right, &denFactors)
	if len(denFactors) != 2 {
		return "", false
	}
	var other ast.Expr
	switch {
	case isSymbolNamed(denFactors[0], variable):
		other = denFactors[1]
	case isSymbolNamed(denFactors[1], variable):
		other = denFactors[0]
	default:
		return "", false
	}

	logSq := func(e ast.Expr) bool {
		pow, ok := e.(*ast.BinaryExpr)
		if !ok || pow == nil || pow.Op != ast.BinaryPow {
			return false
		}
		expRat, ok := evalNumericRationalConstant(pow.Right)
		if !ok || expRat.Cmp(big.NewRat(2, 1)) != 0 {
			return false
		}
		call, ok := pow.Left.(*ast.CallExpr)
		return ok && call != nil && call.Callee != nil && strings.ToLower(call.Callee.Name) == "log" && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable)
	}

	matchExpr := func(e ast.Expr) (kind string, ok bool) {
		b, ok := e.(*ast.BinaryExpr)
		if !ok || b == nil {
			return "", false
		}
		switch b.Op {
		case ast.BinaryAdd:
			if isOneLiteral(b.Left) && logSq(b.Right) || isOneLiteral(b.Right) && logSq(b.Left) {
				return "atan", true
			}
		case ast.BinarySub:
			if isOneLiteral(b.Left) && logSq(b.Right) {
				return "atanh", true
			}
			if logSq(b.Left) && isOneLiteral(b.Right) {
				return "-atanh", true
			}
		}
		return "", false
	}

	kind, ok := matchExpr(other)
	if !ok {
		return "", false
	}
	coeff := strings.TrimSpace(formatExpr(bin.Left))
	if coeff == "" {
		return "", false
	}
	base := ""
	switch kind {
	case "atan":
		base = "arctan(log(" + variable + "))"
	case "atanh":
		base = "arctanh(log(" + variable + "))"
	case "-atanh":
		base = "-arctanh(log(" + variable + "))"
	}
	switch coeff {
	case "1":
		return base, true
	case "-1":
		if strings.HasPrefix(base, "-") {
			return base[1:], true
		}
		return "-" + base, true
	default:
		return "(" + coeff + ")*(" + base + ")", true
	}
}

// tryIntegrateQuadraticChainLog detects
//
//	c*g(x)*g'(x)/(1+g(x)^2) -> (c/2)*log(1+g(x)^2)
//	c*g(x)*g'(x)/(1-g(x)^2) -> (-c/2)*log(1-g(x)^2)
//	c*g(x)*g'(x)/(g(x)^2-1) -> (c/2)*log(g(x)^2-1)
//
// for rational constants c.
func tryIntegrateQuadraticChainLog(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	coeffNum, numFactors := splitNumericCoeffFactors(bin.Left)
	if len(numFactors) != 1 {
		return "", false
	}
	g := numFactors[0]

	denFactors := []ast.Expr{}
	collectMulFactorsSimple(bin.Right, &denFactors)
	if len(denFactors) == 0 {
		return "", false
	}

	for i, factor := range denFactors {
		kind, ok := matchQuadraticChainDenominatorFactor(factor, g)
		if !ok {
			continue
		}

		rest := append([]ast.Expr{}, denFactors[:i]...)
		rest = append(rest, denFactors[i+1:]...)
		restExpr := buildRemainingExpr(rest, nil)

		multiplier := formatRational(coeffNum)
		if restExpr != nil {
			restStr := stripOuterParens(formatExpr(restExpr))
			if restStr == "" {
				continue
			}
			if multiplier == "1" || multiplier == "1/1" {
				multiplier = "1/(" + restStr + ")"
			} else {
				multiplier = multiplier + "*(1/(" + restStr + "))"
			}
		}

		innerDeriv := computeDerivative(g, variable)
		if innerDeriv == "" || innerDeriv == "0" {
			continue
		}
		coeff := matchDerivativeWithCoeff(multiplier, innerDeriv, variable)
		if coeff == "" {
			continue
		}

		coeffRat, ok := numericConstantFromString(coeff)
		if !ok {
			continue
		}
		coeffRat.Mul(coeffRat, big.NewRat(1, 2))
		if kind == "one-minus-square" {
			coeffRat.Neg(coeffRat)
		}

		logArg := stripOuterParens(formatExpr(factor))
		if logArg == "" {
			continue
		}
		return formatScaledLogIntegral(coeffRat, logArg), true
	}

	return "", false
}

func matchQuadraticChainDenominatorFactor(factor ast.Expr, g ast.Expr) (string, bool) {
	bin, ok := factor.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return "", false
	}

	switch bin.Op {
	case ast.BinaryAdd:
		if isOneLiteral(bin.Left) && isSquareOfExpr(bin.Right, g) || isOneLiteral(bin.Right) && isSquareOfExpr(bin.Left, g) {
			return "one-plus-square", true
		}
	case ast.BinarySub:
		if isOneLiteral(bin.Left) && isSquareOfExpr(bin.Right, g) {
			return "one-minus-square", true
		}
		if isSquareOfExpr(bin.Left, g) && isOneLiteral(bin.Right) {
			return "square-minus-one", true
		}
	}

	return "", false
}

func isSquareOfExpr(expr ast.Expr, g ast.Expr) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return false
	}
	expRat, ok := evalNumericRationalConstant(pow.Right)
	if !ok || expRat.Cmp(big.NewRat(2, 1)) != 0 {
		return false
	}
	return sameExprKey(pow.Left, g)
}

func formatScaledLogIntegral(coeff *big.Rat, arg string) string {
	if coeff == nil || arg == "" {
		return ""
	}
	logExpr := "log(" + arg + ")"
	coeffStr := formatRational(coeff)
	switch coeffStr {
	case "1", "1/1":
		return logExpr
	case "-1", "-1/1":
		return "-" + logExpr
	}
	if needsParens(coeffStr) {
		coeffStr = "(" + coeffStr + ")"
	}
	return coeffStr + "*" + logExpr
}

// tryIntegrateLogDerivative detects g'(x)/(a+b*g(x)) and returns (1/b)*log(a+b*g(x)).
func tryIntegrateLogDerivative(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}

	_, b, g, ok := matchAffineInExpr(binExpr.Right)
	if !ok || g == nil || b == nil || b.Sign() == 0 {
		return "", false
	}

	numStr := derivArgText(binExpr.Left)
	innerDerivExpr, derivExprOK := parseDerivativeExpr(g, variable)
	innerDeriv := computeDerivative(g, variable)
	if innerDeriv == "" || innerDeriv == "0" {
		return "", false
	}

	// Strict structural match first (prevents additive false positives while
	// still allowing true additive D(g)/g forms).
	coeffStr := ""
	if derivExprOK {
		if coeff, ok := matchDerivativeCoeffExpr(binExpr.Left, innerDerivExpr); ok && coeff != nil {
			coeffStr = formatRational(coeff)
		}
	}

	if coeffStr == "" {
		// For additive generators, avoid loose string-based fallback.
		if gBin, ok := g.(*ast.BinaryExpr); ok && (gBin.Op == ast.BinaryAdd || gBin.Op == ast.BinarySub) {
			return "", false
		}

		coeffStr = matchDerivativeWithCoeff(numStr, innerDeriv, variable)
		if coeffStr == "" {
			// Try double-angle trig fallback for g = sin(arg)^2 or cos(arg)^2
			if trigCoeff, ok := matchTrigSquaredLogDerivative(binExpr.Left, g, variable); ok {
				coeffStr = trigCoeff
			} else if expanded, ok := expandDoubleAngleSin(binExpr.Left); ok {
				coeffStr = matchDerivativeWithCoeff(expanded, innerDeriv, variable)
			}
			if coeffStr == "" {
				return "", false
			}
		}
	}

	coeffRat, ok := numericConstantFromString(coeffStr)
	if !ok {
		return "", false
	}
	coeffRat.Quo(coeffRat, b)

	logArg := stripOuterParens(formatExpr(binExpr.Right))
	if logArg == "" {
		return "", false
	}
	logExpr := "log(" + logArg + ")"

	coeffOut := formatRational(coeffRat)
	switch coeffOut {
	case "1", "1/1":
		return logExpr, true
	case "-1", "-1/1":
		if strings.HasPrefix(logExpr, "log|") {
			return "-" + logExpr, true
		}
		if strings.HasPrefix(logExpr, "log(") {
			return "-" + logExpr, true
		}
		return "-(" + logExpr + ")", true
	}
	if needsParens(coeffOut) {
		coeffOut = "(" + coeffOut + ")"
	}
	if strings.HasPrefix(logExpr, "log|") {
		return coeffOut + "*" + logExpr, true
	}
	return coeffOut + "*(" + logExpr + ")", true
}

// tryIntegrateSqrtLogDerivative detects sqrt(g(x)) * g'(x)/g(x) and g'(x)/sqrt(g(x))
// and returns 2*sqrt(g(x)) with the correct coefficient.
func tryIntegrateSqrtLogDerivative(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	// Direct form: g'(x)/sqrt(g(x))
	if binExpr, ok := expr.(*ast.BinaryExpr); ok && binExpr.Op == ast.BinaryDiv {
		if g, ok := matchSqrtArg(binExpr.Right); ok {
			derivExpr, ok := parseDerivativeExpr(g, variable)
			if !ok {
				return "", false
			}
			coeff, ok := matchDerivativeCoeffExpr(binExpr.Left, derivExpr)
			if !ok {
				return "", false
			}
			return formatSqrtLogIntegral(coeff, g), true
		}
	}

	// Product form: sqrt(g(x)) * (g'(x)/g(x))
	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}

	for i, factor := range factors {
		g, ok := matchSqrtArg(factor)
		if !ok {
			continue
		}

		rest := append([]ast.Expr{}, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		restExpr := buildRemainingExpr(rest, nil)
		if restExpr == nil {
			continue
		}

		coeff, ok := matchGPrimeOverG(restExpr, g, variable)
		if !ok {
			continue
		}

		return formatSqrtLogIntegral(coeff, g), true
	}

	return "", false
}

// tryIntegrateSqrtPowerDerivative detects sqrt(g(x)) * g'(x) and returns
// (2/3)*g(x)^(3/2) with the correct outer scale.
func tryIntegrateSqrtPowerDerivative(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}

	for i, factor := range factors {
		g, ok := matchSqrtArg(factor)
		if !ok {
			continue
		}

		rest := append([]ast.Expr{}, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		restExpr := buildRemainingExpr(rest, nil)
		if restExpr == nil {
			continue
		}

		derivExpr, ok := parseDerivativeExpr(g, variable)
		if !ok {
			continue
		}
		coeff, ok := matchDerivativeCoeffExpr(restExpr, derivExpr)
		if !ok || coeff == nil || coeff.Sign() == 0 {
			continue
		}

		gStr := stripOuterParens(formatExpr(g))
		if gStr == "" {
			continue
		}
		scale := new(big.Rat).Mul(coeff, big.NewRat(2, 3))
		return applyOuterScale(scale, "("+gStr+")^(3/2)"), true
	}

	return "", false
}

// tryIntegrateRationalPowerDerivative detects c*g'(x)*g(x)^r for rational
// r != -1, including reciprocal radical forms such as g'/sqrt(g) and
// sin(x)/sqrt(cos(x)^3).  Every candidate is verified by differentiation
// before it is exposed as an antiderivative.
func tryIntegrateRationalPowerDerivative(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	nums, dens := collectProductQuotientFactors(expr)
	type powerFactor struct {
		base        ast.Expr
		exponent    *big.Rat
		numerator   bool
		factorIndex int
	}
	var powers []powerFactor
	for i, factor := range nums {
		if base, exp, ok := rationalPowerFactor(factor); ok {
			powers = append(powers, powerFactor{base: base, exponent: exp, numerator: true, factorIndex: i})
		}
	}
	for i, factor := range dens {
		if base, exp, ok := rationalPowerFactor(factor); ok {
			powers = append(powers, powerFactor{base: base, exponent: new(big.Rat).Neg(exp), numerator: false, factorIndex: i})
		}
	}

	for _, pf := range powers {
		nextExp := new(big.Rat).Add(pf.exponent, big.NewRat(1, 1))
		if nextExp.Sign() == 0 {
			continue
		}
		derivExpr, ok := parseDerivativeExpr(pf.base, variable)
		if !ok {
			continue
		}

		restNums := append([]ast.Expr{}, nums...)
		restDens := append([]ast.Expr{}, dens...)
		if pf.numerator {
			restNums = append(restNums[:pf.factorIndex], restNums[pf.factorIndex+1:]...)
		} else {
			restDens = append(restDens[:pf.factorIndex], restDens[pf.factorIndex+1:]...)
		}
		restExpr := buildRemainingExpr(restNums, restDens)
		if restExpr == nil {
			continue
		}

		coeff, ok := matchDerivativeCoeffExpr(restExpr, derivExpr)
		exactDerivativeMatch := ok
		if !ok {
			coeff, ok = matchDerivativeCoeffBySimplification(restExpr, derivExpr, variable)
		}
		if !ok {
			coeff, ok = matchTrigSquareDerivativeCoeff(restExpr, pf.base, variable)
		}
		if !ok || coeff == nil || coeff.Sign() == 0 {
			continue
		}

		scale := new(big.Rat).Quo(coeff, nextExp)
		candidate := formatRationalPowerChainCandidate(scale, pf.base, nextExp)
		if candidate == "" {
			continue
		}
		if !exactDerivativeMatch {
			if !verifyRationalPowerCandidate(formatExpr(expr), candidate, variable) {
				continue
			}
		}
		return candidate, true
	}

	return "", false
}

// tryIntegrateVariableExponentPowerDerivative detects c*g(x)^h(x)*
// (h'(x)*log(g(x)) + h(x)*g'(x)/g(x)) and returns c*g(x)^h(x).
//
// This is the exact logarithmic-derivative identity for a variable-base,
// variable-exponent power:
//
//	D(g^h) = g^h * D(h*log(g)).
//
// It keeps elementary power-tower derivative cases out of the expensive general
// Risch pipeline without treating bare non-derivative towers as elementary.
func tryIntegrateVariableExponentPowerDerivative(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	nums, dens := collectProductQuotientFactors(expr)
	for i, factor := range nums {
		pow, ok := factor.(*ast.BinaryExpr)
		if !ok || pow == nil || pow.Op != ast.BinaryPow || pow.Left == nil || pow.Right == nil {
			continue
		}
		if !exprContainsSymbol(pow.Left, variable) || !exprContainsSymbol(pow.Right, variable) {
			continue
		}
		if _, ok := extractSimpleRationalLiteral(pow.Right); ok {
			continue
		}

		logDeriv, ok := variableExponentPowerLogDerivative(pow.Left, pow.Right, variable)
		if !ok || logDeriv == nil {
			continue
		}

		restNums := append([]ast.Expr{}, nums...)
		restNums = append(restNums[:i], restNums[i+1:]...)
		restExpr := buildRemainingExpr(restNums, dens)
		if restExpr == nil {
			restExpr = ast.NewNumberLiteral(big.NewRat(1, 1))
		}

		coeff, ok := matchDerivativeCoeffExpr(restExpr, logDeriv)
		if !ok {
			coeff, ok = matchDerivativeCoeffBySimplification(restExpr, logDeriv, variable)
		}
		if !ok || coeff == nil || coeff.Sign() == 0 {
			continue
		}

		body := stripOuterParens(formatExpr(pow))
		if body == "" {
			continue
		}
		return applyOuterScale(coeff, body), true
	}

	for i, factor := range nums {
		base, exponent, ok := matchExpLogVariablePowerTower(factor, variable)
		if !ok || base == nil || exponent == nil {
			continue
		}
		logDeriv, ok := variableExponentPowerLogDerivative(base, exponent, variable)
		if !ok || logDeriv == nil {
			continue
		}

		restNums := append([]ast.Expr{}, nums...)
		restNums = append(restNums[:i], restNums[i+1:]...)
		restExpr := buildRemainingExpr(restNums, dens)
		if restExpr == nil {
			restExpr = ast.NewNumberLiteral(big.NewRat(1, 1))
		}

		coeff, ok := matchDerivativeCoeffExpr(restExpr, logDeriv)
		if !ok {
			coeff, ok = matchDerivativeCoeffBySimplification(restExpr, logDeriv, variable)
		}
		if !ok || coeff == nil || coeff.Sign() == 0 {
			continue
		}

		body := stripOuterParens(formatExpr(factor))
		if body == "" {
			continue
		}
		return applyOuterScale(coeff, body), true
	}

	return "", false
}

// tryIntegrateHyperexponentialProductRuleDerivative detects the elementary
// hyperexponential RDE slice
//
//	exp(g(x)) * (Dq(x) + q(x)*Dg(x)) = D(q(x)*exp(g(x))).
//
// In Bronstein's notation, t=exp(g) is a hyperexponential monomial with
// Dt/t=Dg, and this is exactly the first-order RDE Dq+(Dg)q=h over the base
// field.  This pre-exact route only tries a bounded, AST-derived list of q
// candidates and accepts a result only when h/(Dq+qDg) simplifies to a constant.
// That keeps exact product-rule cases out of the expensive general tower without
// fabricating primitives for unsolved RDEs.
func tryIntegrateHyperexponentialProductRuleDerivative(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	nums, dens := collectProductQuotientFactors(expr)
	for i, factor := range nums {
		expArg, ok := hyperexponentialCarrierArg(factor)
		if !ok || expArg == nil || !exprContainsSymbol(expArg, variable) {
			continue
		}
		argDeriv, ok := parseDerivativeExpr(expArg, variable)
		if !ok || argDeriv == nil {
			continue
		}

		restNums := append([]ast.Expr{}, nums...)
		restNums = append(restNums[:i], restNums[i+1:]...)
		restExpr := buildRemainingExpr(restNums, dens)
		if restExpr == nil {
			restExpr = ast.NewNumberLiteral(big.NewRat(1, 1))
		}

		for _, q := range hyperexpProductRuleCandidateQs(restExpr, expArg, variable) {
			if q == nil || astNodeCount(q) > 40 {
				continue
			}
			body := hyperexpProductRuleBody(q, argDeriv, variable)
			if body == nil {
				continue
			}
			coeff, ok := matchDerivativeCoeffExpr(restExpr, body)
			exactMatch := ok
			if !ok {
				if !hyperexpProductRuleNumericallyPlausible(restExpr, body, variable) {
					continue
				}
				coeff, ok = matchDerivativeCoeffBySimplification(restExpr, body, variable)
			}
			if !ok || coeff == nil || coeff.Sign() == 0 {
				continue
			}

			candidate := formatHyperexpProductRuleCandidate(coeff, q, expArg)
			if candidate == "" {
				continue
			}
			if exactMatch {
				return candidate, true
			}
			// matchDerivativeCoeffBySimplification proves rest/body is a constant,
			// so D(coeff*q*exp(g)) = exp(g)*rest by the product-rule identity.
			return candidate, true
		}
	}

	return "", false
}

func hyperexponentialCarrierArg(expr ast.Expr) (ast.Expr, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		if strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "exp" {
			return call.Args[0], true
		}
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if sym, ok := pow.Left.(*ast.Symbol); ok && sym != nil && sym.Name == "e" && pow.Right != nil {
			return pow.Right, true
		}
	}
	return nil, false
}

func hyperexpProductRuleNumericallyPlausible(restExpr, body ast.Expr, variable string) bool {
	if restExpr == nil || body == nil || variable == "" {
		return true
	}
	samples := []float64{1.7, 2.3, 3.1}
	var ref float64
	seen := false
	checked := 0
	for _, x := range samples {
		bindings := map[string]float64{variable: x, "e": math.E, "pi": math.Pi}
		restVal, err1 := evalNumericExprFloat64(restExpr, bindings)
		bodyVal, err2 := evalNumericExprFloat64(body, bindings)
		if err1 != nil || err2 != nil || math.IsNaN(restVal) || math.IsNaN(bodyVal) || math.IsInf(restVal, 0) || math.IsInf(bodyVal, 0) {
			continue
		}
		if math.Abs(bodyVal) < 1e-10 {
			continue
		}
		ratio := restVal / bodyVal
		if math.IsNaN(ratio) || math.IsInf(ratio, 0) {
			continue
		}
		if !seen {
			ref = ratio
			seen = true
			checked++
			continue
		}
		scale := math.Max(1, math.Max(math.Abs(ref), math.Abs(ratio)))
		if math.Abs(ratio-ref) > 1e-7*scale {
			return false
		}
		checked++
	}
	return checked < 2 || seen
}

func hyperexpProductRuleCandidateQs(restExpr, expArg ast.Expr, variable string) []ast.Expr {
	seen := map[string]bool{}
	var out []ast.Expr
	add := func(e ast.Expr) {
		if e == nil {
			return
		}
		e = rewriteNeutralElements(cloneExprAST(e))
		key := ast.FormatS(e)
		if seen[key] {
			return
		}
		seen[key] = true
		out = append(out, e)
	}

	x := ast.NewVariable(variable)
	add(ast.NewNumberLiteral(big.NewRat(1, 1)))
	for i := 1; i <= 6; i++ {
		add(powSymbol(x, i))
	}
	if variable != "" {
		add(ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewVariable(variable)))
		add(ast.NewCall("log", ast.NewVariable(variable)))
		add(ast.NewMul(ast.NewVariable(variable), ast.NewCall("log", ast.NewVariable(variable))))
	}

	opts := defaultCandidateOptions()
	opts.MaxPolyDegree = 4
	opts.MaxKernelPower = 2
	opts.MaxKernelProduct = 2
	opts.MaxCandidates = 80
	opts.IncludeDenominatorLogs = true
	for _, source := range []ast.Expr{restExpr, expArg} {
		for _, cand := range GenerateCandidatesWithOptions(source, variable, opts) {
			add(cand.Expr)
			if len(out) >= 120 {
				return out
			}
		}
	}
	return out
}

func hyperexpProductRuleBody(q, argDeriv ast.Expr, variable string) ast.Expr {
	if q == nil || argDeriv == nil {
		return nil
	}
	// D[q] must be KNOWN. parseDerivativeExpr reports !ok both for an unknown derivative
	// (computeDerivative returns "" when it has no rule for some factor of q, e.g.
	// LambertW or an undefined function) and for a derivative that is exactly 0, and this
	// caller used to substitute 0 for both: the body collapsed to q*Dg and f(x)*exp(x) was
	// "integrated" to f(x)*exp(x) whatever f is (Ferratica-chbde). Only an actual 0
	// licenses dropping D[q]; an unknown derivative declines the candidate.
	qDeriv, ok := hyperexpProductRuleDerivativeOfQ(q, variable)
	if !ok {
		return nil
	}
	body := &ast.BinaryExpr{
		Op:   ast.BinaryAdd,
		Left: qDeriv,
		Right: &ast.BinaryExpr{
			Op:    ast.BinaryMul,
			Left:  cloneExprAST(q),
			Right: cloneExprAST(argDeriv),
		},
	}
	return rewriteNeutralElements(body)
}

// hyperexpLocallyConstantCalls are the calls that are constant on every interval of their
// domain (piecewise-constant step functions), so their derivative is 0 wherever it exists. The
// product-rule route treats such a call as a constant factor of q, and the antiderivative it
// ships is an antiderivative on each interval where those calls are constant -- the same
// reading under which D[abs(x)] = sgn(x). computeDerivative itself has no rule for them (an
// unknown derivative is "" and must never be read as 0), so the route abstracts them locally.
var hyperexpLocallyConstantCalls = map[string]bool{
	"sgn": true, "sign": true, "csgn": true, "heaviside": true,
	"floor": true, "ceil": true, "ceiling": true, "round": true,
}

// hyperexpLocalConstantStandIn records a locally constant call replaced by a fresh symbol.
type hyperexpLocalConstantStandIn struct {
	name string
	call ast.Expr
}

// hyperexpProductRuleDerivativeOfQ returns D[q] when every factor of q has a known derivative
// (locally constant calls count as known, with derivative 0) and ok=false otherwise.
func hyperexpProductRuleDerivativeOfQ(q ast.Expr, variable string) (ast.Expr, bool) {
	used := map[string]bool{variable: true}
	collectSymbolNames(q, used)
	var standIns []hyperexpLocalConstantStandIn
	abstracted := hyperexpAbstractLocallyConstantCalls(q, used, &standIns)

	text := computeDerivative(abstracted, variable)
	if text == "" {
		return nil, false
	}
	deriv, ok := derivativeStringToAST(text)
	if !ok {
		return nil, false
	}
	for _, si := range standIns {
		deriv = substituteSymbolAST(deriv, si.name, cloneExprAST(si.call))
	}
	return deriv, true
}

// hyperexpAbstractLocallyConstantCalls replaces each call from hyperexpLocallyConstantCalls by
// a fresh symbol that is constant in the differentiation variable.
func hyperexpAbstractLocallyConstantCalls(expr ast.Expr, used map[string]bool, standIns *[]hyperexpLocalConstantStandIn) ast.Expr {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		if e.Callee != nil && hyperexpLocallyConstantCalls[strings.ToLower(e.Callee.Name)] {
			name := ""
			for i := len(*standIns); ; i++ {
				name = "hxlc" + strconv.Itoa(i)
				if !used[name] {
					break
				}
			}
			used[name] = true
			*standIns = append(*standIns, hyperexpLocalConstantStandIn{name: name, call: expr})
			return &ast.Symbol{Name: name}
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = hyperexpAbstractLocallyConstantCalls(a, used, standIns)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  hyperexpAbstractLocallyConstantCalls(e.Left, used, standIns),
			Right: hyperexpAbstractLocallyConstantCalls(e.Right, used, standIns),
		}
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: hyperexpAbstractLocallyConstantCalls(e.Expr, used, standIns)}
	default:
		return expr
	}
}

func formatHyperexpProductRuleCandidate(coeff *big.Rat, q, expArg ast.Expr) string {
	if coeff == nil || q == nil || expArg == nil || coeff.Sign() == 0 {
		return ""
	}
	qStr := stripOuterParens(formatExpr(q))
	argStr := stripOuterParens(formatExpr(expArg))
	if qStr == "" || argStr == "" {
		return ""
	}
	base := "exp(" + argStr + ")"
	if qStr != "1" {
		base = "(" + qStr + ")*" + base
	}
	return applyOuterScale(coeff, base)
}

func variableExponentPowerLogDerivative(base, exponent ast.Expr, variable string) (ast.Expr, bool) {
	baseDeriv, ok := parseDerivativeExpr(base, variable)
	if !ok || baseDeriv == nil {
		return nil, false
	}
	exponentDeriv, ok := parseDerivativeExpr(exponent, variable)
	if !ok || exponentDeriv == nil {
		return nil, false
	}

	logBase := &ast.CallExpr{Callee: &ast.Symbol{Name: "log"}, Args: []ast.Expr{cloneExprAST(base)}}
	first := &ast.BinaryExpr{Op: ast.BinaryMul, Left: exponentDeriv, Right: logBase}
	baseRatio := &ast.BinaryExpr{Op: ast.BinaryDiv, Left: baseDeriv, Right: cloneExprAST(base)}
	second := &ast.BinaryExpr{Op: ast.BinaryMul, Left: cloneExprAST(exponent), Right: baseRatio}
	return rewriteNeutralElements(&ast.BinaryExpr{Op: ast.BinaryAdd, Left: first, Right: second}), true
}

func matchExpLogVariablePowerTower(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, nil, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" {
		return nil, nil, false
	}
	nums, dens := collectProductQuotientFactors(call.Args[0])
	if len(dens) != 0 || len(nums) < 2 {
		return nil, nil, false
	}
	for i, factor := range nums {
		logCall, ok := factor.(*ast.CallExpr)
		if !ok || logCall == nil || logCall.Callee == nil || len(logCall.Args) != 1 {
			continue
		}
		name := strings.ToLower(strings.TrimSpace(logCall.Callee.Name))
		if name != "log" && name != "ln" {
			continue
		}
		base := logCall.Args[0]
		if !exprContainsSymbol(base, variable) {
			continue
		}
		rest := append([]ast.Expr{}, nums...)
		rest = append(rest[:i], rest[i+1:]...)
		exponent := buildRemainingExpr(rest, nil)
		if exponent == nil || !exprContainsSymbol(exponent, variable) {
			continue
		}
		if _, ok := extractSimpleRationalLiteral(exponent); ok {
			continue
		}
		return base, exponent, true
	}
	return nil, nil, false
}

// tryIntegrateAffineRationalPowerDirect handles a single affine rational power
//
//	∫ (a*x+b)^p dx = (a*x+b)^(p+1)/(a*(p+1)), p != -1
//	∫ 1/(a*x+b) dx = log(a*x+b)/a.
//
// This is the genus-0 affine substitution u=a*x+b. It is deliberately placed
// before the exact algebraic tower construction, because dependent products like
// (x+1)^(1/2)*(1*(x+1))^(1/9) normalize to a single affine power but otherwise
// build several algebraically dependent radicals.
func tryIntegrateAffineRationalPowerDirect(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	base, exponent, ok := rationalPowerFactor(expr)
	if !ok || base == nil || exponent == nil {
		return "", false
	}
	slope, _, ok := affineCoeffRat(base, variable)
	if !ok || slope == nil || slope.Sign() == 0 {
		return "", false
	}
	if exponent.Sign() == 0 {
		return variable, true
	}
	nextExp := new(big.Rat).Add(exponent, big.NewRat(1, 1))
	if nextExp.Sign() == 0 {
		return applyOuterScale(new(big.Rat).Inv(slope), "log("+stripOuterParens(formatExpr(base))+")"), true
	}
	scale := new(big.Rat).Mul(slope, nextExp)
	scale.Inv(scale)
	candidate := formatRationalPowerChainCandidateSqrtPreferred(scale, base, nextExp)
	return candidate, strings.TrimSpace(candidate) != ""
}

// tryIntegrateMonomialLogDirect handles rational monomial multiples of log(x):
//
//	∫ c*x^a*log(x) dx =
//	  c*x^(a+1)*(log(x)/(a+1) - 1/(a+1)^2), a != -1.
//
// This is integration by parts with u=log(x), dv=x^a dx. The a=-1 case is
// intentionally left to the existing log-tower substitution path.
func tryIntegrateMonomialLogDirect(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	nums, dens := collectProductQuotientFactors(expr)
	coeff := big.NewRat(1, 1)
	exponent := big.NewRat(0, 1)
	logCount := 0
	for _, f := range nums {
		if r, ok := extractNumericConstant(f); ok && r != nil {
			coeff.Mul(coeff, r)
			continue
		}
		if e, ok := variableRationalPowerExponent(f, variable); ok {
			exponent.Add(exponent, e)
			continue
		}
		if isLogOfVariableForPreExact(f, variable) {
			logCount++
			continue
		}
		return "", false
	}
	for _, f := range dens {
		if r, ok := extractNumericConstant(f); ok && r != nil && r.Sign() != 0 {
			coeff.Quo(coeff, r)
			continue
		}
		if e, ok := variableRationalPowerExponent(f, variable); ok {
			exponent.Sub(exponent, e)
			continue
		}
		return "", false
	}
	if logCount != 1 || coeff.Sign() == 0 {
		return "", false
	}
	nextExp := new(big.Rat).Add(exponent, big.NewRat(1, 1))
	if nextExp.Sign() == 0 {
		return "", false
	}
	power := formatVariablePowerForLogIBP(variable, nextExp)
	if power == "" {
		return "", false
	}
	firstScale := new(big.Rat).Quo(new(big.Rat).Set(coeff), nextExp)
	secondScale := new(big.Rat).Quo(new(big.Rat).Neg(coeff), new(big.Rat).Mul(nextExp, nextExp))
	first := applyOuterScale(firstScale, power+"*log("+variable+")")
	second := applyOuterScale(secondScale, power)
	if strings.TrimSpace(first) == "" || strings.TrimSpace(second) == "" {
		return "", false
	}
	return normalizeKeptPatternResult(first + " + " + second), true
}

func variableRationalPowerExponent(expr ast.Expr, variable string) (*big.Rat, bool) {
	if isSymbolNamed(expr, variable) {
		return big.NewRat(1, 1), true
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
		switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
		case "sqrt":
			return big.NewRat(1, 2), true
		case "cbrt":
			return big.NewRat(1, 3), true
		}
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && isSymbolNamed(pow.Left, variable) {
		if exp, ok := extractSimpleRationalLiteral(pow.Right); ok && exp != nil {
			return new(big.Rat).Set(exp), true
		}
	}
	return nil, false
}

func isLogOfVariableForPreExact(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	return (name == "log" || name == "ln") && isSymbolNamed(call.Args[0], variable)
}

func formatVariablePowerForLogIBP(variable string, exponent *big.Rat) string {
	if exponent == nil {
		return ""
	}
	if exponent.Cmp(big.NewRat(1, 1)) == 0 {
		return variable
	}
	if exponent.Cmp(big.NewRat(1, 2)) == 0 {
		return "sqrt(" + variable + ")"
	}
	return variable + "^(" + formatRational(exponent) + ")"
}

func formatRationalPowerChainCandidateSqrtPreferred(scale *big.Rat, base ast.Expr, exponent *big.Rat) string {
	if scale == nil || exponent == nil || exponent.Sign() == 0 {
		return ""
	}
	if exponent.Denom().Cmp(big.NewInt(2)) != 0 || exponent.Num().Sign() <= 0 {
		return formatRationalPowerChainCandidate(scale, base, exponent)
	}
	baseStr := stripOuterParens(formatExpr(base))
	if baseStr == "" {
		return ""
	}
	num := exponent.Num().Int64()
	intPart := num / 2
	hasSqrt := num%2 != 0
	var factors []string
	if intPart == 1 {
		factors = append(factors, "("+baseStr+")")
	} else if intPart > 1 {
		factors = append(factors, "("+baseStr+")^"+strconv.FormatInt(intPart, 10))
	}
	if hasSqrt {
		factors = append(factors, "sqrt("+baseStr+")")
	}
	if len(factors) == 0 {
		factors = append(factors, "1")
	}
	return applyOuterScale(scale, strings.Join(factors, "*"))
}

func nestedLogDepthOfVariable(expr ast.Expr, variable string) int {
	depth := 0
	cur := expr
	for {
		call, ok := cur.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
			break
		}
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if name != "log" && name != "ln" {
			break
		}
		depth++
		cur = call.Args[0]
	}
	if isExactVarSymbol(cur, variable) {
		return depth
	}
	return 0
}

func isArctanOfVariableForPreExact(expr ast.Expr, variable string) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	return (name == "arctan" || name == "atan") && isSymbolNamed(call.Args[0], variable)
}

// logRationalRDEMaxDegree bounds the degree in log(x) of every polynomial the decision below
// builds (including the exponent of a (polynomial in log x)^n factor it expands). It is a
// resource guard, never a verdict: a larger input is not handled and the pipeline continues.
const logRationalRDEMaxDegree = 256

// decideLogRationalRDE decides whether x^m * R(log x), a single product/quotient of numeric
// constants, powers of x, and polynomials in log(x) with a non-monomial polynomial in log(x) in
// the denominator and m != -1, has an elementary integral, by solving the Risch differential
// equation exactly (Ferratica-gj4f1; math in log_rational_rde.go).
//
// With u = log(x) and a = m+1, the integral is ∫ e^{a u} R(u) du. By Bronstein, Symbolic
// Integration I, Thm 5.9.1 (pp.160-161, eq. 5.16) it is elementary iff S' + a S = R has a
// solution S in Q(u), and then x^{m+1} S(log x) is the antiderivative. Lemma 6.1.1 (p.182)
// fixes the denominator of S (no solution when R has a simple pole, else gcd(D, D')) and the
// degree of its numerator, which leaves a linear system over Q.
//
// The result is ok=false when the integrand is not of this shape (or the exact algorithm could
// not decide it); then nothing is claimed. When ok, verdict.Solvable says the integral IS
// elementary (the caller must not declare it non-elementary and continues the pipeline), and a
// non-solvable verdict names the proof step (simple pole, degree bound, or inconsistent linear
// system). The m=-1 case is left to the elementary primitive-log substitution handlers (for
// example 1/(x*(log(x)^2-1))), and a purely monomial log denominator to the handlers of that
// family.
func decideLogRationalRDE(expr ast.Expr, variable string) (logRationalRDEVerdict, bool) {
	if expr == nil || variable == "" {
		return logRationalRDEVerdict{}, false
	}
	nums, dens := collectProductQuotientFactors(expr)
	if len(dens) == 0 {
		return logRationalRDEVerdict{}, false
	}
	isLog := func(e ast.Expr) bool { return isLogOfVariableForPreExact(e, variable) }
	logPoly := func(f ast.Expr) (uPoly, bool) {
		return uPolyFromASTWithGenerator(f, isLog, logRationalRDEMaxDegree)
	}
	xExponent := big.NewRat(0, 1)
	num, den := uOne(), uOne()
	denominatorHasNonMonomialLogFactor := false
	for _, f := range nums {
		if r, ok := extractNumericConstant(f); ok && r != nil {
			if r.Sign() == 0 {
				return logRationalRDEVerdict{}, false
			}
			num = uScale(num, r)
			continue
		}
		if e, ok := variableRationalPowerExponent(f, variable); ok {
			xExponent.Add(xExponent, e)
			continue
		}
		if isPolynomialInLogVariablePower(f, variable) {
			p, ok := logPoly(f)
			if !ok {
				return logRationalRDEVerdict{}, false
			}
			num = uMul(num, p)
			continue
		}
		return logRationalRDEVerdict{}, false
	}
	for _, f := range dens {
		if r, ok := extractNumericConstant(f); ok && r != nil {
			if r.Sign() == 0 {
				return logRationalRDEVerdict{}, false
			}
			den = uScale(den, r)
			continue
		}
		if e, ok := variableRationalPowerExponent(f, variable); ok {
			xExponent.Sub(xExponent, e)
			continue
		}
		if isPolynomialInLogVariablePower(f, variable) {
			if containsLogOfVariable(f, variable) {
				if !isMonomialPowerOfLogVariable(f, variable) {
					denominatorHasNonMonomialLogFactor = true
				}
			}
			p, ok := logPoly(f)
			if !ok {
				return logRationalRDEVerdict{}, false
			}
			den = uMul(den, p)
			continue
		}
		return logRationalRDEVerdict{}, false
	}
	if !denominatorHasNonMonomialLogFactor || xExponent.Cmp(big.NewRat(-1, 1)) == 0 {
		return logRationalRDEVerdict{}, false
	}
	if uIsZero(den) {
		return logRationalRDEVerdict{}, false
	}
	a := new(big.Rat).Add(xExponent, big.NewRat(1, 1))
	return solveLogRationalRDE(a, num, den)
}

func isPolynomialInLogVariable(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	if isLogOfVariableForPreExact(expr, variable) {
		return true
	}
	if _, ok := extractNumericConstant(expr); ok {
		return true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return e != nil && isPolynomialInLogVariable(e.Expr, variable)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return isPolynomialInLogVariable(e.Left, variable) && isPolynomialInLogVariable(e.Right, variable)
		case ast.BinaryPow:
			if !isLogOfVariableForPreExact(e.Left, variable) {
				return false
			}
			exp, ok := extractSimpleRationalLiteral(e.Right)
			return ok && exp != nil && exp.IsInt() && exp.Sign() >= 0
		}
	}
	return false
}

func isPolynomialInLogVariablePower(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	if isPolynomialInLogVariable(expr, variable) {
		return true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return false
	}
	exp, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || exp == nil || !exp.IsInt() || exp.Sign() < 0 {
		return false
	}
	return isPolynomialInLogVariable(pow.Left, variable)
}

func isMonomialPowerOfLogVariable(expr ast.Expr, variable string) bool {
	if isLogOfVariableForPreExact(expr, variable) {
		return true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return false
	}
	exp, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || exp == nil || !exp.IsInt() || exp.Sign() < 0 {
		return false
	}
	return isLogOfVariableForPreExact(pow.Left, variable)
}

func containsLogOfVariable(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	if isLogOfVariableForPreExact(expr, variable) {
		return true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return e != nil && containsLogOfVariable(e.Expr, variable)
	case *ast.BinaryExpr:
		return e != nil && (containsLogOfVariable(e.Left, variable) || containsLogOfVariable(e.Right, variable))
	case *ast.CallExpr:
		if e == nil {
			return false
		}
		for _, arg := range e.Args {
			if containsLogOfVariable(arg, variable) {
				return true
			}
		}
	}
	return false
}

func isX2MinusOne(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return false
	}
	if bin.Op == ast.BinarySub && isVariablePower(bin.Left, variable, 2) {
		if r, ok := extractNumericConstant(bin.Right); ok && r != nil && r.Cmp(big.NewRat(1, 1)) == 0 {
			return true
		}
	}
	if bin.Op == ast.BinaryAdd && isVariablePower(bin.Left, variable, 2) {
		if r, ok := extractNumericConstant(bin.Right); ok && r != nil && r.Cmp(big.NewRat(-1, 1)) == 0 {
			return true
		}
	}
	return false
}

func isVariablePower(expr ast.Expr, variable string, power int) bool {
	if power == 1 {
		return isSymbolNamed(expr, variable)
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSymbolNamed(pow.Left, variable) {
		return false
	}
	if exp, ok := extractSimpleRationalLiteral(pow.Right); ok && exp != nil && exp.IsInt() {
		return exp.Num().Cmp(big.NewInt(int64(power))) == 0
	}
	return false
}

func matchTrigSquareDerivativeCoeff(expr ast.Expr, base ast.Expr, variable string) (*big.Rat, bool) {
	coeff, trigName, arg, ok := matchSingleTrigSquareTerm(base)
	if !ok || coeff == nil || coeff.Sign() == 0 || arg == nil {
		return nil, false
	}
	argStr := formatExpr(arg)
	affine, ok := detectAffineTrigArg(argStr, variable)
	if !ok || affine == nil || affine.Scale == nil || affine.Scale.Sign() == 0 {
		return nil, false
	}
	restCall, ok := expr.(*ast.CallExpr)
	if !ok || restCall.Callee == nil || len(restCall.Args) != 1 || strings.ToLower(restCall.Callee.Name) != "sin" {
		return nil, false
	}
	if !sameExprKey(restCall.Args[0], ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), arg)) {
		return nil, false
	}
	derivCoeff := new(big.Rat).Mul(coeff, affine.Scale)
	switch trigName {
	case "cos":
		derivCoeff.Neg(derivCoeff)
	case "sin":
	default:
		return nil, false
	}
	if derivCoeff.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Inv(derivCoeff), true
}

func matchSingleTrigSquareTerm(expr ast.Expr) (*big.Rat, string, ast.Expr, bool) {
	terms := additiveTermsWithSigns(expr)
	var foundCoeff *big.Rat
	var foundName string
	var foundArg ast.Expr
	for _, term := range terms {
		coeff, factors := splitNumericCoeffFactors(term)
		if len(factors) != 1 {
			continue
		}
		name, arg, ok := matchTrigSquareFactor(factors[0])
		if !ok {
			continue
		}
		if foundCoeff != nil {
			return nil, "", nil, false
		}
		foundCoeff = coeff
		foundName = name
		foundArg = arg
	}
	if foundCoeff == nil {
		return nil, "", nil, false
	}
	return foundCoeff, foundName, foundArg, true
}

func additiveTermsWithSigns(expr ast.Expr) []ast.Expr {
	var terms []ast.Expr
	var walk func(ast.Expr, bool)
	walk = func(e ast.Expr, neg bool) {
		if e == nil {
			return
		}
		if bin, ok := e.(*ast.BinaryExpr); ok {
			switch bin.Op {
			case ast.BinaryAdd:
				walk(bin.Left, neg)
				walk(bin.Right, neg)
				return
			case ast.BinarySub:
				walk(bin.Left, neg)
				walk(bin.Right, !neg)
				return
			}
		}
		if neg {
			terms = append(terms, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e})
		} else {
			terms = append(terms, e)
		}
	}
	walk(expr, false)
	return terms
}

func matchTrigSquareFactor(expr ast.Expr) (string, ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return "", nil, false
	}
	exp, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || exp == nil || exp.Cmp(big.NewRat(2, 1)) != 0 {
		return "", nil, false
	}
	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "sin" && name != "cos" {
		return "", nil, false
	}
	return name, call.Args[0], true
}

func collectProductQuotientFactors(expr ast.Expr) ([]ast.Expr, []ast.Expr) {
	var nums, dens []ast.Expr
	var walk func(ast.Expr, bool)
	walk = func(e ast.Expr, numerator bool) {
		if e == nil {
			return
		}
		if bin, ok := e.(*ast.BinaryExpr); ok {
			switch bin.Op {
			case ast.BinaryMul:
				walk(bin.Left, numerator)
				walk(bin.Right, numerator)
				return
			case ast.BinaryDiv:
				walk(bin.Left, numerator)
				walk(bin.Right, !numerator)
				return
			}
		}
		if numerator {
			nums = append(nums, e)
		} else {
			dens = append(dens, e)
		}
	}
	walk(expr, true)
	return nums, dens
}

func rationalPowerFactor(expr ast.Expr) (ast.Expr, *big.Rat, bool) {
	if expr == nil {
		return nil, nil, false
	}
	if g, ok := matchSqrtArg(expr); ok {
		if pow, ok := g.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
			if exp, ok := extractSimpleRationalLiteral(pow.Right); ok && exp != nil {
				return pow.Left, new(big.Rat).Mul(exp, big.NewRat(1, 2)), true
			}
		}
		return g, big.NewRat(1, 2), true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
		if exp, ok := extractSimpleRationalLiteral(pow.Right); ok && exp != nil {
			return pow.Left, exp, true
		}
	}
	return nil, nil, false
}

func matchDerivativeCoeffBySimplification(expr ast.Expr, deriv ast.Expr, variable string) (*big.Rat, bool) {
	exprStr := formatExpr(expr)
	derivStr := formatExpr(deriv)
	if exprStr == "" || derivStr == "" || derivStr == "0" {
		return nil, false
	}
	ratio, err := SimplifyString("("+exprStr+")/("+derivStr+")", variable)
	if err != nil {
		return nil, false
	}
	parsed, errs := parser.Parse(ratio)
	if len(errs) != 0 || parsed == nil {
		return nil, false
	}
	return evalNumericRationalConstant(parsed)
}

func formatRationalPowerChainCandidate(scale *big.Rat, base ast.Expr, exponent *big.Rat) string {
	if scale == nil || exponent == nil || exponent.Sign() == 0 {
		return ""
	}
	baseStr := stripOuterParens(formatExpr(base))
	if baseStr == "" {
		return ""
	}
	power := ""
	if exponent.Cmp(big.NewRat(1, 1)) == 0 {
		power = "(" + baseStr + ")"
	} else if exponent.Cmp(big.NewRat(1, 2)) == 0 {
		power = "sqrt(" + baseStr + ")"
	} else {
		power = "(" + baseStr + ")^(" + formatRational(exponent) + ")"
	}
	return applyOuterScale(scale, power)
}

// tryIntegrateLogTimesDerivative detects log(g(x)) * g'(x) and returns
// g(x)*log(g(x)) - g(x), with the correct outer scale for constant multiples.
func tryIntegrateLogTimesDerivative(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}

	for i, factor := range factors {
		call, ok := factor.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
			continue
		}
		fn := strings.ToLower(call.Callee.Name)
		if fn != "log" && fn != "ln" {
			continue
		}

		g := call.Args[0]
		rest := append([]ast.Expr{}, factors[:i]...)
		rest = append(rest, factors[i+1:]...)
		restExpr := buildRemainingExpr(rest, nil)
		if restExpr == nil {
			continue
		}

		derivExpr, ok := parseDerivativeExpr(g, variable)
		if !ok {
			continue
		}
		coeff, ok := matchDerivativeCoeffExpr(restExpr, derivExpr)
		if !ok || coeff == nil || coeff.Sign() == 0 {
			continue
		}

		gStr := stripOuterParens(formatExpr(g))
		if gStr == "" {
			continue
		}
		coeffStr := formatRational(coeff)
		switch coeffStr {
		case "1", "1/1":
			return "(" + gStr + ")*log(" + gStr + ") - (" + gStr + ")", true
		case "-1", "-1/1":
			return "-(" + gStr + ")*log(" + gStr + ") + (" + gStr + ")", true
		default:
			leftCoeff := coeffStr
			rightCoeff := coeffStr
			if needsParens(leftCoeff) {
				leftCoeff = "(" + leftCoeff + ")"
			}
			if needsParens(rightCoeff) {
				rightCoeff = "(" + rightCoeff + ")"
			}
			return leftCoeff + "*(" + gStr + ")*log(" + gStr + ") - " + rightCoeff + "*(" + gStr + ")", true
		}
	}

	return "", false
}

func matchGPrimeOverG(expr ast.Expr, g ast.Expr, variable string) (*big.Rat, bool) {
	derivExpr, ok := parseDerivativeExpr(g, variable)
	if !ok {
		return nil, false
	}

	if binExpr, ok := expr.(*ast.BinaryExpr); ok && binExpr.Op == ast.BinaryDiv {
		if sameExprKey(binExpr.Right, g) {
			return matchDerivativeCoeffExpr(binExpr.Left, derivExpr)
		}
	}

	coeffDer, derivFactors := splitNumericCoeffFactors(derivExpr)
	gCoeff, gFactors := splitNumericCoeffFactors(g)
	remaining, ok := removeFactorsByKey(derivFactors, gFactors)
	if !ok {
		return nil, false
	}

	if gCoeff.Sign() == 0 {
		return nil, false
	}
	coeffDer.Quo(coeffDer, gCoeff)

	coeffExpr, exprFactors := splitNumericCoeffFactors(expr)
	derivBase := buildRemainingExpr(remaining, nil)
	exprBase := buildRemainingExpr(exprFactors, nil)
	if !equalMulFactors(exprBase, derivBase) {
		return nil, false
	}

	if coeffDer.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(coeffExpr, coeffDer), true
}

func parseDerivativeExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	derivStr := computeDerivative(expr, variable)
	if derivStr == "" || derivStr == "0" {
		return nil, false
	}
	derivExpr, errs := parser.Parse(derivStr)
	if len(errs) != 0 || derivExpr == nil {
		return nil, false
	}
	return derivExpr, true
}

func matchDerivativeCoeffExpr(expr ast.Expr, deriv ast.Expr) (*big.Rat, bool) {
	coeffExpr, exprFactors := splitNumericCoeffFactors(expr)
	coeffDer, derFactors := splitNumericCoeffFactors(deriv)
	exprBase := buildRemainingExpr(exprFactors, nil)
	derBase := buildRemainingExpr(derFactors, nil)
	if !equalMulFactors(exprBase, derBase) {
		return nil, false
	}
	if coeffDer.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(coeffExpr, coeffDer), true
}

func formatSqrtLogIntegral(coeff *big.Rat, g ast.Expr) string {
	if coeff == nil {
		return ""
	}
	outCoeff := new(big.Rat).Mul(coeff, big.NewRat(2, 1))
	sqrtArg := stripOuterParens(formatExpr(g))
	sqrtExpr := "sqrt(" + sqrtArg + ")"
	coeffStr := formatRational(outCoeff)
	switch coeffStr {
	case "1", "1/1":
		return sqrtExpr
	case "-1", "-1/1":
		return "-" + sqrtExpr
	}
	if needsParens(coeffStr) {
		coeffStr = "(" + coeffStr + ")"
	}
	return coeffStr + "*" + sqrtExpr
}

// tryChainRuleMulHelper checks if outerExpr = f(g(x)) and multiplierExpr = k*g'(x)
func tryChainRuleMulHelper(outerExpr, multiplierExpr ast.Expr, variable string) (string, bool) {
	call, ok := outerExpr.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}

	funcName := strings.ToLower(call.Callee.Name)
	innerArg := call.Args[0]
	innerStr := derivArgText(innerArg)

	// Compute derivative of innerArg
	innerDeriv := computeDerivative(innerArg, variable)
	if innerDeriv == "" {
		return "", false
	}

	// Check if multiplierExpr matches innerDeriv (or is a constant multiple)
	multiplierStr := derivArgText(multiplierExpr)
	coeff := matchDerivativeWithCoeff(multiplierStr, innerDeriv, variable)
	if coeff == "" {
		return "", false
	}

	return applyChainRuleIntegral(funcName, innerStr, coeff)
}

// tryChainRuleDiv handles f(g(x)) / h(x) patterns where 1/h(x) = g'(x)
// This covers arcsin(x)/sqrt(1-x^2) since D(arcsin(x)) = 1/sqrt(1-x^2)
func tryChainRuleDiv(binExpr *ast.BinaryExpr, variable string) (string, bool) {
	numCall, ok := binExpr.Left.(*ast.CallExpr)
	if !ok || numCall.Callee == nil || len(numCall.Args) != 1 {
		return "", false
	}

	funcName := strings.ToLower(numCall.Callee.Name)
	innerArg := numCall.Args[0]
	innerStr := derivArgText(innerArg)
	denStr := derivArgText(binExpr.Right)

	// Check for arcsin(x)/sqrt(1-x^2) pattern
	if funcName == "arcsin" || funcName == "asin" {
		sym, ok := innerArg.(*ast.Symbol)
		if ok && sym.Name == variable {
			// Check if denominator is sqrt(1-x^2)
			if isMatchingSqrtOneMinusXSquared(binExpr.Right, variable) {
				// ∫ arcsin(x)/sqrt(1-x^2) dx = (1/2)*arcsin(x)^2
				return "(1/2)*arcsin(" + variable + ")^2", true
			}
		}
	}

	// Check for arccos(x)/sqrt(1-x^2) pattern - note negative derivative
	if funcName == "arccos" || funcName == "acos" {
		sym, ok := innerArg.(*ast.Symbol)
		if ok && sym.Name == variable {
			if isMatchingSqrtOneMinusXSquared(binExpr.Right, variable) {
				// D(arccos(x)) = -1/sqrt(1-x^2), so ∫ arccos(x)/sqrt(1-x^2) = -(1/2)*arccos(x)^2
				return "(-1/2)*arccos(" + variable + ")^2", true
			}
		}
	}

	// Check for arctan(x)/(1+x^2) pattern
	if funcName == "arctan" || funcName == "atan" {
		sym, ok := innerArg.(*ast.Symbol)
		if ok && sym.Name == variable {
			if isMatchingOnePlusXSquared(binExpr.Right, variable) {
				// ∫ arctan(x)/(1+x^2) dx = (1/2)*arctan(x)^2
				return "(1/2)*arctan(" + variable + ")^2", true
			}
		}
	}

	// General chain rule: f(g(x)) / h(x) where 1/h(x) = k*g'(x)
	innerDeriv := computeDerivative(innerArg, variable)
	if innerDeriv == "" {
		return "", false
	}
	multiplierStr := "1/(" + denStr + ")"
	coeff := matchDerivativeWithCoeff(multiplierStr, innerDeriv, variable)
	if coeff == "" {
		return "", false
	}

	return applyChainRuleIntegral(funcName, innerStr, coeff)
}

func applyChainRuleIntegral(funcName, innerStr, coeff string) (string, bool) {
	switch funcName {
	case "sin":
		// ∫ sin(g) * g' = -cos(g)
		//
		// Prefer emitting a simplified numeric coefficient so downstream tests can match
		// canonical forms like "-2*cos(...)" instead of "(2)*(-cos(...))".
		if coeff == "1" || coeff == "" {
			return "-cos(" + innerStr + ")", true
		}
		if rat, ok := numericConstantFromString(coeff); ok {
			rat.Neg(rat) // coeff * (-cos) = (-coeff) * cos
			c := formatRational(rat)
			switch c {
			case "1", "1/1":
				return "cos(" + innerStr + ")", true
			case "-1", "-1/1":
				return "-cos(" + innerStr + ")", true
			}
			// For numeric rationals, "-1/2*cos(...)" and "-2*cos(...)" don't need parentheses.
			// Keep parens only for additive forms (shouldn't occur for a RatString).
			if strings.Contains(c, "+") {
				c = "(" + c + ")"
			}
			return c + "*cos(" + innerStr + ")", true
		}
		return "(" + coeff + ")*(-cos(" + innerStr + "))", true
	case "cos":
		// ∫ cos(g) * g' = sin(g)
		if coeff == "1" || coeff == "" {
			return "sin(" + innerStr + ")", true
		}
		return "(" + coeff + ")*sin(" + innerStr + ")", true
	case "exp":
		// ∫ exp(g) * g' = exp(g)
		if coeff == "1" || coeff == "" {
			return "exp(" + innerStr + ")", true
		}
		return "(" + coeff + ")*exp(" + innerStr + ")", true
	case "sinh":
		// ∫ sinh(g) * g' = cosh(g)
		if coeff == "1" || coeff == "" {
			return "cosh(" + innerStr + ")", true
		}
		return "(" + coeff + ")*cosh(" + innerStr + ")", true
	case "cosh":
		// ∫ cosh(g) * g' = sinh(g)
		if coeff == "1" || coeff == "" {
			return "sinh(" + innerStr + ")", true
		}
		return "(" + coeff + ")*sinh(" + innerStr + ")", true
	case "tanh":
		// ∫ tanh(g) * g' = log(cosh(g))
		if coeff == "1" || coeff == "" {
			return "log(cosh(" + innerStr + "))", true
		}
		return "(" + coeff + ")*log(cosh(" + innerStr + "))", true
	case "arctan", "atan":
		// ∫ arctan(g) * g' = g*arctan(g) - (1/2)*log(1+g^2)
		base := "(" + innerStr + ")*arctan(" + innerStr + ") + (-1/2)*log(1+(" + innerStr + ")^2)"
		if coeff == "1" || coeff == "" {
			return base, true
		}
		return "(" + coeff + ")*(" + base + ")", true
	case "log", "ln":
		// ∫ log(g) * g'/g = (1/2)*log(g)^2 (but this needs g'/g not g')
		// Skip for now - handled by other patterns
		return "", false
	}

	return "", false
}

// computeDerivative computes the string representation of d/dx(expr)
func computeDerivative(expr ast.Expr, variable string) string {
	if expr == nil {
		return ""
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		return derivativeOfSymbol(e, variable)
	case *ast.NumberLiteral:
		return "0"
	case *ast.ComplexLiteral:
		return "0"
	case *ast.UnaryExpr:
		return derivativeOfUnary(e, variable)
	case *ast.CallExpr:
		return derivativeOfCall(e, variable)
	case *ast.BinaryExpr:
		return derivativeOfBinary(e, variable)
	}
	return ""
}

func derivativeOfSymbol(sym *ast.Symbol, variable string) string {
	if sym == nil {
		return ""
	}
	if sym.Name == variable {
		return "1"
	}
	return "0"
}

func derivativeOfUnary(e *ast.UnaryExpr, variable string) string {
	if e == nil {
		return ""
	}
	inner := computeDerivative(e.Expr, variable)
	if inner == "" {
		return ""
	}
	switch e.Op {
	case ast.UnaryPlus:
		return inner
	case ast.UnaryMinus:
		switch inner {
		case "0":
			return "0"
		case "1":
			return "-1"
		}
		// Strip the sign only from a single signed term: -(-a*b) = a*b. For a sum such as
		// "-1 + 2*x", stripping the leading "-" yields "1 + 2*x", which is not the negation.
		if strings.HasPrefix(inner, "-") && len(inner) > 1 && !hasTopLevelBinaryAddSub(inner) {
			return strings.TrimPrefix(inner, "-")
		}
		return "-(" + inner + ")"
	default:
		return ""
	}
}

func derivativeOfCall(e *ast.CallExpr, variable string) string {
	if e == nil || e.Callee == nil || len(e.Args) == 0 {
		return ""
	}
	funcName := strings.ToLower(e.Callee.Name)
	switch funcName {
	case "polygamma":
		return derivativeOfPolyGammaCall(e, variable)
	case "psi":
		if len(e.Args) == 2 {
			return derivativeOfPolyGammaCall(e, variable)
		}
	}
	if out := derivativeOfSpecialMultiArgCall(e, variable); out != "" {
		return out
	}
	if out := derivativeOfEllipticCall(e, variable); out != "" {
		return out
	}
	if out := derivativeOfOrthogonalPolynomialCall(e, variable); out != "" {
		return out
	}
	if out := derivativeOfHypergeometricCall(e, variable); out != "" {
		return out
	}
	if len(e.Args) != 1 {
		return ""
	}
	innerDeriv := computeDerivative(e.Args[0], variable)
	if innerDeriv == "" {
		return ""
	}
	if innerDeriv == "0" {
		return "0"
	}
	// Ferratica-oui0s: innerStr is faithful text (any operator precedence) for a call
	// argument or a parenthesised slot; innerOp is the same argument as an operand of ^ and /.
	// squaredExprString used to decide the parentheses of u^2 by scanning the text for a
	// top-level + or -, so u = 2*x gave erf(2*x)' = ... exp(-2*x^2) and u = x^3 gave
	// exp(-x^3^2), where the square of the argument is (2*x)^2 and (x^3)^2.
	innerStr := derivArgText(e.Args[0])
	innerOp := derivOperandText(e.Args[0])
	innerSq := innerOp + "^2"

	withInner := func(body string) string {
		if innerDeriv == "1" {
			return body
		}
		return "(" + innerDeriv + ")*" + body
	}
	switch funcName {
	case "exp":
		return withInner("exp(" + innerStr + ")")
	case "sinh":
		return withInner("cosh(" + innerStr + ")")
	case "cosh":
		return withInner("sinh(" + innerStr + ")")
	case "tanh":
		return withInner("sech(" + innerStr + ")^2")
	case "coth":
		if innerDeriv == "1" {
			return "-csch(" + innerStr + ")^2"
		}
		return "(" + innerDeriv + ")*(-csch(" + innerStr + ")^2)"
	case "sech":
		if innerDeriv == "1" {
			return "-sech(" + innerStr + ")*tanh(" + innerStr + ")"
		}
		return "(" + innerDeriv + ")*(-sech(" + innerStr + ")*tanh(" + innerStr + "))"
	case "csch":
		if innerDeriv == "1" {
			return "-csch(" + innerStr + ")*coth(" + innerStr + ")"
		}
		return "(" + innerDeriv + ")*(-csch(" + innerStr + ")*coth(" + innerStr + "))"
	case "log", "ln":
		if innerDeriv == "1" {
			return "1/(" + innerStr + ")"
		}
		return "(" + innerDeriv + ")/(" + innerStr + ")"
	case "sin":
		return withInner("cos(" + innerStr + ")")
	case "cos":
		if innerDeriv == "1" {
			return "-sin(" + innerStr + ")"
		}
		return "(" + innerDeriv + ")*(-sin(" + innerStr + "))"
	case "tan":
		return withInner("sec(" + innerStr + ")^2")
	case "sec":
		return withInner("sec(" + innerStr + ")*tan(" + innerStr + ")")
	case "csc":
		if innerDeriv == "1" {
			return "-csc(" + innerStr + ")*cot(" + innerStr + ")"
		}
		return "(" + innerDeriv + ")*(-csc(" + innerStr + ")*cot(" + innerStr + "))"
	case "cot":
		if innerDeriv == "1" {
			return "-csc(" + innerStr + ")^2"
		}
		return "(" + innerDeriv + ")*(-csc(" + innerStr + ")^2)"
	case "sqrt":
		if innerDeriv == "1" {
			return "1/(2*sqrt(" + innerStr + "))"
		}
		return "(" + innerDeriv + ")/(2*sqrt(" + innerStr + "))"
	case "arcsin", "asin":
		return withInner("1/sqrt(1-" + innerSq + ")")
	case "arccos", "acos":
		if innerDeriv == "1" {
			return "-1/sqrt(1-" + innerSq + ")"
		}
		return "(" + innerDeriv + ")*(-1/sqrt(1-" + innerSq + "))"
	case "arctan", "atan":
		return withInner("1/(1+" + innerSq + ")")
	case "arccot", "acot":
		if innerDeriv == "1" {
			return "-1/(1+" + innerSq + ")"
		}
		return "(" + innerDeriv + ")*(-1/(1+" + innerSq + "))"
	case "arcsec", "asec":
		if innerDeriv == "1" {
			return "1/(abs(" + innerStr + ")*sqrt(" + innerSq + "-1))"
		}
		return "(" + innerDeriv + ")/(abs(" + innerStr + ")*sqrt(" + innerSq + "-1))"
	case "arccsc", "acsc":
		if innerDeriv == "1" {
			return "-1/(abs(" + innerStr + ")*sqrt(" + innerSq + "-1))"
		}
		return "(" + innerDeriv + ")*(-1/(abs(" + innerStr + ")*sqrt(" + innerSq + "-1)))"
	case "arcsinh", "asinh", "arsinh":
		return withInner("1/sqrt(" + innerSq + "+1)")
	case "arccosh", "acosh", "arcosh":
		// Ferratica-ry8rt: D acosh(u) = 1/sinh(acosh u) = 1/(sqrt(u-1)*sqrt(u+1)) with both roots
		// principal (NIST 4.37.19; Corless-Jeffrey p.31: sqrt(u^2-1) differs from the product by the
		// unit exp(pi*i*K), which is -1 for real u < -1, where acosh falls along the real line).
		return withInner("1/(sqrt(" + innerOp + "-1)*sqrt(" + innerOp + "+1))")
	case "arctanh", "atanh", "artanh", "arccoth", "acoth", "arcoth":
		return withInner("1/(1-" + innerSq + ")")
	case "asech", "arcsech", "arsech":
		// D acosh(1/u), in the radicals of the principal branch (NIST 4.37.7, 4.37.19).
		return withInner("(-1/(" + innerSq + "*sqrt(1/" + innerOp + "-1)*sqrt(1/" + innerOp + "+1)))")
	case "acsch", "arccsch", "arcsch":
		// D asinh(1/u) (NIST 4.37.8).
		return withInner("(-1/(" + innerSq + "*sqrt(1+1/" + innerSq + ")))")
	case "erf":
		return withInner("2/sqrt(pi)*exp(-" + innerSq + ")")
	case "erfc":
		if innerDeriv == "1" {
			return "-2/sqrt(pi)*exp(-" + innerSq + ")"
		}
		return "(" + innerDeriv + ")*(-2/sqrt(pi)*exp(-" + innerSq + "))"
	case "erfi":
		return withInner("2/sqrt(pi)*exp(" + innerSq + ")")
	case "inverf", "inverseerf":
		return withInner("sqrt(pi)/2*exp(inverf(" + innerStr + ")^2)")
	case "inverfc", "inverseerfc":
		if innerDeriv == "1" {
			return "-sqrt(pi)/2*exp(inverfc(" + innerStr + ")^2)"
		}
		return "(" + innerDeriv + ")*(-sqrt(pi)/2*exp(inverfc(" + innerStr + ")^2))"
	case "gamma":
		return withInner("Gamma(" + innerStr + ")*digamma(" + innerStr + ")")
	case "factorial":
		// Factorial(u) = Gamma(1+u) (NIST 5.4.1, Mathematica's definition off the integers), so
		// D Factorial(u) = Factorial(u)*psi(1+u)*D(u) (NIST 5.2.2).
		return withInner("Factorial(" + innerStr + ")*digamma(1+(" + innerStr + "))")
	case "digamma", "psi":
		return withInner("PolyGamma(1," + innerStr + ")")
	case "trigamma":
		return withInner("PolyGamma(2," + innerStr + ")")
	case "abs":
		return withInner("sgn(" + innerStr + ")")
	case "ei":
		return withInner("exp(" + innerStr + ")/" + innerOp)
	case "e1", "expintegrale1":
		if innerDeriv == "1" {
			return "-exp(-(" + innerStr + "))/(" + innerStr + ")"
		}
		return "(" + innerDeriv + ")*(-exp(-(" + innerStr + "))/(" + innerStr + "))"
	case "ein":
		return withInner("(1-exp(-(" + innerStr + ")))/(" + innerStr + ")")
	case "si", "sineintegral":
		return withInner("sin(" + innerStr + ")/(" + innerStr + ")")
	case "ci", "cosineintegral":
		return withInner("cos(" + innerStr + ")/(" + innerStr + ")")
	case "cin":
		return withInner("(1-cos(" + innerStr + "))/(" + innerStr + ")")
	case "shi":
		return withInner("sinh(" + innerStr + ")/(" + innerStr + ")")
	case "chi":
		return withInner("cosh(" + innerStr + ")/(" + innerStr + ")")
	case "fresnelc", "fresnel_c":
		return withInner("cos(pi*" + innerSq + "/2)")
	case "fresnels", "fresnel_s":
		return withInner("sin(pi*" + innerSq + "/2)")
	case "dawson", "dawsonf":
		return withInner("1-2*(" + innerStr + ")*DawsonF(" + innerStr + ")")
	case "li":
		return withInner("1/log(" + innerStr + ")")
	case "zeta", "riemannzeta":
		return withInner("ZetaPrime(" + innerStr + ")")
	default:
		return ""
	}
}

func derivativeOfSpecialMultiArgCall(e *ast.CallExpr, variable string) string {
	if e == nil || e.Callee == nil {
		return ""
	}
	funcName := strings.ToLower(strings.TrimSpace(e.Callee.Name))
	chain := func(arg ast.Expr, body string) string {
		dArg := computeDerivative(arg, variable)
		if dArg == "" {
			return ""
		}
		if dArg == "0" {
			return "0"
		}
		if dArg == "1" {
			return body
		}
		return "(" + dArg + ")*(" + body + ")"
	}
	shiftOrder := func(order ast.Expr, delta int) string {
		if order == nil {
			return ""
		}
		if orderRat, ok := evalNumericRationalConstant(order); ok && orderRat != nil {
			return formatRational(new(big.Rat).Add(orderRat, big.NewRat(int64(delta), 1)))
		}
		var shifted ast.Expr
		if delta >= 0 {
			shifted = ast.NewAdd(cloneExprAST(order), ast.NewNumberLiteral(big.NewRat(int64(delta), 1)))
		} else {
			shifted = ast.NewSub(cloneExprAST(order), ast.NewNumberLiteral(big.NewRat(int64(-delta), 1)))
		}
		return strings.TrimSpace(formatExpr(normalizeDerivativeExprAST(shifted)))
	}
	addChainTerm := func(terms *[]string, dArg, partial string) bool {
		if dArg == "" || partial == "" {
			return false
		}
		if dArg == "0" {
			return true
		}
		if dArg == "1" {
			*terms = append(*terms, partial)
			return true
		}
		*terms = append(*terms, "("+dArg+")*("+partial+")")
		return true
	}

	switch funcName {
	case "beta":
		if len(e.Args) != 2 {
			return ""
		}
		a, b := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		da := computeDerivative(e.Args[0], variable)
		db := computeDerivative(e.Args[1], variable)
		if da == "" || db == "" {
			return ""
		}
		if da == "0" && db == "0" {
			return "0"
		}
		terms := make([]string, 0, 2)
		if da != "0" {
			factor := "digamma(" + a + ")-digamma((" + a + ")+(" + b + "))"
			if da == "1" {
				terms = append(terms, factor)
			} else {
				terms = append(terms, "("+da+")*("+factor+")")
			}
		}
		if db != "0" {
			factor := "digamma(" + b + ")-digamma((" + a + ")+(" + b + "))"
			if db == "1" {
				terms = append(terms, factor)
			} else {
				terms = append(terms, "("+db+")*("+factor+")")
			}
		}
		return "Beta(" + a + "," + b + ")*(" + strings.Join(terms, "+") + ")"

	case "gamma", "lowergamma", "gammalower":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		a, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		// Capital GAMMA(a, z) is the upper incomplete function (isUpperGammaSpelling), and d/dz of it has the
		// opposite sign of the lower one (NIST Handbook 8.8.13, 8.8.14).
		if isUpperGammaSpelling(strings.TrimSpace(e.Callee.Name)) {
			return chain(e.Args[1], "-("+z+")^("+a+"-1)*exp(-("+z+"))")
		}
		return chain(e.Args[1], "("+z+")^("+a+"-1)*exp(-("+z+"))")

	case "gammainc", "gamma_inc", "incompletegamma", "uppergamma", "gammaupper":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		a, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		return chain(e.Args[1], "-("+z+")^("+a+"-1)*exp(-("+z+"))")

	case "gammap", "regularizedgammap", "gammaregularizedp":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		a, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		return chain(e.Args[1], "("+z+")^("+a+"-1)*exp(-("+z+"))/Gamma("+a+")")

	case "gammaq", "regularizedgammaq", "gammaregularizedq":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		a, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		return chain(e.Args[1], "-("+z+")^("+a+"-1)*exp(-("+z+"))/Gamma("+a+")")

	case "incompletebeta", "beta_inc", "betainc", "betaincomplete":
		if len(e.Args) != 3 || !isConstantWrtVar(e.Args[0], variable) || !isConstantWrtVar(e.Args[1], variable) {
			return ""
		}
		a, b, x := derivArgText(e.Args[0]), derivArgText(e.Args[1]), derivArgText(e.Args[2])
		return chain(e.Args[2], "("+x+")^("+a+"-1)*(1-("+x+"))^("+b+"-1)")

	case "regularizedincompletebeta", "ibeta", "betaregularized":
		if len(e.Args) != 3 || !isConstantWrtVar(e.Args[0], variable) || !isConstantWrtVar(e.Args[1], variable) {
			return ""
		}
		a, b, x := derivArgText(e.Args[0]), derivArgText(e.Args[1]), derivArgText(e.Args[2])
		return chain(e.Args[2], "("+x+")^("+a+"-1)*(1-("+x+"))^("+b+"-1)/Beta("+a+","+b+")")

	case "expintegrale", "exponentialintegrale":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		nextOrder := shiftOrder(e.Args[0], -1)
		if nextOrder == "" {
			return ""
		}
		z := derivArgText(e.Args[1])
		return chain(e.Args[1], "-ExpIntegralE("+nextOrder+","+z+")")

	case "repeatederfc", "ierfc", "inerfc":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		prevOrder := shiftOrder(e.Args[0], -1)
		if prevOrder == "" {
			return ""
		}
		z := derivArgText(e.Args[1])
		return chain(e.Args[1], "-RepeatedErfcIntegral("+prevOrder+","+z+")")

	case "hurwitzzeta", "zeta_hurwitz":
		if len(e.Args) != 2 {
			return ""
		}
		s, a := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		ds := computeDerivative(e.Args[0], variable)
		da := computeDerivative(e.Args[1], variable)
		shiftedS := shiftOrder(e.Args[0], 1)
		if ds == "" || da == "" || shiftedS == "" {
			return ""
		}
		terms := make([]string, 0, 2)
		if !addChainTerm(&terms, ds, "HurwitzZetaSPrime("+s+","+a+")") {
			return ""
		}
		if !addChainTerm(&terms, da, "-("+s+")*HurwitzZeta("+shiftedS+","+a+")") {
			return ""
		}
		if len(terms) == 0 {
			return "0"
		}
		return strings.Join(terms, "+")

	case "polylog", "polylogarithm":
		if len(e.Args) != 2 {
			return ""
		}
		s, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		ds := computeDerivative(e.Args[0], variable)
		dz := computeDerivative(e.Args[1], variable)
		prevS := shiftOrder(e.Args[0], -1)
		if ds == "" || dz == "" || prevS == "" {
			return ""
		}
		terms := make([]string, 0, 2)
		if !addChainTerm(&terms, ds, "PolyLogOrderDerivative("+s+","+z+")") {
			return ""
		}
		// Li_1(z) = -log(1-z) and Li_0(z) = z/(1-z) are elementary (NIST 25.12.2 differentiated), so the
		// derivative of Li_2 or Li_1 is written without a PolyLog call.
		zPartial := "PolyLog(" + prevS + "," + z + ")/(" + z + ")"
		switch prevS {
		case "1":
			zPartial = "(-log(1-(" + z + ")))/(" + z + ")"
		case "0":
			zPartial = "1/(1-(" + z + "))"
		}
		if !addChainTerm(&terms, dz, zPartial) {
			return ""
		}
		if len(terms) == 0 {
			return "0"
		}
		return strings.Join(terms, "+")

	case "periodiczeta", "periodic_zeta":
		if len(e.Args) != 2 {
			return ""
		}
		x, s := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		dx := computeDerivative(e.Args[0], variable)
		ds := computeDerivative(e.Args[1], variable)
		prevS := shiftOrder(e.Args[1], -1)
		if dx == "" || ds == "" || prevS == "" {
			return ""
		}
		terms := make([]string, 0, 2)
		if !addChainTerm(&terms, dx, "2*pi*i*PeriodicZeta("+x+","+prevS+")") {
			return ""
		}
		if !addChainTerm(&terms, ds, "PeriodicZetaSPrime("+x+","+s+")") {
			return ""
		}
		if len(terms) == 0 {
			return "0"
		}
		return strings.Join(terms, "+")

	case "lerchphi", "lerch", "lerchtranscendent":
		if len(e.Args) != 3 {
			return ""
		}
		z, s, a := derivArgText(e.Args[0]), derivArgText(e.Args[1]), derivArgText(e.Args[2])
		dz := computeDerivative(e.Args[0], variable)
		ds := computeDerivative(e.Args[1], variable)
		da := computeDerivative(e.Args[2], variable)
		prevS := shiftOrder(e.Args[1], -1)
		nextS := shiftOrder(e.Args[1], 1)
		if dz == "" || ds == "" || da == "" || prevS == "" || nextS == "" {
			return ""
		}
		terms := make([]string, 0, 3)
		if !addChainTerm(&terms, dz, "(LerchPhi("+z+","+prevS+","+a+")-("+a+")*LerchPhi("+z+","+s+","+a+"))/("+z+")") {
			return ""
		}
		if !addChainTerm(&terms, ds, "LerchPhiSPrime("+z+","+s+","+a+")") {
			return ""
		}
		if !addChainTerm(&terms, da, "-("+s+")*LerchPhi("+z+","+nextS+","+a+")") {
			return ""
		}
		if len(terms) == 0 {
			return "0"
		}
		return strings.Join(terms, "+")

	case "dirichletl", "dirichlet_l":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[1], variable) {
			return ""
		}
		s, chi := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		return chain(e.Args[0], "DirichletLPrime("+s+","+chi+")")

	case "struveh", "struve_h":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		prevNu, nextNu := shiftOrder(e.Args[0], -1), shiftOrder(e.Args[0], 1)
		if prevNu == "" || nextNu == "" {
			return ""
		}
		// (z/2)^nu: z is a factor of z/2, so a compound z is grouped (oui0s).
		term := "(" + derivOperandText(e.Args[1]) + "/2)^(" + nu + ")/(sqrt(pi)*Gamma(" + nu + "+3/2))"
		return chain(e.Args[1], "(StruveH("+prevNu+","+z+")-StruveH("+nextNu+","+z+")+"+term+")/2")

	case "struvek", "struve_k":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		prevNu, nextNu := shiftOrder(e.Args[0], -1), shiftOrder(e.Args[0], 1)
		if prevNu == "" || nextNu == "" {
			return ""
		}
		// (z/2)^nu: z is a factor of z/2, so a compound z is grouped (oui0s).
		term := "(" + derivOperandText(e.Args[1]) + "/2)^(" + nu + ")/(sqrt(pi)*Gamma(" + nu + "+3/2))"
		return chain(e.Args[1], "(StruveH("+prevNu+","+z+")-StruveH("+nextNu+","+z+")+"+term+"-BesselY("+prevNu+","+z+")+BesselY("+nextNu+","+z+"))/2")

	case "struvel", "modifiedstruvel", "modified_struve_l":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		prevNu, nextNu := shiftOrder(e.Args[0], -1), shiftOrder(e.Args[0], 1)
		if prevNu == "" || nextNu == "" {
			return ""
		}
		// (z/2)^nu: z is a factor of z/2, so a compound z is grouped (oui0s).
		term := "(" + derivOperandText(e.Args[1]) + "/2)^(" + nu + ")/(sqrt(pi)*Gamma(" + nu + "+3/2))"
		return chain(e.Args[1], "(ModifiedStruveL("+prevNu+","+z+")+ModifiedStruveL("+nextNu+","+z+")+"+term+")/2")

	case "struvem", "modifiedstruvem", "modified_struve_m":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		prevNu, nextNu := shiftOrder(e.Args[0], -1), shiftOrder(e.Args[0], 1)
		if prevNu == "" || nextNu == "" {
			return ""
		}
		// (z/2)^nu: z is a factor of z/2, so a compound z is grouped (oui0s).
		term := "(" + derivOperandText(e.Args[1]) + "/2)^(" + nu + ")/(sqrt(pi)*Gamma(" + nu + "+3/2))"
		return chain(e.Args[1], "(ModifiedStruveL("+prevNu+","+z+")+ModifiedStruveL("+nextNu+","+z+")+"+term+"-BesselI("+prevNu+","+z+")-BesselI("+nextNu+","+z+"))/2")

	case "angerj", "anger_j":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		z := derivArgText(e.Args[1])
		prevNu, nextNu := shiftOrder(e.Args[0], -1), shiftOrder(e.Args[0], 1)
		if prevNu == "" || nextNu == "" {
			return ""
		}
		return chain(e.Args[1], "(AngerJ("+prevNu+","+z+")-AngerJ("+nextNu+","+z+"))/2")

	case "webere", "weber_e":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		z := derivArgText(e.Args[1])
		prevNu, nextNu := shiftOrder(e.Args[0], -1), shiftOrder(e.Args[0], 1)
		if prevNu == "" || nextNu == "" {
			return ""
		}
		return chain(e.Args[1], "(WeberE("+prevNu+","+z+")-WeberE("+nextNu+","+z+"))/2")

	case "lommels", "lommel_s", "lommelsmalls", "smalllommel":
		if len(e.Args) != 3 || !isConstantWrtVar(e.Args[0], variable) || !isConstantWrtVar(e.Args[1], variable) {
			return ""
		}
		mu, nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1]), derivArgText(e.Args[2])
		return chain(e.Args[2], "LommelSmallSPrime("+mu+","+nu+","+z+")")

	case "lommelbigs", "lommel_capital_s", "biglommel":
		if len(e.Args) != 3 || !isConstantWrtVar(e.Args[0], variable) || !isConstantWrtVar(e.Args[1], variable) {
			return ""
		}
		mu, nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1]), derivArgText(e.Args[2])
		return chain(e.Args[2], "LommelBigSPrime("+mu+","+nu+","+z+")")

	case "associatedangerwebera", "angerwebera", "anger_weber_a":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		return chain(e.Args[1], "AssociatedAngerWeberAPrime("+nu+","+z+")")

	case "paraboliccylinderu", "parabolic_cylinder_u", "pcfu", "pcu", "weberu":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		a, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		nextA := shiftOrder(e.Args[0], 1)
		if nextA == "" {
			return ""
		}
		return chain(e.Args[1], "-("+z+")/2*ParabolicCylinderU("+a+","+z+")-("+a+"+1/2)*ParabolicCylinderU("+nextA+","+z+")")

	case "paraboliccylinderv", "parabolic_cylinder_v", "pcfv", "pcv", "weberv":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		a, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		nextA := shiftOrder(e.Args[0], 1)
		if nextA == "" {
			return ""
		}
		return chain(e.Args[1], "ParabolicCylinderV("+nextA+","+z+")-("+z+")/2*ParabolicCylinderV("+a+","+z+")")

	case "paraboliccylinderd", "parabolic_cylinder_d", "pcfd", "pcd":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		nu, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		nextNu := shiftOrder(e.Args[0], 1)
		if nextNu == "" {
			return ""
		}
		return chain(e.Args[1], "("+z+")/2*ParabolicCylinderD("+nu+","+z+")-ParabolicCylinderD("+nextNu+","+z+")")

	case "paraboliccylinderw", "parabolic_cylinder_w", "pcfw", "pcw", "weberw":
		if len(e.Args) != 2 || !isConstantWrtVar(e.Args[0], variable) {
			return ""
		}
		a, z := derivArgText(e.Args[0]), derivArgText(e.Args[1])
		return chain(e.Args[1], "ParabolicCylinderWPrime("+a+","+z+")")
	}
	return ""
}

func derivativeOfHypergeometricCall(e *ast.CallExpr, variable string) string {
	if e == nil || e.Callee == nil {
		return ""
	}
	funcName := strings.ToLower(strings.TrimSpace(e.Callee.Name))
	switch funcName {
	case "hyp2f1", "hypergeometric2f1":
		if len(e.Args) != 4 {
			return ""
		}
		for _, param := range e.Args[:3] {
			d := computeDerivative(param, variable)
			if d == "" || d != "0" {
				return ""
			}
		}
		zDeriv := computeDerivative(e.Args[3], variable)
		if zDeriv == "" {
			return ""
		}
		if zDeriv == "0" {
			return "0"
		}
		// DLMF 15.5.1: D[F(a,b;c;z)] = (a*b/c) F(a+1,b+1;c+1;z). Every parameter is rendered by
		// derivArgText (any precedence) in the argument slots, where "+1" can be appended to the
		// text of any expression, and by derivOperandText as a factor of the coefficient, where a
		// sum, difference, negation or quotient must be grouped. Gluing the bare texts gave
		// a=(1+sqrt(2))/2, b=(1-sqrt(2))/2 the coefficient "(1 + sqrt(2)/2*1 - sqrt(2)/2/c)"
		// (Ferratica-oui0s).
		a, b, c, z := derivArgText(e.Args[0]), derivArgText(e.Args[1]), derivArgText(e.Args[2]), derivArgText(e.Args[3])
		aOp, bOp, cOp := derivOperandText(e.Args[0]), derivOperandText(e.Args[1]), derivOperandText(e.Args[2])
		body := "(" + aOp + "*" + bOp + "/" + cOp + ")*Hypergeometric2F1(" + a + "+1," + b + "+1," + c + "+1," + z + ")"
		if zDeriv == "1" {
			return body
		}
		return "(" + zDeriv + ")*(" + body + ")"
	case "appellf1":
		// D AppellF1(a,b1,b2,c,X,Y) = (a*b1/c)*AppellF1(a+1,b1+1,b2,c+1,X,Y)*D[X]
		//                           + (a*b2/c)*AppellF1(a+1,b1,b2+1,c+1,X,Y)*D[Y],
		// the series NIST Handbook of Mathematical Functions (2010) eq 16.13.1 (p.413) differentiated
		// termwise, valid for constant a, b1, b2, c (Ferratica-swnq).
		if len(e.Args) != 6 {
			return ""
		}
		for _, param := range e.Args[:4] {
			d := computeDerivative(param, variable)
			if d == "" || d != "0" {
				return ""
			}
		}
		dx := computeDerivative(e.Args[4], variable)
		dy := computeDerivative(e.Args[5], variable)
		if dx == "" || dy == "" {
			return ""
		}
		if dx == "0" && dy == "0" {
			return "0"
		}
		// Parameters are grouped as in the 2F1 rule above (Ferratica-oui0s): derivArgText
		// in the argument slots, derivOperandText as a factor of a*b/c.
		a, b1, b2, c := derivArgText(e.Args[0]), derivArgText(e.Args[1]), derivArgText(e.Args[2]), derivArgText(e.Args[3])
		aOp, b1Op, b2Op, cOp := derivOperandText(e.Args[0]), derivOperandText(e.Args[1]), derivOperandText(e.Args[2]), derivOperandText(e.Args[3])
		x, y := derivArgText(e.Args[4]), derivArgText(e.Args[5])
		var terms []string
		if dx != "0" {
			terms = append(terms, "(("+aOp+"*"+b1Op+"/"+cOp+")*AppellF1("+a+"+1,"+b1+"+1,"+b2+","+c+"+1,"+x+","+y+"))*("+dx+")")
		}
		if dy != "0" {
			terms = append(terms, "(("+aOp+"*"+b2Op+"/"+cOp+")*AppellF1("+a+"+1,"+b1+","+b2+"+1,"+c+"+1,"+x+","+y+"))*("+dy+")")
		}
		return strings.Join(terms, "+")
	default:
		return ""
	}
}

func derivativeOfEllipticCall(e *ast.CallExpr, variable string) string {
	if e == nil || e.Callee == nil {
		return ""
	}
	funcName := strings.ToLower(e.Callee.Name)
	withFactor := func(arg ast.Expr, body string) string {
		argDeriv := computeDerivative(arg, variable)
		if argDeriv == "" {
			return ""
		}
		if argDeriv == "0" {
			return "0"
		}
		if argDeriv == "1" {
			return body
		}
		return "(" + argDeriv + ")*" + body
	}
	// argStr renders argument i for a comma-separated slot, argOp for a factor, base or
	// denominator, where a compound argument must be grouped (Ferratica-oui0s).
	argStr := func(i int) string {
		return derivArgText(e.Args[i])
	}
	argOp := func(i int) string {
		return derivOperandText(e.Args[i])
	}
	argsConstantFrom := func(start int) bool {
		for i := start; i < len(e.Args); i++ {
			if !isConstantWrtVar(e.Args[i], variable) {
				return false
			}
		}
		return true
	}

	switch funcName {
	case "elliptick":
		if len(e.Args) != 1 {
			return ""
		}
		k, kOp := argStr(0), argOp(0)
		return withFactor(e.Args[0], "(EllipticE("+k+")-(1-"+kOp+"^2)*EllipticK("+k+"))/("+kOp+"*(1-"+kOp+"^2))")
	case "elliptice":
		switch len(e.Args) {
		case 1:
			k := argStr(0)
			return withFactor(e.Args[0], "(EllipticE("+k+")-EllipticK("+k+"))/"+argOp(0))
		case 2:
			if !argsConstantFrom(1) {
				return ""
			}
			phi := argStr(0)
			kOp := argOp(1)
			return withFactor(e.Args[0], "sqrt(1-"+kOp+"^2*sin("+phi+")^2)")
		}
	case "ellipticf":
		if len(e.Args) != 2 || !argsConstantFrom(1) {
			return ""
		}
		phi := argStr(0)
		kOp := argOp(1)
		return withFactor(e.Args[0], "1/sqrt(1-"+kOp+"^2*sin("+phi+")^2)")
	case "ellipticpi":
		if len(e.Args) != 3 || !argsConstantFrom(1) {
			return ""
		}
		phi := argStr(0)
		alphaOp := argOp(1)
		kOp := argOp(2)
		return withFactor(e.Args[0], "1/((1-"+alphaOp+"^2*sin("+phi+")^2)*sqrt(1-"+kOp+"^2*sin("+phi+")^2))")
	case "jacobisn", "sn":
		if len(e.Args) != 2 || !argsConstantFrom(1) {
			return ""
		}
		u := argStr(0)
		k := argStr(1)
		return withFactor(e.Args[0], "JacobiCN("+u+","+k+")*JacobiDN("+u+","+k+")")
	case "jacobicn", "cn":
		if len(e.Args) != 2 || !argsConstantFrom(1) {
			return ""
		}
		u := argStr(0)
		k := argStr(1)
		return withFactor(e.Args[0], "(-JacobiSN("+u+","+k+")*JacobiDN("+u+","+k+"))")
	case "jacobidn", "dn":
		if len(e.Args) != 2 || !argsConstantFrom(1) {
			return ""
		}
		u := argStr(0)
		k := argStr(1)
		return withFactor(e.Args[0], "(-"+argOp(1)+"^2*JacobiSN("+u+","+k+")*JacobiCN("+u+","+k+"))")
	case "weierstrassp", "weierstrasswp", "wp":
		if len(e.Args) != 3 || !argsConstantFrom(1) {
			return ""
		}
		z := argStr(0)
		return withFactor(e.Args[0], "WeierstrassPPrime("+z+","+argStr(1)+","+argStr(2)+")")
	case "weierstrasszeta":
		if len(e.Args) != 3 || !argsConstantFrom(1) {
			return ""
		}
		z := argStr(0)
		return withFactor(e.Args[0], "(-WeierstrassP("+z+","+argStr(1)+","+argStr(2)+"))")
	case "weierstrasssigma":
		if len(e.Args) != 3 || !argsConstantFrom(1) {
			return ""
		}
		z := argStr(0)
		g2 := argStr(1)
		g3 := argStr(2)
		return withFactor(e.Args[0], "WeierstrassSigma("+z+","+g2+","+g3+")*WeierstrassZeta("+z+","+g2+","+g3+")")
	}
	return ""
}

func derivativeOfOrthogonalPolynomialCall(e *ast.CallExpr, variable string) string {
	if e == nil || e.Callee == nil {
		return ""
	}
	funcName := strings.ToLower(strings.TrimSpace(e.Callee.Name))
	funcName = strings.ReplaceAll(funcName, "_", "")
	// Only these are polynomials in their last argument, constant at degree 0. BesselJ(0, z) is not.
	switch funcName {
	case "jacobip", "jacobi", "gegenbauerc", "gegenbauer", "ultrasphericalc", "ultraspherical", "chebyshevt",
		"chebyshevu", "legendrep", "legendre", "laguerrel", "laguerre", "hermiteh", "hermite":
	default:
		return ""
	}
	withLastArgFactor := func(body string) string {
		if len(e.Args) == 0 {
			return ""
		}
		arg := e.Args[len(e.Args)-1]
		argDeriv := computeDerivative(arg, variable)
		if argDeriv == "" {
			return ""
		}
		if argDeriv == "0" {
			return "0"
		}
		if argDeriv == "1" {
			return body
		}
		return "(" + argDeriv + ")*" + body
	}
	argsConstantExceptLast := func() bool {
		for i := 0; i+1 < len(e.Args); i++ {
			if !isConstantWrtVar(e.Args[i], variable) {
				return false
			}
		}
		return true
	}
	if !argsConstantExceptLast() {
		return ""
	}
	degreeIsZero := func() bool {
		if len(e.Args) == 0 {
			return false
		}
		r, ok := evalNumericRationalConstant(e.Args[0])
		return ok && r != nil && r.Sign() == 0
	}
	if degreeIsZero() {
		return "0"
	}
	// arg renders argument i for a comma-separated slot or an additive term, argOp for a factor,
	// base or denominator, where a compound argument must be grouped (Ferratica-oui0s).
	arg := func(i int) string { return derivArgText(e.Args[i]) }
	argOp := func(i int) string { return derivOperandText(e.Args[i]) }
	shift := func(i, delta int) string {
		return shiftOrthogonalDerivativeArgString(e.Args[i], delta)
	}

	switch funcName {
	case "jacobip", "jacobi":
		if len(e.Args) != 4 {
			return ""
		}
		n := arg(0)
		alpha := arg(1)
		beta := arg(2)
		x := arg(3)
		body := "(1/2)*(" + n + "+" + alpha + "+" + beta + "+1)*JacobiP(" + shift(0, -1) + "," + shift(1, 1) + "," + shift(2, 1) + "," + x + ")"
		return withLastArgFactor(body)
	case "gegenbauerc", "gegenbauer", "ultrasphericalc", "ultraspherical":
		if len(e.Args) != 3 {
			return ""
		}
		lambda := arg(1)
		x := arg(2)
		body := "2*(" + lambda + ")*GegenbauerC(" + shift(0, -1) + "," + shift(1, 1) + "," + x + ")"
		return withLastArgFactor(body)
	case "chebyshevt":
		if len(e.Args) != 2 {
			return ""
		}
		body := "(" + arg(0) + ")*ChebyshevU(" + shift(0, -1) + "," + arg(1) + ")"
		return withLastArgFactor(body)
	case "chebyshevu":
		if len(e.Args) != 2 {
			return ""
		}
		n := arg(0)
		x := arg(1)
		xOp := argOp(1)
		body := "((" + n + "+1)*ChebyshevT(" + shift(0, 1) + "," + x + ")-" + xOp + "*ChebyshevU(" + n + "," + x + "))/(" + xOp + "^2-1)"
		return withLastArgFactor(body)
	case "legendrep", "legendre":
		if len(e.Args) != 2 {
			return ""
		}
		n := arg(0)
		x := arg(1)
		xOp := argOp(1)
		body := "(" + n + ")*(LegendreP(" + shift(0, -1) + "," + x + ")-" + xOp + "*LegendreP(" + n + "," + x + "))/(1-" + xOp + "^2)"
		return withLastArgFactor(body)
	case "laguerrel", "laguerre":
		switch len(e.Args) {
		case 2:
			x := arg(1)
			return withLastArgFactor("(-LaguerreL(" + shift(0, -1) + ",1," + x + "))")
		case 3:
			x := arg(2)
			return withLastArgFactor("(-LaguerreL(" + shift(0, -1) + "," + shift(1, 1) + "," + x + "))")
		default:
			return ""
		}
	case "hermiteh", "hermite":
		if len(e.Args) != 2 {
			return ""
		}
		body := "2*(" + arg(0) + ")*HermiteH(" + shift(0, -1) + "," + arg(1) + ")"
		return withLastArgFactor(body)
	}
	return ""
}

func shiftOrthogonalDerivativeArgString(expr ast.Expr, delta int) string {
	if expr == nil {
		return ""
	}
	if r, ok := evalNumericRationalConstant(expr); ok && r != nil {
		shifted := new(big.Rat).Add(new(big.Rat).Set(r), big.NewRat(int64(delta), 1))
		return formatRational(shifted)
	}
	var shifted ast.Expr
	if delta >= 0 {
		shifted = ast.NewAdd(cloneExprAST(expr), ast.NewNumberLiteral(big.NewRat(int64(delta), 1)))
	} else {
		shifted = ast.NewSub(cloneExprAST(expr), ast.NewNumberLiteral(big.NewRat(int64(-delta), 1)))
	}
	out := strings.TrimSpace(formatExpr(normalizeDerivativeExprAST(shifted)))
	out = strings.ReplaceAll(out, " + ", "+")
	out = strings.ReplaceAll(out, " - ", "-")
	return out
}

func derivativeOfPolyGammaCall(e *ast.CallExpr, variable string) string {
	if e == nil || e.Callee == nil || len(e.Args) != 2 {
		return ""
	}
	order := e.Args[0]
	arg := e.Args[1]
	if !isConstantWrtVar(order, variable) {
		return ""
	}

	argDeriv := computeDerivative(arg, variable)
	if argDeriv == "" {
		return ""
	}
	if argDeriv == "0" {
		return "0"
	}

	nextOrder := incrementPolyGammaOrderString(order)
	if nextOrder == "" {
		return ""
	}
	body := "PolyGamma(" + nextOrder + "," + derivArgText(arg) + ")"
	if argDeriv == "1" {
		return body
	}
	return "(" + argDeriv + ")*" + body
}

func incrementPolyGammaOrderString(order ast.Expr) string {
	if order == nil {
		return ""
	}
	if orderRat, ok := evalNumericRationalConstant(order); ok && orderRat != nil {
		return formatRational(new(big.Rat).Add(orderRat, big.NewRat(1, 1)))
	}
	nextOrder := normalizeDerivativeExprAST(ast.NewAdd(cloneExprAST(order), oneExprAST()))
	return strings.TrimSpace(formatExpr(nextOrder))
}

func derivativeOfBinary(e *ast.BinaryExpr, variable string) string {
	if e == nil {
		return ""
	}
	switch e.Op {
	case ast.BinaryPow:
		return derivativeOfPower(e.Left, e.Right, variable)
	case ast.BinaryMul:
		return derivativeOfProduct(e.Left, e.Right, variable)
	case ast.BinaryDiv:
		return derivativeOfQuotient(e.Left, e.Right, variable)
	case ast.BinaryAdd, ast.BinarySub:
		return derivativeOfSum(e.Left, e.Right, e.Op, variable)
	default:
		return ""
	}
}

func derivativeOfPower(base, exp ast.Expr, variable string) string {
	if sym, ok := base.(*ast.Symbol); ok && sym != nil && sym.Name == "e" {
		expDeriv := computeDerivative(exp, variable)
		if expDeriv == "" {
			return ""
		}
		if expDeriv == "0" {
			return "0"
		}
		expDerivAST, ok := derivativeStringToAST(expDeriv)
		if !ok {
			return ""
		}
		result := ast.NewMul(ast.NewPower(cloneExprAST(base), cloneExprAST(exp)), expDerivAST)
		return normalizeDerivativeASTString(result, variable)
	}

	if expRat, ok := evalNumericRationalConstant(exp); ok && expRat != nil {
		if expRat.Sign() == 0 {
			return "0"
		}
		baseDeriv := computeDerivative(base, variable)
		if baseDeriv == "" {
			return ""
		}
		if baseDeriv == "0" {
			return "0"
		}
		if expRat.Cmp(big.NewRat(1, 1)) == 0 {
			return baseDeriv
		}

		baseDerivAST, ok := derivativeStringToAST(baseDeriv)
		if !ok {
			return ""
		}
		exponentMinusOne := new(big.Rat).Sub(new(big.Rat).Set(expRat), big.NewRat(1, 1))
		result := ast.NewMul(
			ast.NewNumberLiteral(new(big.Rat).Set(expRat)),
			ast.NewMul(
				ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(exponentMinusOne)),
				baseDerivAST,
			),
		)
		return normalizeDerivativeASTString(result, variable)
	}

	baseDeriv := computeDerivative(base, variable)
	expDeriv := computeDerivative(exp, variable)
	if baseDeriv == "" || expDeriv == "" {
		return ""
	}
	if baseDeriv == "0" && expDeriv == "0" {
		return "0"
	}

	var terms []ast.Expr
	if expDeriv != "0" {
		expDerivAST, ok := derivativeStringToAST(expDeriv)
		if !ok {
			return ""
		}
		terms = append(terms, ast.NewMul(expDerivAST, ast.NewCall("log", cloneExprAST(base))))
	}
	if baseDeriv != "0" {
		baseDerivAST, ok := derivativeStringToAST(baseDeriv)
		if !ok {
			return ""
		}
		switch {
		case baseDerivAST.IsOne() && sameExprKey(exp, base):
			terms = append(terms, oneExprAST())
		case sameExprKey(baseDerivAST, base):
			terms = append(terms, cloneExprAST(exp))
		case baseDerivAST.IsOne():
			terms = append(terms, ast.NewDiv(cloneExprAST(exp), cloneExprAST(base)))
		default:
			terms = append(terms, ast.NewMul(cloneExprAST(exp), ast.NewDiv(baseDerivAST, cloneExprAST(base))))
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	sum := terms[0]
	for i := 1; i < len(terms); i++ {
		sum = ast.NewAdd(sum, terms[i])
	}
	result := ast.NewMul(ast.NewPower(cloneExprAST(base), cloneExprAST(exp)), sum)
	return normalizeDerivativeASTString(result, variable)
}

// derivativeOfProduct implements (l*r)' = l'*r + l*r'.
//
// Ferratica-cavur: when one factor is constant the rule returns the short form
// "<constant factor>*(<derivative>)" directly as text. The constant factor is a factor of the
// result, so it is printed with derivOperandText (grouped unless atomic): the bare concatenation
// printed (a+b)*sin(x) as "a + b*(cos(x))". The quotient rule's denominator is placed in explicit
// parentheses and printed with derivArgText.
func derivativeOfProduct(left, right ast.Expr, variable string) string {
	ld := computeDerivative(left, variable)
	rd := computeDerivative(right, variable)
	if ld == "" || rd == "" {
		return ""
	}
	if ld == "0" && rd == "0" {
		return "0"
	}
	if ld == "0" {
		return derivOperandText(left) + "*(" + rd + ")"
	}
	if rd == "0" {
		return "(" + ld + ")*" + derivOperandText(right)
	}
	ldAST, ok := derivativeStringToAST(ld)
	if !ok {
		return ""
	}
	rdAST, ok := derivativeStringToAST(rd)
	if !ok {
		return ""
	}
	result := ast.NewAdd(
		ast.NewMul(ldAST, cloneExprAST(right)),
		ast.NewMul(cloneExprAST(left), rdAST),
	)
	return normalizeDerivativeASTString(result, variable)
}

func derivativeOfQuotient(left, right ast.Expr, variable string) string {
	ld := computeDerivative(left, variable)
	rd := computeDerivative(right, variable)
	if ld == "" || rd == "" {
		return ""
	}
	if ld == "0" && rd == "0" {
		return "0"
	}
	if rd == "0" {
		if ld == "1" {
			return "1/(" + derivArgText(right) + ")"
		}
		return "(" + ld + ")/(" + derivArgText(right) + ")"
	}
	rdAST, ok := derivativeStringToAST(rd)
	if !ok {
		return ""
	}
	den := ast.NewPower(cloneExprAST(right), ast.NewNumberLiteral(big.NewRat(2, 1)))
	if ld == "0" {
		num := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(cloneExprAST(left), rdAST)}
		return normalizeDerivativeASTString(ast.NewDiv(num, den), variable)
	}
	ldAST, ok := derivativeStringToAST(ld)
	if !ok {
		return ""
	}
	num := ast.NewSub(
		ast.NewMul(ldAST, cloneExprAST(right)),
		ast.NewMul(cloneExprAST(left), rdAST),
	)
	return normalizeDerivativeASTString(ast.NewDiv(num, den), variable)
}

func derivativeOfSum(left, right ast.Expr, op ast.BinaryOp, variable string) string {
	ld := computeDerivative(left, variable)
	rd := computeDerivative(right, variable)
	if ld == "" || rd == "" {
		return ""
	}
	if ld == "0" && rd == "0" {
		return "0"
	}
	if ld == "0" {
		if op == ast.BinarySub {
			return "-(" + rd + ")"
		}
		return rd
	}
	if rd == "0" {
		return ld
	}
	opStr := "+"
	if op == ast.BinarySub {
		opStr = "-"
		// ld - (a + b) must not print as "ld - a + b".
		if hasTopLevelBinaryAddSub(rd) {
			rd = "(" + rd + ")"
		}
	}
	return ld + " " + opStr + " " + rd
}

// hasTopLevelBinaryAddSub reports whether the formatted expression s contains a binary
// + or - outside every bracket, so that s cannot be negated by flipping its leading sign
// nor subtracted without grouping. A sign at index 0, or one directly after one of the
// operators ( ^ * / + - or a comma, is unary and does not count. The test errs toward
// reporting a binary sign (the result is then merely an extra pair of parentheses), and
// it deliberately has no scientific-notation exemption: numbers print as exact rationals
// (3/2), and a trailing 'e' may be the Euler symbol or the end of an identifier.
func hasTopLevelBinaryAddSub(s string) bool {
	depth := 0
	var prev byte
	for i := 0; i < len(s); i++ {
		ch := s[i]
		switch ch {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case '+', '-':
			if depth == 0 && prev != 0 && !strings.ContainsRune("(^*/+-,", rune(prev)) {
				return true
			}
		}
		if ch != ' ' && ch != '\t' {
			prev = ch
		}
	}
	return false
}

// derivArgText renders e as faithful, parser-round-trippable text for a comma-separated call
// argument, or for the inside of an explicit pair of parentheses.
//
// Ferratica-oui0s: the special-function derivative rules used to print their arguments
// with astToString, which ignores operator precedence ((a+b)*c printed as "a + b*c"), prints
// -(a+b) as "-a + b", and returns "" for a call of more than one argument. formatExpr decides
// parentheses from the AST, so the text always parses back to the same tree. formatExpr does
// not parenthesise a ComplexLiteral nested under an operator, so a tree containing one is
// printed by ast.Format instead, which does.
func derivArgText(e ast.Expr) string {
	if e == nil {
		return ""
	}
	if derivContainsComplexLiteral(e) {
		return strings.TrimSpace(ast.Format(e))
	}
	return strings.TrimSpace(formatExpr(e))
}

// derivOperandText renders e for use as an operand of *, / or ^ or after a unary minus:
// parenthesised unless the AST node is atomic (derivOperandIsAtomic). The decision is made on the
// node type, never on the characters of the text, so "p+q", "r-s", "-a", "1/2", "a*b" and
// "x^2" are all grouped and only a symbol, a call or a non-negative integer is left bare.
func derivOperandText(e ast.Expr) string {
	text := derivArgText(e)
	if text == "" || derivOperandIsAtomic(e) {
		return text
	}
	return "(" + text + ")"
}

// derivOperandIsAtomic reports whether e prints as a single token or a call, so that it binds at
// least as tightly as any operator it can be an operand of.
func derivOperandIsAtomic(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol, *ast.CallExpr:
		return true
	case *ast.NumberLiteral:
		return n != nil && n.Value != nil && n.Value.IsInt() && n.Value.Sign() >= 0
	}
	return false
}

// derivPrintable reports whether every node of e is one that formatExpr and ast.Format print: a
// symbol, a number, a complex literal, a unary or binary operation with a known operator, or a call
// that has a callee. formatExpr prints any other node as "?", which must never reach an answer.
func derivPrintable(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n != nil
	case *ast.NumberLiteral:
		return n != nil
	case *ast.ComplexLiteral:
		return n != nil
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && derivPrintable(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv, ast.BinaryPow:
			return derivPrintable(n.Left) && derivPrintable(n.Right)
		}
		return false
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		for _, arg := range n.Args {
			if !derivPrintable(arg) {
				return false
			}
		}
		return true
	}
	return false
}

func derivContainsComplexLiteral(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		return true
	case *ast.UnaryExpr:
		return n != nil && derivContainsComplexLiteral(n.Expr)
	case *ast.BinaryExpr:
		return n != nil && (derivContainsComplexLiteral(n.Left) || derivContainsComplexLiteral(n.Right))
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, arg := range n.Args {
			if derivContainsComplexLiteral(arg) {
				return true
			}
		}
	}
	return false
}

func derivativeStringToAST(deriv string) (ast.Expr, bool) {
	deriv = strings.TrimSpace(deriv)
	if deriv == "" {
		return nil, false
	}
	out, errs := parser.Parse(deriv)
	if len(errs) != 0 || out == nil {
		return nil, false
	}
	return out, true
}

func simplifyDerivativePowersAST(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: simplifyDerivativePowersAST(e.Expr)}
	case *ast.CallExpr:
		if e == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = simplifyDerivativePowersAST(a)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := simplifyDerivativePowersAST(e.Left)
		right := simplifyDerivativePowersAST(e.Right)
		if e.Op == ast.BinaryPow {
			if expRat, ok := evalNumericRationalConstant(right); ok && expRat != nil {
				switch expRat.Cmp(big.NewRat(0, 1)) {
				case 0:
					return oneExprAST()
				default:
					if expRat.Cmp(big.NewRat(1, 1)) == 0 {
						return left
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	default:
		return cloneExprAST(expr)
	}
}

func normalizeDerivativeExprAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	cleaned := simplifyDerivativePowersAST(expr)
	cleaned = rewriteNeutralElements(cleaned)
	cleaned = rewriteExactMulDivCancellation(cleaned)
	cleaned = simplifyDerivativePowersAST(cleaned)
	cleaned = rewriteNeutralElements(cleaned)
	cleaned = simplifyKnownConstantCallsAST(cleaned)
	cleaned = rewriteExactMulDivCancellation(cleaned)
	cleaned = simplifyDerivativePowersAST(cleaned)
	return rewriteNeutralElements(cleaned)
}

func normalizeDerivativeASTString(expr ast.Expr, variable string) string {
	if expr == nil {
		return ""
	}
	cleaned := normalizeDerivativeExprAST(cloneExprAST(expr))
	return strings.TrimSpace(formatExpr(cleaned))
}

// matchDerivativeWithCoeff checks if exprStr matches derivStr (possibly with a constant coefficient)
// Returns the coefficient as a string, or "" if no match
// Examples:
//   - derivStr="exp(x)", exprStr="exp(x)" → "1"
//   - derivStr="2*x^(2-1)", exprStr="x" → "1/2" (since D(x^2)=2x and we have x)
func matchDerivativeWithCoeff(exprStr, derivStr, variable string) string {
	exprStr = strings.TrimSpace(exprStr)
	derivStr = strings.TrimSpace(derivStr)

	// Normalize spacing for reciprocal checks
	exprStr = strings.ReplaceAll(exprStr, " ", "")
	derivStr = strings.ReplaceAll(derivStr, " ", "")

	// Direct match
	if exprStr == derivStr {
		return "1"
	}

	// Check for patterns like "2*x^(2-1)" which equals "2*x"
	// First, try to simplify derivStr if it contains "(n-1)" patterns
	simplifiedDeriv := simplifyPowerDerivative(derivStr, variable)

	if exprStr == simplifiedDeriv {
		return "1"
	}

	// Generic coefficient extraction (supports multi-digit constants).
	if coeff := matchLeadingNumericRatio(exprStr, simplifiedDeriv); coeff != "" {
		return coeff
	}
	if coeff := matchLeadingNumericRatio(exprStr, derivStr); coeff != "" {
		return coeff
	}

	// Reciprocal pattern: expr = 1/u, deriv = 1/(k*u) => coeff = k
	if kRat, ok := matchReciprocalScale(exprStr, derivStr); ok {
		return formatRational(kRat)
	}
	// Reciprocal pattern: expr = 1/(k*u), deriv = 1/u => coeff = 1/k
	if kRat, ok := matchReciprocalScale(derivStr, exprStr); ok {
		if kRat.Sign() != 0 {
			inv := new(big.Rat).Inv(kRat)
			return formatRational(inv)
		}
	}

	// Check if exprStr = exp(something) and derivStr = exprStr (for exp(x)*exp(x) type)
	if strings.HasPrefix(exprStr, "exp(") && derivStr == exprStr {
		return "1"
	}

	// Robust fallback: parse both expressions and compare multiplicative factors modulo ordering.
	// This fixes cases like:
	//   exprStr="exp(x)*exp(exp(x))" vs derivStr="exp(exp(x))*exp(x)".
	if exprAST, errs := parser.Parse(exprStr); len(errs) == 0 && exprAST != nil {
		if derivAST, errs2 := parser.Parse(derivStr); len(errs2) == 0 && derivAST != nil {
			if coeff, ok := matchDerivativeCoeffExpr(exprAST, derivAST); ok && coeff != nil && coeff.Sign() != 0 {
				return formatRational(coeff)
			}
		}
		if simplifiedDeriv != derivStr {
			if derivAST, errs2 := parser.Parse(simplifiedDeriv); len(errs2) == 0 && derivAST != nil {
				if coeff, ok := matchDerivativeCoeffExpr(exprAST, derivAST); ok && coeff != nil && coeff.Sign() != 0 {
					return formatRational(coeff)
				}
			}
		}
	}

	return ""
}

// matchReciprocalScale checks for expr = 1/u and deriv = 1/(k*u).
// Returns k when matched.
func matchReciprocalScale(exprStr, derivStr string) (*big.Rat, bool) {
	kStr, rest, ok := splitReciprocalScale(derivStr)
	if !ok {
		return nil, false
	}
	exprArg, ok := normalizeReciprocalArgument(exprStr)
	if !ok {
		return nil, false
	}
	exprArg = stripOuterParens(exprArg)
	rest = stripOuterParens(rest)
	if exprArg != rest {
		return nil, false
	}
	kRat, ok := numericConstantFromString(kStr)
	if !ok {
		return nil, false
	}
	return kRat, true
}

// splitReciprocalScale parses 1/(k*rest) returning k and rest.
func splitReciprocalScale(s string) (string, string, bool) {
	s = strings.TrimSpace(s)
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		return "", "", false
	}

	div, ok := parsed.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv {
		return "", "", false
	}
	leftRat, ok := asRat(div.Left)
	if !ok || leftRat == nil || leftRat.Cmp(big.NewRat(1, 1)) != 0 {
		return "", "", false
	}

	den := div.Right
	mul, ok := den.(*ast.BinaryExpr)
	if !ok || mul.Op != ast.BinaryMul {
		return "", "", false
	}

	var kRat *big.Rat
	var restExpr ast.Expr
	if k, ok := asRat(mul.Left); ok && k != nil {
		kRat = k
		restExpr = mul.Right
	} else if k, ok := asRat(mul.Right); ok && k != nil {
		kRat = k
		restExpr = mul.Left
	} else {
		return "", "", false
	}
	if kRat.Sign() == 0 || restExpr == nil {
		return "", "", false
	}

	return formatRational(kRat), strings.TrimSpace(formatExpr(restExpr)), true
}

// normalizeReciprocalArgument parses 1/(u) or 1/u and returns u.
func normalizeReciprocalArgument(s string) (string, bool) {
	s = strings.TrimSpace(s)
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	div, ok := parsed.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv {
		return "", false
	}
	leftRat, ok := asRat(div.Left)
	if !ok || leftRat == nil || leftRat.Cmp(big.NewRat(1, 1)) != 0 {
		return "", false
	}
	return strings.TrimSpace(formatExpr(div.Right)), true
}

// simplifyPowerDerivative simplifies patterns like "2*x^(2-1)" to "2*x"
func simplifyPowerDerivative(s, variable string) string {
	if s == "" {
		return s
	}

	// Reduce "(n-1)" exponent templates for any integer n.
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		if i+5 < len(s) && s[i] == '^' && s[i+1] == '(' {
			j := i + 2
			if j < len(s) && (s[j] == '-' || s[j] == '+') {
				j++
			}
			start := j
			for j < len(s) && s[j] >= '0' && s[j] <= '9' {
				j++
			}
			if start == j || j+2 >= len(s) || s[j] != '-' || s[j+1] != '1' || s[j+2] != ')' {
				b.WriteByte(s[i])
				continue
			}
			nVal, err := strconv.Atoi(s[start:j])
			if err != nil {
				b.WriteByte(s[i])
				continue
			}
			exp := nVal - 1
			switch exp {
			case 0:
				b.WriteString("^0")
			case 1:
				// x^1 -> x
			default:
				b.WriteString("^")
				b.WriteString(strconv.Itoa(exp))
			}
			i = j + 2
			continue
		}
		b.WriteByte(s[i])
	}
	out := b.String()

	// x^0 -> 1 (with variable token boundaries).
	if variable != "" {
		re := regexp.MustCompile(`\b` + regexp.QuoteMeta(variable) + `\^0\b`)
		out = re.ReplaceAllString(out, "1")
	}

	// Normalize trivial multiplicative identities introduced by x^0 -> 1.
	out = strings.ReplaceAll(out, "*1", "")
	out = strings.ReplaceAll(out, "1*", "")
	out = strings.TrimSpace(out)
	if out == "" {
		return "1"
	}
	return out
}
