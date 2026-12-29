package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// isRationalInOneExponential reports that expr is a rational function of t = exp(c*x) over the constants: the variable
// occurs only in exponentials with linear arguments whose slopes are rational multiples of one c. Its integral is the
// integral of a rational function of t, dx = dt/(c*t), and "rational functions always have elementary integrals"
// (Bronstein, Symbolic Integration I, Chapter 2, p.35). No Ei term occurs, and every candidate costs a verification that
// must fail: with three symbolic factors a+b*exp(x) the scale inference did not finish (Ferratica-w4gg4).
func isRationalInOneExponential(expr ast.Expr, variable string) bool {
	var slope *RationalFunc
	var rational func(e ast.Expr) bool
	rational = func(e ast.Expr) bool {
		if !exprDependsOnVariable(e, variable) {
			return true
		}
		if arg, ok := eiPhase3ExpArgument(e); ok {
			c, ok := linearSlope(arg, variable)
			if !ok {
				return false
			}
			if slope == nil {
				slope = c
			}
			return rationalFuncIsRationalConstant(c.Div(slope).Simplify())
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && rational(n.Expr)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
				return rational(n.Left) && rational(n.Right)
			case ast.BinaryPow:
				k, ok := evalNumericRationalConstant(n.Right)
				return ok && k != nil && k.IsInt() && rational(n.Left)
			}
		}
		return false
	}
	return rational(expr) && slope != nil
}

// linearSlope is c of an argument c*x+d, c != 0, with c and d rational functions of the parameters.
func linearSlope(arg ast.Expr, variable string) (*RationalFunc, bool) {
	r, ok := pwcRationalFunc(arg)
	if !ok {
		return nil, false
	}
	p, err := rationalToPolyOverFieldExact(r, variable)
	if err != nil || p.Degree() != 1 {
		return nil, false
	}
	return p.LeadingCoeff(), true
}

func tryIntegrateEiPhase3Direct(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if preferStructuredEiFallbackAfterExactCore(expr, variable) {
		return "", false
	}
	if !hasExplicitEiPhase3Trigger(expr, variable) {
		return "", false
	}
	if isRationalInOneExponential(expr, variable) {
		return "", false
	}
	// The direct Ei candidate generator is justified for hyperexponential or
	// logarithmic rational-pole shapes. If an algebraic radical is mixed with a
	// hyperbolic wrapper, the expression belongs to an algebraic extension over
	// the exponential field; speculative Ei candidates there are outside the
	// phase-3 theorem surface and can make verification dominate the exact route.
	if eiPhase3HasAlgebraicHyperbolicObstruction(expr) {
		return "", false
	}
	integrand := formatExpr(expr)
	normalized := normalizeForVerification(expr, variable)
	expArgs, bases := collectEiPhase3DirectIngredients(normalized, variable)
	// Ei candidates are only relevant when an exponential carrier is present.
	// Treating every reciprocal denominator as an Ei base sends ordinary
	// trig/radical rational integrals into expensive false-candidate verification.
	if len(expArgs) == 0 || len(bases) == 0 {
		return "", false
	}

	addCandidate := func(candidates *[]string, candidate string) {
		candidate = strings.TrimSpace(candidate)
		if candidate == "" {
			return
		}
		for _, existing := range *candidates {
			if existing == candidate {
				return
			}
		}
		*candidates = append(*candidates, candidate)
	}

	filter := newEiGuessFilter(normalized, variable)
	var candidates []string
	for _, base := range bases {
		u := formatEiPhase3Expr(base)
		if u == "" {
			continue
		}
		if !filter.expIsNew(base) {
			addCandidate(&candidates, "Ei("+u+")")
			addCandidate(&candidates, "Ei(-("+u+"))")
		}
		if filter.expIsNew(eiPhase3Reciprocal(base)) {
			continue
		}
		addCandidate(&candidates, "("+u+")*exp(1/("+u+"))-Ei(1/("+u+"))")
	}
	for _, vExpr := range expArgs {
		v := formatEiPhase3Expr(vExpr)
		if v == "" {
			continue
		}
		for _, base := range bases {
			u := formatEiPhase3Expr(base)
			if u == "" || filter.differenceVaries(vExpr, base) {
				continue
			}
			expShift := "exp(" + v + ")/exp(" + u + ")"
			addCandidate(&candidates, expShift+"*Ei("+u+")")
			addCandidate(&candidates, expShift+"*Ei(-("+u+"))")
			addCandidate(&candidates, expShift+"*Ei("+u+")-exp("+v+")/("+u+")")
			addCandidate(&candidates, "exp("+v+")*log("+u+")-"+expShift+"*Ei("+u+")")
		}
	}

	for _, candidate := range candidates {
		if formatted, ok := scaleAndVerifyEiPhase3Candidate(integrand, variable, candidate); ok {
			return formatted, true
		}
	}
	return "", false
}

func eiPhase3Reciprocal(e ast.Expr) ast.Expr {
	return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: integerAST(1), Right: cloneExprAST(e)}
}

func preferStructuredEiFallbackAfterExactCore(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return false
	}
	if sym, ok := bin.Right.(*ast.Symbol); !ok || sym == nil || sym.Name != variable {
		return false
	}
	call, ok := bin.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" || len(call.Args) != 1 {
		return false
	}
	return isSignedBareVariable(call.Args[0], variable)
}

func isSignedBareVariable(expr ast.Expr, variable string) bool {
	switch n := expr.(type) {
	case *ast.Symbol:
		return n != nil && n.Name == variable
	case *ast.UnaryExpr:
		return n != nil && n.Op == ast.UnaryMinus && isSignedBareVariable(n.Expr, variable)
	}
	return false
}

func eiPhase3HasAlgebraicHyperbolicObstruction(expr ast.Expr) bool {
	hasRadical := false
	hasHyperbolic := false
	var walk func(ast.Expr)
	walk = func(node ast.Expr) {
		if node == nil {
			return
		}
		switch n := node.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && !isIntegerLiteralAST(n.Right) {
				hasRadical = true
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			name := ""
			if n.Callee != nil {
				name = strings.ToLower(strings.TrimSpace(n.Callee.Name))
			}
			switch name {
			case "sqrt", "cbrt":
				hasRadical = true
			case "sinh", "cosh", "tanh", "sech", "csch", "coth":
				hasHyperbolic = true
			}
			for _, arg := range n.Args {
				walk(arg)
			}
		}
	}
	walk(expr)
	return hasRadical && hasHyperbolic
}

func collectEiPhase3DirectIngredients(expr ast.Expr, variable string) ([]ast.Expr, []ast.Expr) {
	var factors []ast.Expr
	collectMulReciprocalFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		factors = append(factors, expr)
	}

	expArgs := make([]ast.Expr, 0, 4)
	bases := make([]ast.Expr, 0, 8)
	seenExp := map[string]bool{}
	seenBase := map[string]bool{}
	addExp := func(e ast.Expr) {
		if e == nil || !exprDependsOnVariable(e, variable) {
			// exp of a variable-free argument is a constant factor, not a hyperexponential carrier:
			// no Ei term can arise from it, and every candidate built on it only costs a verification
			// that must fail. The builder spells the parameter e as e^k = exp(k), so a RATIONAL
			// image such as 1/((u^2-d)^5*e^3*(c*u^2+b*e-c*d)^2) used to qualify here and its false
			// candidates' verification swelled for minutes (Ferratica-egohk).
			return
		}
		key := ast.FormatS(e)
		if seenExp[key] {
			return
		}
		seenExp[key] = true
		expArgs = append(expArgs, e)
	}
	addBase := func(e ast.Expr) {
		if e == nil || !exprDependsOnVariable(e, variable) {
			return
		}
		key := ast.FormatS(e)
		if seenBase[key] {
			return
		}
		seenBase[key] = true
		bases = append(bases, e)
	}

	var visit func(ast.Expr)
	visit = func(node ast.Expr) {
		if node == nil {
			return
		}
		if arg, ok := eiPhase3ExpArgument(node); ok {
			addExp(arg)
			if den, ok := eiPhase3UnitReciprocalDenominator(arg); ok {
				addBase(den)
			}
		}
		if base, ok := eiPhase3ReciprocalBase(node); ok {
			addBase(base)
			addBase(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(base)})
		}
		if call, ok := node.(*ast.CallExpr); ok && isLogCall(call) && len(call.Args) == 1 {
			addBase(call.Args[0])
		}
		switch n := node.(type) {
		case *ast.UnaryExpr:
			visit(n.Expr)
		case *ast.BinaryExpr:
			visit(n.Left)
			visit(n.Right)
		case *ast.CallExpr:
			for _, arg := range n.Args {
				visit(arg)
			}
		}
	}
	for _, factor := range factors {
		visit(factor)
	}
	visit(expr)
	return expArgs, bases
}

func eiPhase3ExpArgument(expr ast.Expr) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	if div, ok := expr.(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv && isEiPhase3OneExpr(div.Left) {
		if arg, ok := eiPhase3ExpArgument(div.Right); ok {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: arg}, true
		}
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		if strings.EqualFold(strings.TrimSpace(call.Callee.Name), "exp") {
			return call.Args[0], true
		}
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && isEulerSymbolExpr(pow.Left) {
		return pow.Right, true
	}
	return nil, false
}

func eiPhase3ReciprocalBase(expr ast.Expr) (ast.Expr, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv || !isEiPhase3OneExpr(div.Left) {
		return nil, false
	}
	if isEiPhase3ExponentialCarrier(div.Right) {
		return nil, false
	}
	if pow, ok := div.Right.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		if isEiPhase3ExponentialCarrier(pow.Left) {
			return nil, false
		}
		if n, ok := integerLiteralValue(pow.Right); ok && n > 0 {
			return pow.Left, true
		}
	}
	return div.Right, true
}

func isEiPhase3ExponentialCarrier(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	if _, ok := eiPhase3ExpArgument(expr); ok {
		return true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		return isEiPhase3ExponentialCarrier(pow.Left)
	}
	return false
}

func eiPhase3UnitReciprocalDenominator(expr ast.Expr) (ast.Expr, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv || !isEiPhase3OneExpr(div.Left) {
		return nil, false
	}
	return div.Right, true
}

func isEiPhase3OneExpr(expr ast.Expr) bool {
	n, ok := expr.(*ast.NumberLiteral)
	return ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(1, 1)) == 0
}

func formatEiPhase3Expr(expr ast.Expr) string {
	if expr == nil {
		return ""
	}
	return strings.TrimSpace(formatExpr(expr))
}

func scaleAndVerifyEiPhase3Candidate(integrand, variable, core string) (string, bool) {
	core = strings.TrimSpace(core)
	if core == "" {
		return "", false
	}

	if formatted, ok := verifyEiPhase3RawCandidate(integrand, variable, core); ok {
		return formatted, true
	}

	if !shouldInferEiPhase3ConstantScale(integrand, core) {
		return "", false
	}

	if scale, field, ok := inferSiCiPhase5ConstantScale(integrand, variable, core); ok && scale != nil && !scale.IsZero() && field != nil {
		scaled := formatSpecialTermWithScale("("+core+")", formatPhase5ConstantScale(scale, field))
		if formatted, ok := verifyEiPhase3RawCandidate(integrand, variable, scaled); ok {
			return formatted, true
		}
	}
	return "", false
}

func verifyEiPhase3RawCandidate(integrand, variable, raw string) (string, bool) {
	formatted := FinalizeOutput(raw, OutputFinalizeOptions{
		Variable:                      variable,
		ApplyLegacyTrigSimplification: true,
	})
	if formatted == "" || formatted == "0" || formatted == "Non-elementary integral" {
		return "", false
	}
	if containsExposedInternalVar(formatted, variable) || containsEiPhase3ExposedInternalConstant(formatted) {
		return "", false
	}
	// A confirmed numeric Mismatch refutes the candidate before the symbolic differentiation is
	// asked. The candidates of this route are speculative, and VerifyByDifferentiation builds a
	// differential field over every parameter of the integrand for each of them: on
	// x*log((a+b*x)^p*(c+d*x)^q) (RUBI 3.2.3, batch 09) the first candidate alone sat in a
	// multivariate gcd over Q(a,b,c,d,p,q) for minutes, for an answer that is wrong at every sample
	// point. The sweep is the both-sign complex check of verifyRenderedAnswerNumeric; only a
	// Mismatch (a disagreement confirmed at 256 bits) decides anything here, and a Match or a
	// Decline leaves the acceptance exactly where it was, with the symbolic record.
	if verifyRenderedAnswerNumeric(integrand, formatted, variable) == renderedMismatch {
		return "", false
	}
	// The rendered sweep cannot evaluate Ei and declines every candidate of this route; the
	// branch-aware complex-AD check can (special_function_cdeval.go), and its REFUTATION is the
	// same confirmed disagreement. A refutation declines; a certificate for a pair with more
	// parameters than the value tables hold (hypergeometricVerifyParamSetsWide) is the acceptance
	// evidence by itself, as for the reviewed theorem routes, because the exact differentiation below
	// builds a differential field over every parameter and allocated 1.2 TB on the thirteen-parameter
	// candidate for log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/(x*log(i*(j*(h*x)^t)^u)) (RUBI 3.2.2), where the
	// certificate was skipped and nothing stood before the builder. Otherwise the exact record decides.
	v := verifyHypergeometricAnswerByComplexAD(integrand, formatted, variable)
	if v != nil && v.Refuted() {
		return "", false
	}
	if v != nil && v.Certifies() {
		if names, _, ok := hypergeometricFreeParams(variable, mustParseOrNil(integrand), mustParseOrNil(formatted)); ok && len(names) > len(hypergeometricVerifyParamSetsWide[0]) {
			return formatted, true
		}
	}
	// Requires a non-skipped record. This read .Skipped directly, which missed the dependent-trig
	// skip (VerifyByDifferentiation set only the Details text, Ferratica-m3xp8); the typed
	// verdict now sees it.
	ver := VerifyByDifferentiation(integrand, formatted, variable)
	if ver.AcceptsUnskipped() {
		return formatted, true
	}
	return "", false
}

// hasExplicitEiPhase3Trigger reports an explicit exponential carrier exp(v) / E^v with v DEPENDING on
// the variable, or a log call. An exponential of a variable-free argument is a constant factor, not a
// hyperexponential carrier (the same rule as collectEiPhase3DirectIngredients' addExp). It matters for
// a parameter named e: the builder reads e^2 as exp(2), so a RUBI row such as
// (d+e*x)^(-5-2*p)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^p passed this gate on its a*e^2 term alone, and the
// speculative Ei candidates built from its symbolic powers (exp(p*log(...))) then spent 200-260 s in
// exact-differentiation verification for an integrand with no exponential or logarithm in it.
func hasExplicitEiPhase3Trigger(expr ast.Expr, variable string) bool {
	if expr == nil {
		return false
	}
	if arg, ok := eiPhase3ExpArgument(expr); ok && exprDependsOnVariable(arg, variable) {
		return true
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && isLogCall(call) && len(call.Args) == 1 {
		return true
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return hasExplicitEiPhase3Trigger(n.Expr, variable)
	case *ast.BinaryExpr:
		return hasExplicitEiPhase3Trigger(n.Left, variable) || hasExplicitEiPhase3Trigger(n.Right, variable)
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if hasExplicitEiPhase3Trigger(arg, variable) {
				return true
			}
		}
	}
	return false
}

func shouldInferEiPhase3ConstantScale(integrand, core string) bool {
	if containsEiPhase3ScaleObstruction(integrand) || containsEiPhase3ScaleObstruction(core) {
		return false
	}
	return true
}

func containsEiPhase3ScaleObstruction(expr string) bool {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return true
	}
	return eiPhase3ExprHasScaleObstruction(parsed)
}

func eiPhase3ExprHasScaleObstruction(expr ast.Expr) bool {
	switch n := expr.(type) {
	case nil:
		return false
	case *ast.UnaryExpr:
		return eiPhase3ExprHasScaleObstruction(n.Expr)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !isIntegerLiteralAST(n.Right) {
			return true
		}
		return eiPhase3ExprHasScaleObstruction(n.Left) || eiPhase3ExprHasScaleObstruction(n.Right)
	case *ast.CallExpr:
		name := ""
		if n.Callee != nil {
			name = strings.ToLower(strings.TrimSpace(n.Callee.Name))
		}
		switch name {
		case "sqrt", "sin", "cos", "tan", "sec", "csc", "cot",
			"arcsin", "asin", "arccos", "acos", "arctan", "atan",
			"sinh", "cosh", "tanh", "sech", "csch", "coth",
			"arcsinh", "asinh", "arccosh", "acosh", "arctanh", "atanh":
			return true
		}
		for _, arg := range n.Args {
			if eiPhase3ExprHasScaleObstruction(arg) {
				return true
			}
		}
	}
	return false
}

func isIntegerLiteralAST(expr ast.Expr) bool {
	n, ok := expr.(*ast.NumberLiteral)
	return ok && n != nil && n.Value != nil && n.Value.IsInt()
}

func containsEiPhase3ExposedInternalConstant(output string) bool {
	return strings.Contains(output, "cexp")
}
