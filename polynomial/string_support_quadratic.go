package polynomial

import (
	"ferratica/ast"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

func matchOnePlusSquareArg(expr ast.Expr) (ast.Expr, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryAdd {
		return nil, false
	}
	if isExprOne(binExpr.Left) {
		return extractSquareBase(binExpr.Right)
	}
	if isExprOne(binExpr.Right) {
		return extractSquareBase(binExpr.Left)
	}
	return nil, false
}

func matchOneMinusSquareArg(expr ast.Expr) (ast.Expr, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinarySub {
		return nil, false
	}
	if !isExprOne(binExpr.Left) {
		return nil, false
	}
	return extractSquareBase(binExpr.Right)
}

// matchOnePlusSquareArgWithFactor matches denominator shapes:
//
//	1 + g(x)^2
//	h(x) * (1 + g(x)^2)
//
// and returns (g, h) where h is nil for the direct case.
func matchOnePlusSquareArgWithFactor(expr ast.Expr) (inner ast.Expr, factor ast.Expr, ok bool) {
	if g, matched := matchOnePlusSquareArg(expr); matched {
		return g, nil, true
	}
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryMul {
		return nil, nil, false
	}
	if g, matched := matchOnePlusSquareArg(binExpr.Left); matched {
		return g, binExpr.Right, true
	}
	if g, matched := matchOnePlusSquareArg(binExpr.Right); matched {
		return g, binExpr.Left, true
	}
	return nil, nil, false
}

// matchOneMinusSquareArgWithFactor matches denominator shapes:
//
//	1 - g(x)^2
//	h(x) * (1 - g(x)^2)
//
// and returns (g, h) where h is nil for the direct case.
func matchOneMinusSquareArgWithFactor(expr ast.Expr) (inner ast.Expr, factor ast.Expr, ok bool) {
	if g, matched := matchOneMinusSquareArg(expr); matched {
		return g, nil, true
	}
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryMul {
		return nil, nil, false
	}
	if g, matched := matchOneMinusSquareArg(binExpr.Left); matched {
		return g, binExpr.Right, true
	}
	if g, matched := matchOneMinusSquareArg(binExpr.Right); matched {
		return g, binExpr.Left, true
	}
	return nil, nil, false
}

func extractSquareBase(expr ast.Expr) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return nil, false
	}

	expLit, ok := pow.Right.(*ast.NumberLiteral)
	if !ok || expLit.Value == nil || !expLit.Value.IsInt() {
		return nil, false
	}

	expInt := new(big.Int).Set(expLit.Value.Num())
	if expInt.Sign() <= 0 || expInt.Bit(0) != 0 {
		return nil, false
	}

	half := new(big.Int).Rsh(expInt, 1)
	if half.Cmp(big.NewInt(1)) == 0 {
		return pow.Left, true
	}

	halfRat := new(big.Rat).SetInt(half)
	return ast.NewPower(pow.Left, ast.NewNumberLiteral(halfRat)), true
}

// tryIntegrateInvVarSqrtSymbolicQuadratic handles the generic parametric family
//
//	∫ K/(x*sqrt(A*x^2+B*x+C)) dx
//
// where A, B, C, K are independent of x and C is generically nonzero. With
// u = 1/x the integral becomes
//
//	-K ∫ du/sqrt(C*u^2+B*u+A),
//
// and the standard quadratic-radical primitive gives
//
//	-K/sqrt(C) * log((2*sqrt(C)*sqrt(A*x^2+B*x+C)+B*x+2*C)/x).
//
// This is a theorem-level pre-exact handler over the exact coefficient field.
// It intentionally covers both symbolic and rational A,B,C: the same field
// identity applies in either case, and routing numeric inputs through a
// separate Euler chart made correctness depend unnecessarily on presentation
// and pole-shape heuristics.
//
// The primitive is valid only where its logarithm's argument g is nonzero. With
// y = sqrt(A*x^2+B*x+C) and gbar = (-2*sqrt(C)*y+B*x+2*C)/x, g*gbar = (B^2-4*A*C)/x^2,
// so the route requires the discriminant to be PROVED nonzero in the coefficient field
// (Ferratica-tgqac). When it vanishes, the radicand is C*(x-r)^2, y/(x-r) is a
// constant whose square is C, and K(x)[y]/(y^2-R) has the two components
// y = +-sqrt(C)*(x-r) (Schultz, Lemma 7.4, p.28). g is identically zero on one of them,
// while an integral must hold on every component (Schultz §7.2, pp.28-29); on the real
// line that is every x on one side of r. 1/(x*sqrt(-4+12*x-9*x^2)) shipped log(0) for
// every x > 2/3. The route declines, and the general path integrates per component.
func tryIntegrateInvVarSqrtSymbolicQuadratic(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}
	if containsVariable(binExpr.Left, variable) {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(binExpr.Right, &factors)
	foundVar := false
	var sqrtArg ast.Expr
	var denomIndependent ast.Expr

	for _, f := range factors {
		sign := 1
		core := f
		if unary, ok := core.(*ast.UnaryExpr); ok && unary.Op == ast.UnaryMinus {
			sign = -1
			core = unary.Expr
		}
		if sym, ok := core.(*ast.Symbol); ok && sym.Name == variable {
			if foundVar {
				return "", false
			}
			foundVar = true
			if sign < 0 {
				denomIndependent = mulExpr(denomIndependent, ast.NewNumberLiteral(big.NewRat(-1, 1)))
			}
			continue
		}
		if call, ok := core.(*ast.CallExpr); ok && call.Callee != nil && strings.ToLower(call.Callee.Name) == "sqrt" && len(call.Args) == 1 {
			if sqrtArg != nil || sign < 0 {
				return "", false
			}
			sqrtArg = call.Args[0]
			continue
		}
		if containsVariable(core, variable) {
			return "", false
		}
		if sign < 0 {
			core = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), core)
		}
		denomIndependent = mulExpr(denomIndependent, core)
	}
	if !foundVar || sqrtArg == nil {
		return "", false
	}

	aCoeff, bCoeff, cCoeff, ok := symbolicQuadraticCoefficients(sqrtArg, variable)
	if !ok || aCoeff == nil || cCoeff == nil || isExprSyntacticZero(aCoeff) || isExprSyntacticZero(cCoeff) {
		return "", false
	}
	if bCoeff == nil {
		bCoeff = ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	// The primitive needs B^2 - 4*A*C != 0 (Ferratica-tgqac): see the doc comment.
	discriminant := ast.NewSub(
		ast.NewPower(bCoeff, ast.NewNumberLiteral(big.NewRat(2, 1))),
		ast.NewMul(ast.NewNumberLiteral(big.NewRat(4, 1)), ast.NewMul(aCoeff, cCoeff)),
	)
	if !isExprNonzeroInCoefficientField(discriminant) {
		return "", false
	}
	numStr := formatExpr(binExpr.Left)
	if numStr == "" {
		return "", false
	}
	coeffStr := numStr
	if denomIndependent != nil && !isExprOne(denomIndependent) {
		denomStr := formatExpr(denomIndependent)
		if denomStr == "" {
			return "", false
		}
		coeffStr = "(" + coeffStr + ")/(" + denomStr + ")"
	}

	qStr := formatExpr(sqrtArg)
	bStr := formatExpr(bCoeff)
	cStr := formatExpr(cCoeff)
	if qStr == "" || bStr == "" || cStr == "" {
		return "", false
	}
	logArg := "(2*sqrt(" + cStr + ")*sqrt(" + qStr + ") + (" + bStr + ")*" + variable + " + 2*(" + cStr + "))/" + variable
	base := "-log(" + logArg + ")/sqrt(" + cStr + ")"
	if coeffStr == "1" {
		return base, true
	}
	if coeffStr == "-1" {
		return strings.TrimPrefix(base, "-"), true
	}
	return "(" + coeffStr + ")*(" + base + ")", true
}

func symbolicQuadraticCoefficients(expr ast.Expr, variable string) (ast.Expr, ast.Expr, ast.Expr, bool) {
	var terms []ast.Expr
	collectAddTermsRec(expr, &terms, false)
	var coeffs [3]ast.Expr
	for _, term := range terms {
		deg, coeff, ok := splitMonomialByVariable(term, variable)
		if !ok || deg < 0 || deg > 2 || coeff == nil {
			return nil, nil, nil, false
		}
		coeffs[deg] = addExpr(coeffs[deg], coeff)
	}
	for i := range coeffs {
		if coeffs[i] != nil {
			coeffs[i] = rewriteNeutralElements(coeffs[i])
		}
	}
	return coeffs[2], coeffs[1], coeffs[0], true
}

func splitMonomialByVariable(term ast.Expr, variable string) (int, ast.Expr, bool) {
	if term == nil {
		return 0, nil, false
	}
	sign := 1
	if unary, ok := term.(*ast.UnaryExpr); ok && unary.Op == ast.UnaryMinus {
		sign = -1
		term = unary.Expr
	}
	var factors []ast.Expr
	collectMulFactorsSimple(term, &factors)
	degree := 0
	var coeff ast.Expr
	for _, f := range factors {
		fDeg, ok := variablePowerFactorDegree(f, variable)
		if ok {
			degree += fDeg
			continue
		}
		if containsVariable(f, variable) {
			return 0, nil, false
		}
		coeff = mulExpr(coeff, f)
	}
	if coeff == nil {
		coeff = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if sign < 0 {
		coeff = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), coeff)
	}
	return degree, rewriteNeutralElements(coeff), true
}

func variablePowerFactorDegree(expr ast.Expr, variable string) (int, bool) {
	if sym, ok := expr.(*ast.Symbol); ok && sym.Name == variable {
		return 1, true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return 0, false
	}
	if sym, ok := pow.Left.(*ast.Symbol); !ok || sym.Name != variable {
		return 0, false
	}
	expLit, ok := pow.Right.(*ast.NumberLiteral)
	if !ok || expLit.Value == nil || !expLit.Value.IsInt() {
		return 0, false
	}
	n := expLit.Value.Num()
	if n == nil || !n.IsInt64() {
		return 0, false
	}
	deg := n.Int64()
	if deg < 0 || deg > 2 {
		return 0, false
	}
	return int(deg), true
}

// isExprSyntacticZero reports whether a coefficient expression (free of the integration variable)
// is zero: syntactically, as an exact rational number, or as an element of the coefficient field
// Q(params)(atoms) after exact normalization. The callers divide by, or take the square root of,
// the coefficient, so a zero that is only hidden by presentation must be recognized:
// 1/(x*sqrt(2+2*a-2*(1+a)+b*x^2+c*x^4)) has the constant term 2+2*a-2*(1+a) = 0, and the
// inverse-x quadratic-radical route shipped -log(...)/sqrt(0) for it (Ferratica-g85c4).
// An expression the builder cannot normalize is reported as not (known to be) zero.
func isExprSyntacticZero(expr ast.Expr) bool {
	if expr == nil {
		return true
	}
	if expr.IsZero() {
		return true
	}
	if rat, ok := extractNumericConstant(expr); ok {
		return rat.Sign() == 0
	}
	return isExprZeroInCoefficientField(expr)
}

// isExprZeroInCoefficientField normalizes expr with a fresh FieldBuilder (every symbol a
// parameter, every call an exact tower generator) and reports whether it is the zero element.
func isExprZeroInCoefficientField(expr ast.Expr) bool {
	if expr == nil {
		return true
	}
	fb := NewFieldBuilder("__zero_probe_var")
	rf, err := fb.BuildNormalized(expr)
	if err != nil || rf == nil {
		return false
	}
	return rf.IsZero()
}

// isExprNonzeroInCoefficientField is the positive counterpart of isExprZeroInCoefficientField:
// it reports whether expr is PROVED to be a nonzero element of the coefficient field. An
// expression the builder cannot normalize is not known to be nonzero, so it reports false.
func isExprNonzeroInCoefficientField(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	if rat, ok := extractNumericConstant(expr); ok {
		return rat.Sign() != 0
	}
	fb := NewFieldBuilder("__zero_probe_var")
	rf, err := fb.BuildNormalized(expr)
	return err == nil && rf != nil && !rf.IsZero()
}

// tryIntegrateInvXSqrtPosQuadratic handles 1/(x*sqrt(x²-c)) patterns.
// ∫ 1/(x*sqrt(x²-c)) dx = -arctan(1/sqrt(x²-c)) for c > 0
// If c < 0, this reduces to 1/(x*sqrt(x²+|c|)) which is handled elsewhere.
func tryIntegrateInvXSqrtPosQuadratic(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}

	numRat, ok := extractNumericConstant(binExpr.Left)
	if !ok {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(binExpr.Right, &factors)

	foundVar := false
	var sqrtArg ast.Expr
	denomConst := big.NewRat(1, 1)

	for _, f := range factors {
		if rat, ok := extractNumericConstant(f); ok {
			denomConst.Mul(denomConst, rat)
			continue
		}
		switch e := f.(type) {
		case *ast.Symbol:
			if e.Name != variable {
				return "", false
			}
			foundVar = true
		case *ast.CallExpr:
			if e.Callee == nil || strings.ToLower(e.Callee.Name) != "sqrt" || len(e.Args) != 1 {
				return "", false
			}
			if sqrtArg != nil {
				return "", false
			}
			sqrtArg = e.Args[0]
		default:
			return "", false
		}
	}

	if !foundVar || sqrtArg == nil || denomConst.Sign() == 0 {
		return "", false
	}

	c, ok := matchXSquaredPlusConst(sqrtArg, variable)
	if !ok {
		return "", false
	}

	if c.Sign() >= 0 {
		return "", false
	}

	cAbs := new(big.Rat).Neg(c)
	sqrtArgStr := variable + "^2 - " + formatRational(cAbs)
	sqrtTerm := "sqrt(" + sqrtArgStr + ")"
	sqrtCStr := ""
	if sqrtCRat := tryRatSqrt(cAbs); sqrtCRat != nil {
		sqrtCStr = formatRational(sqrtCRat)
	} else {
		sqrtCStr = formatSqrtRat(cAbs)
	}
	if sqrtCStr == "" {
		return "", false
	}
	inner := "1/" + sqrtTerm
	if sqrtCStr != "1" {
		inner = sqrtCStr + "/" + sqrtTerm
	}

	coeffRat := new(big.Rat).Set(numRat)
	coeffRat.Quo(coeffRat, denomConst)
	coeffRat.Neg(coeffRat)

	if sqrtCStr == "1" {
		coeffStr := formatRational(coeffRat)
		if coeffStr == "-1" || coeffStr == "-1/1" {
			return "-arctan(" + inner + ")", true
		}
		if coeffStr == "1" || coeffStr == "1/1" {
			return "arctan(" + inner + ")", true
		}
		if needsParens(coeffStr) {
			coeffStr = "(" + coeffStr + ")"
		}
		return coeffStr + "*arctan(" + inner + ")", true
	}

	coeffStr := "(" + formatRational(coeffRat) + "/" + sqrtCStr + ")"
	return coeffStr + "*arctan(" + inner + ")", true
}

// tryIntegrateReciprocalSqrtSymbolicSquareDifference handles
// c/sqrt(u^2-x^2), where u is independent of x but not purely numeric.
// We use the exact antiderivative arctan(x/sqrt(u^2-x^2)), whose derivative
// is 1/sqrt(u^2-x^2) without any sqrt(u^2)=u sign assumptions.
func tryIntegrateReciprocalSqrtSymbolicSquareDifference(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}
	if exprDependsOnVariable(binExpr.Left, variable) {
		return "", false
	}

	sqrtCall, ok := isSqrtCall(binExpr.Right)
	if !ok || sqrtCall == nil || len(sqrtCall.Args) != 1 {
		return "", false
	}

	_, radicandStr, ok := matchIndependentSquareMinusXSquared(sqrtCall.Args[0], variable)
	if !ok {
		return "", false
	}

	coeffStr := formatIndependentExprString(binExpr.Left)
	baseTerm := "arctan(" + variable + "/sqrt(" + radicandStr + "))"
	if coeffStr == "1" {
		return baseTerm, true
	}
	return "(" + coeffStr + ")*(" + baseTerm + ")", true
}

func tryIntegrateParametricQuadraticRadicalRubi(expr ast.Expr, variable string) (string, bool) {
	if base, ok := matchSqrtParamPlusXOverParamMinusX(expr, variable); ok {
		radicand := "((" + base + "+" + variable + ")/(" + base + "-" + variable + "))"
		result := "2*(" + base + ")*arctan(sqrt(" + radicand + ")) - (" + base + "-" + variable + ")*sqrt(" + radicand + ")"
		return result, true
	}

	if sqrtCall, ok := isSqrtCall(expr); ok && sqrtCall != nil && len(sqrtCall.Args) == 1 {
		if radicand, lower, upper, ok := matchIntervalQuadraticRadicand(sqrtCall.Args[0], variable); ok {
			arg := intervalQuadraticArctanArg(lower, upper, radicand, variable)
			mid := intervalQuadraticMid(lower, upper, variable)
			diffSq := "((" + lower + ")-(" + upper + "))^2"
			result := "(-1/8)*" + diffSq + "*arctan(" + arg + ") - (1/4)*(" + mid + ")*sqrt(" + radicand + ")"
			return result, true
		}
	}

	if radicand, lower, upper, ok := matchIntervalQuadraticRadicand(expr, variable); ok {
		arg := intervalQuadraticArctanArg(lower, upper, radicand, variable)
		mid := intervalQuadraticMid(lower, upper, variable)
		diffSq := "((" + lower + ")-(" + upper + "))^2"
		result := "(-1/8)*" + diffSq + "*arctan(" + arg + ") - (1/4)*(" + mid + ")*sqrt(" + radicand + ")"
		return result, true
	}

	if div, ok := expr.(*ast.BinaryExpr); ok && div != nil && div.Op == ast.BinaryDiv && isOneNumberLiteral(div.Left) {
		if sqrtCall, ok := isSqrtCall(div.Right); ok && sqrtCall != nil && len(sqrtCall.Args) == 1 {
			if radicand, lower, upper, ok := matchIntervalQuadraticRadicand(sqrtCall.Args[0], variable); ok {
				return "-arctan(" + intervalQuadraticArctanArg(lower, upper, radicand, variable) + ")", true
			}
		}
	}

	return "", false
}

func matchSqrtParamPlusXOverParamMinusX(expr ast.Expr, variable string) (string, bool) {
	arg, ok := sqrtLikeArgument(expr)
	if !ok {
		return "", false
	}
	div, ok := arg.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", false
	}
	p1, ok := matchParamPlusX(div.Left, variable)
	if !ok {
		return "", false
	}
	p2, ok := matchParamMinusX(div.Right, variable)
	if !ok || p1 != p2 {
		return "", false
	}
	return p1, true
}

func matchIntervalQuadraticRadicand(expr ast.Expr, variable string) (radicand, lower, upper string, ok bool) {
	mul, ok := expr.(*ast.BinaryExpr)
	if !ok || mul == nil || mul.Op != ast.BinaryMul {
		return "", "", "", false
	}
	if upper, ok = matchParamMinusX(mul.Left, variable); ok {
		if lower, ok = matchXMinusParam(mul.Right, variable); ok {
			return intervalQuadraticRadicand(lower, upper, variable), lower, upper, true
		}
	}
	if upper, ok = matchParamMinusX(mul.Right, variable); ok {
		if lower, ok = matchXMinusParam(mul.Left, variable); ok {
			return intervalQuadraticRadicand(lower, upper, variable), lower, upper, true
		}
	}
	return "", "", "", false
}

func sqrtLikeArgument(expr ast.Expr) (ast.Expr, bool) {
	if call, ok := isSqrtCall(expr); ok && call != nil && len(call.Args) == 1 {
		return call.Args[0], true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	exp, ok := evalNumericRationalConstant(pow.Right)
	if !ok || exp == nil || exp.Cmp(big.NewRat(1, 2)) != 0 {
		return nil, false
	}
	return pow.Left, true
}

func matchParamPlusX(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return "", false
	}
	if isSymbolName(bin.Left, variable) && !exprDependsOnVariable(bin.Right, variable) {
		return formatIndependentExprString(bin.Right), true
	}
	if isSymbolName(bin.Right, variable) && !exprDependsOnVariable(bin.Left, variable) {
		return formatIndependentExprString(bin.Left), true
	}
	return "", false
}

func matchParamMinusX(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinarySub {
		return "", false
	}
	if !exprDependsOnVariable(bin.Left, variable) && isSymbolName(bin.Right, variable) {
		return formatIndependentExprString(bin.Left), true
	}
	return "", false
}

func matchXMinusParam(expr ast.Expr, variable string) (string, bool) {
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil {
		if bin.Op == ast.BinarySub && isSymbolName(bin.Left, variable) && !exprDependsOnVariable(bin.Right, variable) {
			return formatIndependentExprString(bin.Right), true
		}
		if bin.Op == ast.BinaryAdd {
			if isSymbolName(bin.Left, variable) {
				if p, ok := matchNegatedIndependent(bin.Right, variable); ok {
					return p, true
				}
			}
			if isSymbolName(bin.Right, variable) {
				if p, ok := matchNegatedIndependent(bin.Left, variable); ok {
					return p, true
				}
			}
		}
	}
	return "", false
}

func matchNegatedIndependent(expr ast.Expr, variable string) (string, bool) {
	un, ok := expr.(*ast.UnaryExpr)
	if !ok || un == nil || un.Op != ast.UnaryMinus || exprDependsOnVariable(un.Expr, variable) {
		return "", false
	}
	return formatIndependentExprString(un.Expr), true
}

func isSymbolName(expr ast.Expr, name string) bool {
	sym, ok := expr.(*ast.Symbol)
	return ok && sym != nil && sym.Name == name
}

func isOneNumberLiteral(expr ast.Expr) bool {
	lit, ok := expr.(*ast.NumberLiteral)
	return ok && lit != nil && lit.Value != nil && lit.Value.Cmp(big.NewRat(1, 1)) == 0
}

func intervalQuadraticRadicand(lower, upper, variable string) string {
	return "-(" + lower + ")*(" + upper + ")+((" + lower + ")+(" + upper + "))*" + variable + "-" + variable + "^2"
}

func intervalQuadraticMid(lower, upper, variable string) string {
	return "(" + lower + ")+(" + upper + ")-2*" + variable
}

func intervalQuadraticArctanArg(lower, upper, radicand, variable string) string {
	return "(" + intervalQuadraticMid(lower, upper, variable) + ")/(2*sqrt(" + radicand + "))"
}

// tryIntegrateSqrtQuadraticGeneral handles 1/sqrt(x²+bx+c) by completing the square.
// Uses arcsinh or log form depending on the discriminant.
func tryIntegrateSqrtQuadraticGeneral(expr ast.Expr, variable string) (string, bool) {
	numConst, aCoeff, bCoeff, cCoeff, ok := matchInvSqrtQuadraticGeneral(expr, variable)
	if !ok || aCoeff.Sign() == 0 {
		return "", false
	}

	// Complete the square: ax² + bx + c = a(x + b/(2a))² + (c - b²/(4a))
	// Let u = x + b/(2a), then du = dx
	// 1/sqrt(a*u² + k) where k = c - b²/(4a)

	twoA := new(big.Rat).Mul(big.NewRat(2, 1), aCoeff)
	shift := new(big.Rat).Quo(bCoeff, twoA) // b/(2a)

	bSquared := new(big.Rat).Mul(bCoeff, bCoeff)
	fourA := new(big.Rat).Mul(big.NewRat(4, 1), aCoeff)
	k := new(big.Rat).Sub(cCoeff, new(big.Rat).Quo(bSquared, fourA)) // c - b²/(4a)

	if k.Sign() == 0 {
		// Degenerate case: sqrt(a*(x+d)²) = |x+d|*sqrt(a)
		return "", false
	}

	// For a > 0 and k > 0: 1/sqrt(a)*arcsinh((x+d)*sqrt(a/k))
	// = 1/sqrt(a)*log((x+d)*sqrt(a/k) + sqrt((x+d)²*a/k + 1))
	// = 1/sqrt(a)*log(sqrt(a)*(x+d) + sqrt(a*(x+d)² + k)) - 1/sqrt(a)*log(sqrt(k))
	// = 1/sqrt(a)*log(sqrt(a)*(x+d) + sqrt(ax² + bx + c))

	if aCoeff.Sign() > 0 {
		sqrtAStr := formatSqrtRat(aCoeff)
		if sqrtAStr == "" {
			return "", false
		}

		shiftedVar := variable
		if shift.Sign() != 0 {
			shiftStr := formatRational(shift)
			if shift.Sign() > 0 {
				shiftedVar = variable + " + " + shiftStr
			} else {
				shiftedVar = variable + " - " + formatRational(new(big.Rat).Neg(shift))
			}
		}

		if k.Sign() > 0 && shift.Sign() == 0 {
			sqrtKStr := formatSqrtRat(k)
			if sqrtKStr == "" {
				return "", false
			}
			arg := shiftedVar
			if sqrtKStr == "1" {
				if sqrtAStr != "1" {
					arg = sqrtAStr + "*(" + shiftedVar + ")"
				}
			} else if sqrtAStr == "1" {
				arg = formatInverseFunctionQuotientArg(shiftedVar, sqrtKStr)
			} else {
				arg = formatInverseFunctionQuotientArg(sqrtAStr+"*("+shiftedVar+")", sqrtKStr)
			}

			if sqrtAStr == "1" {
				if numConst.Cmp(big.NewRat(1, 1)) == 0 {
					return "arcsinh(" + arg + ")", true
				}
				return formatRational(numConst) + "*arcsinh(" + arg + ")", true
			}
			if numConst.Cmp(big.NewRat(1, 1)) == 0 {
				return "(1/" + sqrtAStr + ")*arcsinh(" + arg + ")", true
			}
			return "(" + formatRational(numConst) + "/" + sqrtAStr + ")*arcsinh(" + arg + ")", true
		}

		// Build the quadratic expression string
		quadStr := buildQuadraticString(aCoeff, bCoeff, cCoeff, variable)
		sqrtQuad := "sqrt(" + quadStr + ")"

		// log argument: sqrt(a)*(x+d) + sqrt(ax²+bx+c)
		var logArg string
		if sqrtAStr == "1" {
			// a = 1, so sqrt(1)*(x+d) = (x+d)
			logArg = "(" + shiftedVar + ") + " + sqrtQuad
		} else {
			logArg = sqrtAStr + "*(" + shiftedVar + ") + " + sqrtQuad
		}

		// Coefficient: numConst / sqrt(a)
		if sqrtAStr == "1" && numConst.Cmp(big.NewRat(1, 1)) == 0 {
			// 1/1 = 1, just return log
			return "log(" + logArg + ")", true
		}
		if sqrtAStr == "1" {
			// 1/1 * numConst = numConst
			return formatRational(numConst) + "*log(" + logArg + ")", true
		}
		if numConst.Cmp(big.NewRat(1, 1)) == 0 {
			return "(1/" + sqrtAStr + ")*log(" + logArg + ")", true
		}
		return "(" + formatRational(numConst) + "/" + sqrtAStr + ")*log(" + logArg + ")", true
	}

	// For a < 0 and k > 0: (1/sqrt(-a))*arcsin((x+d)*sqrt(-a)/sqrt(k))
	// since ax^2+bx+c = -A*(x+d)^2 + k with A=-a>0 after completing the square.
	if k.Sign() > 0 {
		A := new(big.Rat).Neg(aCoeff) // -a > 0
		sqrtAStr := formatSqrtRat(A)
		sqrtKStr := formatSqrtRat(k)
		if sqrtAStr == "" || sqrtKStr == "" {
			return "", false
		}

		shiftedVar := variable
		if shift.Sign() != 0 {
			shiftStr := formatRational(shift)
			if shift.Sign() > 0 {
				shiftedVar = variable + " + " + shiftStr
			} else {
				shiftedVar = variable + " - " + formatRational(new(big.Rat).Neg(shift))
			}
		}

		// arcsin argument: (sqrt(A)*(x+d))/sqrt(k)
		arg := formatInverseFunctionQuotientArg(shiftedVar, sqrtKStr)
		if sqrtKStr == "1" {
			// Avoid unhelpful arcsin((...)/1) formatting (breaks regression expectations).
			if sqrtAStr == "1" {
				arg = shiftedVar
			} else {
				arg = sqrtAStr + "*(" + shiftedVar + ")"
			}
		} else if sqrtAStr != "1" {
			arg = formatInverseFunctionQuotientArg(sqrtAStr+"*("+shiftedVar+")", sqrtKStr)
		}

		// Coefficient: numConst / sqrt(A)
		if sqrtAStr == "1" {
			if numConst.Cmp(big.NewRat(1, 1)) == 0 {
				return "arcsin(" + arg + ")", true
			}
			return formatRational(numConst) + "*arcsin(" + arg + ")", true
		}
		if numConst.Cmp(big.NewRat(1, 1)) == 0 {
			return "(1/" + sqrtAStr + ")*arcsin(" + arg + ")", true
		}
		return "(" + formatRational(numConst) + "/" + sqrtAStr + ")*arcsin(" + arg + ")", true
	}

	return "", false
}

func formatInverseFunctionQuotientArg(num, den string) string {
	num = strings.TrimSpace(num)
	den = strings.TrimSpace(den)
	if den == "" || den == "1" {
		return num
	}
	numPart := num
	if !isSimpleInverseFunctionQuotientAtom(numPart) {
		numPart = "(" + numPart + ")"
	}
	if strings.Contains(den, "/") {
		return numPart + "/(" + den + ")"
	}
	return numPart + "/" + den
}

func isSimpleInverseFunctionQuotientAtom(s string) bool {
	if s == "" {
		return false
	}
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			continue
		}
		return false
	}
	return true
}

// tryIntegratePolynomialOverSqrtConstMinusXSquared handles
//
//	P(x) / sqrt(c - x^2), c > 0,
//
// for rational-coefficient polynomials P. With x = sqrt(c) sin(theta),
// x^n dx/sqrt(c-x^2) = c^(n/2) sin(theta)^n dtheta, and the sine-power recurrence gives
//
//	I_0 = arcsin(x/sqrt(c)),
//	I_1 = -sqrt(c-x^2),
//	I_n = -x^(n-1)*sqrt(c-x^2)/n + ((n-1)c/n) I_(n-2).
func tryIntegratePolynomialOverSqrtConstMinusXSquared(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}

	sqrtCall, ok := binExpr.Right.(*ast.CallExpr)
	if !ok || sqrtCall.Callee == nil || strings.ToLower(sqrtCall.Callee.Name) != "sqrt" || len(sqrtCall.Args) != 1 {
		return "", false
	}

	aCoeff, bCoeff, cCoeff, ok := matchQuadraticGeneral(sqrtCall.Args[0], variable)
	if !ok || aCoeff.Cmp(big.NewRat(-1, 1)) != 0 || bCoeff.Sign() != 0 || cCoeff.Sign() <= 0 {
		return "", false
	}

	coeffs := make(map[int]*big.Rat)
	for _, term := range collectAddTerms(binExpr.Left) {
		coeff, pow := extractTermCoeffPow(term, variable)
		if coeff == nil || pow < 0 {
			return "", false
		}
		if _, ok := coeffs[pow]; !ok {
			coeffs[pow] = new(big.Rat)
		}
		coeffs[pow].Add(coeffs[pow], coeff)
	}
	if len(coeffs) == 0 {
		return "", false
	}

	sqrtQuad := "sqrt(" + formatConstMinusXSquared(cCoeff, variable) + ")"
	memo := make(map[int]string)
	parts := make([]string, 0, len(coeffs))
	// Highest power first: a map range would print the terms in a different order on each call
	// (Ferratica-mbltg).
	pows := make([]int, 0, len(coeffs))
	for pow := range coeffs {
		pows = append(pows, pow)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(pows)))
	for _, pow := range pows {
		coeff := coeffs[pow]
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		primitive, ok := monomialOverSqrtConstMinusXSquaredPrimitive(pow, cCoeff, sqrtQuad, variable, memo)
		if !ok {
			return "", false
		}
		parts = append(parts, applyOuterScale(coeff, primitive))
	}
	if len(parts) == 0 {
		return "0", true
	}
	return strings.Join(parts, " + "), true
}

// tryIntegratePolynomialOverSqrtNegQuadraticGeneral handles
//
//	P(x) / sqrt(a*x^2+b*x+c), a<0,
//
// for rational-coefficient polynomials P. Completing the square gives
// Q(x)=k-A*u^2 with A=-a>0 and u=x+b/(2a), so the integral reduces to the
// exact recurrence for ∫u^n/sqrt(k-Au^2)du.
func tryIntegratePolynomialOverSqrtNegQuadraticGeneral(expr ast.Expr, variable string) (string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return "", false
	}

	sqrtCall, ok := binExpr.Right.(*ast.CallExpr)
	if !ok || sqrtCall.Callee == nil || strings.ToLower(sqrtCall.Callee.Name) != "sqrt" || len(sqrtCall.Args) != 1 {
		return "", false
	}

	aCoeff, bCoeff, cCoeff, ok := matchQuadraticGeneral(sqrtCall.Args[0], variable)
	if !ok || aCoeff.Sign() >= 0 {
		return "", false
	}

	coeffs := make(map[int]*big.Rat)
	for _, term := range collectAddTerms(binExpr.Left) {
		coeff, pow := extractTermCoeffPow(term, variable)
		if coeff == nil || pow < 0 {
			return "", false
		}
		if coeffs[pow] == nil {
			coeffs[pow] = new(big.Rat)
		}
		coeffs[pow].Add(coeffs[pow], coeff)
	}
	if len(coeffs) == 0 {
		return "", false
	}

	twoA := new(big.Rat).Mul(big.NewRat(2, 1), aCoeff)
	shift := new(big.Rat).Quo(bCoeff, twoA) // u = x + b/(2a)
	bSquared := new(big.Rat).Mul(bCoeff, bCoeff)
	fourA := new(big.Rat).Mul(big.NewRat(4, 1), aCoeff)
	k := new(big.Rat).Sub(cCoeff, new(big.Rat).Quo(bSquared, fourA))
	if k.Sign() <= 0 {
		return "", false
	}
	A := new(big.Rat).Neg(aCoeff)
	if A.Sign() <= 0 {
		return "", false
	}

	shiftedCoeffs := shiftPolynomialToCompletedSquareVariable(coeffs, shift)
	if len(shiftedCoeffs) == 0 {
		return "", false
	}

	u := shiftedQuadraticVariableString(variable, shift)
	sqrtQuad := "sqrt(" + buildQuadraticString(aCoeff, bCoeff, cCoeff, variable) + ")"
	memo := make(map[int]string)
	parts := make([]string, 0, len(shiftedCoeffs))
	// Highest power first: a map range would print the terms in a different order on each call
	// (Ferratica-mbltg).
	pows := make([]int, 0, len(shiftedCoeffs))
	for pow := range shiftedCoeffs {
		pows = append(pows, pow)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(pows)))
	for _, pow := range pows {
		coeff := shiftedCoeffs[pow]
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		primitive, ok := monomialOverSqrtNegQuadraticPrimitive(pow, A, k, u, sqrtQuad, memo)
		if !ok {
			return "", false
		}
		parts = append(parts, applyOuterScale(coeff, primitive))
	}
	if len(parts) == 0 {
		return "0", true
	}
	return strings.TrimSpace(normalizeKeptPatternResult(joinSignedTerms(parts))), true
}

func monomialOverSqrtConstMinusXSquaredPrimitive(n int, c *big.Rat, sqrtQuad, variable string, memo map[int]string) (string, bool) {
	if n < 0 || c == nil || c.Sign() <= 0 {
		return "", false
	}
	if got, ok := memo[n]; ok {
		return got, true
	}

	var result string
	switch n {
	case 0:
		sqrtC := formatSqrtRat(c)
		if sqrtC == "" {
			return "", false
		}
		arg := variable
		if sqrtC != "1" {
			arg = formatInverseFunctionQuotientArg(variable, sqrtC)
		}
		result = "arcsin(" + arg + ")"
	case 1:
		result = "-(" + sqrtQuad + ")"
	default:
		prev, ok := monomialOverSqrtConstMinusXSquaredPrimitive(n-2, c, sqrtQuad, variable, memo)
		if !ok {
			return "", false
		}
		radicalTerm := multiplySimpleFactors(powerString(variable, n-1), sqrtQuad)
		first := applyOuterScale(big.NewRat(-1, int64(n)), radicalTerm)
		secondCoeff := new(big.Rat).Mul(big.NewRat(int64(n-1), int64(n)), c)
		second := applyOuterScale(secondCoeff, prev)
		result = first + " + " + second
	}
	memo[n] = result
	return result, true
}

func monomialOverSqrtNegQuadraticPrimitive(n int, A, k *big.Rat, u, sqrtQuad string, memo map[int]string) (string, bool) {
	if n < 0 || A == nil || A.Sign() <= 0 || k == nil || k.Sign() <= 0 {
		return "", false
	}
	if got, ok := memo[n]; ok {
		return got, true
	}

	var result string
	switch n {
	case 0:
		sqrtA := formatSqrtRat(A)
		sqrtK := formatSqrtRat(k)
		if sqrtA == "" || sqrtK == "" {
			return "", false
		}
		argNum := u
		if sqrtA != "1" {
			argNum = multiplySimpleFactors(sqrtA, parenthesizeForProduct(u))
		}
		arg := formatInverseFunctionQuotientArg(argNum, sqrtK)
		result = "arcsin(" + arg + ")"
		if sqrtA != "1" {
			result = applyOuterScale(big.NewRat(1, 1), "(1/"+sqrtA+")*("+result+")")
		}
	case 1:
		result = applyOuterScale(new(big.Rat).Inv(new(big.Rat).Neg(A)), sqrtQuad)
	default:
		prev, ok := monomialOverSqrtNegQuadraticPrimitive(n-2, A, k, u, sqrtQuad, memo)
		if !ok {
			return "", false
		}
		denom := new(big.Rat).Mul(big.NewRat(int64(n), 1), A)
		radicalCoeff := new(big.Rat).Neg(new(big.Rat).Inv(denom))
		radicalTerm := multiplySimpleFactors(parenthesizeForProduct(powerOfExpressionString(u, n-1)), sqrtQuad)
		first := applyOuterScale(radicalCoeff, radicalTerm)
		secondCoeff := new(big.Rat).Mul(big.NewRat(int64(n-1), 1), k)
		secondCoeff.Quo(secondCoeff, denom)
		second := applyOuterScale(secondCoeff, prev)
		result = joinSignedTerms([]string{first, second})
	}
	memo[n] = result
	return result, true
}

func shiftPolynomialToCompletedSquareVariable(coeffs map[int]*big.Rat, shift *big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat)
	if shift == nil {
		shift = big.NewRat(0, 1)
	}
	negShift := new(big.Rat).Neg(shift)
	for pow, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 || pow < 0 {
			continue
		}
		for j := 0; j <= pow; j++ {
			term := new(big.Rat).Set(coeff)
			term.Mul(term, big.NewRat(int64(binomialInt(pow, j)), 1))
			term.Mul(term, ratPowInt(negShift, pow-j))
			if out[j] == nil {
				out[j] = new(big.Rat)
			}
			out[j].Add(out[j], term)
		}
	}
	for pow, coeff := range out {
		if coeff == nil || coeff.Sign() == 0 {
			delete(out, pow)
		}
	}
	return out
}

func shiftedQuadraticVariableString(variable string, shift *big.Rat) string {
	if shift == nil || shift.Sign() == 0 {
		return variable
	}
	if shift.Sign() > 0 {
		return variable + " + " + formatRational(shift)
	}
	return variable + " - " + formatRational(new(big.Rat).Neg(shift))
}

func powerOfExpressionString(expr string, pow int) string {
	expr = strings.TrimSpace(expr)
	if pow <= 0 || expr == "" {
		return "1"
	}
	if pow == 1 {
		return expr
	}
	if isBareIdentifier(expr) {
		return expr + "^" + strconv.Itoa(pow)
	}
	return "(" + expr + ")^" + strconv.Itoa(pow)
}

func parenthesizeForProduct(expr string) string {
	expr = strings.TrimSpace(expr)
	if expr == "" || isBareIdentifier(expr) || isSimpleCallLike(expr) || strings.HasPrefix(expr, "(") {
		return expr
	}
	return "(" + expr + ")"
}

func formatConstMinusXSquared(c *big.Rat, variable string) string {
	if c == nil {
		return "0 - " + variable + "^2"
	}
	return formatRational(c) + " - " + variable + "^2"
}

func powerString(variable string, pow int) string {
	switch pow {
	case 0:
		return "1"
	case 1:
		return variable
	default:
		return variable + "^" + strconv.Itoa(pow)
	}
}

func multiplySimpleFactors(factors ...string) string {
	parts := make([]string, 0, len(factors))
	for _, f := range factors {
		f = strings.TrimSpace(f)
		if f == "" || f == "1" {
			continue
		}
		parts = append(parts, f)
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, "*")
}

func matchInvSqrtQuadraticGeneral(expr ast.Expr, variable string) (numConst, aCoeff, bCoeff, cCoeff *big.Rat, ok bool) {
	if numConst, aCoeff, bCoeff, cCoeff, ok = matchInvSqrtQuadraticDirect(expr, variable); ok {
		return numConst, aCoeff, bCoeff, cCoeff, true
	}
	return matchInvSqrtQuadraticNormalized(expr, variable)
}

func matchInvSqrtQuadraticDirect(expr ast.Expr, variable string) (numConst, aCoeff, bCoeff, cCoeff *big.Rat, ok bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryDiv {
		return nil, nil, nil, nil, false
	}

	numConst, ok = extractNumericConstant(binExpr.Left)
	if !ok {
		return nil, nil, nil, nil, false
	}

	sqrtCall, ok := binExpr.Right.(*ast.CallExpr)
	if !ok || sqrtCall.Callee == nil || strings.ToLower(sqrtCall.Callee.Name) != "sqrt" || len(sqrtCall.Args) != 1 {
		return nil, nil, nil, nil, false
	}

	aCoeff, bCoeff, cCoeff, ok = matchQuadraticGeneral(sqrtCall.Args[0], variable)
	if !ok {
		return nil, nil, nil, nil, false
	}

	return new(big.Rat).Set(numConst), new(big.Rat).Set(aCoeff), new(big.Rat).Set(bCoeff), new(big.Rat).Set(cCoeff), true
}

func matchInvSqrtQuadraticNormalized(expr ast.Expr, variable string) (numConst, aCoeff, bCoeff, cCoeff *big.Rat, ok bool) {
	factors := flattenMulFactors(expr)
	if len(factors) == 0 {
		return nil, nil, nil, nil, false
	}

	coeff := big.NewRat(1, 1)
	foundVarReciprocal := false
	foundLinearReciprocal := false
	var linearConst, linearCoeff *big.Rat

	for _, factor := range factors {
		if rat, ok := evalNumericRationalConstant(factor); ok {
			coeff.Mul(coeff, rat)
			continue
		}

		if exp, ok := matchVarPowerFactor(factor, variable); ok {
			if exp.Cmp(big.NewRat(-1, 2)) != 0 || foundVarReciprocal {
				return nil, nil, nil, nil, false
			}
			foundVarReciprocal = true
			continue
		}

		a, b, n, p, extraM, ok := matchAffinePowerFactor(factor, variable)
		if !ok {
			return nil, nil, nil, nil, false
		}
		if p.Cmp(big.NewRat(-1, 2)) != 0 || n.Cmp(big.NewRat(1, 1)) != 0 {
			return nil, nil, nil, nil, false
		}
		if extraM != nil && extraM.Cmp(big.NewRat(-1, 2)) == 0 {
			if foundVarReciprocal || foundLinearReciprocal {
				return nil, nil, nil, nil, false
			}
			foundVarReciprocal = true
			foundLinearReciprocal = true
			linearConst = new(big.Rat).Set(a)
			linearCoeff = new(big.Rat).Set(b)
			continue
		}
		if foundLinearReciprocal || (extraM != nil && extraM.Sign() != 0) {
			return nil, nil, nil, nil, false
		}
		linearConst = new(big.Rat).Set(a)
		linearCoeff = new(big.Rat).Set(b)
		foundLinearReciprocal = true
	}

	if !foundVarReciprocal || !foundLinearReciprocal || coeff.Sign() == 0 || linearConst == nil || linearCoeff == nil {
		return nil, nil, nil, nil, false
	}

	return new(big.Rat).Set(coeff), new(big.Rat).Set(linearCoeff), new(big.Rat).Set(linearConst), big.NewRat(0, 1), true
}

// tryIntegrateSqrtNegQuadraticGeneral handles sqrt(ax²+bx+c) when a<0 and the completed-square
// constant term k is positive, producing an arcsin form.
// This covers sqrt(c-x^2) for any positive rational c.
func tryIntegrateSqrtNegQuadraticGeneral(expr ast.Expr, variable string) (string, bool) {
	coeffExpr := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		switch {
		case !exprDependsOnVariable(mul.Left, variable) && exprDependsOnVariable(mul.Right, variable):
			coeffExpr = mul.Left
			expr = mul.Right
		case !exprDependsOnVariable(mul.Right, variable) && exprDependsOnVariable(mul.Left, variable):
			coeffExpr = mul.Right
			expr = mul.Left
		}
	}

	if sqrtCall, ok := isSqrtCall(expr); ok && sqrtCall != nil && len(sqrtCall.Args) == 1 {
		if base, radicandStr, matched := matchIndependentSquareMinusXSquared(sqrtCall.Args[0], variable); matched {
			baseStr := formatIndependentExprString(base)
			coeffStr := formatIndependentExprString(coeffExpr)
			atanTerm := "arctan(" + variable + "/sqrt(" + radicandStr + "))"
			result := "((" + variable + ")/2)*sqrt(" + radicandStr + ") + ((" + buildIndependentSquareString(baseStr) + ")/2)*" + atanTerm
			if coeffStr == "1" {
				return result, true
			}
			return "(" + coeffStr + ")*(" + result + ")", true
		}
	}

	coeff := big.NewRat(1, 1)
	inner := expr

	// Allow constant multiple: c*sqrt(quadratic)
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		if c, ok := extractNumericConstant(mul.Left); ok {
			if call, ok := isSqrtCall(mul.Right); ok && call != nil {
				coeff = c
				inner = mul.Right
			}
		} else if c, ok := extractNumericConstant(mul.Right); ok {
			if call, ok := isSqrtCall(mul.Left); ok && call != nil {
				coeff = c
				inner = mul.Left
			}
		}
	}

	sqrtCall, ok := inner.(*ast.CallExpr)
	if !ok || sqrtCall == nil || sqrtCall.Callee == nil || strings.ToLower(sqrtCall.Callee.Name) != "sqrt" || len(sqrtCall.Args) != 1 {
		return "", false
	}

	aCoeff, bCoeff, cCoeff, ok := matchQuadraticGeneral(sqrtCall.Args[0], variable)
	if !ok || aCoeff.Sign() >= 0 {
		return "", false
	}

	twoA := new(big.Rat).Mul(big.NewRat(2, 1), aCoeff)
	shift := new(big.Rat).Quo(bCoeff, twoA) // b/(2a)

	bSquared := new(big.Rat).Mul(bCoeff, bCoeff)
	fourA := new(big.Rat).Mul(big.NewRat(4, 1), aCoeff)
	k := new(big.Rat).Sub(cCoeff, new(big.Rat).Quo(bSquared, fourA)) // c - b²/(4a)
	if k.Sign() <= 0 {
		return "", false
	}

	A := new(big.Rat).Neg(aCoeff) // -a > 0
	sqrtAStr := formatSqrtRat(A)
	sqrtKStr := formatSqrtRat(k)
	if sqrtAStr == "" || sqrtKStr == "" {
		return "", false
	}

	u := variable
	if shift.Sign() != 0 {
		if shift.Sign() > 0 {
			u = variable + " + " + formatRational(shift)
		} else {
			u = variable + " - " + formatRational(new(big.Rat).Neg(shift))
		}
	}

	quadStr := buildQuadraticString(aCoeff, bCoeff, cCoeff, variable)
	sqrtQuad := "sqrt(" + quadStr + ")"

	// First term: (u/2)*sqrt(quad)
	first := "((" + u + ")/2)*" + sqrtQuad

	// Second term: (k/(2*sqrt(A)))*arcsin((sqrt(A)*u)/sqrt(k))
	arg := formatInverseFunctionQuotientArg(u, sqrtKStr)
	if sqrtAStr != "1" {
		arg = formatInverseFunctionQuotientArg(sqrtAStr+"*("+u+")", sqrtKStr)
	}

	kOver2 := new(big.Rat).Quo(k, big.NewRat(2, 1))
	var secondCoeff string
	if sqrtAStr == "1" {
		secondCoeff = formatRational(kOver2)
	} else {
		secondCoeff = "(" + formatRational(kOver2) + "/" + sqrtAStr + ")"
	}
	second := secondCoeff + "*arcsin(" + arg + ")"

	base := first + " + " + second

	// Apply outer coefficient if present.
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return base, true
	}
	return "(" + formatRational(coeff) + ")*(" + base + ")", true
}

func matchIndependentSquareMinusXSquared(expr ast.Expr, variable string) (ast.Expr, string, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinarySub {
		return nil, "", false
	}
	if !isXSquared(binExpr.Right, variable) {
		return nil, "", false
	}
	base, ok := extractIndependentNonNumericSquareBase(binExpr.Left, variable)
	if !ok {
		return nil, "", false
	}
	return base, stripOuterParens(formatExpr(rewriteNeutralElements(expr))), true
}

func extractIndependentNonNumericSquareBase(expr ast.Expr, variable string) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return nil, false
	}
	if !isExprTwo(pow.Right) {
		return nil, false
	}
	if exprDependsOnVariable(pow.Left, variable) {
		return nil, false
	}
	if _, ok := extractNumericConstant(pow.Left); ok {
		return nil, false
	}
	return pow.Left, true
}

func isExprTwo(expr ast.Expr) bool {
	lit, ok := expr.(*ast.NumberLiteral)
	return ok && lit != nil && lit.Value != nil && lit.Value.RatString() == "2"
}

func formatIndependentExprString(expr ast.Expr) string {
	if expr == nil {
		return "1"
	}
	return stripOuterParens(formatExpr(rewriteNeutralElements(expr)))
}

func buildIndependentSquareString(expr string) string {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return "0"
	}
	if isBareIdentifier(expr) || isSimpleCallLike(expr) {
		return expr + "^2"
	}
	return "(" + expr + ")^2"
}

func isBareIdentifier(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		switch {
		case r == '_':
		case r >= 'a' && r <= 'z':
		case r >= 'A' && r <= 'Z':
		case i > 0 && r >= '0' && r <= '9':
		default:
			return false
		}
	}
	return true
}

func isSimpleCallLike(s string) bool {
	if !strings.HasSuffix(s, ")") {
		return false
	}
	depth := 0
	for i, r := range s {
		switch r {
		case '(':
			if depth == 0 && i == 0 {
				return false
			}
			depth++
		case ')':
			depth--
			if depth < 0 {
				return false
			}
		}
	}
	return depth == 0
}

// matchQuadraticGeneral extracts coefficients a, b, c from ax² + bx + c
func matchQuadraticGeneral(expr ast.Expr, variable string) (*big.Rat, *big.Rat, *big.Rat, bool) {
	a := big.NewRat(0, 1)
	b := big.NewRat(0, 1)
	c := big.NewRat(0, 1)

	terms := collectAddTerms(expr)

	for _, term := range terms {
		coeff, pow := extractTermCoeffPow(term, variable)
		if coeff == nil {
			return nil, nil, nil, false
		}
		switch pow {
		case 2:
			a.Add(a, coeff)
		case 1:
			b.Add(b, coeff)
		case 0:
			c.Add(c, coeff)
		default:
			return nil, nil, nil, false // Not quadratic
		}
	}

	return a, b, c, true
}

func matchLinearInX(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	a := big.NewRat(0, 1)
	b := big.NewRat(0, 1)

	terms := collectAddTerms(expr)
	if len(terms) == 0 {
		return nil, nil, false
	}

	for _, term := range terms {
		coeff, pow := extractTermCoeffPow(term, variable)
		if coeff == nil {
			return nil, nil, false
		}
		switch pow {
		case 1:
			a.Add(a, coeff)
		case 0:
			b.Add(b, coeff)
		default:
			return nil, nil, false
		}
	}

	if a.Sign() == 0 {
		return nil, nil, false
	}

	return a, b, true
}

// buildQuadraticString builds a string representation of ax² + bx + c
func buildQuadraticString(a, b, c *big.Rat, variable string) string {
	var parts []string

	if a.Sign() != 0 {
		if a.Cmp(big.NewRat(1, 1)) == 0 {
			parts = append(parts, variable+"^2")
		} else if a.Cmp(big.NewRat(-1, 1)) == 0 {
			parts = append(parts, "-"+variable+"^2")
		} else {
			parts = append(parts, formatRational(a)+"*"+variable+"^2")
		}
	}

	if b.Sign() != 0 {
		prefix := ""
		if len(parts) > 0 {
			if b.Sign() > 0 {
				prefix = " + "
			} else {
				prefix = " - "
				b = new(big.Rat).Neg(b)
			}
		}
		if b.Cmp(big.NewRat(1, 1)) == 0 {
			parts = append(parts, prefix+variable)
		} else if b.Cmp(big.NewRat(-1, 1)) == 0 {
			parts = append(parts, "-"+variable)
		} else {
			parts = append(parts, prefix+formatRational(b)+"*"+variable)
		}
	}

	if c.Sign() != 0 {
		cStr := formatRational(c)
		if c.Sign() > 0 && len(parts) > 0 {
			cStr = " + " + cStr
		} else if c.Sign() < 0 && len(parts) > 0 {
			cStr = " - " + formatRational(new(big.Rat).Neg(c))
		}
		parts = append(parts, cStr)
	}

	if len(parts) == 0 {
		return "0"
	}

	return strings.Join(parts, "")
}

func matchXSquaredPlusConst(expr ast.Expr, variable string) (*big.Rat, bool) {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}

	switch binExpr.Op {
	case ast.BinaryAdd:
		if isXSquared(binExpr.Left, variable) {
			return extractNumericConstant(binExpr.Right)
		}
		if isXSquared(binExpr.Right, variable) {
			return extractNumericConstant(binExpr.Left)
		}
	case ast.BinarySub:
		// x² - c => returns -c
		if isXSquared(binExpr.Left, variable) {
			c, ok := extractNumericConstant(binExpr.Right)
			if !ok {
				return nil, false
			}
			return new(big.Rat).Neg(c), true
		}
		// c - x² => return -c (representing x² + (-c) = -(c - x²) relationship)
		// But this is better handled as a separate case since integration formulas differ
		if isXSquared(binExpr.Right, variable) {
			c, ok := extractNumericConstant(binExpr.Left)
			if !ok {
				return nil, false
			}
			// Return negative to indicate -x² + c form
			return new(big.Rat).Neg(c), true
		}
	}

	return nil, false
}

func isXSquared(expr ast.Expr, variable string) bool {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return false
	}
	sym, ok := pow.Left.(*ast.Symbol)
	if !ok || sym.Name != variable {
		return false
	}
	exp, ok := pow.Right.(*ast.NumberLiteral)
	if !ok || exp.Value == nil || exp.Value.RatString() != "2" {
		return false
	}
	return true
}

// isMatchingOnePlusXSquared checks if expr is 1+x^2 or x^2+1
func isMatchingOnePlusXSquared(expr ast.Expr, variable string) bool {
	binExpr, ok := expr.(*ast.BinaryExpr)
	if !ok || binExpr.Op != ast.BinaryAdd {
		return false
	}

	// Check both orderings: 1+x^2 or x^2+1
	checkOnePlusXSq := func(one, power ast.Expr) bool {
		if lit, ok := one.(*ast.NumberLiteral); ok && lit.Value != nil && lit.Value.RatString() == "1" {
			if pow, ok := power.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
				if sym, ok := pow.Left.(*ast.Symbol); ok && sym.Name == variable {
					if exp, ok := pow.Right.(*ast.NumberLiteral); ok && exp.Value != nil && exp.Value.RatString() == "2" {
						return true
					}
				}
			}
		}
		return false
	}

	return checkOnePlusXSq(binExpr.Left, binExpr.Right) || checkOnePlusXSq(binExpr.Right, binExpr.Left)
}
