package polynomial

import (
	"ferratica/ast"
	"errors"
	"fmt"
	"math"
	"math/big"
	"strings"
)

// errPathFunctionCall declines a call that is not of one argument, or has no name.
var errPathFunctionCall = errors.New("unsupported path function call")

type parametricComplexDerivative struct {
	reAST ast.Expr
	imAST ast.Expr
	text  string
}

func complexExprToAST(cc *complexConstExpr) ast.Expr {
	if cc == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	re := cloneExprAST(cc.Re)
	im := cloneExprAST(cc.Im)
	if isZeroStandaloneRealExpr(im) {
		return re
	}
	imagTerm := ast.NewMul(im, &ast.Symbol{Name: "i"})
	if isZeroStandaloneRealExpr(re) {
		return imagTerm
	}
	return ast.NewAdd(re, imagTerm)
}

func formatStandaloneComplexExpr(cc *complexConstExpr) string {
	if cc == nil {
		return "0"
	}
	reText := formatStandaloneComplexPart(cc.Re)
	imText := formatStandaloneComplexPart(cc.Im)
	reZero := realExprCanonicalString(cc.Re) == "0"
	imZero := realExprCanonicalString(cc.Im) == "0"
	switch {
	case reZero && imZero:
		return "0"
	case imZero:
		return reText
	case reZero:
		switch realExprCanonicalString(cc.Im) {
		case "1":
			return "i"
		case "-1":
			return "-i"
		default:
			return "(" + imText + ")*i"
		}
	default:
		imSign, err := realExprSign(cc.Im)
		if err == nil {
			if imSign < 0 {
				return reText + " - (" + formatStandaloneComplexPart(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cc.Im}) + ")*i"
			}
			if imSign > 0 {
				return reText + " + (" + imText + ")*i"
			}
		}
		return reText + " + (" + imText + ")*i"
	}
}

func evaluateComplexExprAtASTPoint(expr, point ast.Expr, variable string) (*complexConstExpr, string, error) {
	substituted := substituteSymbolAST(cloneExprAST(expr), variable, point)
	cc, err := evalStandaloneComplexConstExpr(normalizeStandaloneExprMode(cloneExprAST(substituted), variable, true))
	if err != nil {
		return nil, "", err
	}
	if err := checkedComplexConstant(substituted, cc); err != nil {
		return nil, "", err
	}
	cc = collapseStandaloneComplexConstExpr(cc)
	return cc, formatStandaloneComplexExpr(cc), nil
}

func evaluateComplexExprAtPoint(expr, variable, pointExpr string) (*complexConstExpr, string, error) {
	parsed, _, err := parseComplexPathExpr(expr, variable)
	if err != nil {
		return nil, "", err
	}
	point, err := parseStandaloneComplexConst(pointExpr)
	if err != nil {
		return nil, "", err
	}
	return evaluateComplexExprAtASTPoint(parsed, complexExprToAST(point), variable)
}

func differentiateParametricComplexAST(pathExpr ast.Expr, parameter string) (*parametricComplexDerivative, error) {
	cc, err := evalStandaloneComplexSymbolicExpr(pathExpr)
	if err != nil {
		return nil, fmt.Errorf("parametrization is not supported for smooth-path differentiation: %w", err)
	}
	reDerivAST, err := differentiateStandaloneRealAST(cc.Re, parameter)
	if err != nil {
		return nil, err
	}
	imDerivAST, err := differentiateStandaloneRealAST(cc.Im, parameter)
	if err != nil {
		return nil, err
	}
	reAST := normalizeStandaloneExpr(rewriteNeutralElements(reDerivAST), parameter)
	imAST := normalizeStandaloneExpr(rewriteNeutralElements(imDerivAST), parameter)
	reAST = normalizeStandaloneExpr(simplifyKnownConstantCallsAST(reAST), parameter)
	imAST = normalizeStandaloneExpr(simplifyKnownConstantCallsAST(imAST), parameter)
	return &parametricComplexDerivative{
		reAST: reAST,
		imAST: imAST,
		text:  formatStandaloneComplexExpr(&complexConstExpr{Re: reAST, Im: imAST}),
	}, nil
}

func differentiateParametricComplexExpr(pathExpr, parameter string) (*parametricComplexDerivative, error) {
	parsed, _, err := parseComplexPathExpr(pathExpr, parameter)
	if err != nil {
		return nil, err
	}
	return differentiateParametricComplexAST(parsed, parameter)
}

// standaloneRealDiff is the differentiator of differentiateStandaloneRealAST, with its options.
//
// generalPower adds the rule for a power whose exponent is not a rational number:
//
//	d(f^g) = f^g * (g'*log(f) + g*f'/f),
//
// with its special cases g free of the variable, g*f^(g-1)*f', and f free of it, f^g*log(f)*g'
// (f^g*g' for f = e), so that neither brings in a log or a division it does not need. On principal
// branches f^g = exp(g*log(f)) (Corless-Jeffrey 1996, p.28), and the rule is the chain rule of that
// exponential wherever f^g is differentiable. Only the CLI's diff (DiffExprString) turns it on. The
// integration routes and the verifier (verifyByStandaloneDerivativeASTFallback) that differentiate
// here too still decline such a power: enabling the rule for them changes which integrals they
// handle and certify, which only a RUBI run can judge.
//
// complexAbs differentiates |u| for a u that need not be real (abs_derivative.go), and re, im and
// conjugate. Without it D|u| = u*u'/|u|, which holds where u is real; the integration routes keep that
// rule, because they compare derivatives where the logarithms and roots inside |u| are real.
type standaloneRealDiff struct {
	generalPower bool
	complexAbs   bool
}

func differentiateStandaloneRealAST(expr ast.Expr, variable string) (ast.Expr, error) {
	return standaloneRealDiff{}.diff(expr, variable)
}

func (d standaloneRealDiff) diff(expr ast.Expr, variable string) (ast.Expr, error) {
	if expr == nil {
		return zeroExprAST(), nil
	}
	if !containsVariable(expr, variable) {
		return zeroExprAST(), nil
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return zeroExprAST(), nil
	case *ast.Symbol:
		if n.Name == variable {
			return ast.NewNumberLiteral(big.NewRat(1, 1)), nil
		}
		return zeroExprAST(), nil
	case *ast.UnaryExpr:
		inner, err := d.diff(n.Expr, variable)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, nil
		case ast.UnaryMinus:
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: inner}, nil
		default:
			return nil, fmt.Errorf("unsupported unary operator %v", n.Op)
		}
	case *ast.BinaryExpr:
		return d.binary(n, variable)
	case *ast.CallExpr:
		return d.call(n, variable)
	default:
		return nil, fmt.Errorf("unsupported path expression type %T", expr)
	}
}

func (d standaloneRealDiff) binary(expr *ast.BinaryExpr, variable string) (ast.Expr, error) {
	leftDeriv, err := d.diff(expr.Left, variable)
	if err != nil {
		return nil, err
	}
	rightDeriv, err := d.diff(expr.Right, variable)
	if err != nil {
		return nil, err
	}
	switch expr.Op {
	case ast.BinaryAdd:
		return ast.NewAdd(leftDeriv, rightDeriv), nil
	case ast.BinarySub:
		return ast.NewSub(leftDeriv, rightDeriv), nil
	case ast.BinaryMul:
		return ast.NewAdd(
			ast.NewMul(leftDeriv, cloneExprAST(expr.Right)),
			ast.NewMul(cloneExprAST(expr.Left), rightDeriv),
		), nil
	case ast.BinaryDiv:
		num := ast.NewSub(
			ast.NewMul(leftDeriv, cloneExprAST(expr.Right)),
			ast.NewMul(cloneExprAST(expr.Left), rightDeriv),
		)
		den := ast.NewPower(cloneExprAST(expr.Right), ast.NewNumberLiteral(big.NewRat(2, 1)))
		return ast.NewDiv(num, den), nil
	case ast.BinaryPow:
		expRat, ok := evalNumericRat(expr.Right)
		if !ok || expRat == nil {
			if d.generalPower {
				return generalPowerDerivativeAST(expr.Left, expr.Right, leftDeriv, rightDeriv, variable), nil
			}
			return nil, fmt.Errorf("unsupported non-constant exponent in path derivative")
		}
		if expRat.Sign() == 0 {
			return zeroExprAST(), nil
		}
		newExp := new(big.Rat).Sub(new(big.Rat).Set(expRat), big.NewRat(1, 1))
		pow := ast.NewPower(cloneExprAST(expr.Left), ast.NewNumberLiteral(newExp))
		return ast.NewMul(
			ast.NewNumberLiteral(new(big.Rat).Set(expRat)),
			ast.NewMul(pow, leftDeriv),
		), nil
	default:
		return nil, fmt.Errorf("unsupported binary operator %v", expr.Op)
	}
}

func (d standaloneRealDiff) call(expr *ast.CallExpr, variable string) (ast.Expr, error) {
	if expr == nil || expr.Callee == nil {
		return nil, errPathFunctionCall
	}
	if !containsVariable(expr, variable) {
		return zeroExprAST(), nil
	}
	if d.complexAbs && !isAbsLikeCall(expr) && !isComplexPartCall(expr) {
		for _, arg := range expr.Args {
			if needsRealVariableRules(arg, variable) {
				return d.callOverRealVariableRules(expr, variable)
			}
		}
	}
	if deriv, ok, err := slaterSpecialDerivativeAST(expr, variable, d.diff); ok {
		if err != nil {
			return nil, err
		}
		if deriv == nil {
			return nil, fmt.Errorf("unsupported Slater special-function form")
		}
		return deriv, nil
	}
	name := normalizeStandaloneVariable(expr.Callee.Name, "")
	lower := strings.ToLower(name)
	if lower != "abs" && lower != "modulus" && lower != "sgn" && lower != "sign" {
		if derivText := derivativeOfCall(expr, variable); derivText != "" {
			derivAST, err := parseStandaloneExpr(derivText)
			if err != nil {
				return nil, err
			}
			return derivAST, nil
		}
	}
	if len(expr.Args) != 1 {
		return nil, errPathFunctionCall
	}
	arg := expr.Args[0]
	argDeriv, err := d.diff(arg, variable)
	if err != nil {
		return nil, err
	}
	var outer ast.Expr
	switch lower {
	case "exp":
		outer = ast.NewCall("exp", cloneExprAST(arg))
	case "sin":
		outer = ast.NewCall("cos", cloneExprAST(arg))
	case "cos":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("sin", cloneExprAST(arg))}
	case "tan":
		outer = ast.NewPower(ast.NewCall("sec", cloneExprAST(arg)), ast.NewNumberLiteral(big.NewRat(2, 1)))
	case "sinh":
		outer = ast.NewCall("cosh", cloneExprAST(arg))
	case "cosh":
		outer = ast.NewCall("sinh", cloneExprAST(arg))
	case "tanh":
		outer = ast.NewPower(ast.NewCall("sech", cloneExprAST(arg)), ast.NewNumberLiteral(big.NewRat(2, 1)))
	case "log", "ln":
		outer = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(arg))
	case "sqrt":
		outer = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewCall("sqrt", cloneExprAST(arg))))
	case "re", "im", "conjugate", "conj":
		if !d.complexAbs {
			return nil, fmt.Errorf("unsupported path function %s", expr.Callee.Name)
		}
		return complexPartDerivativeAST(lower, argDeriv, variable), nil
	case "abs", "modulus":
		if d.complexAbs {
			return absDerivativeAST(arg, argDeriv, variable), nil
		}
		outer = ast.NewDiv(cloneExprAST(arg), ast.NewCall("abs", cloneExprAST(arg)))
	case "sgn", "sign":
		return distributionalSignDerivativeAST(arg, argDeriv, variable)
	case "heaviside":
		// heaviside(u) = (1 + sgn(u))/2 away from u = 0.
		twice, err := distributionalSignDerivativeAST(arg, argDeriv, variable)
		if err != nil {
			return nil, err
		}
		return halfOfDistribution(twice), nil
	case "arcsin", "asin":
		outer = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewCall("sqrt", ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1))))))
	case "arccos", "acos":
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewCall("sqrt", ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1))))))}
	case "acoth", "arccoth":
		// D acoth(u) = D atanh(1/u) = 1/(1 - u^2), the same rational function as atanh.
		outer = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1)))))
	case "asech", "arcsech":
		// asech(u) = acosh(1/u), so D = (-1/u^2)/(sqrt(1/u-1)*sqrt(1/u+1)), both roots principal.
		w := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(arg))
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1))), ast.NewMul(ast.NewCall("sqrt", ast.NewSub(w, ast.NewNumberLiteral(big.NewRat(1, 1)))), ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(w), ast.NewNumberLiteral(big.NewRat(1, 1)))))))}
	case "acsch", "arccsch":
		// acsch(u) = asinh(1/u), so D = (-1/u^2)/sqrt(1 + 1/u^2).
		outer = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1))), ast.NewCall("sqrt", ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1))))))))}
	case "arctan", "atan":
		outer = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(cloneExprAST(arg), ast.NewNumberLiteral(big.NewRat(2, 1)))))
	default:
		return nil, fmt.Errorf("unsupported path function %s", expr.Callee.Name)
	}
	return ast.NewMul(argDeriv, outer), nil
}

// generalPowerDerivativeAST is d(f^g) for an exponent g that is not a rational number, given
// df = f' and dg = g' (see standaloneRealDiff). f and g do not both lack the variable: the caller
// has already returned 0 for such a power.
func generalPowerDerivativeAST(f, g, df, dg ast.Expr, variable string) ast.Expr {
	power := func() ast.Expr { return ast.NewPower(cloneExprAST(f), cloneExprAST(g)) }
	logF := func() ast.Expr { return ast.NewCall("log", cloneExprAST(f)) }
	switch {
	case !containsVariable(g, variable):
		// g*f^(g-1)*f'
		lowered := ast.NewPower(cloneExprAST(f), ast.NewSub(cloneExprAST(g), ast.NewNumberLiteral(big.NewRat(1, 1))))
		return ast.NewMul(cloneExprAST(g), ast.NewMul(lowered, df))
	case !containsVariable(f, variable):
		// f^g*log(f)*g', and e^g*g' since log(e) = 1.
		if sym, ok := f.(*ast.Symbol); ok && sym.Name == "e" {
			return ast.NewMul(power(), dg)
		}
		return ast.NewMul(ast.NewMul(power(), logF()), dg)
	}
	// f^g*(g'*log(f) + g*f'/f)
	return ast.NewMul(power(), ast.NewAdd(ast.NewMul(dg, logF()), ast.NewDiv(ast.NewMul(cloneExprAST(g), df), cloneExprAST(f))))
}

func evaluateParametricDerivativeAtPoint(pathExpr, parameter, pointExpr string) (*parametricComplexDerivative, *complexConstExpr, string, error) {
	deriv, err := differentiateParametricComplexExpr(pathExpr, parameter)
	if err != nil {
		return nil, nil, "", err
	}
	point, err := parseStandaloneComplexConst(pointExpr)
	if err != nil {
		return nil, nil, "", err
	}
	if !isZeroStandaloneComplexExpr(point.Im) {
		return nil, nil, "", fmt.Errorf("path parameter %s must be real for tangent evaluation", pointExpr)
	}
	reAt, err := substituteSingleVarIntoString(ast.Format(deriv.reAST), parameter, point.Re)
	if err != nil {
		return nil, nil, "", err
	}
	imAt, err := substituteSingleVarIntoString(ast.Format(deriv.imAST), parameter, point.Re)
	if err != nil {
		return nil, nil, "", err
	}
	reValAST, err := parseStandaloneExpr(reAt)
	if err != nil {
		return nil, nil, "", err
	}
	imValAST, err := parseStandaloneExpr(imAt)
	if err != nil {
		return nil, nil, "", err
	}
	reValAST = normalizeStandaloneExpr(reValAST, parameter)
	imValAST = normalizeStandaloneExpr(imValAST, parameter)
	value := collapseStandaloneComplexConstExpr(&complexConstExpr{Re: reValAST, Im: imValAST})
	return deriv, value, formatStandaloneComplexExpr(value), nil
}

func collapseStandaloneComplexConstExpr(cc *complexConstExpr) *complexConstExpr {
	if cc == nil {
		return cc
	}
	return &complexConstExpr{
		Re: collapseStandaloneRealConstantAST(cc.Re),
		Im: collapseStandaloneRealConstantAST(cc.Im),
	}
}

func collapseStandaloneRealConstantAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return zeroExprAST()
	}
	expr = normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(expr)), "x")
	if standaloneExprHasFreeSymbols(expr) {
		return expr
	}
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		return ast.NewNumberLiteral(rat)
	}
	val, err := evalNumericExprFloat64(expr, nil)
	if err != nil {
		return expr
	}
	if rat := approximateSmallRational(val, 1e-10, 128); rat != nil {
		return ast.NewNumberLiteral(rat)
	}
	return expr
}

func isZeroStandaloneComplexExpr(expr ast.Expr) bool {
	if expr == nil {
		return true
	}
	expr = collapseStandaloneRealConstantAST(expr)
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		return rat.Sign() == 0
	}
	val, err := evalNumericExprFloat64(expr, nil)
	if err != nil {
		return false
	}
	return math.Abs(val) <= 1e-14
}

func approximateSmallRational(v, tol float64, maxDen int64) *big.Rat {
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return nil
	}
	for den := int64(1); den <= maxDen; den++ {
		num := math.Round(v * float64(den))
		if math.Abs(v-num/float64(den)) <= tol {
			return big.NewRat(int64(num), den)
		}
	}
	return nil
}

func PathTangentString(pathExpr, parameter, pointExpr string) (string, error) {
	parameter = normalizeStandaloneVariable(parameter, "t")
	deriv, value, valueText, err := evaluateParametricDerivativeAtPoint(pathExpr, parameter, pointExpr)
	if err != nil {
		return "", err
	}
	zero, err := complexExprIsZero(value)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"gamma'(" + parameter + ") = " + deriv.text,
		"gamma'(" + pointExpr + ") = " + valueText,
		"regular = " + map[bool]string{true: "false", false: "true"}[zero],
	}), nil
}

func ImageTangentString(mapExpr, pathExpr, mapVar, parameter, pointExpr string) (string, error) {
	mapVar = normalizeStandaloneVariable(mapVar, "z")
	parameter = normalizeStandaloneVariable(parameter, "t")
	pathVal, _, err := evaluateComplexExprAtPoint(pathExpr, parameter, pointExpr)
	if err != nil {
		return "", err
	}
	pathDeriv, pathTan, pathTanText, err := evaluateParametricDerivativeAtPoint(pathExpr, parameter, pointExpr)
	if err != nil {
		return "", err
	}
	fDeriv, err := ComplexDifferentiateString(mapExpr, mapVar)
	if err != nil {
		return "", err
	}
	fDerivAST, err := parseStandaloneExpr(fDeriv)
	if err != nil {
		return "", err
	}
	imageScale, imageScaleText, err := evaluateComplexExprAtASTPoint(logExpOnSheetOf(fDerivAST, mapVar, complexExprToAST(pathVal)), complexExprToAST(pathVal), mapVar)
	if err != nil {
		return "", err
	}
	imageTan := complexMul(imageScale, pathTan)
	return formatStandaloneObject([]string{
		"gamma(" + pointExpr + ") = " + formatStandaloneComplexExpr(pathVal),
		"gamma'(" + parameter + ") = " + pathDeriv.text,
		"gamma'(" + pointExpr + ") = " + pathTanText,
		"f'(" + mapVar + ") = " + fDeriv,
		"f'(gamma(" + pointExpr + ")) = " + imageScaleText,
		"(f∘gamma)'(" + pointExpr + ") = " + formatStandaloneComplexExpr(imageTan),
	}), nil
}

func PathAngleString(path1, path2, param1, param2, point1, point2 string) (string, error) {
	param1 = normalizeStandaloneVariable(param1, "t")
	param2 = normalizeStandaloneVariable(param2, "s")
	_, value1, value1Text, err := evaluateParametricDerivativeAtPoint(path1, param1, point1)
	if err != nil {
		return "", err
	}
	_, value2, value2Text, err := evaluateParametricDerivativeAtPoint(path2, param2, point2)
	if err != nil {
		return "", err
	}
	zero1, err := complexExprIsZero(value1)
	if err != nil {
		return "", err
	}
	zero2, err := complexExprIsZero(value2)
	if err != nil {
		return "", err
	}
	if zero1 || zero2 {
		return "", fmt.Errorf("path_angle requires non-zero tangent vectors at the chosen parameters")
	}
	ratio, err := complexDiv(value2, value1)
	if err != nil {
		return "", err
	}
	angle, err := principalArgStringForComplex(ratio)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"gamma1'(" + point1 + ") = " + value1Text,
		"gamma2'(" + point2 + ") = " + value2Text,
		"angle = " + angle,
	}), nil
}

func IsConformalString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeComplexFunctionExpr(parsed, variable)
	analysis, err := analyzeComplexHolomorphic(parsed, variable)
	if err != nil {
		return "", err
	}
	if analysis.reason != "" {
		return "false (" + analysis.reason + ")", nil
	}
	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil {
		return "", err
	}
	pointAST = normalizeStandaloneExpr(pointAST, variable)
	ok, reason, err := analysis.region.containsPoint(pointAST)
	if err != nil {
		return "", err
	}
	if !ok {
		return "false (" + reason + ")", nil
	}
	deriv, err := ComplexDifferentiateString(expr, variable)
	if err != nil {
		return "", err
	}
	derivAST, err := parseStandaloneExpr(deriv)
	if err != nil {
		return "", err
	}
	value, valueText, err := evaluateComplexExprAtASTPoint(logExpOnSheetOf(derivAST, variable, pointAST), pointAST, variable)
	if err != nil {
		return "", err
	}
	zero, err := complexExprIsZero(value)
	if err != nil {
		return "", err
	}
	if zero {
		return "false (f'(" + pointExpr + ") = 0)", nil
	}
	return "true (holomorphic at " + pointExpr + " and f'(" + pointExpr + ") = " + valueText + " != 0)", nil
}
