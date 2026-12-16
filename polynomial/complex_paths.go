package polynomial

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

func rewriteComplexLiteralsForDisplay(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.ComplexLiteral:
		if e == nil {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		reRat, _ := e.Real.Rat(nil)
		imRat, _ := e.Imag.Rat(nil)
		if reRat == nil || imRat == nil {
			return expr
		}
		rePart := ast.NewNumberLiteral(reRat)
		switch imRat.Sign() {
		case 0:
			return rePart
		default:
			absIm := new(big.Rat).Abs(imRat)
			imagBase := ast.Expr(ast.NewVariable("i"))
			if absIm.Cmp(big.NewRat(1, 1)) != 0 {
				imagBase = ast.NewMul(ast.NewNumberLiteral(absIm), imagBase)
			}
			if imRat.Sign() < 0 {
				if reRat.Sign() == 0 {
					return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: imagBase}
				}
				return ast.NewSub(rePart, imagBase)
			}
			if reRat.Sign() == 0 {
				return imagBase
			}
			return ast.NewAdd(rePart, imagBase)
		}
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteComplexLiteralsForDisplay(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteComplexLiteralsForDisplay(e.Left),
			Right: rewriteComplexLiteralsForDisplay(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteComplexLiteralsForDisplay(arg)
		}
		return ast.NewCall(e.Callee.Name, args...)
	default:
		return expr
	}
}

func samePathExpr(a, b ast.Expr) bool {
	if a == nil || b == nil {
		return a == b
	}
	return ast.Format(rewriteNeutralElements(cloneExprAST(a))) == ast.Format(rewriteNeutralElements(cloneExprAST(b)))
}

func matchPathTrigSquare(expr ast.Expr, name string) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return nil, false
	}
	call, ok := bin.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || strings.ToLower(call.Callee.Name) != name || len(call.Args) != 1 {
		return nil, false
	}
	exp, ok := bin.Right.(*ast.NumberLiteral)
	if !ok || exp == nil || exp.Value == nil || exp.Value.Cmp(big.NewRat(2, 1)) != 0 {
		return nil, false
	}
	return call.Args[0], true
}

func matchPathTrigSelfProduct(expr ast.Expr, name string) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return nil, false
	}
	leftCall, lok := bin.Left.(*ast.CallExpr)
	rightCall, rok := bin.Right.(*ast.CallExpr)
	if !lok || !rok || leftCall == nil || rightCall == nil || leftCall.Callee == nil || rightCall.Callee == nil {
		return nil, false
	}
	if len(leftCall.Args) != 1 || len(rightCall.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(leftCall.Callee.Name) != name || strings.ToLower(rightCall.Callee.Name) != name {
		return nil, false
	}
	if !samePathExpr(leftCall.Args[0], rightCall.Args[0]) {
		return nil, false
	}
	return leftCall.Args[0], true
}

func matchPathTrigProduct(expr ast.Expr) (ast.Expr, ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return nil, nil, false
	}
	leftCall, lok := bin.Left.(*ast.CallExpr)
	rightCall, rok := bin.Right.(*ast.CallExpr)
	if !lok || !rok || leftCall == nil || rightCall == nil || leftCall.Callee == nil || rightCall.Callee == nil {
		return nil, nil, false
	}
	if len(leftCall.Args) != 1 || len(rightCall.Args) != 1 {
		return nil, nil, false
	}
	leftName := strings.ToLower(leftCall.Callee.Name)
	rightName := strings.ToLower(rightCall.Callee.Name)
	if leftName == "sin" && rightName == "cos" {
		return leftCall.Args[0], rightCall.Args[0], true
	}
	if leftName == "cos" && rightName == "sin" {
		return rightCall.Args[0], leftCall.Args[0], true
	}
	return nil, nil, false
}

func simplifyComplexPathDisplayAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return rewriteNeutralElements(&ast.UnaryExpr{Op: e.Op, Expr: simplifyComplexPathDisplayAST(e.Expr)})
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := simplifyComplexPathDisplayAST(e.Left)
		right := simplifyComplexPathDisplayAST(e.Right)
		switch e.Op {
		case ast.BinarySub:
			if leftArg, ok := matchPathTrigSquare(left, "cos"); ok {
				if rightArg, ok := matchPathTrigSquare(right, "sin"); ok && samePathExpr(leftArg, rightArg) {
					return ast.NewCall("cos", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), leftArg))
				}
			}
			if leftArg, ok := matchPathTrigSquare(left, "sin"); ok {
				if rightArg, ok := matchPathTrigSquare(right, "cos"); ok && samePathExpr(leftArg, rightArg) {
					return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("cos", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), leftArg))}
				}
			}
			if leftArg, ok := matchPathTrigSelfProduct(left, "cos"); ok {
				if rightArg, ok := matchPathTrigSelfProduct(right, "sin"); ok && samePathExpr(leftArg, rightArg) {
					return ast.NewCall("cos", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), leftArg))
				}
			}
			if leftArg, ok := matchPathTrigSelfProduct(left, "sin"); ok {
				if rightArg, ok := matchPathTrigSelfProduct(right, "cos"); ok && samePathExpr(leftArg, rightArg) {
					return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("cos", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), leftArg))}
				}
			}
		case ast.BinaryAdd:
			if leftSinArg, leftCosArg, ok := matchPathTrigProduct(left); ok {
				if rightSinArg, rightCosArg, ok := matchPathTrigProduct(right); ok &&
					samePathExpr(leftSinArg, leftCosArg) &&
					samePathExpr(rightSinArg, rightCosArg) &&
					samePathExpr(leftSinArg, rightSinArg) {
					return ast.NewCall("sin", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), leftSinArg))
				}
			}
		case ast.BinaryMul:
			if coeff, ok := left.(*ast.NumberLiteral); ok && coeff != nil && coeff.Value != nil && coeff.Value.Cmp(big.NewRat(2, 1)) == 0 {
				if sinArg, cosArg, ok := matchPathTrigProduct(right); ok && samePathExpr(sinArg, cosArg) {
					return ast.NewCall("sin", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), sinArg))
				}
			}
			if coeff, ok := right.(*ast.NumberLiteral); ok && coeff != nil && coeff.Value != nil && coeff.Value.Cmp(big.NewRat(2, 1)) == 0 {
				if sinArg, cosArg, ok := matchPathTrigProduct(left); ok && samePathExpr(sinArg, cosArg) {
					return ast.NewCall("sin", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), sinArg))
				}
			}
		}
		return rewriteNeutralElements(&ast.BinaryExpr{Op: e.Op, Left: left, Right: right})
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = simplifyComplexPathDisplayAST(arg)
		}
		return ast.NewCall(e.Callee.Name, args...)
	default:
		return expr
	}
}

func formatComplexPathExpr(expr ast.Expr, variable string) (string, error) {
	cleaned := normalizeStandaloneExpr(cloneExprAST(expr), variable)
	cleaned = simplifyKnownConstantCallsAST(rewriteNeutralElements(cleaned))
	cleaned = rewriteComplexLiteralsForDisplay(cleaned)
	cleaned = simplifyComplexPathDisplayAST(cleaned)
	return formatExpr(cleaned), nil
}

func formatComplexPathRealPart(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	cleaned := simplifyKnownConstantCallsAST(rewriteNeutralElements(cloneExprAST(expr)))
	cleaned = rewriteComplexLiteralsForDisplay(cleaned)
	cleaned = simplifyComplexPathDisplayAST(cleaned)
	return formatExpr(cleaned)
}

func parseComplexPathArg(expr, variable string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	return normalizeStandaloneExpr(parsed, variable), nil
}

func LinePathString(alphaExpr, betaExpr string) (string, error) {
	alpha, err := parseComplexPathArg(alphaExpr, "t")
	if err != nil {
		return "", err
	}
	beta, err := parseComplexPathArg(betaExpr, "t")
	if err != nil {
		return "", err
	}
	t := ast.NewVariable("t")
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	gamma := ast.NewAdd(ast.NewMul(ast.NewSub(one, t), alpha), ast.NewMul(t, beta))
	body, err := formatComplexPathExpr(gamma, "t")
	if err != nil {
		return "", err
	}
	return "gamma(t) = " + body + ", t in R", nil
}

func SegmentPathString(alphaExpr, betaExpr string) (string, error) {
	out, err := LinePathString(alphaExpr, betaExpr)
	if err != nil {
		return "", err
	}
	return strings.Replace(out, "t in R", "t in [0,1]", 1), nil
}

func CirclePathString(centerExpr, radiusExpr string) (string, error) {
	center, err := parseComplexPathArg(centerExpr, "t")
	if err != nil {
		return "", err
	}
	radius, err := parseComplexPathArg(radiusExpr, "t")
	if err != nil {
		return "", err
	}
	t := ast.NewVariable("t")
	unitCircle := ast.NewAdd(ast.NewCall("cos", t), ast.NewMul(ast.NewVariable("i"), ast.NewCall("sin", t)))
	gamma := ast.NewAdd(center, ast.NewMul(radius, unitCircle))
	body, err := formatComplexPathExpr(gamma, "t")
	if err != nil {
		return "", err
	}
	return "gamma(t) = " + body + ", t in [0,2*pi]", nil
}

func ArcPathString(centerExpr, radiusExpr, startExpr, endExpr string) (string, error) {
	center, err := parseComplexPathArg(centerExpr, "t")
	if err != nil {
		return "", err
	}
	radius, err := parseComplexPathArg(radiusExpr, "t")
	if err != nil {
		return "", err
	}
	start, err := parseComplexPathArg(startExpr, "t")
	if err != nil {
		return "", err
	}
	end, err := parseComplexPathArg(endExpr, "t")
	if err != nil {
		return "", err
	}
	t := ast.NewVariable("t")
	unitCircle := ast.NewAdd(ast.NewCall("cos", t), ast.NewMul(ast.NewVariable("i"), ast.NewCall("sin", t)))
	gamma := ast.NewAdd(center, ast.NewMul(radius, unitCircle))
	body, err := formatComplexPathExpr(gamma, "t")
	if err != nil {
		return "", err
	}
	startStr := formatExpr(simplifyKnownConstantCallsAST(rewriteNeutralElements(start)))
	endStr := formatExpr(simplifyKnownConstantCallsAST(rewriteNeutralElements(end)))
	return "gamma(t) = " + body + ", t in [" + startStr + "," + endStr + "]", nil
}

func EllipsePathString(aExpr, bExpr string) (string, error) {
	a, err := parseComplexPathArg(aExpr, "t")
	if err != nil {
		return "", err
	}
	b, err := parseComplexPathArg(bExpr, "t")
	if err != nil {
		return "", err
	}
	t := ast.NewVariable("t")
	gamma := ast.NewAdd(ast.NewMul(a, ast.NewCall("cos", t)), ast.NewMul(ast.NewVariable("i"), ast.NewMul(b, ast.NewCall("sin", t))))
	body, err := formatComplexPathExpr(gamma, "t")
	if err != nil {
		return "", err
	}
	return "gamma(t) = " + body + ", t in [0,2*pi]", nil
}

func ParabolaPathString(aExpr string) (string, error) {
	a, err := parseComplexPathArg(aExpr, "t")
	if err != nil {
		return "", err
	}
	t := ast.NewVariable("t")
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	gamma := ast.NewAdd(ast.NewMul(a, ast.NewPower(t, two)), ast.NewMul(two, ast.NewMul(ast.NewVariable("i"), ast.NewMul(a, t))))
	body, err := formatComplexPathExpr(gamma, "t")
	if err != nil {
		return "", err
	}
	return "gamma(t) = " + body + ", t in R", nil
}

func HyperbolaPathString(aExpr, bExpr string) (string, error) {
	a, err := parseComplexPathArg(aExpr, "t")
	if err != nil {
		return "", err
	}
	b, err := parseComplexPathArg(bExpr, "t")
	if err != nil {
		return "", err
	}
	t := ast.NewVariable("t")
	gamma := ast.NewAdd(ast.NewMul(a, ast.NewCall("cosh", t)), ast.NewMul(ast.NewVariable("i"), ast.NewMul(b, ast.NewCall("sinh", t))))
	body, err := formatComplexPathExpr(gamma, "t")
	if err != nil {
		return "", err
	}
	return "gamma(t) = " + body + ", t in R", nil
}

func ImagePathString(mapExpr, pathExpr, mapVar, param string) (string, error) {
	mapVar = normalizeStandaloneVariable(mapVar, "z")
	param = normalizeStandaloneVariable(param, "t")

	fAST, err := parseStandaloneExpr(mapExpr)
	if err != nil {
		return "", err
	}
	fAST = normalizeStandaloneExpr(fAST, mapVar)

	gammaAST, _, err := parseComplexPathExpr(pathExpr, param)
	if err != nil {
		return "", err
	}

	composed := substituteSymbolAST(cloneExprAST(fAST), mapVar, cloneExprAST(gammaAST))
	composed = normalizeStandaloneExpr(rewriteNeutralElements(composed), param)
	composed = simplifyKnownConstantCallsAST(composed)

	pathStr, err := formatComplexPathExpr(gammaAST, param)
	if err != nil {
		return "", err
	}
	imageStr, err := formatComplexPathExpr(composed, param)
	if err != nil {
		return "", err
	}
	parts := []string{
		"gamma(" + param + ") = " + pathStr,
		"w(" + param + ") = " + imageStr,
	}

	if cc, err := evalStandaloneComplexSymbolicExpr(composed); err == nil && cc != nil {
		parts = append(parts,
			"u("+param+") = "+formatComplexPathRealPart(cc.Re, param),
			"v("+param+") = "+formatComplexPathRealPart(cc.Im, param),
		)
	}

	return strings.Join(parts, "; "), nil
}
