package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

var (
	halfRat = big.NewRat(1, 2)
	twoRat  = big.NewRat(2, 1)
	fourRat = big.NewRat(4, 1)
)

func isHypergeometric1F1LikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "hyp1f1", "hypergeometric1f1", "kummerm":
		return true
	default:
		return false
	}
}

func isHypergeometricULikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "hyperu", "kummeru", "hypergeometricu", "tricomiu":
		return true
	default:
		return false
	}
}

func isWhittakerMLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "whittakerm", "whittaker_m":
		return true
	default:
		return false
	}
}

func isWhittakerWLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "whittakerw", "whittaker_w":
		return true
	default:
		return false
	}
}

func isWhittakerLikeName(name string) bool {
	return isWhittakerMLikeName(name) || isWhittakerWLikeName(name)
}

func isBesselILikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "besseli", "bessel_i":
		return true
	default:
		return false
	}
}

func isBesselJLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "besselj", "bessel_j":
		return true
	default:
		return false
	}
}

func isBesselYLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "bessely", "bessel_y":
		return true
	default:
		return false
	}
}

func isHankelH1LikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "hankelh1", "hankel_h1", "hankel1", "besselh1", "bessel_h1":
		return true
	default:
		return false
	}
}

func isHankelH2LikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "hankelh2", "hankel_h2", "hankel2", "besselh2", "bessel_h2":
		return true
	default:
		return false
	}
}

func isBesselKLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "besselk", "bessel_k":
		return true
	default:
		return false
	}
}

func isBesselLikeName(name string) bool {
	return isBesselILikeName(name) || isBesselJLikeName(name) || isBesselYLikeName(name) || isBesselKLikeName(name) || isHankelH1LikeName(name) || isHankelH2LikeName(name)
}

func isBesselBranchCutLikeName(name string) bool {
	return isBesselYLikeName(name) || isBesselKLikeName(name) || isHankelH1LikeName(name) || isHankelH2LikeName(name)
}

func isLaguerreLikeName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "laguerrel", "laguerre_l":
		return true
	default:
		return false
	}
}

func isConfluentHypergeometricLikeName(name string) bool {
	return isHypergeometric1F1LikeName(name) || isHypergeometricULikeName(name)
}

func isSlaterSpecialLikeName(name string) bool {
	return isConfluentHypergeometricLikeName(name) || isWhittakerLikeName(name) || isBesselLikeName(name) || isLaguerreLikeName(name)
}

func containsConfluentHypergeometricLikeCall(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return containsConfluentHypergeometricLikeCall(e.Expr)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		return containsConfluentHypergeometricLikeCall(e.Left) || containsConfluentHypergeometricLikeCall(e.Right)
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return false
		}
		if isSlaterSpecialLikeName(e.Callee.Name) {
			return true
		}
		for _, arg := range e.Args {
			if containsConfluentHypergeometricLikeCall(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func rewriteConfluentHypergeometricCallsAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteConfluentHypergeometricCallsAST(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		return &ast.BinaryExpr{Op: e.Op, Left: rewriteConfluentHypergeometricCallsAST(e.Left), Right: rewriteConfluentHypergeometricCallsAST(e.Right)}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteConfluentHypergeometricCallsAST(arg)
		}
		call := &ast.CallExpr{Callee: &ast.Symbol{Name: canonicalSpecialOutputFunctionName(e.Callee.Name)}, Args: args}
		if reduced := reduceConfluentHypergeometricCall(call); reduced != nil {
			return rewriteConfluentHypergeometricCallsAST(reduced)
		}
		return call
	default:
		return expr
	}
}

func reduceConfluentHypergeometricCall(call *ast.CallExpr) ast.Expr {
	if call == nil || call.Callee == nil {
		return nil
	}
	switch call.Callee.Name {
	case "Hypergeometric1F1":
		if len(call.Args) != 3 {
			return nil
		}
		a, b, z := call.Args[0], call.Args[1], call.Args[2]
		if sameExprAST(a, b) {
			return ast.NewCall("exp", cloneExprAST(z))
		}
		if isZeroAST(z) || isZeroAST(a) {
			return oneExprAST()
		}
		if u, ok := stripLeadingUnaryMinus(z); ok && exprEqualsAddConst(b, a, big.NewRat(1, 1)) {
			return ast.NewMul(cloneExprAST(a), ast.NewMul(ast.NewPower(cloneExprAST(u), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(a)}), ast.NewCall("gamma", cloneExprAST(a), cloneExprAST(u))))
		}
		if sameHalf(a) && sameThreeHalves(b) {
			if u, ok := stripNegSquareAST(z); ok {
				return ast.NewDiv(ast.NewCall("erf", cloneExprAST(u)), cloneExprAST(u))
			}
		}
		if exprEqualsScaled(b, a, twoRat) {
			return ast.NewMul(
				ast.NewCall("exp", ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))),
				ast.NewMul(
					ast.NewPower(ast.NewDiv(cloneExprAST(z), ratLiteralAST(fourRat)), ast.NewSub(ratLiteralAST(halfRat), cloneExprAST(a))),
					ast.NewMul(
						ast.NewCall("Gamma", ast.NewAdd(cloneExprAST(a), ratLiteralAST(halfRat))),
						ast.NewCall("BesselI", ast.NewSub(cloneExprAST(a), ratLiteralAST(halfRat)), ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))),
					),
				),
			)
		}
		if n, ok := integerExpr(a); ok && n <= 0 {
			if alpha, ok := stripLeadingConstAddAST(b, big.NewRat(1, 1)); ok {
				deg := int(-n)
				coeff := ast.NewDiv(ast.NewNumberLiteral(factorialRat(deg)), pochhammerAST(ast.NewAdd(cloneExprAST(alpha), oneExprAST()), deg))
				return ast.NewMul(coeff, ast.NewCall("LaguerreL", ast.NewNumberLiteral(big.NewRat(int64(deg), 1)), cloneExprAST(alpha), cloneExprAST(z)))
			}
		}
		return nil
	case "HypergeometricU":
		if len(call.Args) != 3 {
			return nil
		}
		a, b, z := call.Args[0], call.Args[1], call.Args[2]
		if reduced := reduceTricomiUToGammaIncAST(a, b, z); reduced != nil {
			return reduced
		}
		if sameHalf(a) && sameHalf(b) {
			if u, ok := stripSquareAST(z); ok {
				return ast.NewMul(ratLiteralAST(twoRat), ast.NewMul(ast.NewCall("exp", cloneExprAST(z)), ast.NewCall("erfc", cloneExprAST(u))))
			}
		}
		if exprEqualsScaled(b, a, twoRat) {
			return ast.NewMul(
				ast.NewCall("exp", ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))),
				ast.NewMul(
					ast.NewPower(cloneExprAST(z), ast.NewSub(ratLiteralAST(halfRat), cloneExprAST(a))),
					ast.NewMul(
						ast.NewPower(ast.NewCall("sqrt", &ast.Symbol{Name: "pi"}), &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: oneExprAST()}),
						ast.NewCall("BesselK", ast.NewSub(cloneExprAST(a), ratLiteralAST(halfRat)), ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))),
					),
				),
			)
		}
		if n, ok := integerExpr(a); ok && n <= 0 {
			if alpha, ok := stripLeadingConstAddAST(b, big.NewRat(1, 1)); ok {
				deg := int(-n)
				var coeff ast.Expr = ast.NewNumberLiteral(factorialRat(deg))
				if deg%2 == 1 {
					coeff = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: coeff}
				}
				return ast.NewMul(coeff, ast.NewCall("LaguerreL", ast.NewNumberLiteral(big.NewRat(int64(deg), 1)), cloneExprAST(alpha), cloneExprAST(z)))
			}
		}
		if reduced := reduceUContinuationAST(a, b, z); reduced != nil {
			return reduced
		}
		return nil
	case "WhittakerM":
		if len(call.Args) != 3 {
			return nil
		}
		if reduced := reduceWhittakerContinuationAST(true, call.Args[0], call.Args[1], call.Args[2]); reduced != nil {
			return reduced
		}
		return nil
	case "WhittakerW":
		if len(call.Args) != 3 {
			return nil
		}
		if reduced := reduceWhittakerContinuationAST(false, call.Args[0], call.Args[1], call.Args[2]); reduced != nil {
			return reduced
		}
		if reduced := reduceWhittakerWToGammaIncAST(call.Args[0], call.Args[1], call.Args[2]); reduced != nil {
			return reduced
		}
		return nil
	case "LaguerreL":
		if len(call.Args) == 3 {
			if n, ok := integerExpr(call.Args[0]); ok && n == 0 {
				return oneExprAST()
			}
		}
		return nil
	default:
		return nil
	}
}

func slaterSpecialDerivativeAST(call *ast.CallExpr, variable string, diffArg func(ast.Expr, string) (ast.Expr, error)) (ast.Expr, bool, error) {
	if call == nil || call.Callee == nil {
		return nil, false, nil
	}
	name := canonicalSpecialOutputFunctionName(call.Callee.Name)
	switch name {
	case "Hypergeometric2F1":
		if len(call.Args) != 4 {
			return nil, true, nil
		}
		if containsVariable(call.Args[0], variable) || containsVariable(call.Args[1], variable) || containsVariable(call.Args[2], variable) {
			return nil, true, fmt.Errorf("Hypergeometric2F1 parameter differentiation is not supported")
		}
		argDeriv, err := diffArg(call.Args[3], variable)
		if err != nil {
			return nil, true, err
		}
		outer := ast.NewMul(
			ast.NewDiv(ast.NewMul(cloneExprAST(call.Args[0]), cloneExprAST(call.Args[1])), cloneExprAST(call.Args[2])),
			ast.NewCall(
				"Hypergeometric2F1",
				ast.NewAdd(cloneExprAST(call.Args[0]), oneExprAST()),
				ast.NewAdd(cloneExprAST(call.Args[1]), oneExprAST()),
				ast.NewAdd(cloneExprAST(call.Args[2]), oneExprAST()),
				cloneExprAST(call.Args[3]),
			),
		)
		return multiplyByDerivative(outer, argDeriv), true, nil
	case "Hypergeometric1F1", "HypergeometricU":
		if len(call.Args) != 3 {
			return nil, true, nil
		}
		argDeriv, err := diffArg(call.Args[2], variable)
		if err != nil {
			return nil, true, err
		}
		deriv, err := confluentHypergeometricDerivativeAST(call, variable, argDeriv)
		return deriv, true, err
	case "WhittakerM":
		if len(call.Args) != 3 {
			return nil, true, nil
		}
		k, m, z := cloneExprAST(call.Args[0]), cloneExprAST(call.Args[1]), cloneExprAST(call.Args[2])
		argDeriv, err := diffArg(call.Args[2], variable)
		if err != nil {
			return nil, true, err
		}
		outer := ast.NewDiv(
			ast.NewSub(
				ast.NewMul(ast.NewAdd(ast.NewAdd(cloneExprAST(m), cloneExprAST(k)), ratLiteralAST(halfRat)), ast.NewCall("WhittakerM", ast.NewAdd(cloneExprAST(k), oneExprAST()), cloneExprAST(m), cloneExprAST(z))),
				ast.NewMul(ast.NewSub(cloneExprAST(k), ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))), ast.NewCall("WhittakerM", cloneExprAST(k), cloneExprAST(m), cloneExprAST(z))),
			),
			cloneExprAST(z),
		)
		return multiplyByDerivative(outer, argDeriv), true, nil
	case "WhittakerW":
		if len(call.Args) != 3 {
			return nil, true, nil
		}
		k, m, z := cloneExprAST(call.Args[0]), cloneExprAST(call.Args[1]), cloneExprAST(call.Args[2])
		argDeriv, err := diffArg(call.Args[2], variable)
		if err != nil {
			return nil, true, err
		}
		outer := ast.NewDiv(
			ast.NewSub(
				ast.NewMul(ast.NewSub(ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat)), cloneExprAST(k)), ast.NewCall("WhittakerW", cloneExprAST(k), cloneExprAST(m), cloneExprAST(z))),
				ast.NewCall("WhittakerW", ast.NewAdd(cloneExprAST(k), oneExprAST()), cloneExprAST(m), cloneExprAST(z)),
			),
			cloneExprAST(z),
		)
		return multiplyByDerivative(outer, argDeriv), true, nil
	case "BesselI":
		if len(call.Args) != 2 {
			return nil, true, nil
		}
		argDeriv, err := diffArg(call.Args[1], variable)
		if err != nil {
			return nil, true, err
		}
		outer := ast.NewMul(ratLiteralAST(halfRat), ast.NewAdd(ast.NewCall("BesselI", ast.NewSub(cloneExprAST(call.Args[0]), oneExprAST()), cloneExprAST(call.Args[1])), ast.NewCall("BesselI", ast.NewAdd(cloneExprAST(call.Args[0]), oneExprAST()), cloneExprAST(call.Args[1]))))
		return multiplyByDerivative(outer, argDeriv), true, nil
	case "BesselJ", "BesselY", "HankelH1", "HankelH2":
		if len(call.Args) != 2 {
			return nil, true, nil
		}
		argDeriv, err := diffArg(call.Args[1], variable)
		if err != nil {
			return nil, true, err
		}
		outer := ast.NewMul(ratLiteralAST(halfRat), ast.NewSub(ast.NewCall(name, ast.NewSub(cloneExprAST(call.Args[0]), oneExprAST()), cloneExprAST(call.Args[1])), ast.NewCall(name, ast.NewAdd(cloneExprAST(call.Args[0]), oneExprAST()), cloneExprAST(call.Args[1]))))
		return multiplyByDerivative(outer, argDeriv), true, nil
	case "BesselK":
		if len(call.Args) != 2 {
			return nil, true, nil
		}
		argDeriv, err := diffArg(call.Args[1], variable)
		if err != nil {
			return nil, true, err
		}
		outer := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(ratLiteralAST(halfRat), ast.NewAdd(ast.NewCall("BesselK", ast.NewSub(cloneExprAST(call.Args[0]), oneExprAST()), cloneExprAST(call.Args[1])), ast.NewCall("BesselK", ast.NewAdd(cloneExprAST(call.Args[0]), oneExprAST()), cloneExprAST(call.Args[1]))))}
		return multiplyByDerivative(outer, argDeriv), true, nil
	case "LaguerreL":
		if len(call.Args) != 3 {
			return nil, true, nil
		}
		argDeriv, err := diffArg(call.Args[2], variable)
		if err != nil {
			return nil, true, err
		}
		outer := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("LaguerreL", ast.NewSub(cloneExprAST(call.Args[0]), oneExprAST()), ast.NewAdd(cloneExprAST(call.Args[1]), oneExprAST()), cloneExprAST(call.Args[2]))}
		return multiplyByDerivative(outer, argDeriv), true, nil
	default:
		return nil, false, nil
	}
}

func isZeroAST(expr ast.Expr) bool {
	if expr == nil {
		return true
	}
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		return rat.Sign() == 0
	}
	return false
}

func simplifyConfluentHypergeometricConstantCall(call *ast.CallExpr) ast.Expr {
	if call == nil || call.Callee == nil {
		return nil
	}
	switch canonicalSpecialOutputFunctionName(call.Callee.Name) {
	case "Hypergeometric1F1":
		if len(call.Args) != 3 {
			return nil
		}
		if isZeroAST(call.Args[2]) || isZeroAST(call.Args[0]) {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		if sameExprAST(call.Args[0], call.Args[1]) {
			return ast.NewCall("exp", cloneExprAST(call.Args[2]))
		}
		return nil
	case "LaguerreL":
		if len(call.Args) == 3 {
			if n, ok := integerExpr(call.Args[0]); ok && n == 0 {
				return ast.NewNumberLiteral(big.NewRat(1, 1))
			}
		}
		return nil
	default:
		return nil
	}
}

func confluentHypergeometricDerivativeAST(call *ast.CallExpr, variable string, argDeriv ast.Expr) (ast.Expr, error) {
	if call == nil || call.Callee == nil || len(call.Args) != 3 {
		return nil, nil
	}
	a := cloneExprAST(call.Args[0])
	b := cloneExprAST(call.Args[1])
	z := cloneExprAST(call.Args[2])
	var outer ast.Expr
	switch canonicalSpecialOutputFunctionName(call.Callee.Name) {
	case "Hypergeometric1F1":
		outer = ast.NewMul(ast.NewDiv(a, b), ast.NewCall("Hypergeometric1F1", ast.NewAdd(cloneExprAST(a), oneExprAST()), ast.NewAdd(cloneExprAST(b), oneExprAST()), z))
	case "HypergeometricU":
		outer = ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a}, ast.NewCall("HypergeometricU", ast.NewAdd(cloneExprAST(a), oneExprAST()), ast.NewAdd(cloneExprAST(b), oneExprAST()), z))
	default:
		return nil, nil
	}
	return multiplyByDerivative(outer, argDeriv), nil
}

func reduceUContinuationAST(a, b, z ast.Expr) ast.Expr {
	base, winding, ok := stripContinuationArgument(z)
	if !ok {
		return nil
	}
	if winding == 0 {
		return ast.NewCall("HypergeometricU", cloneExprAST(a), cloneExprAST(b), cloneExprAST(base))
	}
	phase := continuationPhaseAST(cloneExprAST(b), -winding)
	coeffM := ast.NewMul(
		ast.NewSub(oneExprAST(), cloneExprAST(phase)),
		ast.NewDiv(ast.NewCall("Gamma", ast.NewSub(oneExprAST(), cloneExprAST(b))), ast.NewCall("Gamma", ast.NewSub(ast.NewAdd(oneExprAST(), cloneExprAST(a)), cloneExprAST(b)))),
	)
	return ast.NewAdd(
		ast.NewMul(coeffM, ast.NewCall("Hypergeometric1F1", cloneExprAST(a), cloneExprAST(b), cloneExprAST(base))),
		ast.NewMul(phase, ast.NewCall("HypergeometricU", cloneExprAST(a), cloneExprAST(b), cloneExprAST(base))),
	)
}

func reduceWhittakerMDefinitionAST(k, m, z ast.Expr) ast.Expr {
	a := ast.NewSub(ast.NewAdd(ratLiteralAST(halfRat), cloneExprAST(m)), cloneExprAST(k))
	b := ast.NewAdd(oneExprAST(), ast.NewMul(ratLiteralAST(twoRat), cloneExprAST(m)))
	return ast.NewMul(
		ast.NewCall("exp", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))}),
		ast.NewMul(
			ast.NewPower(cloneExprAST(z), ast.NewAdd(cloneExprAST(m), ratLiteralAST(halfRat))),
			ast.NewCall("Hypergeometric1F1", a, b, cloneExprAST(z)),
		),
	)
}

func reduceWhittakerWDefinitionAST(k, m, z ast.Expr) ast.Expr {
	a := ast.NewSub(ast.NewAdd(ratLiteralAST(halfRat), cloneExprAST(m)), cloneExprAST(k))
	b := ast.NewAdd(oneExprAST(), ast.NewMul(ratLiteralAST(twoRat), cloneExprAST(m)))
	return ast.NewMul(
		ast.NewCall("exp", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))}),
		ast.NewMul(
			ast.NewPower(cloneExprAST(z), ast.NewAdd(cloneExprAST(m), ratLiteralAST(halfRat))),
			ast.NewCall("HypergeometricU", a, b, cloneExprAST(z)),
		),
	)
}

func reduceWhittakerWToGammaIncAST(k, m, z ast.Expr) ast.Expr {
	base, ok := extractHalfBaseAST(m)
	if !(exprDifferenceEqualsConst(m, k, halfRat) || (ok && exprEqualsHalfBaseMinusConstAST(k, base, oneExprAST()))) {
		return nil
	}
	twoM := ast.NewMul(ratLiteralAST(twoRat), cloneExprAST(m))
	return ast.NewMul(
		ast.NewCall("exp", ast.NewDiv(cloneExprAST(z), ratLiteralAST(twoRat))),
		ast.NewMul(
			ast.NewPower(cloneExprAST(z), ast.NewSub(ratLiteralAST(halfRat), cloneExprAST(m))),
			ast.NewCall("GammaInc", twoM, cloneExprAST(z)),
		),
	)
}

func reduceWhittakerContinuationAST(isM bool, k, m, z ast.Expr) ast.Expr {
	base, winding, ok := stripContinuationArgument(z)
	if !ok {
		return nil
	}
	if winding == 0 {
		name := "WhittakerW"
		if isM {
			name = "WhittakerM"
		}
		return ast.NewCall(name, cloneExprAST(k), cloneExprAST(m), cloneExprAST(base))
	}
	pref := continuationPhaseAST(ast.NewAdd(cloneExprAST(m), ratLiteralAST(halfRat)), winding)
	name := "WhittakerW"
	if isM {
		name = "WhittakerM"
		return ast.NewMul(pref, ast.NewCall(name, cloneExprAST(k), cloneExprAST(m), cloneExprAST(base)))
	}
	phase := continuationPhaseAST(ast.NewAdd(ast.NewMul(ratLiteralAST(twoRat), cloneExprAST(m)), oneExprAST()), -winding)
	coeffM := ast.NewMul(pref,
		ast.NewMul(
			ast.NewSub(oneExprAST(), cloneExprAST(phase)),
			ast.NewDiv(ast.NewCall("Gamma", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewMul(ratLiteralAST(twoRat), cloneExprAST(m))}), ast.NewCall("Gamma", ast.NewSub(ratLiteralAST(halfRat), ast.NewAdd(cloneExprAST(m), cloneExprAST(k))))),
		),
	)
	coeffW := ast.NewMul(pref, phase)
	return ast.NewAdd(
		ast.NewMul(coeffM, ast.NewCall("WhittakerM", cloneExprAST(k), cloneExprAST(m), cloneExprAST(base))),
		ast.NewMul(coeffW, ast.NewCall("WhittakerW", cloneExprAST(k), cloneExprAST(m), cloneExprAST(base))),
	)
}

func stripContinuationArgument(expr ast.Expr) (ast.Expr, int64, bool) {
	mul, ok := expr.(*ast.BinaryExpr)
	if !ok || mul.Op != ast.BinaryMul {
		return nil, 0, false
	}
	if n, ok := extractContinuationWinding(mul.Left); ok {
		return mul.Right, n, true
	}
	if n, ok := extractContinuationWinding(mul.Right); ok {
		return mul.Left, n, true
	}
	return nil, 0, false
}

func extractContinuationWinding(expr ast.Expr) (int64, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" || len(call.Args) != 1 {
		return 0, false
	}
	factors := flattenMulFactorsSlater(call.Args[0])
	numeric := big.NewRat(1, 1)
	piCount := 0
	iCount := 0
	for _, factor := range factors {
		switch f := factor.(type) {
		case *ast.NumberLiteral:
			if f == nil || f.Value == nil {
				return 0, false
			}
			numeric.Mul(numeric, f.Value)
		case *ast.Symbol:
			name := strings.ToLower(strings.TrimSpace(f.Name))
			switch name {
			case "pi":
				piCount++
			case "i":
				iCount++
			default:
				return 0, false
			}
		case *ast.ComplexLiteral:
			if f == nil {
				return 0, false
			}
			re, _ := f.Real.Rat(nil)
			im, _ := f.Imag.Rat(nil)
			if re == nil || im == nil {
				return 0, false
			}
			if re.Sign() == 0 && im.Cmp(big.NewRat(1, 1)) == 0 {
				iCount++
				continue
			}
			if re.Sign() == 0 && im.Cmp(big.NewRat(-1, 1)) == 0 {
				iCount++
				numeric.Neg(numeric)
				continue
			}
			return 0, false
		default:
			return 0, false
		}
	}
	if piCount != 1 || iCount != 1 {
		return 0, false
	}
	numeric.Quo(numeric, twoRat)
	if !numeric.IsInt() || !numeric.Num().IsInt64() {
		return 0, false
	}
	return numeric.Num().Int64(), true
}

func flattenMulFactorsSlater(expr ast.Expr) []ast.Expr {
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryMul {
		return append(flattenMulFactorsSlater(bin.Left), flattenMulFactorsSlater(bin.Right)...)
	}
	return []ast.Expr{expr}
}

func continuationPhaseAST(multiplier ast.Expr, winding int64) ast.Expr {
	if winding == 0 {
		return oneExprAST()
	}
	arg := ast.NewMul(
		ratLiteralAST(big.NewRat(2*winding, 1)),
		ast.NewMul(&ast.Symbol{Name: "pi"}, ast.NewMul(&ast.Symbol{Name: "i"}, cloneExprAST(multiplier))),
	)
	return ast.NewCall("exp", arg)
}

func stripLeadingConstAddAST(expr ast.Expr, c *big.Rat) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return nil, false
	}
	if rat, ok := asRat(bin.Left); ok && rat.Cmp(c) == 0 {
		return bin.Right, true
	}
	if rat, ok := asRat(bin.Right); ok && rat.Cmp(c) == 0 {
		return bin.Left, true
	}
	return nil, false
}

func exprEqualsAddConst(expr, base ast.Expr, c *big.Rat) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return false
	}
	if rat, ok := asRat(bin.Left); ok && rat.Cmp(c) == 0 && sameExprAST(bin.Right, base) {
		return true
	}
	if rat, ok := asRat(bin.Right); ok && rat.Cmp(c) == 0 && sameExprAST(bin.Left, base) {
		return true
	}
	return false
}

func exprEqualsScaled(expr, base ast.Expr, scale *big.Rat) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return false
	}
	if rat, ok := asRat(bin.Left); ok && rat.Cmp(scale) == 0 && sameExprAST(bin.Right, base) {
		return true
	}
	if rat, ok := asRat(bin.Right); ok && rat.Cmp(scale) == 0 && sameExprAST(bin.Left, base) {
		return true
	}
	return false
}

func exprDifferenceEqualsConst(left, right ast.Expr, c *big.Rat) bool {
	diff := ast.NewSub(cloneExprAST(left), cloneExprAST(right))
	simplified := simplifyOutputAST(normalizeForVerification(diff, "x"), "x")
	rat, ok := evalNumericRat(simplified)
	return ok && rat != nil && rat.Cmp(c) == 0
}

func extractHalfBaseAST(expr ast.Expr) (ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryDiv:
			if r, ok := asRat(e.Right); ok && r.Cmp(twoRat) == 0 {
				return e.Left, true
			}
		case ast.BinaryMul:
			if r, ok := asRat(e.Left); ok && r.Cmp(halfRat) == 0 {
				return e.Right, true
			}
			if r, ok := asRat(e.Right); ok && r.Cmp(halfRat) == 0 {
				return e.Left, true
			}
		}
	}
	return nil, false
}

func exprEqualsHalfBaseMinusConstAST(expr, base, c ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.BinaryDiv:
			if r, ok := asRat(e.Right); ok && r.Cmp(twoRat) == 0 {
				if sub, ok := e.Left.(*ast.BinaryExpr); ok && sub != nil && sub.Op == ast.BinarySub && sameExprAST(sub.Left, base) && sameExprAST(sub.Right, c) {
					return true
				}
			}
		case ast.BinaryMul:
			if r, ok := asRat(e.Left); ok && r.Cmp(halfRat) == 0 {
				if sub, ok := e.Right.(*ast.BinaryExpr); ok && sub != nil && sub.Op == ast.BinarySub && sameExprAST(sub.Left, base) && sameExprAST(sub.Right, c) {
					return true
				}
			}
			if r, ok := asRat(e.Right); ok && r.Cmp(halfRat) == 0 {
				if sub, ok := e.Left.(*ast.BinaryExpr); ok && sub != nil && sub.Op == ast.BinarySub && sameExprAST(sub.Left, base) && sameExprAST(sub.Right, c) {
					return true
				}
			}
		case ast.BinarySub:
			if sameExprAST(e.Left, mHalfOf(base)) && sameExprAST(e.Right, ratLiteralAST(halfRat)) {
				return true
			}
		}
	}
	return false
}

func mHalfOf(base ast.Expr) ast.Expr {
	return ast.NewDiv(cloneExprAST(base), ratLiteralAST(twoRat))
}

func stripSquareAST(expr ast.Expr) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	if rat, ok := asRat(pow.Right); ok && rat.Cmp(twoRat) == 0 {
		return pow.Left, true
	}
	return nil, false
}

func stripNegSquareAST(expr ast.Expr) (ast.Expr, bool) {
	if inner, ok := stripLeadingUnaryMinus(expr); ok {
		return stripSquareAST(inner)
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		if rat, ok := asRat(bin.Left); ok && rat.Cmp(big.NewRat(-1, 1)) == 0 {
			return stripSquareAST(bin.Right)
		}
		if rat, ok := asRat(bin.Right); ok && rat.Cmp(big.NewRat(-1, 1)) == 0 {
			return stripSquareAST(bin.Left)
		}
	}
	return nil, false
}

func sameHalf(expr ast.Expr) bool {
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		return rat.Cmp(halfRat) == 0
	}
	return false
}

func sameThreeHalves(expr ast.Expr) bool {
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		return rat.Cmp(big.NewRat(3, 2)) == 0
	}
	return false
}

func integerExpr(expr ast.Expr) (int64, bool) {
	rat, ok := evalNumericRat(expr)
	if !ok || rat == nil || !rat.IsInt() || !rat.Num().IsInt64() {
		return 0, false
	}
	return rat.Num().Int64(), true
}

func factorialRat(n int) *big.Rat {
	return new(big.Rat).SetInt(factorialBigInt(n))
}

func pochhammerAST(base ast.Expr, n int) ast.Expr {
	if n <= 0 {
		return oneExprAST()
	}
	out := cloneExprAST(base)
	for k := 1; k < n; k++ {
		out = ast.NewMul(out, ast.NewAdd(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(int64(k), 1))))
	}
	return out
}

func ratLiteralAST(r *big.Rat) ast.Expr {
	return ast.NewNumberLiteral(new(big.Rat).Set(r))
}
