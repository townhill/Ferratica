package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// TrigExpandString applies exact trigonometric expansion identities to a
// standalone expression. It expands angle-addition/subtraction, double-angle,
// power-reduction, and product-to-sum forms while preserving exact algebra.
func TrigExpandString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeTrigIdentityExpr(parsed, variable)
	expanded := fixedPointTrigRewrite(parsed, variable, trigExpandAST)
	return formatTrigIdentityStandaloneExpr(expanded, variable), nil
}

// TrigSimplifyString applies exact trigonometric simplification identities to a
// standalone expression. It simplifies Pythagorean identities, reverse
// angle-addition/double-angle forms, and product-to-sum/half-angle outputs.
func TrigSimplifyString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeTrigIdentityExpr(parsed, variable)
	simplified := fixedPointTrigRewrite(parsed, variable, trigSimplifyAST)
	return formatTrigIdentityStandaloneExpr(simplified, variable), nil
}

func formatTrigIdentityStandaloneExpr(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	return formatExpr(normalizeTrigIdentityExpr(cloneExprAST(expr), variable))
}

// normalizeTrigIdentityExpr is the cleanup pass of trigsimp and trigexpand. Their output is read
// as an identity on the real line with principal roots, so it runs the branch-safe modes of the
// output simplifier and the standalone normalizer: sqrt(1 - cos(u)^2) is |sin u|, not sin u, and
// (b^p)^q is b^(p*q) only where that is exact (Corless-Jeffrey, The Unwinding Number, p.32,
// Aslaksen test 2: sqrt(z^2) = z only for arg z in (-pi/2, pi/2]). The radicand may still be
// simplified under the root (Ferratica-82v4w).
func normalizeTrigIdentityExpr(expr ast.Expr, variable string) ast.Expr {
	cleaned := rewriteNeutralElements(simplifyOutputASTMode(expr, variable, true))
	return normalizeStandaloneExprMode(cleaned, variable, true)
}

func fixedPointTrigRewrite(expr ast.Expr, variable string, rewrite func(ast.Expr, string) ast.Expr) ast.Expr {
	current := cloneExprAST(expr)
	for i := 0; i < 12; i++ {
		next := rewrite(current, variable)
		next = normalizeTrigIdentityExpr(next, variable)
		if ast.FormatS(next) == ast.FormatS(current) {
			return next
		}
		current = next
	}
	return current
}

func trigExpandAST(expr ast.Expr, variable string) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: trigExpandAST(e.Expr, variable)}
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		left := trigExpandAST(e.Left, variable)
		right := trigExpandAST(e.Right, variable)
		cur := &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		if expanded := tryExpandTrigLocal(cur); expanded != nil {
			return expanded
		}
		return cur
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = trigExpandAST(arg, variable)
		}
		cur := &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}
		if expanded := tryExpandTrigLocal(cur); expanded != nil {
			return expanded
		}
		return cur
	default:
		return cloneExprAST(expr)
	}
}

func trigSimplifyAST(expr ast.Expr, variable string) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return nil
		}
		cur := &ast.UnaryExpr{Op: e.Op, Expr: trigSimplifyAST(e.Expr, variable)}
		if simplified := trySimplifyTrigLocal(cur); simplified != nil {
			return simplified
		}
		return cur
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		left := trigSimplifyAST(e.Left, variable)
		right := trigSimplifyAST(e.Right, variable)
		cur := &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		if simplified := trySimplifyTrigLocal(cur); simplified != nil {
			return simplified
		}
		return cur
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = trigSimplifyAST(arg, variable)
		}
		cur := &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}
		if simplified := trySimplifyTrigLocal(cur); simplified != nil {
			return simplified
		}
		return cur
	default:
		return cloneExprAST(expr)
	}
}

func tryExpandTrigLocal(expr ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.CallExpr:
		return tryExpandTrigCall(n)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryPow:
			return tryExpandTrigPower(n)
		}
	}
	return nil
}

func trySimplifyTrigLocal(expr ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.CallExpr:
		return trySimplifyTrigCall(n)
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			if inner, ok := n.Expr.(*ast.UnaryExpr); ok && inner != nil && inner.Op == ast.UnaryMinus {
				return inner.Expr
			}
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			if simplified := trySimplifyTrigProduct(n); simplified != nil {
				return simplified
			}
		case ast.BinaryAdd, ast.BinarySub:
			if simplified := trySimplifyTrigAdditive(n); simplified != nil {
				return simplified
			}
		}
	}
	return nil
}

func tryExpandTrigCall(call *ast.CallExpr) ast.Expr {
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	arg := call.Args[0]
	switch name {
	case "sin":
		if inner, neg := stripLeadingUnaryMinus(arg); neg {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: tryExpandTrigCall(ast.NewCall("sin", inner))}
		}
		if inner, ok := matchScaledArgument(arg, big.NewRat(2, 1)); ok {
			return scaledStandaloneExprAST(big.NewRat(2, 1), ast.NewMul(ast.NewCall("sin", inner), ast.NewCall("cos", cloneExprAST(inner))))
		}
		if a, b, subtract, ok := splitAdditiveArgument(arg); ok {
			first := ast.NewMul(ast.NewCall("sin", a), ast.NewCall("cos", b))
			second := ast.NewMul(ast.NewCall("cos", cloneExprAST(a)), ast.NewCall("sin", cloneExprAST(b)))
			if subtract {
				return ast.NewSub(first, second)
			}
			return ast.NewAdd(first, second)
		}
	case "cos":
		if inner, neg := stripLeadingUnaryMinus(arg); neg {
			return ast.NewCall("cos", inner)
		}
		if inner, ok := matchScaledArgument(arg, big.NewRat(2, 1)); ok {
			return ast.NewSub(
				ast.NewPower(ast.NewCall("cos", inner), ast.NewNumberLiteral(big.NewRat(2, 1))),
				ast.NewPower(ast.NewCall("sin", cloneExprAST(inner)), ast.NewNumberLiteral(big.NewRat(2, 1))),
			)
		}
		if a, b, subtract, ok := splitAdditiveArgument(arg); ok {
			first := ast.NewMul(ast.NewCall("cos", a), ast.NewCall("cos", b))
			second := ast.NewMul(ast.NewCall("sin", cloneExprAST(a)), ast.NewCall("sin", cloneExprAST(b)))
			if subtract {
				return ast.NewAdd(first, second)
			}
			return ast.NewSub(first, second)
		}
	case "tan":
		if inner, neg := stripLeadingUnaryMinus(arg); neg {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("tan", inner)}
		}
		if inner, ok := matchScaledArgument(arg, big.NewRat(2, 1)); ok {
			num := scaledStandaloneExprAST(big.NewRat(2, 1), ast.NewCall("tan", inner))
			den := ast.NewSub(oneExprAST(), ast.NewPower(ast.NewCall("tan", cloneExprAST(inner)), ast.NewNumberLiteral(big.NewRat(2, 1))))
			return ast.NewDiv(num, den)
		}
		if a, b, subtract, ok := splitAdditiveArgument(arg); ok {
			ta := ast.NewCall("tan", a)
			tb := ast.NewCall("tan", b)
			if subtract {
				return ast.NewDiv(
					ast.NewSub(ta, tb),
					ast.NewAdd(oneExprAST(), ast.NewMul(ast.NewCall("tan", cloneExprAST(a)), ast.NewCall("tan", cloneExprAST(b)))),
				)
			}
			return ast.NewDiv(
				ast.NewAdd(ta, tb),
				ast.NewSub(oneExprAST(), ast.NewMul(ast.NewCall("tan", cloneExprAST(a)), ast.NewCall("tan", cloneExprAST(b)))),
			)
		}
	}
	return nil
}

func tryExpandTrigPower(bin *ast.BinaryExpr) ast.Expr {
	if bin == nil || bin.Op != ast.BinaryPow {
		return nil
	}
	exp, ok := evalNumericRat(bin.Right)
	if !ok || exp == nil || exp.Cmp(big.NewRat(2, 1)) != 0 {
		return nil
	}
	call, ok := bin.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil
	}
	arg := cloneExprAST(call.Args[0])
	doubleArg := scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(arg))
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "sin":
		return ast.NewDiv(ast.NewSub(oneExprAST(), ast.NewCall("cos", doubleArg)), ast.NewNumberLiteral(big.NewRat(2, 1)))
	case "cos":
		return ast.NewDiv(ast.NewAdd(oneExprAST(), ast.NewCall("cos", doubleArg)), ast.NewNumberLiteral(big.NewRat(2, 1)))
	}
	return nil
}

func trySimplifyTrigCall(call *ast.CallExpr) ast.Expr {
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	arg := call.Args[0]
	if rat, ok := evalNumericRat(arg); ok && rat != nil {
		switch name {
		case "sin", "tan":
			if rat.Sign() == 0 {
				return zeroExprAST()
			}
		case "cos", "sec":
			if rat.Sign() == 0 {
				return oneExprAST()
			}
		}
	}
	if inner, neg := stripLeadingUnaryMinus(arg); neg {
		switch name {
		case "sin", "tan", "cot", "csc":
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall(call.Callee.Name, inner)}
		case "cos", "sec":
			return ast.NewCall(call.Callee.Name, inner)
		}
	}
	return nil
}

func trySimplifyTrigProduct(bin *ast.BinaryExpr) ast.Expr {
	coeff, factors := decomposeScaledFactors(bin)
	if coeff == nil || len(factors) != 2 {
		return nil
	}
	if argA, argB, ok := matchNamedTrigPairFactors(factors, "sin", "cos"); ok && sameExprAST(argA, argB) {
		scale := new(big.Rat).Quo(coeff, big.NewRat(2, 1))
		return scaledStandaloneExprAST(scale, ast.NewCall("sin", scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(argA))))
	}
	return nil
}

func trySimplifyTrigAdditive(bin *ast.BinaryExpr) ast.Expr {
	terms := collectScaledAdditiveTerms(bin)
	if len(terms) < 2 {
		return nil
	}

	for i := 0; i < len(terms); i++ {
		for j := i + 1; j < len(terms); j++ {
			if replacement, ok := matchTrigAdditivePair(terms[i], terms[j]); ok {
				next := replaceAdditiveTerms(terms, []int{i, j}, replacement)
				return buildAdditiveTermsExpr(next)
			}
		}
	}
	return nil
}

func matchTrigAdditivePair(a, b scaledTrigTerm) (scaledTrigTerm, bool) {
	if replacement, ok := matchPythagoreanPair(a, b); ok {
		return replacement, true
	}
	if replacement, ok := matchSecCscPair(a, b); ok {
		return replacement, true
	}
	if replacement, ok := matchDoubleAnglePair(a, b); ok {
		return replacement, true
	}
	if replacement, ok := matchAngleAdditionPair(a, b); ok {
		return replacement, true
	}
	if replacement, ok := matchProductToSumReversePair(a, b); ok {
		return replacement, true
	}
	if replacement, ok := matchHalfAngleReversePair(a, b); ok {
		return replacement, true
	}
	return scaledTrigTerm{}, false
}

func matchPythagoreanPair(a, b scaledTrigTerm) (scaledTrigTerm, bool) {
	if ratCmp(a.coeff, b.coeff) != 0 {
		return scaledTrigTerm{}, false
	}
	argA, okA := matchTrigSquareFactors(a.factors, "sin")
	argB, okB := matchTrigSquareFactors(b.factors, "cos")
	if okA && okB && sameExprAST(argA, argB) {
		return scaledTrigTerm{coeff: cloneTrigRat(a.coeff), factors: nil}, true
	}
	argA, okA = matchTrigSquareFactors(a.factors, "cos")
	argB, okB = matchTrigSquareFactors(b.factors, "sin")
	if okA && okB && sameExprAST(argA, argB) {
		return scaledTrigTerm{coeff: cloneTrigRat(a.coeff), factors: nil}, true
	}
	return scaledTrigTerm{}, false
}

func matchSecCscPair(a, b scaledTrigTerm) (scaledTrigTerm, bool) {
	two := big.NewRat(2, 1)
	if isConstantTerm(a) && ratCmp(a.coeff, b.coeff) == 0 && a.coeff.Sign() > 0 {
		if arg, ok := matchTrigSquareFactors(b.factors, "tan"); ok {
			return scaledTrigTerm{coeff: cloneTrigRat(a.coeff), factors: []ast.Expr{ast.NewPower(ast.NewCall("sec", cloneExprAST(arg)), ast.NewNumberLiteral(two))}}, true
		}
		if arg, ok := matchTrigSquareFactors(b.factors, "cot"); ok {
			return scaledTrigTerm{coeff: cloneTrigRat(a.coeff), factors: []ast.Expr{ast.NewPower(ast.NewCall("csc", cloneExprAST(arg)), ast.NewNumberLiteral(two))}}, true
		}
	}
	if isConstantTerm(b) && ratCmp(a.coeff, b.coeff) == 0 && b.coeff.Sign() > 0 {
		if arg, ok := matchTrigSquareFactors(a.factors, "tan"); ok {
			return scaledTrigTerm{coeff: cloneTrigRat(b.coeff), factors: []ast.Expr{ast.NewPower(ast.NewCall("sec", cloneExprAST(arg)), ast.NewNumberLiteral(two))}}, true
		}
		if arg, ok := matchTrigSquareFactors(a.factors, "cot"); ok {
			return scaledTrigTerm{coeff: cloneTrigRat(b.coeff), factors: []ast.Expr{ast.NewPower(ast.NewCall("csc", cloneExprAST(arg)), ast.NewNumberLiteral(two))}}, true
		}
	}

	if ratCmpAbs(a.coeff, b.coeff) == 0 {
		if argA, okA := matchTrigSquareFactors(a.factors, "sec"); okA {
			if argB, okB := matchTrigSquareFactors(b.factors, "tan"); okB && sameExprAST(argA, argB) && a.coeff.Sign() > 0 && b.coeff.Sign() < 0 {
				return scaledTrigTerm{coeff: cloneTrigRat(a.coeff), factors: nil}, true
			}
		}
		if argA, okA := matchTrigSquareFactors(a.factors, "csc"); okA {
			if argB, okB := matchTrigSquareFactors(b.factors, "cot"); okB && sameExprAST(argA, argB) && a.coeff.Sign() > 0 && b.coeff.Sign() < 0 {
				return scaledTrigTerm{coeff: cloneTrigRat(a.coeff), factors: nil}, true
			}
		}
		if argA, okA := matchTrigSquareFactors(a.factors, "tan"); okA {
			if argB, okB := matchTrigSquareFactors(b.factors, "sec"); okB && sameExprAST(argA, argB) && a.coeff.Sign() < 0 && b.coeff.Sign() > 0 {
				return scaledTrigTerm{coeff: cloneTrigRat(b.coeff), factors: nil}, true
			}
		}
		if argA, okA := matchTrigSquareFactors(a.factors, "cot"); okA {
			if argB, okB := matchTrigSquareFactors(b.factors, "csc"); okB && sameExprAST(argA, argB) && a.coeff.Sign() < 0 && b.coeff.Sign() > 0 {
				return scaledTrigTerm{coeff: cloneTrigRat(b.coeff), factors: nil}, true
			}
		}
	}
	return scaledTrigTerm{}, false
}

func matchDoubleAnglePair(a, b scaledTrigTerm) (scaledTrigTerm, bool) {
	if arg, ok := matchTrigSquareFactors(a.factors, "cos"); ok && isConstantTerm(b) {
		if out, ok := matchCosSquareLinearCombo(arg, a.coeff, b.coeff); ok {
			return out, true
		}
	}
	if arg, ok := matchTrigSquareFactors(b.factors, "cos"); ok && isConstantTerm(a) {
		if out, ok := matchCosSquareLinearCombo(arg, b.coeff, a.coeff); ok {
			return out, true
		}
	}
	if arg, ok := matchTrigSquareFactors(a.factors, "sin"); ok && isConstantTerm(b) {
		if out, ok := matchSinSquareLinearCombo(arg, a.coeff, b.coeff); ok {
			return out, true
		}
	}
	if arg, ok := matchTrigSquareFactors(b.factors, "sin"); ok && isConstantTerm(a) {
		if out, ok := matchSinSquareLinearCombo(arg, b.coeff, a.coeff); ok {
			return out, true
		}
	}

	argA, okA := matchTrigSquareFactors(a.factors, "cos")
	argB, okB := matchTrigSquareFactors(b.factors, "sin")
	if okA && okB && sameExprAST(argA, argB) && ratCmpAbs(a.coeff, b.coeff) == 0 {
		if a.coeff.Sign() > 0 && b.coeff.Sign() < 0 {
			return scaledTrigTerm{
				coeff:   cloneTrigRatAbs(a.coeff),
				factors: []ast.Expr{ast.NewCall("cos", scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(argA)))},
			}, true
		}
		if a.coeff.Sign() < 0 && b.coeff.Sign() > 0 {
			return scaledTrigTerm{
				coeff:   new(big.Rat).Neg(cloneTrigRatAbs(a.coeff)),
				factors: []ast.Expr{ast.NewCall("cos", scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(argA)))},
			}, true
		}
	}

	argA, okA = matchTrigSquareFactors(a.factors, "sin")
	argB, okB = matchTrigSquareFactors(b.factors, "cos")
	if okA && okB && sameExprAST(argA, argB) && ratCmpAbs(a.coeff, b.coeff) == 0 {
		if a.coeff.Sign() > 0 && b.coeff.Sign() < 0 {
			return scaledTrigTerm{
				coeff:   new(big.Rat).Neg(cloneTrigRatAbs(a.coeff)),
				factors: []ast.Expr{ast.NewCall("cos", scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(argA)))},
			}, true
		}
		if a.coeff.Sign() < 0 && b.coeff.Sign() > 0 {
			return scaledTrigTerm{
				coeff:   cloneTrigRatAbs(a.coeff),
				factors: []ast.Expr{ast.NewCall("cos", scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(argA)))},
			}, true
		}
	}
	return scaledTrigTerm{}, false
}

func matchAngleAdditionPair(a, b scaledTrigTerm) (scaledTrigTerm, bool) {
	if u, v, ok := matchNamedTrigPairFactors(a.factors, "sin", "cos"); ok {
		if u2, v2, ok2 := matchNamedTrigPairFactors(b.factors, "cos", "sin"); ok2 && sameExprAST(u, u2) && sameExprAST(v, v2) && ratCmpAbs(a.coeff, b.coeff) == 0 {
			scale := cloneTrigRatAbs(a.coeff)
			if a.coeff.Sign() == b.coeff.Sign() {
				if a.coeff.Sign() < 0 {
					scale.Neg(scale)
				}
				return scaledTrigTerm{
					coeff:   scale,
					factors: []ast.Expr{ast.NewCall("sin", ast.NewAdd(cloneExprAST(u), cloneExprAST(v)))},
				}, true
			}
			if a.coeff.Sign() < 0 {
				scale.Neg(scale)
			}
			return scaledTrigTerm{
				coeff:   scale,
				factors: []ast.Expr{ast.NewCall("sin", ast.NewSub(cloneExprAST(u), cloneExprAST(v)))},
			}, true
		}
	}

	if u, v, ok := matchNamedTrigPairFactors(a.factors, "cos", "cos"); ok {
		if u2, v2, ok2 := matchNamedTrigPairFactors(b.factors, "sin", "sin"); ok2 && sameExprAST(u, u2) && sameExprAST(v, v2) && ratCmpAbs(a.coeff, b.coeff) == 0 {
			scale := cloneTrigRatAbs(a.coeff)
			if a.coeff.Sign() == b.coeff.Sign() {
				if a.coeff.Sign() < 0 {
					scale.Neg(scale)
				}
				return scaledTrigTerm{
					coeff:   scale,
					factors: []ast.Expr{ast.NewCall("cos", ast.NewSub(cloneExprAST(u), cloneExprAST(v)))},
				}, true
			}
			if a.coeff.Sign() < 0 {
				scale.Neg(scale)
			}
			return scaledTrigTerm{
				coeff:   scale,
				factors: []ast.Expr{ast.NewCall("cos", ast.NewAdd(cloneExprAST(u), cloneExprAST(v)))},
			}, true
		}
	}
	return scaledTrigTerm{}, false
}

func matchProductToSumReversePair(a, b scaledTrigTerm) (scaledTrigTerm, bool) {
	if ratCmp(a.coeff, b.coeff) != 0 {
		return scaledTrigTerm{}, false
	}
	if leftA, rightA, subA, okA := extractSingleTrigAdditiveTerm(a.factors, "sin"); okA {
		if leftB, rightB, subB, okB := extractSingleTrigAdditiveTerm(b.factors, "sin"); okB {
			if !subA && subB && sameExprAST(leftA, leftB) && sameExprAST(rightA, rightB) {
				scale := new(big.Rat).Mul(cloneTrigRat(a.coeff), big.NewRat(2, 1))
				return scaledTrigTerm{
					coeff:   scale,
					factors: canonicalizeFactors([]ast.Expr{ast.NewCall("sin", cloneExprAST(leftA)), ast.NewCall("cos", cloneExprAST(rightA))}),
				}, true
			}
		}
	}

	if ratCmpAbs(a.coeff, b.coeff) != 0 {
		return scaledTrigTerm{}, false
	}
	if leftA, rightA, subA, okA := extractSingleTrigAdditiveTerm(a.factors, "cos"); okA {
		if leftB, rightB, subB, okB := extractSingleTrigAdditiveTerm(b.factors, "cos"); okB && sameExprAST(leftA, leftB) && sameExprAST(rightA, rightB) {
			scale := new(big.Rat).Mul(cloneTrigRatAbs(a.coeff), big.NewRat(2, 1))
			switch {
			case subA && !subB && a.coeff.Sign() == b.coeff.Sign():
				if a.coeff.Sign() < 0 {
					scale.Neg(scale)
				}
				return scaledTrigTerm{
					coeff:   scale,
					factors: canonicalizeFactors([]ast.Expr{ast.NewCall("cos", cloneExprAST(leftA)), ast.NewCall("cos", cloneExprAST(rightA))}),
				}, true
			case subA && !subB && a.coeff.Sign() == -b.coeff.Sign():
				if a.coeff.Sign() < 0 {
					scale.Neg(scale)
				}
				return scaledTrigTerm{
					coeff:   scale,
					factors: canonicalizeFactors([]ast.Expr{ast.NewCall("sin", cloneExprAST(leftA)), ast.NewCall("sin", cloneExprAST(rightA))}),
				}, true
			}
		}
	}
	return scaledTrigTerm{}, false
}

func matchHalfAngleReversePair(a, b scaledTrigTerm) (scaledTrigTerm, bool) {
	if !isConstantTerm(a) || !isSingleTrigCallTerm(b, "cos") {
		if !isConstantTerm(b) || !isSingleTrigCallTerm(a, "cos") {
			return scaledTrigTerm{}, false
		}
		a, b = b, a
	}
	if ratCmpAbs(a.coeff, b.coeff) != 0 {
		return scaledTrigTerm{}, false
	}
	cosArg := b.factors[0].(*ast.CallExpr).Args[0]
	inner, ok := matchScaledArgument(cosArg, big.NewRat(2, 1))
	if !ok {
		return scaledTrigTerm{}, false
	}
	scale := new(big.Rat).Mul(cloneTrigRatAbs(a.coeff), big.NewRat(2, 1))
	if a.coeff.Sign() > 0 && b.coeff.Sign() < 0 {
		return scaledTrigTerm{
			coeff:   scale,
			factors: []ast.Expr{ast.NewPower(ast.NewCall("sin", cloneExprAST(inner)), ast.NewNumberLiteral(big.NewRat(2, 1)))},
		}, true
	}
	if a.coeff.Sign() > 0 && b.coeff.Sign() > 0 {
		return scaledTrigTerm{
			coeff:   scale,
			factors: []ast.Expr{ast.NewPower(ast.NewCall("cos", cloneExprAST(inner)), ast.NewNumberLiteral(big.NewRat(2, 1)))},
		}, true
	}
	return scaledTrigTerm{}, false
}

func matchCosSquareLinearCombo(arg ast.Expr, trigCoeff, constCoeff *big.Rat) (scaledTrigTerm, bool) {
	if trigCoeff.Sign() == 0 || constCoeff.Sign() == 0 {
		return scaledTrigTerm{}, false
	}
	if ratCmpAbs(trigCoeff, new(big.Rat).Mul(cloneTrigRatAbs(constCoeff), big.NewRat(2, 1))) != 0 {
		return scaledTrigTerm{}, false
	}
	scale := new(big.Rat).Quo(cloneTrigRatAbs(trigCoeff), big.NewRat(2, 1))
	if trigCoeff.Sign() > 0 && constCoeff.Sign() < 0 {
		return scaledTrigTerm{
			coeff:   scale,
			factors: []ast.Expr{ast.NewCall("cos", scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(arg)))},
		}, true
	}
	return scaledTrigTerm{}, false
}

func matchSinSquareLinearCombo(arg ast.Expr, trigCoeff, constCoeff *big.Rat) (scaledTrigTerm, bool) {
	if trigCoeff.Sign() == 0 || constCoeff.Sign() == 0 {
		return scaledTrigTerm{}, false
	}
	if ratCmpAbs(trigCoeff, new(big.Rat).Mul(cloneTrigRatAbs(constCoeff), big.NewRat(2, 1))) != 0 {
		return scaledTrigTerm{}, false
	}
	scale := new(big.Rat).Quo(cloneTrigRatAbs(trigCoeff), big.NewRat(2, 1))
	if trigCoeff.Sign() < 0 && constCoeff.Sign() > 0 {
		return scaledTrigTerm{
			coeff:   scale,
			factors: []ast.Expr{ast.NewCall("cos", scaledStandaloneExprAST(big.NewRat(2, 1), cloneExprAST(arg)))},
		}, true
	}
	return scaledTrigTerm{}, false
}

type scaledTrigTerm struct {
	coeff   *big.Rat
	factors []ast.Expr
}

func collectScaledAdditiveTerms(expr ast.Expr) []scaledTrigTerm {
	out := make([]scaledTrigTerm, 0, 4)
	collectScaledAdditiveTermsInto(expr, big.NewRat(1, 1), &out)
	return out
}

func collectScaledAdditiveTermsInto(expr ast.Expr, scale *big.Rat, out *[]scaledTrigTerm) {
	if expr == nil {
		return
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			collectScaledAdditiveTermsInto(n.Expr, new(big.Rat).Neg(cloneTrigRat(scale)), out)
			return
		}
	case *ast.BinaryExpr:
		if n != nil {
			switch n.Op {
			case ast.BinaryAdd:
				collectScaledAdditiveTermsInto(n.Left, scale, out)
				collectScaledAdditiveTermsInto(n.Right, scale, out)
				return
			case ast.BinarySub:
				collectScaledAdditiveTermsInto(n.Left, scale, out)
				collectScaledAdditiveTermsInto(n.Right, new(big.Rat).Neg(cloneTrigRat(scale)), out)
				return
			}
		}
	}
	coeff, factors := decomposeScaledFactors(expr)
	*out = append(*out, scaledTrigTerm{
		coeff:   new(big.Rat).Mul(cloneTrigRat(scale), coeff),
		factors: factors,
	})
}

func replaceAdditiveTerms(terms []scaledTrigTerm, remove []int, replacement scaledTrigTerm) []scaledTrigTerm {
	drop := make(map[int]bool, len(remove))
	for _, idx := range remove {
		drop[idx] = true
	}
	out := make([]scaledTrigTerm, 0, len(terms)-len(remove)+1)
	for i, term := range terms {
		if drop[i] {
			continue
		}
		out = append(out, term)
	}
	if replacement.coeff != nil && replacement.coeff.Sign() != 0 {
		out = append(out, replacement)
	}
	return out
}

func buildAdditiveTermsExpr(terms []scaledTrigTerm) ast.Expr {
	var out ast.Expr
	for _, term := range terms {
		if term.coeff == nil || term.coeff.Sign() == 0 {
			continue
		}
		expr := scaledStandaloneExprAST(term.coeff, buildFactorsExpr(term.factors))
		if out == nil {
			out = expr
			continue
		}
		out = ast.NewAdd(out, expr)
	}
	if out == nil {
		return zeroExprAST()
	}
	return out
}

func decomposeScaledFactors(expr ast.Expr) (*big.Rat, []ast.Expr) {
	coeff := big.NewRat(1, 1)
	factors := make([]ast.Expr, 0, 4)
	collectScaledFactors(expr, coeff, &factors)
	return coeff, canonicalizeFactors(factors)
}

func collectScaledFactors(expr ast.Expr, coeff *big.Rat, factors *[]ast.Expr) {
	if expr == nil {
		return
	}
	if rat, ok := evalNumericRat(expr); ok && rat != nil {
		coeff.Mul(coeff, rat)
		return
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n != nil && n.Op == ast.UnaryMinus {
			coeff.Neg(coeff)
			collectScaledFactors(n.Expr, coeff, factors)
			return
		}
	case *ast.BinaryExpr:
		if n != nil {
			switch n.Op {
			case ast.BinaryMul:
				collectScaledFactors(n.Left, coeff, factors)
				collectScaledFactors(n.Right, coeff, factors)
				return
			case ast.BinaryDiv:
				if rat, ok := evalNumericRat(n.Right); ok && rat != nil && rat.Sign() != 0 {
					collectScaledFactors(n.Left, coeff, factors)
					coeff.Quo(coeff, rat)
					return
				}
			}
		}
	}
	*factors = append(*factors, cloneExprAST(expr))
}

func canonicalizeFactors(factors []ast.Expr) []ast.Expr {
	if len(factors) == 0 {
		return nil
	}
	out := make([]ast.Expr, len(factors))
	copy(out, factors)
	sort.Slice(out, func(i, j int) bool {
		return ast.FormatS(out[i]) < ast.FormatS(out[j])
	})
	return out
}

func buildFactorsExpr(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return oneExprAST()
	}
	out := cloneExprAST(factors[0])
	for i := 1; i < len(factors); i++ {
		out = ast.NewMul(out, cloneExprAST(factors[i]))
	}
	return out
}

func splitAdditiveArgument(expr ast.Expr) (ast.Expr, ast.Expr, bool, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return nil, nil, false, false
	}
	switch bin.Op {
	case ast.BinaryAdd:
		return cloneExprAST(bin.Left), cloneExprAST(bin.Right), false, true
	case ast.BinarySub:
		return cloneExprAST(bin.Left), cloneExprAST(bin.Right), true, true
	default:
		return nil, nil, false, false
	}
}

func matchScaledArgument(expr ast.Expr, want *big.Rat) (ast.Expr, bool) {
	coeff, factors := decomposeScaledFactors(expr)
	if ratCmp(coeff, want) != 0 || len(factors) != 1 {
		return nil, false
	}
	return cloneExprAST(factors[0]), true
}

func matchTrigSquareFactors(factors []ast.Expr, name string) (ast.Expr, bool) {
	if len(factors) == 1 {
		if pow, ok := factors[0].(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
			exp, ok := evalNumericRat(pow.Right)
			if ok && exp != nil && exp.Cmp(big.NewRat(2, 1)) == 0 {
				if call, ok := pow.Left.(*ast.CallExpr); ok && call != nil && call.Callee != nil && strings.EqualFold(call.Callee.Name, name) && len(call.Args) == 1 {
					return cloneExprAST(call.Args[0]), true
				}
			}
		}
	}
	if len(factors) == 2 {
		left, lok := factors[0].(*ast.CallExpr)
		right, rok := factors[1].(*ast.CallExpr)
		if lok && rok && left != nil && right != nil && left.Callee != nil && right.Callee != nil &&
			strings.EqualFold(left.Callee.Name, name) && strings.EqualFold(right.Callee.Name, name) &&
			len(left.Args) == 1 && len(right.Args) == 1 && sameExprAST(left.Args[0], right.Args[0]) {
			return cloneExprAST(left.Args[0]), true
		}
	}
	return nil, false
}

func matchNamedTrigPairFactors(factors []ast.Expr, first, second string) (ast.Expr, ast.Expr, bool) {
	if len(factors) != 2 {
		return nil, nil, false
	}
	callA, okA := factors[0].(*ast.CallExpr)
	callB, okB := factors[1].(*ast.CallExpr)
	if !okA || !okB || callA == nil || callB == nil || callA.Callee == nil || callB.Callee == nil || len(callA.Args) != 1 || len(callB.Args) != 1 {
		return nil, nil, false
	}
	if strings.EqualFold(callA.Callee.Name, first) && strings.EqualFold(callB.Callee.Name, second) {
		return cloneExprAST(callA.Args[0]), cloneExprAST(callB.Args[0]), true
	}
	if strings.EqualFold(callA.Callee.Name, second) && strings.EqualFold(callB.Callee.Name, first) {
		return cloneExprAST(callB.Args[0]), cloneExprAST(callA.Args[0]), true
	}
	return nil, nil, false
}

func extractSingleTrigAdditiveTerm(factors []ast.Expr, name string) (ast.Expr, ast.Expr, bool, bool) {
	if len(factors) != 1 {
		return nil, nil, false, false
	}
	call, ok := factors[0].(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || !strings.EqualFold(call.Callee.Name, name) || len(call.Args) != 1 {
		return nil, nil, false, false
	}
	left, right, subtract, ok := splitAdditiveArgument(call.Args[0])
	return left, right, subtract, ok
}

func isConstantTerm(term scaledTrigTerm) bool {
	return len(term.factors) == 0
}

func isSingleTrigCallTerm(term scaledTrigTerm, name string) bool {
	if len(term.factors) != 1 {
		return false
	}
	call, ok := term.factors[0].(*ast.CallExpr)
	return ok && call != nil && call.Callee != nil && strings.EqualFold(call.Callee.Name, name) && len(call.Args) == 1
}

func ratCmp(a, b *big.Rat) int {
	if a == nil && b == nil {
		return 0
	}
	if a == nil {
		return -1
	}
	if b == nil {
		return 1
	}
	return a.Cmp(b)
}

func ratCmpAbs(a, b *big.Rat) int {
	if a == nil || b == nil {
		return ratCmp(a, b)
	}
	return new(big.Rat).Abs(a).Cmp(new(big.Rat).Abs(b))
}

func cloneTrigRat(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	return new(big.Rat).Set(r)
}

func cloneTrigRatAbs(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	return new(big.Rat).Abs(r)
}
