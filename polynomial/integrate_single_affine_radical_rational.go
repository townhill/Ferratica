package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateSingleAffineRadicalRational is the complete genus-zero reduction
// for K(x, (a+b*x)^(1/q)).  With w^q=a+b*x,
//
//	x = (w^q-a)/b,       dx = q*w^(q-1)/b dw,
//
// every rational expression in x and rational powers of the one affine base
// becomes rational in w.  Acceptance is delegated to the verified rational
// core; this function performs no pattern-specific antiderivative matching.
// See Trager/images/Appendix/page_286.png--page_292.png for the simple-radical field
// reduction used here.
func tryIntegrateSingleAffineRadicalRational(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	presentation, ok := detectSingleAffineRadicalPresentation(expr, variable)
	if !ok || presentation.q < 2 || presentation.q > maxShiftedLinearPowerRoot || presentation.b.Sign() == 0 {
		return "", false
	}

	wVar := freshVariableName("__wAffine", expr)
	rewritten, ok := rewriteSingleAffineRadical(
		expr, variable, wVar, presentation.a, presentation.b, presentation.q,
	)
	if !ok || rewritten == nil {
		return "", false
	}
	jacobian := ast.NewDiv(
		ast.NewMul(
			ast.NewNumberLiteral(big.NewRat(int64(presentation.q), 1)),
			ast.NewPower(ast.NewVariable(wVar), ast.NewNumberLiteral(big.NewRat(int64(presentation.q-1), 1))),
		),
		ast.NewNumberLiteral(new(big.Rat).Set(presentation.b)),
	)
	transformed := rewriteNeutralElements(rewriteSameBaseRationalPowerProducts(
		rewriteNestedRationalPowers(ast.NewMul(rewritten, jacobian)),
	))
	primitiveW, ok := integrateCertifiedRationalSubstitutionImage(transformed, wVar)
	if !ok {
		return "", false
	}

	primitiveAST, errs := parser.Parse(primitiveW)
	if len(errs) != 0 || primitiveAST == nil {
		return "", false
	}
	// Preserve the chosen simple-field generator when a conventional exact root
	// spelling exists.  Substituting w=base^(1/q) and immediately normalizing
	// nested powers can otherwise turn w^k into base^(k/q), needlessly changing
	// established sqrt/cbrt output (and obscuring the field generator used by the
	// rationalization certificate).
	var wBack ast.Expr
	switch presentation.q {
	case 2:
		wBack = ast.NewCall("sqrt", cloneExprAST(presentation.base))
	case 3:
		wBack = ast.NewCall("cbrt", cloneExprAST(presentation.base))
	default:
		wBack = ast.NewPower(
			cloneExprAST(presentation.base),
			ast.NewNumberLiteral(big.NewRat(1, int64(presentation.q))),
		)
	}
	primitiveX := substituteSymbolAST(primitiveAST, wVar, wBack)
	primitiveX = rewriteThirdPowersToCbrtAST(rewriteHalfPowersToSqrtAST(
		rewriteSameBaseRationalPowerProducts(rewriteNestedRationalPowers(primitiveX)),
	))
	out := strings.TrimSpace(formatExpr(rewriteNeutralElements(primitiveX)))
	if out == "" {
		return "", false
	}
	return normalizeKeptPatternResult(out), true
}

type singleAffineRadicalPresentation struct {
	base ast.Expr
	a    *big.Rat
	b    *big.Rat
	q    int
}

func detectSingleAffineRadicalPresentation(expr ast.Expr, variable string) (*singleAffineRadicalPresentation, bool) {
	var presentation *singleAffineRadicalPresentation
	valid := true
	var walk func(ast.Expr)
	walk = func(node ast.Expr) {
		if !valid || node == nil {
			return
		}
		if base, exponent, matched := rationalPowerFactor(node); matched && exponent != nil &&
			!exponent.IsInt() && containsVariable(base, variable) {
			a, b, affine := matchExactAffineRationalBase(base, variable)
			if !affine ||
				a == nil || b == nil || b.Sign() == 0 || !exponent.Denom().IsInt64() {
				valid = false
				return
			}
			den := int(exponent.Denom().Int64())
			if den < 2 {
				valid = false
				return
			}
			if presentation == nil {
				presentation = &singleAffineRadicalPresentation{
					base: cloneExprAST(base), a: new(big.Rat).Set(a), b: new(big.Rat).Set(b), q: den,
				}
			} else {
				if presentation.a.Cmp(a) != 0 || presentation.b.Cmp(b) != 0 {
					valid = false
					return
				}
				presentation.q = lcmInt(presentation.q, den)
			}
			return
		}
		switch n := node.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, arg := range n.Args {
				walk(arg)
			}
		}
	}
	walk(expr)
	return presentation, valid && presentation != nil
}

func rewriteSingleAffineRadical(expr ast.Expr, variable, wVar string, a, b *big.Rat, q int) (ast.Expr, bool) {
	xOfW := ast.NewDiv(
		ast.NewSub(
			ast.NewPower(ast.NewVariable(wVar), ast.NewNumberLiteral(big.NewRat(int64(q), 1))),
			ast.NewNumberLiteral(new(big.Rat).Set(a)),
		),
		ast.NewNumberLiteral(new(big.Rat).Set(b)),
	)
	var rewrite func(ast.Expr) (ast.Expr, bool)
	rewrite = func(node ast.Expr) (ast.Expr, bool) {
		if base, exponent, matched := rationalPowerFactor(node); matched && exponent != nil &&
			!exponent.IsInt() && containsVariable(base, variable) {
			ba, bb, affine := matchExactAffineRationalBase(base, variable)
			if !affine ||
				ba.Cmp(a) != 0 || bb.Cmp(b) != 0 {
				return nil, false
			}
			power := new(big.Rat).Mul(exponent, big.NewRat(int64(q), 1))
			if !power.IsInt() {
				return nil, false
			}
			return buildPowerWithExponent(ast.NewVariable(wVar), power), true
		}
		switch n := node.(type) {
		case *ast.NumberLiteral:
			return cloneExprAST(n), true
		case *ast.Symbol:
			if n.Name == variable {
				return cloneExprAST(xOfW), true
			}
			return cloneExprAST(n), true
		case *ast.UnaryExpr:
			inner, ok := rewrite(n.Expr)
			return &ast.UnaryExpr{Op: n.Op, Expr: inner}, ok
		case *ast.BinaryExpr:
			left, okL := rewrite(n.Left)
			right, okR := rewrite(n.Right)
			if !okL || !okR {
				return nil, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				var ok bool
				args[i], ok = rewrite(arg)
				if !ok {
					return nil, false
				}
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}, true
		default:
			return nil, false
		}
	}
	return rewrite(expr)
}

// matchExactAffineRationalBase recognizes an affine element of Q(x) by exact
// rational-function normalization.  This includes presentation-equivalent
// forms such as 1-3*(1+x) and -2-3*x without expanding the surrounding
// algebraic expression.
func matchExactAffineRationalBase(expr ast.Expr, variable string) (a, b *big.Rat, ok bool) {
	if aa, bb, n, baseExp, matched := matchNormalizedAffineConstPlusConstTimesVarPower(expr, variable); matched {
		integerN, nInt := ratAsInt64IfInteger(n)
		if baseExp != nil && baseExp.Sign() == 0 && integerN && nInt == 1 {
			return aa, bb, aa != nil && bb != nil
		}
	}
	rat, matched := exprToUniRational(expr, variable)
	if !matched {
		return nil, nil, false
	}
	numerator := uniTrim(rat.num)
	denominator := uniTrim(rat.den)
	if len(numerator) > 2 || len(denominator) != 1 || denominator[0] == nil || denominator[0].Sign() == 0 {
		return nil, nil, false
	}
	constant := big.NewRat(0, 1)
	linear := big.NewRat(0, 1)
	if len(numerator) > 0 && numerator[0] != nil {
		constant.Quo(numerator[0], denominator[0])
	}
	if len(numerator) > 1 && numerator[1] != nil {
		linear.Quo(numerator[1], denominator[0])
	}
	return constant, linear, true
}
