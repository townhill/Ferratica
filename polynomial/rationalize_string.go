package polynomial

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

type standaloneDenominatorRationalization struct {
	multiplier  ast.Expr
	denominator ast.Expr
}

// RationalizeString clears supported radical and complex-style denominators in a
// standalone expression without falling back to the general simplifier, so the
// public output preserves the rationalized form.
func RationalizeString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	current := normalizeRationalizedStandaloneExpr(parsed, variable)

	for i := 0; i < 12; i++ {
		next, changed := rationalizeStandaloneExprAST(current, variable)
		next = normalizeRationalizedStandaloneExpr(next, variable)
		if !changed || ast.FormatS(next) == ast.FormatS(current) {
			current = next
			break
		}
		current = next
	}

	return formatRationalizedStandaloneExpr(current, variable), nil
}

func rationalizeStandaloneExprAST(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil {
		return zeroExprAST(), false
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return cloneExprAST(expr), false
	case *ast.UnaryExpr:
		if e == nil {
			return zeroExprAST(), false
		}
		inner, changed := rationalizeStandaloneExprAST(e.Expr, variable)
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, changed
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return cloneExprAST(expr), false
		}
		args := make([]ast.Expr, len(e.Args))
		changed := false
		for i, arg := range e.Args {
			var argChanged bool
			args[i], argChanged = rationalizeStandaloneExprAST(arg, variable)
			changed = changed || argChanged || ast.FormatS(args[i]) != ast.FormatS(arg)
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}, changed
	case *ast.BinaryExpr:
		if e == nil {
			return zeroExprAST(), false
		}
		left, lChanged := rationalizeStandaloneExprAST(e.Left, variable)
		right, rChanged := rationalizeStandaloneExprAST(e.Right, variable)
		rebuilt := &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
		if e.Op != ast.BinaryDiv {
			return rebuilt, lChanged || rChanged
		}
		if step, ok := rationalizeStandaloneDenominator(right, variable); ok {
			return ast.NewDiv(
				ast.NewMul(cloneExprAST(left), cloneExprAST(step.multiplier)),
				cloneExprAST(step.denominator),
			), true
		}
		return rebuilt, lChanged || rChanged
	default:
		return cloneExprAST(expr), false
	}
}

func rationalizeStandaloneDenominator(den ast.Expr, variable string) (standaloneDenominatorRationalization, bool) {
	if den == nil {
		return standaloneDenominatorRationalization{}, false
	}
	if step, ok := quotientDenominatorRationalization(den); ok {
		return step, true
	}
	if step, ok := complexDenominatorRationalization(den, variable); ok {
		return step, true
	}
	if step, ok := radicalBinomialDenominatorRationalization(den, variable); ok {
		return step, true
	}
	if step, ok := radicalFactorDenominatorRationalization(den); ok {
		return step, true
	}
	if step, ok := productDenominatorRationalization(den, variable); ok {
		return step, true
	}
	return standaloneDenominatorRationalization{}, false
}

func quotientDenominatorRationalization(den ast.Expr) (standaloneDenominatorRationalization, bool) {
	bin, ok := den.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return standaloneDenominatorRationalization{}, false
	}
	return standaloneDenominatorRationalization{
		multiplier:  cloneExprAST(bin.Right),
		denominator: cloneExprAST(bin.Left),
	}, true
}

func complexDenominatorRationalization(den ast.Expr, variable string) (standaloneDenominatorRationalization, bool) {
	cc, err := evalStandaloneComplexSymbolicExpr(den)
	if err != nil || cc == nil {
		return standaloneDenominatorRationalization{}, false
	}
	if realExprCanonicalString(cc.Im) == "0" {
		return standaloneDenominatorRationalization{}, false
	}
	conjugate := complexExprToAST(&complexConstExpr{
		Re: cloneExprAST(cc.Re),
		Im: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(cc.Im)},
	})
	denominator := normalizeRationalizedStandaloneExpr(
		ast.NewAdd(squareStandaloneExpr(cc.Re), squareStandaloneExpr(cc.Im)),
		variable,
	)
	return standaloneDenominatorRationalization{
		multiplier:  conjugate,
		denominator: denominator,
	}, true
}

func radicalBinomialDenominatorRationalization(den ast.Expr, variable string) (standaloneDenominatorRationalization, bool) {
	bin, ok := den.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return standaloneDenominatorRationalization{}, false
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return standaloneDenominatorRationalization{}, false
	}
	leftHasRadical := containsStandaloneRadical(bin.Left)
	rightHasRadical := containsStandaloneRadical(bin.Right)
	if !leftHasRadical && !rightHasRadical {
		return standaloneDenominatorRationalization{}, false
	}

	leftSquare, okLeft := squareWithoutRadicals(bin.Left, variable)
	rightSquare, okRight := squareWithoutRadicals(bin.Right, variable)
	if !okLeft || !okRight {
		return standaloneDenominatorRationalization{}, false
	}

	var multiplier ast.Expr
	switch bin.Op {
	case ast.BinaryAdd:
		multiplier = ast.NewSub(cloneExprAST(bin.Left), cloneExprAST(bin.Right))
	case ast.BinarySub:
		multiplier = ast.NewAdd(cloneExprAST(bin.Left), cloneExprAST(bin.Right))
	}

	denominator := normalizeRationalizedStandaloneExpr(ast.NewSub(leftSquare, rightSquare), variable)
	if containsStandaloneRadical(denominator) || realExprCanonicalString(denominator) == "0" {
		return standaloneDenominatorRationalization{}, false
	}

	return standaloneDenominatorRationalization{
		multiplier:  multiplier,
		denominator: denominator,
	}, true
}

func productDenominatorRationalization(den ast.Expr, variable string) (standaloneDenominatorRationalization, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(den, &factors)
	if len(factors) < 2 {
		return standaloneDenominatorRationalization{}, false
	}
	for i, factor := range factors {
		var (
			step standaloneDenominatorRationalization
			ok   bool
		)
		if step, ok = quotientDenominatorRationalization(factor); !ok {
			if step, ok = radicalBinomialDenominatorRationalization(factor, variable); !ok {
				step, ok = radicalFactorDenominatorRationalization(factor)
			}
		}
		if !ok {
			continue
		}
		newFactors := make([]ast.Expr, 0, len(factors))
		newFactors = append(newFactors, cloneFactorsAST(factors[:i])...)
		if canonical := normalizeRationalizedStandaloneExpr(step.denominator, variable); realExprCanonicalString(canonical) != "1" {
			newFactors = append(newFactors, canonical)
		}
		newFactors = append(newFactors, cloneFactorsAST(factors[i+1:])...)
		return standaloneDenominatorRationalization{
			multiplier:  step.multiplier,
			denominator: rebuildMul(newFactors),
		}, true
	}
	return standaloneDenominatorRationalization{}, false
}

func radicalFactorDenominatorRationalization(den ast.Expr) (standaloneDenominatorRationalization, bool) {
	base, exponent, ok := standaloneRationalPowerData(den)
	if !ok || exponent == nil {
		return standaloneDenominatorRationalization{}, false
	}

	if exponent.Sign() < 0 {
		return standaloneDenominatorRationalization{
			multiplier:  buildStandalonePowerExpr(base, new(big.Rat).Neg(exponent)),
			denominator: oneExprAST(),
		}, true
	}
	if exponent.Sign() == 0 || exponent.IsInt() {
		return standaloneDenominatorRationalization{}, false
	}

	ceilExp := ceilPositiveRat(exponent)
	if ceilExp == nil || ceilExp.Cmp(exponent) == 0 {
		return standaloneDenominatorRationalization{}, false
	}
	complement := new(big.Rat).Sub(ceilExp, exponent)
	return standaloneDenominatorRationalization{
		multiplier:  buildStandalonePowerExpr(base, complement),
		denominator: buildStandalonePowerExpr(base, ceilExp),
	}, true
}

func standaloneRationalPowerData(expr ast.Expr) (ast.Expr, *big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return nil, nil, false
		}
		switch strings.ToLower(strings.TrimSpace(e.Callee.Name)) {
		case "sqrt":
			return cloneExprAST(e.Args[0]), big.NewRat(1, 2), true
		case "cbrt":
			return cloneExprAST(e.Args[0]), big.NewRat(1, 3), true
		default:
			return nil, nil, false
		}
	case *ast.BinaryExpr:
		if e == nil || e.Op != ast.BinaryPow {
			return nil, nil, false
		}
		exp, ok := evalNumericRationalConstant(e.Right)
		if !ok || exp == nil || exp.Denom().Cmp(big.NewInt(1)) == 0 {
			return nil, nil, false
		}
		return cloneExprAST(e.Left), new(big.Rat).Set(exp), true
	default:
		return nil, nil, false
	}
}

func buildStandalonePowerExpr(base ast.Expr, exponent *big.Rat) ast.Expr {
	if exponent == nil {
		return cloneExprAST(base)
	}
	if exponent.Sign() == 0 {
		return oneExprAST()
	}
	if exponent.Cmp(big.NewRat(1, 1)) == 0 {
		return cloneExprAST(base)
	}
	switch exponent.Cmp(big.NewRat(1, 2)) {
	case 0:
		return ast.NewCall("sqrt", cloneExprAST(base))
	}
	if exponent.Cmp(big.NewRat(1, 3)) == 0 {
		return ast.NewCall("cbrt", cloneExprAST(base))
	}
	return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(new(big.Rat).Set(exponent)))
}

func ceilPositiveRat(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	if r.Sign() <= 0 {
		return big.NewRat(0, 1)
	}
	q := new(big.Int).Quo(r.Num(), r.Denom())
	if new(big.Int).Rem(r.Num(), r.Denom()).Sign() != 0 {
		q.Add(q, big.NewInt(1))
	}
	return new(big.Rat).SetInt(q)
}

func squareWithoutRadicals(expr ast.Expr, variable string) (ast.Expr, bool) {
	square := normalizeRationalizedStandaloneExpr(squareStandaloneExpr(expr), variable)
	if containsStandaloneRadical(square) {
		return nil, false
	}
	return square, true
}

func containsStandaloneRadical(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(e.Callee.Name)) {
		case "sqrt", "cbrt":
			return true
		}
		for _, arg := range e.Args {
			if containsStandaloneRadical(arg) {
				return true
			}
		}
		return false
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return containsStandaloneRadical(e.Expr)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		if e.Op == ast.BinaryPow {
			if exp, ok := evalNumericRationalConstant(e.Right); ok && exp != nil && !exp.IsInt() {
				return true
			}
		}
		return containsStandaloneRadical(e.Left) || containsStandaloneRadical(e.Right)
	default:
		return false
	}
}

func cloneFactorsAST(factors []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		out = append(out, cloneExprAST(factor))
	}
	return out
}

func normalizeRationalizedStandaloneExpr(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return zeroExprAST()
	}
	current := rewriteNeutralElements(cloneExprAST(expr))
	for i := 0; i < 8; i++ {
		next := rewriteNeutralElements(simplifyRationalizedStandaloneAST(current, variable))
		next = rewriteExactMulDivCancellation(next)
		// sqrt(1/z) -> 1/sqrt(z) and sqrt(cot u) -> 1/sqrt(tan u) are off by -1 where z (tan u) is a
		// negative real, and sqrt(p/q) -> sqrt(p)/sqrt(q) is wrong unless q is a positive number
		// (Corless-Jeffrey p.32): rationalize(sqrt(1/x)) was sqrt(x)/x, the negative of the input
		// for x < 0. Only the branch-safe split is applied (Ferratica-jr29g).
		next = rewriteSqrtRationalArgumentBranchSafe(next)
		next = rewriteSqrtProductForVar(next, variable)
		next = rewriteSqrtQuotientForVar(next, variable)
		next = rewriteHalfPowersToSqrtAST(next)
		next = rewriteThirdPowersToCbrtAST(next)
		next = rewriteHyperbolicParityAST(next)
		next = rewriteNeutralElements(simplifyRationalizedStandaloneAST(next, variable))
		if ast.FormatS(next) == ast.FormatS(current) {
			return next
		}
		current = next
	}
	return current
}

func formatRationalizedStandaloneExpr(expr ast.Expr, variable string) string {
	cleaned := normalizeRationalizedStandaloneExpr(expr, variable)
	return formatExpr(cleaned)
}

func simplifyRationalizedStandaloneAST(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}

	current := expr
	for i := 0; i < 8; i++ {
		next := simplifyRationalizedStandaloneASTOnce(current)
		next = simplifyPythagoreanIdentityAST(next, variable)
		if ast.FormatS(next) == ast.FormatS(current) {
			return next
		}
		current = next
	}
	return current
}

func simplifyRationalizedStandaloneASTOnce(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		inner := simplifyRationalizedStandaloneASTOnce(e.Expr)
		switch e.Op {
		case ast.UnaryPlus:
			return inner
		case ast.UnaryMinus:
			if innerNum, ok := asRat(inner); ok {
				return ast.NewNumberLiteral(new(big.Rat).Neg(innerNum))
			}
			if nested, ok := inner.(*ast.UnaryExpr); ok && nested.Op == ast.UnaryMinus {
				return nested.Expr
			}
			return &ast.UnaryExpr{Op: e.Op, Expr: inner}
		default:
			return &ast.UnaryExpr{Op: e.Op, Expr: inner}
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = simplifyRationalizedStandaloneASTOnce(arg)
		}
		return &ast.CallExpr{
			Callee: &ast.Symbol{Name: canonicalSpecialOutputFunctionName(e.Callee.Name)},
			Args:   args,
		}
	case *ast.BinaryExpr:
		left := simplifyRationalizedStandaloneASTOnce(e.Left)
		right := simplifyRationalizedStandaloneASTOnce(e.Right)
		if simplified := simplifyRationalizedStandaloneBinaryNode(e.Op, left, right); simplified != nil {
			return simplified
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	default:
		return expr
	}
}

func simplifyRationalizedStandaloneBinaryNode(op ast.BinaryOp, left, right ast.Expr) ast.Expr {
	switch op {
	case ast.BinaryAdd:
		if left != nil && left.IsZero() {
			return right
		}
		if right != nil && right.IsZero() {
			return left
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok {
				return ast.NewNumberLiteral(new(big.Rat).Add(l, r))
			}
		}
		if neg, ok := right.(*ast.UnaryExpr); ok && neg.Op == ast.UnaryMinus {
			return &ast.BinaryExpr{Op: ast.BinarySub, Left: left, Right: neg.Expr}
		}
		if neg, ok := left.(*ast.UnaryExpr); ok && neg.Op == ast.UnaryMinus {
			return &ast.BinaryExpr{Op: ast.BinarySub, Left: right, Right: neg.Expr}
		}
	case ast.BinarySub:
		if right != nil && right.IsZero() {
			return left
		}
		if left != nil && left.IsZero() {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}
		}
		if sameExprAST(left, right) {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok {
				return ast.NewNumberLiteral(new(big.Rat).Sub(l, r))
			}
		}
	case ast.BinaryMul:
		if (left != nil && left.IsZero()) || (right != nil && right.IsZero()) {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		if left != nil && left.IsOne() {
			return right
		}
		if right != nil && right.IsOne() {
			return left
		}
		if isNegOne(left) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}
		}
		if isNegOne(right) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: left}
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok {
				return ast.NewNumberLiteral(new(big.Rat).Mul(l, r))
			}
		}
	case ast.BinaryDiv:
		if left != nil && left.IsZero() {
			return ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		if right != nil && right.IsOne() {
			return left
		}
		if sameExprAST(left, right) {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok && r.Sign() != 0 {
				return ast.NewNumberLiteral(new(big.Rat).Quo(l, r))
			}
		}
	case ast.BinaryPow:
		if right != nil && right.IsOne() {
			return left
		}
		if rightNum, ok := asRat(right); ok {
			if rightNum.Sign() == 0 {
				return ast.NewNumberLiteral(big.NewRat(1, 1))
			}
		}
		if l, ok := asRat(left); ok {
			if r, ok := asRat(right); ok && r.IsInt() {
				exp := r.Num().Int64()
				if exp >= 0 && exp <= 12 {
					pow := new(big.Rat).SetInt64(1)
					base := new(big.Rat).Set(l)
					for i := int64(0); i < exp; i++ {
						pow.Mul(pow, base)
					}
					return ast.NewNumberLiteral(pow)
				}
			}
		}
		if innerPow, ok := left.(*ast.BinaryExpr); ok && innerPow.Op == ast.BinaryPow {
			if m, ok := asRat(innerPow.Right); ok {
				if n, ok := asRat(right); ok {
					return buildPowerWithExponent(innerPow.Left, new(big.Rat).Mul(m, n))
				}
			}
		}
		full := &ast.BinaryExpr{Op: ast.BinaryPow, Left: left, Right: right}
		if fp := simplifyFuncPowAST(full); fp != nil {
			return fp
		}
	}

	return nil
}
