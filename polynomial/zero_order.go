package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// ZeroOrderString returns the vanishing order of an analytic/removable germ at
// z0. It returns 0 for a nonzero analytic value, a positive integer for a zero
// of finite order, and "infinity" for the identically-zero local germ.
func ZeroOrderString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	order, infinite, err := zeroOrderAtPoint(parsed, variable, pointAST)
	if err != nil {
		return "", err
	}
	if infinite {
		return "infinity", nil
	}
	return fmt.Sprintf("%d", order), nil
}

func zeroOrderAtPoint(parsed ast.Expr, variable string, pointAST ast.Expr) (int, bool, error) {
	data, err := laurentSeriesDataForExpr(ast.Format(parsed), parsed, variable, pointAST, 1, 0)
	if err != nil {
		return 0, false, err
	}
	if data.poleOrder > 0 {
		return 0, false, fmt.Errorf("zero_order requires an analytic/removable point; use pole_order or singularity_type for poles")
	}

	current := simplifyStandaloneFormattedExpr(parsed, variable)
	if folded := withoutHiddenZeros(current); folded != current { // log(6)-log(2)-log(3) is 0
		reparsed, err := parseStandaloneExpr(folded)
		if err != nil {
			return 0, false, err
		}
		current = simplifyStandaloneFormattedExpr(reparsed, variable)
	}
	if current == "0" {
		return 0, true, nil
	}
	pointText := ast.Format(pointAST)
	// A coefficient that is 0 but not written as 0, such as log(i-1) + log(1/(i-1)), is not a value
	// (Ferratica-mifm4). unproved holds one that is 0 to 180 bits only.
	unproved := ""
	undecided := func() error {
		return fmt.Errorf("zero_order is undecided: %s is 0 to %d bits and was not proved to be 0", unproved, zeroOrderBits)
	}
	hiddenZeros := 0
	for order := 0; ; order++ {
		lim, err := LimitString(current, variable, pointText)
		if err != nil {
			return 0, false, err
		}
		if !isFiniteLaurentLimit(lim, variable) {
			return 0, false, fmt.Errorf("zero_order requires an analytic/removable point; limit obstruction at derivative order %d", order)
		}
		if value := simplifyLaurentCoefficientText(lim, variable); value != "0" {
			if !constantTextIsNumericallyZero(value) {
				if unproved != "" {
					return 0, false, undecided()
				}
				return order, false, nil
			}
			if unproved == "" && !constantTextIsZero(value) {
				unproved = value
			}
			// (log(6)-log(2)-log(3))*exp(z) is 0, and every derivative hides it.
			if hiddenZeros++; hiddenZeros > maxHiddenZeros {
				return 0, false, fmt.Errorf("zero_order is undecided: %d derivatives are 0 at %s = %s, the first of them written as a constant that was not simplified", order+1, variable, pointText)
			}
		} else if order == maxHiddenZeros || order == maxUndecidedZeros {
			// The limit proves such a constant to be 0 and writes 0 for it, so the derivatives of
			// log(6)*exp(z)-log(2)*exp(z)-log(3)*exp(z) are 0 without end. Only a function that is not
			// 0 everywhere has a last one.
			if seems := constantZeroVerdict(parsed, nil); seems == afZero || seems == afUndecided && order == maxUndecidedZeros {
				return 0, false, fmt.Errorf("zero_order is undecided: %d derivatives are 0 at %s = %s, and the function was not shown to be other than 0", order+1, variable, pointText)
			}
		}
		next := "0"
		if strings.TrimSpace(current) != "0" {
			if next, err = DifferentiateString(current, variable); err != nil {
				return 0, false, err
			}
		}
		current = next
		if current == "0" {
			if unproved != "" {
				return 0, false, undecided()
			}
			return 0, true, nil
		}
	}
}

const (
	zeroOrderBits     = 180
	maxHiddenZeros    = 8
	maxUndecidedZeros = 64 // for a function that constantZeroVerdict cannot evaluate
)

// constantTextIsNumericallyZero reports a constant that is 0 to zeroOrderBits and not proved to be
// another value, as 1/10^60 is.
func constantTextIsNumericallyZero(text string) bool {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	value, ok := principalValue256(parsed)
	if !ok || magnitude256(value.re, value.im).Cmp(new(big.Float).SetMantExp(big.NewFloat(1), -zeroOrderBits)) > 0 {
		return false
	}
	parts, err := evalStandaloneComplexConstExpr(normalizeStandaloneExprMode(parsed, "", true))
	if err != nil {
		return true
	}
	for _, part := range []ast.Expr{parts.Re, parts.Im} {
		if sign, err := realExprSign(part); err == nil && sign != 0 {
			return false
		}
	}
	return true
}

// constantTextIsZero proves that a constant is 0. A combination n1*log(r1) + n2*log(r2) + ... with
// integers n_k is a multiple of 2*pi*i when the product of the r_k^n_k is 1, and then its value to 180 bits decides.
func constantTextIsZero(text string) bool {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	if constantProvablyZero(parsed) {
		return true
	}
	product, ok := exponentialOfLogSum(parsed)
	return ok && constantProvablyZero(ast.NewSub(product, oneExprAST())) && constantTextIsNumericallyZero(text)
}

// exponentialOfLogSum is exp(e) without logarithms, for a sum e of integer multiples of logarithms.
func exponentialOfLogSum(e ast.Expr) (ast.Expr, bool) {
	if q, ok := evalNumericRationalConstant(e); ok && q.Sign() == 0 {
		return oneExprAST(), true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := exponentialOfLogSum(n.Expr)
		if !ok || n.Op != ast.UnaryMinus {
			return inner, ok && n.Op == ast.UnaryPlus
		}
		return ast.NewDiv(oneExprAST(), inner), true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			factor, rest := n.Left, n.Right
			q, ok := evalNumericRationalConstant(factor)
			if !ok {
				q, ok = evalNumericRationalConstant(rest)
				rest = factor
			}
			inner, logs := exponentialOfLogSum(rest)
			return ast.NewPower(inner, ast.NewNumberLiteral(q)), ok && logs && q.IsInt()
		}
		left, okL := exponentialOfLogSum(n.Left)
		right, okR := exponentialOfLogSum(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			return ast.NewMul(left, right), okL && okR
		case ast.BinarySub:
			return ast.NewDiv(left, right), okL && okR
		}
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && (n.Callee.Name == "log" || n.Callee.Name == "ln") {
			return n.Args[0], true
		}
	}
	return nil, false
}
