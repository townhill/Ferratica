package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// tryIntegrateXPowerOverSqrtQuartic matches high-value algebraic substitutions of the form:
//   - ∫ x / sqrt(a*x^4 + c) dx
//   - ∫ x^3 / sqrt(a*x^4 + c) dx
//
// These are elementary for rational a,c (with sign-dependent inverse trig/hyperbolic forms).
// This fast path exists because the full algorithmic pipeline intentionally defers some
// algebraic towers, but these integrals occur frequently in tests and in practice.
func tryIntegrateXPowerOverSqrtQuartic(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	coeff, pow, ok := matchConstTimesXPow(bin.Left, variable)
	if !ok || coeff == nil || (pow != 1 && pow != 3) {
		return "", false
	}

	sqrtCall, ok := isSqrtCall(bin.Right)
	if !ok || sqrtCall == nil || len(sqrtCall.Args) != 1 {
		return "", false
	}

	a, c, quadStr, ok := matchQuarticAX4PlusC(sqrtCall.Args[0], variable)
	if !ok || a == nil || c == nil || a.Sign() == 0 {
		return "", false
	}
	sqrtQuad := "sqrt(" + quadStr + ")"

	// ∫ (k*x^3)/sqrt(a*x^4+c) dx = (k/(2*a))*sqrt(a*x^4+c)
	if pow == 3 {
		den := new(big.Rat).Mul(big.NewRat(2, 1), a)
		k := new(big.Rat).Quo(coeff, den)
		kStr := formatRational(k)
		if kStr == "1" {
			return sqrtQuad, true
		}
		if kStr == "-1" {
			return "-" + sqrtQuad, true
		}
		return "(" + kStr + ")*" + sqrtQuad, true
	}

	// ∫ (k*x)/sqrt(a*x^4+c) dx = (k/(2*sqrt(a))) * arcsinh(x^2*sqrt(a/c))  when c>0
	// More generally: (k/2) * ∫ du/sqrt(a*u^2+c), u=x^2.
	if c.Sign() <= 0 {
		// Leave negative/zero constants to the general pipeline for now.
		return "", false
	}

	ratio := new(big.Rat).Quo(a, c) // a/c
	sqrtRatio := formatSqrtRat(ratio)
	if sqrtRatio == "" {
		return "", false
	}

	arg := variable + "^2"
	if sqrtRatio != "1" {
		arg = "(" + sqrtRatio + ")*" + arg
	}

	sqrtA := formatSqrtRat(a)
	if sqrtA == "" {
		return "", false
	}

	// coefficient = k/(2*sqrt(a))
	coeffNum := new(big.Rat).Set(coeff)
	coeffDen := new(big.Rat).Mul(big.NewRat(2, 1), big.NewRat(1, 1))
	coeffNum.Quo(coeffNum, coeffDen) // k/2
	coeffStr := formatRational(coeffNum)

	prefix := ""
	if sqrtA != "1" {
		if coeffStr == "1" {
			prefix = "(1/" + sqrtA + ")*"
		} else if coeffStr == "-1" {
			prefix = "(-1/" + sqrtA + ")*"
		} else {
			prefix = "(" + coeffStr + "/" + sqrtA + ")*"
		}
	} else {
		if coeffStr == "1" {
			prefix = ""
		} else if coeffStr == "-1" {
			prefix = "-"
		} else {
			prefix = "(" + coeffStr + ")*"
		}
	}

	return prefix + "arcsinh(" + arg + ")", true
}

func matchConstTimesXPow(expr ast.Expr, variable string) (*big.Rat, int, bool) {
	if expr == nil {
		return nil, 0, false
	}

	// x
	if isSymbolNamed(expr, variable) {
		return big.NewRat(1, 1), 1, true
	}

	// x^n
	if p, ok := expr.(*ast.BinaryExpr); ok && p != nil && p.Op == ast.BinaryPow && isSymbolNamed(p.Left, variable) {
		if n, ok := p.Right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil {
			if n.Value.Cmp(big.NewRat(1, 1)) == 0 {
				return big.NewRat(1, 1), 1, true
			}
			if n.Value.Cmp(big.NewRat(3, 1)) == 0 {
				return big.NewRat(1, 1), 3, true
			}
		}
	}

	// c*x or x*c
	if m, ok := expr.(*ast.BinaryExpr); ok && m != nil && m.Op == ast.BinaryMul {
		if c, ok := extractNumericConstant(m.Left); ok {
			if isSymbolNamed(m.Right, variable) {
				return c, 1, true
			}
			if p, pow, ok := matchConstTimesXPow(m.Right, variable); ok && p != nil && pow > 0 {
				return new(big.Rat).Mul(c, p), pow, true
			}
		}
		if c, ok := extractNumericConstant(m.Right); ok {
			if isSymbolNamed(m.Left, variable) {
				return c, 1, true
			}
			if p, pow, ok := matchConstTimesXPow(m.Left, variable); ok && p != nil && pow > 0 {
				return new(big.Rat).Mul(c, p), pow, true
			}
		}
	}

	return nil, 0, false
}

func matchQuarticAX4PlusC(expr ast.Expr, variable string) (*big.Rat, *big.Rat, string, bool) {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || b == nil {
		return nil, nil, "", false
	}

	switch b.Op {
	case ast.BinaryAdd:
		if a, okA := matchAX4(b.Left, variable); okA {
			if c, okC := extractNumericConstant(b.Right); okC {
				return a, c, buildQuarticString(a, c, variable), true
			}
		}
		if a, okA := matchAX4(b.Right, variable); okA {
			if c, okC := extractNumericConstant(b.Left); okC {
				return a, c, buildQuarticString(a, c, variable), true
			}
		}
	case ast.BinarySub:
		// left - right
		if a, okA := matchAX4(b.Left, variable); okA {
			if c, okC := extractNumericConstant(b.Right); okC {
				return a, new(big.Rat).Neg(c), buildQuarticString(a, new(big.Rat).Neg(c), variable), true
			}
		}
		// const - ax^4
		if c, okC := extractNumericConstant(b.Left); okC {
			if a, okA := matchAX4(b.Right, variable); okA {
				return new(big.Rat).Neg(a), c, buildQuarticString(new(big.Rat).Neg(a), c, variable), true
			}
		}
	}

	return nil, nil, "", false
}

func matchAX4(expr ast.Expr, variable string) (*big.Rat, bool) {
	// x^4
	if p, ok := expr.(*ast.BinaryExpr); ok && p != nil && p.Op == ast.BinaryPow && isSymbolNamed(p.Left, variable) {
		if n, ok := p.Right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(4, 1)) == 0 {
			return big.NewRat(1, 1), true
		}
	}
	// a*x^4
	if m, ok := expr.(*ast.BinaryExpr); ok && m != nil && m.Op == ast.BinaryMul {
		if a, okA := extractNumericConstant(m.Left); okA {
			if p, ok := m.Right.(*ast.BinaryExpr); ok && p != nil && p.Op == ast.BinaryPow && isSymbolNamed(p.Left, variable) {
				if n, ok := p.Right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(4, 1)) == 0 {
					return a, true
				}
			}
		}
		if a, okA := extractNumericConstant(m.Right); okA {
			if p, ok := m.Left.(*ast.BinaryExpr); ok && p != nil && p.Op == ast.BinaryPow && isSymbolNamed(p.Left, variable) {
				if n, ok := p.Right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(4, 1)) == 0 {
					return a, true
				}
			}
		}
	}
	return nil, false
}

func buildQuarticString(a, c *big.Rat, x string) string {
	aStr := formatRational(a)
	cStr := formatRational(absRatLocal(c))

	var term string
	if aStr == "1" {
		term = x + "^4"
	} else if aStr == "-1" {
		term = "-" + x + "^4"
	} else {
		term = aStr + "*" + x + "^4"
	}

	if c.Sign() == 0 {
		return term
	}
	if c.Sign() > 0 {
		return term + " + " + cStr
	}
	return term + " - " + cStr
}

func absRatLocal(x *big.Rat) *big.Rat {
	if x == nil {
		return new(big.Rat)
	}
	if x.Sign() < 0 {
		return new(big.Rat).Neg(x)
	}
	return new(big.Rat).Set(x)
}
