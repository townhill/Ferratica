package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Compact primitives for INT dx/(a*cos(v) + b*sin(v))^n (Ferratica-kjf6).
//
// THE PROBLEM. These integrate correctly through the Weierstrass substitution t = tan(v/2), but
// the primitive is then a rational function of t and stays that way: INT dx/(cos x + sin x)^6
// came back as a 1447-character polynomial of DEGREE 29 in tan(x/2). Correct, and unusable.
//
// WHY NOT REWRITE THE WEIERSTRASS ANSWER. The obvious repair -- substitute t = sin/(1+cos) and
// reduce modulo sin^2+cos^2 = 1 -- works on small members but EXPLODES on the ones that matter:
// applied to the degree-29 answer above it produced 1,937,408 characters, because clearing
// t = s/(1+c) introduces (1+c)^29 and the conjugate rationalization then squares it. Measured,
// not assumed. The compression has to come from a recurrence, not from rewriting the expanded
// form -- which is what kjf6 asks for.
//
// THE RECURRENCE. Write D = a*cos v + b*sin v and K = b*cos v - a*sin v, and R^2 = a^2 + b^2.
// Then D = R*sin(v+phi) with sin phi = a/R, cos phi = b/R, so cos(v+phi) = K/R and
//
//	cot(v+phi) = K/D,   csc(v+phi) = R/D
//
// are RATIONAL in sin v and cos v -- no argument shift and no arctan appears in the answer.
// Substituting into the standard cosecant reduction
// INT csc^n u du = -cos u*csc^(n-1) u/(n-1) + (n-2)/(n-1) INT csc^(n-2) u du gives
//
//	I_n = -K/((n-1)*R^2*D^(n-1)) + (n-2)/((n-1)*R^2) * I_(n-2)
//
// bottoming at I_2 = -K/(R^2*D) (the (n-2) factor vanishes there) for even n, and at
// I_1 = (1/R)*log((R-K)/D) for odd n, since tan(u/2) = (1-cos u)/sin u = (R-K)/D.
//
// Verified numerically before implementation: a=b=1 n=6 and a=2 b=3 n=4 both match the
// integrand to ~1e-11.
//
//	INT dx/(cos x + sin x)^6 = -K/(10*D^5) - K/(15*D^3) - K/(15*D),  K = cos x - sin x
//
// about fifty characters against the previous fourteen hundred.

// linearTrigDenominator describes a matched a*cos(v) + b*sin(v) raised to a power.
type linearTrigDenominator struct {
	a, b  *big.Rat
	power int
}

// tryIntegrateLinearTrigPower integrates 1/(a*cos(v)+b*sin(v))^n by the cosecant recurrence.
// ok=false is an honest decline; the caller falls through to the ordinary routes.
func tryIntegrateLinearTrigPower(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	den, ok := matchLinearTrigReciprocalPower(expr, variable)
	if !ok || den.power < 2 {
		// n = 1 is already handled compactly elsewhere; this route exists for the powers whose
		// Weierstrass form blows up.
		return "", false
	}

	out, ok := buildLinearTrigPowerPrimitive(den, variable)
	if !ok || strings.TrimSpace(out) == "" {
		return "", false
	}
	// Certify before returning: the recurrence is exact, but the matcher's reading of a, b and
	// n is what could be wrong, and a numeric derivative check catches that directly.
	if verifyAntiderivativeNumericVerdict(formatExpr(expr), out, variable, nil) != numericDerivativePass {
		return "", false
	}
	return out, true
}

// buildLinearTrigPowerPrimitive unrolls the recurrence into a closed form.
func buildLinearTrigPowerPrimitive(den linearTrigDenominator, variable string) (string, bool) {
	r2 := new(big.Rat).Add(new(big.Rat).Mul(den.a, den.a), new(big.Rat).Mul(den.b, den.b))
	if r2.Sign() == 0 {
		return "", false
	}
	dStr := linearTrigCombination(den.a, den.b, variable)         // D = a*cos + b*sin
	kStr := linearTrigCombination(den.b, negRat(den.a), variable) // K = b*cos - a*sin
	if dStr == "" || kStr == "" {
		return "", false
	}

	// coeff[j] is the rational multiplier of -K/D^j accumulated by the recurrence.
	coeff := map[int]*big.Rat{}
	// carry is the rational factor in front of the current I_n as the recurrence descends.
	carry := big.NewRat(1, 1)
	n := den.power
	for n >= 2 {
		nm1 := big.NewRat(int64(n-1), 1)
		// term: carry * (-K) / ((n-1)*R^2*D^(n-1))
		termCoeff := new(big.Rat).Quo(new(big.Rat).Set(carry), new(big.Rat).Mul(nm1, r2))
		if c, seen := coeff[n-1]; seen {
			coeff[n-1] = new(big.Rat).Add(c, termCoeff)
		} else {
			coeff[n-1] = termCoeff
		}
		// carry *= (n-2)/((n-1)*R^2)
		carry = new(big.Rat).Quo(
			new(big.Rat).Mul(carry, big.NewRat(int64(n-2), 1)),
			new(big.Rat).Mul(nm1, r2))
		n -= 2
		if carry.Sign() == 0 {
			n = -1 // the (n-2) factor vanished at n=2: the recursion is complete
			break
		}
	}

	var parts []string
	for j := den.power - 1; j >= 1; j-- {
		c, seen := coeff[j]
		if !seen || c.Sign() == 0 {
			continue
		}
		denomStr := fmt.Sprintf("(%s)", dStr)
		if j > 1 {
			denomStr = fmt.Sprintf("(%s)^%d", dStr, j)
		}
		parts = append(parts, fmt.Sprintf("(%s)*(%s)/%s", ratExpr(new(big.Rat).Neg(c)), kStr, denomStr))
	}

	// Odd powers bottom out at I_1 = (1/R)*log((R-K)/D), which needs R = sqrt(a^2+b^2).
	if n == 1 && carry.Sign() != 0 {
		rStr := sqrtOfRatExpr(r2)
		parts = append(parts, fmt.Sprintf("(%s)/(%s)*log((%s - (%s))/(%s))",
			ratExpr(carry), rStr, rStr, kStr, dStr))
	}
	if len(parts) == 0 {
		return "", false
	}
	return strings.Join(parts, " + "), true
}

func negRat(r *big.Rat) *big.Rat { return new(big.Rat).Neg(r) }

// linearTrigCombination renders p*cos(v) + q*sin(v) tidily: unit coefficients are dropped, a
// coefficient of -1 becomes a leading minus, and a negative second term is joined with " - "
// rather than " + (-...)".
func linearTrigCombination(p, q *big.Rat, variable string) string {
	one := big.NewRat(1, 1)
	minusOne := big.NewRat(-1, 1)
	render := func(c *big.Rat, fn string, lead bool) string {
		call := fmt.Sprintf("%s(%s)", fn, variable)
		switch {
		case c.Cmp(one) == 0:
			if lead {
				return call
			}
			return " + " + call
		case c.Cmp(minusOne) == 0:
			if lead {
				return "-" + call
			}
			return " - " + call
		case c.Sign() < 0:
			body := fmt.Sprintf("%s*%s", ratExpr(new(big.Rat).Neg(c)), call)
			if lead {
				return "-" + body
			}
			return " - " + body
		default:
			body := fmt.Sprintf("%s*%s", ratExpr(c), call)
			if lead {
				return body
			}
			return " + " + body
		}
	}

	out := ""
	if p.Sign() != 0 {
		out += render(p, "cos", true)
	}
	if q.Sign() != 0 {
		out += render(q, "sin", out == "")
	}
	return out
}

// sqrtOfRatExpr renders sqrt(r), collapsing it to the exact value when r is a perfect square so
// the output does not carry a pointless sqrt(1) or sqrt(4).
func sqrtOfRatExpr(r *big.Rat) string {
	if root, ok := ratSqrtIfPerfectSquare(r); ok {
		return ratExpr(root)
	}
	return fmt.Sprintf("sqrt(%s)", ratExpr(r))
}

// matchLinearTrigReciprocalPower recognises 1/(a*cos(v)+b*sin(v))^n and (a*cos+b*sin)^(-n).
// It is deliberately narrow: anything it cannot read exactly is declined, which costs coverage
// rather than correctness, and the caller falls through to the general routes.
func matchLinearTrigReciprocalPower(e ast.Expr, variable string) (linearTrigDenominator, bool) {
	var base ast.Expr
	var power int

	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryDiv:
			if !isRationalOneLiteral(n.Left) {
				return linearTrigDenominator{}, false
			}
			b, p, ok := splitTrigPowerBase(n.Right)
			if !ok {
				return linearTrigDenominator{}, false
			}
			base, power = b, p
		case ast.BinaryPow:
			exp, ok := rationalLiteralValue(n.Right)
			if !ok || !exp.IsInt() || exp.Sign() >= 0 {
				return linearTrigDenominator{}, false
			}
			base = n.Left
			power = int(new(big.Rat).Neg(exp).Num().Int64())
		default:
			return linearTrigDenominator{}, false
		}
	default:
		return linearTrigDenominator{}, false
	}
	if base == nil || power < 1 || power > 64 {
		return linearTrigDenominator{}, false
	}

	a, b, ok := matchLinearTrigCombination(base, variable)
	if !ok {
		return linearTrigDenominator{}, false
	}
	if a.Sign() == 0 && b.Sign() == 0 {
		return linearTrigDenominator{}, false
	}
	return linearTrigDenominator{a: a, b: b, power: power}, true
}

// splitTrigPowerBase reads BASE^n (n a positive integer literal) or a bare BASE as n = 1.
func splitTrigPowerBase(e ast.Expr) (ast.Expr, int, bool) {
	if bin, ok := e.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
		exp, ok := rationalLiteralValue(bin.Right)
		if !ok || !exp.IsInt() || exp.Sign() <= 0 {
			return nil, 0, false
		}
		return bin.Left, int(exp.Num().Int64()), true
	}
	return e, 1, true
}

// matchLinearTrigCombination reads a*cos(v) + b*sin(v) with rational a, b.
func matchLinearTrigCombination(e ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	a, b := new(big.Rat), new(big.Rat)
	var walk func(node ast.Expr, sign *big.Rat) bool
	walk = func(node ast.Expr, sign *big.Rat) bool {
		switch n := node.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd:
				return walk(n.Left, sign) && walk(n.Right, sign)
			case ast.BinarySub:
				return walk(n.Left, sign) && walk(n.Right, new(big.Rat).Neg(sign))
			case ast.BinaryMul:
				if c, ok := rationalLiteralValue(n.Left); ok {
					return walk(n.Right, new(big.Rat).Mul(sign, c))
				}
				if c, ok := rationalLiteralValue(n.Right); ok {
					return walk(n.Left, new(big.Rat).Mul(sign, c))
				}
				return false
			}
			return false
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				return walk(n.Expr, new(big.Rat).Neg(sign))
			}
			return false
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 {
				return false
			}
			sym, ok := n.Args[0].(*ast.Symbol)
			if !ok || sym.Name != variable {
				return false // only the bare variable; a scaled argument changes dx
			}
			switch n.Callee.Name {
			case "cos":
				a.Add(a, sign)
				return true
			case "sin":
				b.Add(b, sign)
				return true
			}
			return false
		}
		return false
	}
	if !walk(e, big.NewRat(1, 1)) {
		return nil, nil, false
	}
	return a, b, true
}

func isRationalOneLiteral(e ast.Expr) bool {
	v, ok := rationalLiteralValue(e)
	return ok && v.Cmp(big.NewRat(1, 1)) == 0
}

func rationalLiteralValue(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(n.Value), true
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			v, ok := rationalLiteralValue(n.Expr)
			if !ok {
				return nil, false
			}
			return new(big.Rat).Neg(v), true
		}
	case *ast.BinaryExpr:
		l, lok := rationalLiteralValue(n.Left)
		r, rok := rationalLiteralValue(n.Right)
		if !lok || !rok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return new(big.Rat).Add(l, r), true
		case ast.BinarySub:
			return new(big.Rat).Sub(l, r), true
		case ast.BinaryMul:
			return new(big.Rat).Mul(l, r), true
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(l, r), true
		}
	}
	return nil, false
}
