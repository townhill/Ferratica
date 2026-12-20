package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Circular functions at a rational multiple of pi (Ferratica-3cyz1).
//
// simplify "tan(pi/2)" printed (sin(pi))/(1+cos(pi)), which is 0/0: the half-angle spelling
// tan(u/2) = sin(u)/(1 + cos(u)) divides by zero exactly where tan(u/2) has its pole. The pole is
// decided here exactly, from the rational r of the argument r*pi (limitPiMultiple): tan and sec
// have poles where 2r is an odd integer, cot and csc where r is an integer. An argument that is
// not a rational multiple of pi is not decided, and nothing is concluded from that.

// trigPoleAtPiMultiple reports whether name(arg) is a pole of a circular function at a rational
// multiple of pi. false means "not proved a pole".
func trigPoleAtPiMultiple(name string, arg ast.Expr) bool {
	r, ok := limitPiMultiple(arg)
	if !ok {
		return false
	}
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "tan", "sec":
		twice := new(big.Rat).Mul(r, big.NewRat(2, 1))
		return twice.IsInt() && twice.Num().Bit(0) == 1
	case "cot", "csc":
		return r.IsInt()
	}
	return false
}

// rationalSinPiTwelfths is sin(k*pi/12) for k in 0..23 when that value is rational: 0, +-1/2 and
// +-1 (by Niven's theorem there are no others, but only the listed values are used).
func rationalSinPiTwelfths(k int64) (*big.Rat, bool) {
	switch ((k % 24) + 24) % 24 {
	case 0, 12:
		return big.NewRat(0, 1), true
	case 2, 10:
		return big.NewRat(1, 2), true
	case 6:
		return big.NewRat(1, 1), true
	case 14, 22:
		return big.NewRat(-1, 2), true
	case 18:
		return big.NewRat(-1, 1), true
	}
	return nil, false
}

// rationalTanPiTwelfths is tan(k*pi/12) when it is rational: 0 at multiples of pi and +-1 at odd
// multiples of pi/4. ok is false at a pole and at every other angle.
func rationalTanPiTwelfths(k int64) (*big.Rat, bool) {
	switch ((k % 12) + 12) % 12 { // tan has period pi
	case 0:
		return big.NewRat(0, 1), true
	case 3:
		return big.NewRat(1, 1), true
	case 9:
		return big.NewRat(-1, 1), true
	}
	return nil, false
}

// rationalTrigAtPiMultiple is the exact value of name(r*pi) when it is a rational number and r*pi
// is not a pole of the function.
func rationalTrigAtPiMultiple(name string, r *big.Rat) (*big.Rat, bool) {
	twelve := new(big.Rat).Mul(r, big.NewRat(12, 1))
	if !twelve.IsInt() {
		return nil, false
	}
	k := new(big.Int).Mod(twelve.Num(), big.NewInt(24)).Int64()
	inverse := func(v *big.Rat, ok bool) (*big.Rat, bool) {
		if !ok || v.Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).Inv(v), true
	}
	switch name {
	case "sin":
		return rationalSinPiTwelfths(k)
	case "cos":
		return rationalSinPiTwelfths(k + 6)
	case "tan":
		return rationalTanPiTwelfths(k)
	case "cot":
		return rationalTanPiTwelfths(6 - k) // cot(t) = tan(pi/2 - t)
	case "sec":
		return inverse(rationalSinPiTwelfths(k + 6))
	case "csc":
		return inverse(rationalSinPiTwelfths(k))
	}
	return nil, false
}

// foldRationalTrigValues replaces every circular function call at a rational multiple of pi whose
// value is a rational number by that number: tan(pi/4) = 1, cos(pi/3) = 1/2, sec(pi) = -1,
// cot(pi/2) = 0. Poles and irrational values are left as written.
func foldRationalTrigValues(expr ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: foldRationalTrigValues(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		return &ast.BinaryExpr{Op: n.Op, Left: foldRationalTrigValues(n.Left), Right: foldRationalTrigValues(n.Right)}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = foldRationalTrigValues(arg)
		}
		if len(args) == 1 {
			if r, ok := limitPiMultiple(args[0]); ok {
				if v, okV := rationalTrigAtPiMultiple(strings.ToLower(strings.TrimSpace(n.Callee.Name)), r); okV {
					return ast.NewNumberLiteral(v)
				}
			}
		}
		return ast.NewCall(n.Callee.Name, args...)
	default:
		return expr
	}
}
