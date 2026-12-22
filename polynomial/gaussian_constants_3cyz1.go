package polynomial

import (
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
)

// Exact arithmetic on Gaussian rational constants, and their public notation
// (Ferratica-3cyz1).
//
// The parser folds 1 + i into one ComplexLiteral, which ast.Format prints as (1+1i). The
// simplifier kept such a literal as an opaque atom, so simplify "(1+i)^2" printed (1+1i)^2 and
// abs(i) printed abs((0+1i)), and spFromAST (expand, the simplify certificate) refused every
// literal but the unit. A ComplexLiteral holds binary floats, each an exact rational, so its value
// in Q(i) is exact: the constants are evaluated there, and what is printed is written a + b*i.

// gaussianMaxExponent bounds the integer exponent of an evaluated power; the result of a larger
// one is not worth printing as a number.
const gaussianMaxExponent = 4096

type gaussianRat struct{ re, im *big.Rat }

func (z gaussianRat) isZero() bool { return z.re.Sign() == 0 && z.im.Sign() == 0 }

func (z gaussianRat) mul(w gaussianRat) gaussianRat {
	re := new(big.Rat).Sub(new(big.Rat).Mul(z.re, w.re), new(big.Rat).Mul(z.im, w.im))
	im := new(big.Rat).Add(new(big.Rat).Mul(z.re, w.im), new(big.Rat).Mul(z.im, w.re))
	return gaussianRat{re, im}
}

// norm is re^2 + im^2.
func (z gaussianRat) norm() *big.Rat {
	return new(big.Rat).Add(new(big.Rat).Mul(z.re, z.re), new(big.Rat).Mul(z.im, z.im))
}

// inverse is 1/z for z != 0.
func (z gaussianRat) inverse() gaussianRat {
	n := z.norm()
	return gaussianRat{new(big.Rat).Quo(z.re, n), new(big.Rat).Neg(new(big.Rat).Quo(z.im, n))}
}

func (z gaussianRat) pow(n int64) (gaussianRat, bool) {
	if n < 0 {
		if z.isZero() {
			return gaussianRat{}, false
		}
		z, n = z.inverse(), -n
	}
	out := gaussianRat{big.NewRat(1, 1), new(big.Rat)}
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			out = out.mul(z)
		}
		z = z.mul(z)
	}
	return out, true
}

// complexLiteralExact is the value of a ComplexLiteral in Q(i). A finite big.Float is a rational
// number, so the conversion is exact; ok is false only for a missing or infinite component.
func complexLiteralExact(n *ast.ComplexLiteral) (gaussianRat, bool) {
	if n == nil || n.Real == nil || n.Imag == nil || n.Real.IsInf() || n.Imag.IsInf() {
		return gaussianRat{}, false
	}
	re, _ := n.Real.Rat(nil)
	im, _ := n.Imag.Rat(nil)
	return gaussianRat{re, im}, true
}

// evalGaussianConstant evaluates a constant built from rational numbers, the imaginary unit, + - *
// / and integer powers. imaginary reports whether the unit occurs in it.
func evalGaussianConstant(expr ast.Expr) (z gaussianRat, imaginary, ok bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return z, false, false
		}
		return gaussianRat{new(big.Rat).Set(n.Value), new(big.Rat)}, false, true
	case *ast.ComplexLiteral:
		z, ok = complexLiteralExact(n)
		return z, true, ok
	case *ast.UnaryExpr:
		if n == nil {
			return z, false, false
		}
		z, imaginary, ok = evalGaussianConstant(n.Expr)
		if ok && n.Op == ast.UnaryMinus {
			z = gaussianRat{new(big.Rat).Neg(z.re), new(big.Rat).Neg(z.im)}
		}
		return z, imaginary, ok && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus)
	case *ast.BinaryExpr:
		if n == nil {
			return z, false, false
		}
		return evalGaussianBinary(n)
	}
	return z, false, false
}

func evalGaussianBinary(n *ast.BinaryExpr) (z gaussianRat, imaginary, ok bool) {
	l, li, okL := evalGaussianConstant(n.Left)
	r, ri, okR := evalGaussianConstant(n.Right)
	if !okL || !okR {
		return z, false, false
	}
	if z, ok = gaussianOperation(n.Op, l, r); !ok {
		return gaussianRat{}, false, false
	}
	return z, li || ri, true
}

// gaussianOperation is l op r: + - * /, or an integer power up to gaussianMaxExponent.
func gaussianOperation(op ast.BinaryOp, l, r gaussianRat) (gaussianRat, bool) {
	switch op {
	case ast.BinaryAdd:
		return gaussianRat{new(big.Rat).Add(l.re, r.re), new(big.Rat).Add(l.im, r.im)}, true
	case ast.BinarySub:
		return gaussianRat{new(big.Rat).Sub(l.re, r.re), new(big.Rat).Sub(l.im, r.im)}, true
	case ast.BinaryMul:
		return l.mul(r), true
	case ast.BinaryDiv:
		if r.isZero() {
			return gaussianRat{}, false
		}
		return l.mul(r.inverse()), true
	case ast.BinaryPow:
		if r.im.Sign() != 0 || !r.re.IsInt() || !r.re.Num().IsInt64() {
			return gaussianRat{}, false
		}
		e := r.re.Num().Int64()
		if e > gaussianMaxExponent || e < -gaussianMaxExponent {
			return gaussianRat{}, false
		}
		return l.pow(e)
	}
	return gaussianRat{}, false
}

// gaussianAST writes z as a, b*i or a + b*i, with the unit as the parser's own literal.
func gaussianAST(z gaussianRat) ast.Expr {
	unit := func() ast.Expr { return ast.NewComplex(new(big.Float), big.NewFloat(1)) }
	num := func(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r)) }
	if z.im.Sign() == 0 {
		return num(z.re)
	}
	abs := new(big.Rat).Abs(z.im)
	var imag ast.Expr = unit()
	if abs.Cmp(big.NewRat(1, 1)) != 0 {
		imag = ast.NewMul(num(abs), unit())
	}
	if z.re.Sign() == 0 {
		if z.im.Sign() < 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: imag}
		}
		return imag
	}
	if z.im.Sign() < 0 {
		return ast.NewSub(num(z.re), imag)
	}
	return ast.NewAdd(num(z.re), imag)
}

// gaussianAbsAST is |z| for a Gaussian rational: sqrt(re^2 + im^2), a rational when the norm is a
// square.
func gaussianAbsAST(z gaussianRat) ast.Expr {
	n := z.norm()
	numRoot, denRoot := new(big.Int).Sqrt(n.Num()), new(big.Int).Sqrt(n.Denom())
	if new(big.Int).Mul(numRoot, numRoot).Cmp(n.Num()) == 0 && new(big.Int).Mul(denRoot, denRoot).Cmp(n.Denom()) == 0 {
		return ast.NewNumberLiteral(new(big.Rat).SetFrac(numRoot, denRoot))
	}
	return ast.NewCall("sqrt", ast.NewNumberLiteral(n))
}

// foldGaussianConstants evaluates, exactly, every maximal constant subexpression in Q(i) that
// contains the imaginary unit, and abs of one: (1+i)^2 = 2*i, (1+i)^6 = -8*i, i^2 = -1, abs(i) = 1,
// abs(1+i) = sqrt(2). A constant without the unit is left as written.
func foldGaussianConstants(expr ast.Expr) ast.Expr {
	if z, imaginary, ok := evalGaussianConstant(expr); ok {
		if imaginary {
			return gaussianAST(z)
		}
		return expr
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: foldGaussianConstants(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		return &ast.BinaryExpr{Op: n.Op, Left: foldGaussianConstants(n.Left), Right: foldGaussianConstants(n.Right)}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		if len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "abs") {
			if z, imaginary, ok := evalGaussianConstant(n.Args[0]); ok && imaginary {
				return gaussianAbsAST(z)
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = foldGaussianConstants(arg)
		}
		return ast.NewCall(n.Callee.Name, args...)
	}
	return expr
}

// complexLiteralText matches the text ast.Format writes for a ComplexLiteral: (re+imi), (re-imi).
var complexLiteralText = regexp.MustCompile(`\((-?[0-9]+(?:\.[0-9]+)?)([+-])([0-9]+(?:\.[0-9]+)?)i\)`)

// complexLiteralPublicNotation rewrites every complex literal of s, printed by ast.Format as
// (a+bi), in the notation a + b*i: (1+1i) -> (1 + i), (0+1i) -> i, (0-2i) -> (-2*i),
// (3-2i) -> (3 - 2*i). Each replacement is a single atom, like the literal it replaces, and the
// parser reads it back as the same number. The parentheses are dropped when the literal is the
// whole text or already the sole content of a pair.
func complexLiteralPublicNotation(s string) string {
	if !strings.Contains(s, "i)") {
		return s
	}
	var b strings.Builder
	last := 0
	for _, m := range complexLiteralText.FindAllStringSubmatchIndex(s, -1) {
		re, sign, im := s[m[2]:m[3]], s[m[4]:m[5]], s[m[6]:m[7]]
		enclosed := (m[0] == 0 && m[1] == len(s)) ||
			(m[0] > 0 && s[m[0]-1] == '(' && m[1] < len(s) && s[m[1]] == ')')
		b.WriteString(s[last:m[0]])
		b.WriteString(complexLiteralAtom(re, sign, im, enclosed))
		last = m[1]
	}
	b.WriteString(s[last:])
	return b.String()
}

func complexLiteralAtom(re, sign, im string, enclosed bool) string {
	imag := "i"
	if im != "1" {
		imag = im + "*i"
	}
	var body string
	switch {
	case re == "0" && sign == "+":
		if im == "1" {
			return "i" // an identifier: an atom without parentheses
		}
		body = imag
	case re == "0":
		body = "-" + imag
	default:
		body = re + " " + sign + " " + imag
	}
	if enclosed {
		return body
	}
	return "(" + body + ")"
}
