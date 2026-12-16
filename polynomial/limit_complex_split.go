package polynomial

// The real and imaginary parts of a complex constant, split WITHOUT any branch choice, and compared
// by rigorous enclosures (Ferratica-skroc, PR #292 review; see limit_complex_exact.go).
//
// The split is the algebra of a + b*i: sums, products, quotients and integer powers act on the
// parts exactly, a real function (sqrt, log, sin, ...) is applied only to an argument whose
// imaginary part is the exact rational 0, and exp(x + i*y) = exp(x)*cos(y) + i*exp(x)*sin(y). A
// function of a genuinely complex argument (a square root of -1 + i*t, a logarithm of i) needs a
// branch, and the split refuses it. Parts that are exact rationals are folded as they arise, so
// i*i has imaginary part 0 and a real function of i^2 is recognised as real.
//
// The parts go to constantEnclosure (constant_enclosure.go): outward-rounded interval arithmetic
// with bounded remainders, which refuses a radical or a logarithm of a non-positive number and a
// division by an interval containing 0. A value that comes out as an interval is therefore only a
// statement about the REAL principal-branch constant that the part spells, and two parts with
// disjoint enclosures are different.

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

// limitSplitPart is a real constant: an exact rational (rat != nil), or an expression.
type limitSplitPart struct {
	rat  *big.Rat
	expr ast.Expr
}

func limitSplitRat(q *big.Rat) limitSplitPart { return limitSplitPart{rat: q} }

func (p limitSplitPart) isZero() bool { return p.rat != nil && p.rat.Sign() == 0 }
func (p limitSplitPart) isOne() bool  { return p.rat != nil && p.rat.Cmp(big.NewRat(1, 1)) == 0 }

func (p limitSplitPart) toExpr() ast.Expr {
	if p.rat != nil {
		return ast.NewNumberLiteral(new(big.Rat).Set(p.rat))
	}
	return p.expr
}

func limitSplitAdd(a, b limitSplitPart) limitSplitPart {
	switch {
	case a.rat != nil && b.rat != nil:
		return limitSplitRat(new(big.Rat).Add(a.rat, b.rat))
	case a.isZero():
		return b
	case b.isZero():
		return a
	}
	return limitSplitPart{expr: ast.NewAdd(a.toExpr(), b.toExpr())}
}

func limitSplitNeg(a limitSplitPart) limitSplitPart {
	if a.rat != nil {
		return limitSplitRat(new(big.Rat).Neg(a.rat))
	}
	return limitSplitPart{expr: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a.expr}}
}

// limitSplitProvablyDefined reports whether a part is a defined real number (nonzero too, when
// nonzero is set): a rational, or an expression with a rigorous enclosure (that excludes 0) at some
// working precision. Folding 0*X to 0 or 0/X to 0 drops X, and with it any proof that X is defined:
// 0*log(0) is not 0, it is undefined, and the enclosure that would refuse it never sees it.
func limitSplitProvablyDefined(p limitSplitPart, nonzero bool) bool {
	if p.rat != nil {
		return !nonzero || p.rat.Sign() != 0
	}
	for _, prec := range constantEnclosurePrecisions {
		enc, ok := constantEnclosure(p.expr, nil, prec)
		if !ok {
			continue
		}
		if !nonzero || enc.lo.Sign() > 0 || enc.hi.Sign() < 0 {
			return true
		}
	}
	return false
}

func limitSplitMul(a, b limitSplitPart) limitSplitPart {
	switch {
	case a.rat != nil && b.rat != nil:
		return limitSplitRat(new(big.Rat).Mul(a.rat, b.rat))
	case a.isZero() && limitSplitProvablyDefined(b, false), b.isZero() && limitSplitProvablyDefined(a, false):
		return limitSplitRat(new(big.Rat))
	case a.isOne():
		return b
	case b.isOne():
		return a
	}
	return limitSplitPart{expr: ast.NewMul(a.toExpr(), b.toExpr())}
}

// limitSplitDiv is a/b, or ok = false for a rational zero denominator.
func limitSplitDiv(a, b limitSplitPart) (limitSplitPart, bool) {
	switch {
	case b.isZero():
		return limitSplitPart{}, false
	case a.rat != nil && b.rat != nil:
		return limitSplitRat(new(big.Rat).Quo(a.rat, b.rat)), true
	case a.isZero() && limitSplitProvablyDefined(b, true):
		return a, true
	case b.isOne():
		return a, true
	}
	return limitSplitPart{expr: ast.NewDiv(a.toExpr(), b.toExpr())}, true
}

// limitSplitVal is re + im*i.
type limitSplitVal struct{ re, im limitSplitPart }

func limitSplitMulVal(a, b limitSplitVal) limitSplitVal {
	return limitSplitVal{
		re: limitSplitAdd(limitSplitMul(a.re, b.re), limitSplitNeg(limitSplitMul(a.im, b.im))),
		im: limitSplitAdd(limitSplitMul(a.re, b.im), limitSplitMul(a.im, b.re)),
	}
}

func limitSplitDivVal(a, b limitSplitVal) (limitSplitVal, bool) {
	if b.im.isZero() {
		re, okR := limitSplitDiv(a.re, b.re)
		im, okI := limitSplitDiv(a.im, b.re)
		return limitSplitVal{re: re, im: im}, okR && okI
	}
	den := limitSplitAdd(limitSplitMul(b.re, b.re), limitSplitMul(b.im, b.im))
	re, okR := limitSplitDiv(limitSplitAdd(limitSplitMul(a.re, b.re), limitSplitMul(a.im, b.im)), den)
	im, okI := limitSplitDiv(limitSplitAdd(limitSplitMul(a.im, b.re), limitSplitNeg(limitSplitMul(a.re, b.im))), den)
	return limitSplitVal{re: re, im: im}, okR && okI
}

// limitRealCall is name(arg) for a real part, as an expression for the enclosure.
func limitRealCall(name string, arg limitSplitPart) limitSplitPart {
	return limitSplitPart{expr: ast.NewCall(name, arg.toExpr())}
}

// limitRealImagSplit splits a constant into its real and imaginary parts (see the file comment).
func limitRealImagSplit(e ast.Expr) (limitSplitVal, bool) {
	zero := limitSplitRat(new(big.Rat))
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return limitSplitVal{}, false
		}
		return limitSplitVal{re: limitSplitRat(new(big.Rat).Set(n.Value)), im: zero}, true
	case *ast.ComplexLiteral:
		if n == nil || n.Real == nil || n.Imag == nil || n.Real.IsInf() || n.Imag.IsInf() {
			return limitSplitVal{}, false
		}
		re, _ := n.Real.Rat(nil)
		im, _ := n.Imag.Rat(nil)
		if re == nil || im == nil {
			return limitSplitVal{}, false
		}
		return limitSplitVal{re: limitSplitRat(re), im: limitSplitRat(im)}, true
	case *ast.Symbol:
		if n == nil {
			return limitSplitVal{}, false
		}
		// pi and e only as the builder spells them (lower case, exactly): E, Pi and PI are ordinary
		// symbols, i.e. real parameters, which the split does not read.
		switch {
		case isImaginaryUnitSymbolName(n.Name):
			return limitSplitVal{re: zero, im: limitSplitRat(big.NewRat(1, 1))}, true
		case n.Name == "pi", isEulerSymbolName(n.Name):
			return limitSplitVal{re: limitSplitPart{expr: ast.NewVariable(n.Name)}, im: zero}, true
		}
		return limitSplitVal{}, false
	case *ast.UnaryExpr:
		if n == nil {
			return limitSplitVal{}, false
		}
		v, ok := limitRealImagSplit(n.Expr)
		if !ok {
			return limitSplitVal{}, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return limitSplitVal{re: limitSplitNeg(v.re), im: limitSplitNeg(v.im)}, true
		case ast.UnaryPlus:
			return v, true
		}
	case *ast.BinaryExpr:
		if n == nil {
			return limitSplitVal{}, false
		}
		return limitRealImagSplitBinary(n)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return limitSplitVal{}, false
		}
		arg, ok := limitRealImagSplit(n.Args[0])
		if !ok {
			return limitSplitVal{}, false
		}
		return limitRealImagSplitCall(strings.ToLower(n.Callee.Name), arg)
	}
	return limitSplitVal{}, false
}

func limitRealImagSplitBinary(n *ast.BinaryExpr) (limitSplitVal, bool) {
	zero := limitSplitRat(new(big.Rat))
	if n.Op == ast.BinaryPow {
		k, isConst := evalNumericRationalConstant(n.Right)
		base, ok := limitRealImagSplit(n.Left)
		if !isConst || k == nil || !ok {
			return limitSplitVal{}, false
		}
		if !k.IsInt() {
			// A fractional power: only of a REAL base, applied as a real power; the enclosure
			// refuses a negative base, where the principal value is not real.
			if !base.im.isZero() {
				return limitSplitVal{}, false
			}
			return limitSplitVal{re: limitSplitPart{expr: ast.NewPower(base.re.toExpr(), ast.NewNumberLiteral(new(big.Rat).Set(k)))}, im: zero}, true
		}
		if !k.Num().IsInt64() {
			return limitSplitVal{}, false
		}
		e := k.Num().Int64()
		if e > limitSplitMaxPower || e < -limitSplitMaxPower {
			return limitSplitVal{}, false
		}
		negative := e < 0
		if negative {
			e = -e
		}
		out := limitSplitVal{re: limitSplitRat(big.NewRat(1, 1)), im: zero}
		for i := int64(0); i < e; i++ {
			out = limitSplitMulVal(out, base)
		}
		if negative {
			return limitSplitDivVal(limitSplitVal{re: limitSplitRat(big.NewRat(1, 1)), im: zero}, out)
		}
		return out, true
	}
	a, okA := limitRealImagSplit(n.Left)
	b, okB := limitRealImagSplit(n.Right)
	if !okA || !okB {
		return limitSplitVal{}, false
	}
	switch n.Op {
	case ast.BinaryAdd:
		return limitSplitVal{re: limitSplitAdd(a.re, b.re), im: limitSplitAdd(a.im, b.im)}, true
	case ast.BinarySub:
		return limitSplitVal{re: limitSplitAdd(a.re, limitSplitNeg(b.re)), im: limitSplitAdd(a.im, limitSplitNeg(b.im))}, true
	case ast.BinaryMul:
		return limitSplitMulVal(a, b), true
	case ast.BinaryDiv:
		return limitSplitDivVal(a, b)
	}
	return limitSplitVal{}, false
}

func limitRealImagSplitCall(name string, arg limitSplitVal) (limitSplitVal, bool) {
	zero := limitSplitRat(new(big.Rat))
	if name == "exp" {
		// exp(x + i*y) = exp(x)*(cos y + i*sin y): no branch.
		scale := limitRealCall("exp", arg.re)
		if arg.im.isZero() {
			return limitSplitVal{re: scale, im: zero}, true
		}
		return limitSplitVal{
			re: limitSplitMul(scale, limitRealCall("cos", arg.im)),
			im: limitSplitMul(scale, limitRealCall("sin", arg.im)),
		}, true
	}
	switch name {
	case "sqrt", "cbrt", "log", "ln", "sin", "cos", "tan", "atan", "arctan", "sinh", "cosh", "tanh", "abs":
		// A real function of a real argument. The enclosure refuses an argument outside the real
		// principal domain (a root or logarithm of a non-positive number).
		if !arg.im.isZero() {
			return limitSplitVal{}, false
		}
		return limitSplitVal{re: limitRealCall(name, arg.re), im: zero}, true
	}
	return limitSplitVal{}, false
}

// limitSplitEnclose encloses BOTH parts of a split value at prec, or reports ok = false. Neither part
// may be trusted alone: the split reads sqrt, cbrt and log of a real argument as real, which holds
// only on the real principal domain. The enclosure refuses an argument outside that domain, and such
// a call always survives into some part of the value (an exact zero factor removes it only from a
// term that is 0). sqrt(-2) splits as (sqrt(-2), 0) and i*sqrt(-2) as (0, sqrt(-2)); their exact
// parts 0 are wrong and must never be compared on their own.
func limitSplitEnclose(v limitSplitVal, prec uint) (re, im fiv, ok bool) {
	re, ok = constantEnclosure(v.re.toExpr(), nil, prec)
	if !ok {
		return fiv{}, fiv{}, false
	}
	im, ok = constantEnclosure(v.im.toExpr(), nil, prec)
	if !ok {
		return fiv{}, fiv{}, false
	}
	return re, im, true
}

// limitSplitsProvablyDiffer reports whether, at some working precision where all four parts of the
// two split constants are enclosed (limitSplitEnclose), the real parts or the imaginary parts have
// disjoint enclosures.
func limitSplitsProvablyDiffer(a, b limitSplitVal) bool {
	for _, prec := range constantEnclosurePrecisions {
		ar, ai, okA := limitSplitEnclose(a, prec)
		br, bi, okB := limitSplitEnclose(b, prec)
		if !okA || !okB {
			continue
		}
		if ar.disjointFrom(br) || ai.disjointFrom(bi) {
			return true
		}
	}
	return false
}
