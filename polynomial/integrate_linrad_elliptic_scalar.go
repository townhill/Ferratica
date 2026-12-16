package polynomial

// Exact scalars for the linear-radical elliptic route (integrate_linrad_elliptic.go): a rational number
// when every input is one (the numeric RUBI rows), otherwise an expression of the caller's parameters.
// Folding the rational case keeps the numeric answers short and exact; the symbolic case builds the AST
// without simplification (the complex-AD certificate, not a symbolic simplifier, decides correctness).

import (
	"math/big"

	"ferratica/ast"
)

type lrs struct {
	r *big.Rat
	e ast.Expr
}

func lrRat(r *big.Rat) lrs { return lrs{r: new(big.Rat).Set(r)} }

func lrInt(n int64) lrs { return lrs{r: new(big.Rat).SetInt64(n)} }

func lrExpr(e ast.Expr) lrs {
	if lit, ok := e.(*ast.NumberLiteral); ok && lit.Value != nil {
		return lrRat(lit.Value)
	}
	return lrs{e: e}
}

func (a lrs) isRat() bool { return a.r != nil }

func (a lrs) isZero() bool { return a.r != nil && a.r.Sign() == 0 }

func (a lrs) isOne() bool { return a.r != nil && a.r.Cmp(big.NewRat(1, 1)) == 0 }

func (a lrs) ast() ast.Expr {
	if a.r == nil {
		return cloneExprAST(a.e)
	}
	if a.r.IsInt() {
		return ast.NewInteger(new(big.Int).Set(a.r.Num()))
	}
	return ast.NewDiv(ast.NewInteger(new(big.Int).Set(a.r.Num())), ast.NewInteger(new(big.Int).Set(a.r.Denom())))
}

func lrAdd(a, b lrs) lrs {
	switch {
	case a.isZero():
		return b
	case b.isZero():
		return a
	case a.r != nil && b.r != nil:
		return lrRat(new(big.Rat).Add(a.r, b.r))
	}
	return lrs{e: ast.NewAdd(a.ast(), b.ast())}
}

func lrNeg(a lrs) lrs {
	if a.r != nil {
		return lrRat(new(big.Rat).Neg(a.r))
	}
	return lrs{e: ast.NewMul(ast.NewInteger(big.NewInt(-1)), a.ast())}
}

func lrSub(a, b lrs) lrs {
	switch {
	case b.isZero():
		return a
	case a.r != nil && b.r != nil:
		return lrRat(new(big.Rat).Sub(a.r, b.r))
	}
	return lrs{e: ast.NewSub(a.ast(), b.ast())}
}

func lrMul(a, b lrs) lrs {
	switch {
	case a.isZero() || b.isZero():
		return lrInt(0)
	case a.isOne():
		return b
	case b.isOne():
		return a
	case a.r != nil && b.r != nil:
		return lrRat(new(big.Rat).Mul(a.r, b.r))
	}
	return lrs{e: ast.NewMul(a.ast(), b.ast())}
}

// lrDiv panics on a rational zero divisor (every caller runs under the route's recover).
func lrDiv(a, b lrs) lrs {
	if b.isZero() {
		panic("linrad: division by zero")
	}
	switch {
	case a.isZero():
		return a
	case b.isOne():
		return a
	case a.r != nil && b.r != nil:
		return lrRat(new(big.Rat).Quo(a.r, b.r))
	}
	return lrs{e: ast.NewDiv(a.ast(), b.ast())}
}

func lrPow(a lrs, n int) lrs {
	if n == 0 {
		return lrInt(1)
	}
	if n < 0 {
		return lrDiv(lrInt(1), lrPow(a, -n))
	}
	if a.r != nil {
		out := new(big.Rat).SetInt64(1)
		for i := 0; i < n; i++ {
			out.Mul(out, a.r)
		}
		return lrRat(out)
	}
	if n == 1 {
		return a
	}
	return lrs{e: ast.NewPower(a.ast(), ast.NewInteger(big.NewInt(int64(n))))}
}

// lrConst folds an x-free expression through the scalar operations.
func lrConst(e ast.Expr) lrs {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return lrExpr(n)
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return lrNeg(lrConst(n.Expr))
		}
		if n.Op == ast.UnaryPlus {
			return lrConst(n.Expr)
		}
	case *ast.BinaryExpr:
		l, r := lrConst(n.Left), lrConst(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			return lrAdd(l, r)
		case ast.BinarySub:
			return lrSub(l, r)
		case ast.BinaryMul:
			return lrMul(l, r)
		case ast.BinaryDiv:
			if r.isZero() {
				return lrs{e: e}
			}
			return lrDiv(l, r)
		case ast.BinaryPow:
			if k, ok := sfbpSmallInteger(n.Right); ok && k >= -64 && k <= 64 && !(k < 0 && l.isZero()) {
				return lrPow(l, int(k))
			}
		}
	}
	return lrs{e: e}
}

// ---- polynomials in one variable over lrs (coefficient slices, lowest degree first) ----

type lrPoly []lrs

func lrPolyTrim(p lrPoly) lrPoly {
	for len(p) > 0 && p[len(p)-1].isZero() {
		p = p[:len(p)-1]
	}
	return p
}

func lrPolyAdd(p, q lrPoly) lrPoly {
	n := len(p)
	if len(q) > n {
		n = len(q)
	}
	out := make(lrPoly, n)
	for i := range out {
		out[i] = lrInt(0)
		if i < len(p) {
			out[i] = lrAdd(out[i], p[i])
		}
		if i < len(q) {
			out[i] = lrAdd(out[i], q[i])
		}
	}
	return lrPolyTrim(out)
}

func lrPolyScale(p lrPoly, c lrs) lrPoly {
	out := make(lrPoly, len(p))
	for i := range p {
		out[i] = lrMul(p[i], c)
	}
	return lrPolyTrim(out)
}

func lrPolyMul(p, q lrPoly) lrPoly {
	if len(p) == 0 || len(q) == 0 {
		return nil
	}
	out := make(lrPoly, len(p)+len(q)-1)
	for i := range out {
		out[i] = lrInt(0)
	}
	for i := range p {
		for j := range q {
			out[i+j] = lrAdd(out[i+j], lrMul(p[i], q[j]))
		}
	}
	return lrPolyTrim(out)
}

func lrPolyPow(p lrPoly, n int) lrPoly {
	out := lrPoly{lrInt(1)}
	for i := 0; i < n; i++ {
		out = lrPolyMul(out, p)
	}
	return out
}

// lrSqrt is sqrt(a): exact for the square of a rational, the principal root as written otherwise.
func lrSqrt(a lrs) lrs {
	if a.r != nil && a.r.Sign() > 0 {
		n, d := new(big.Int).Sqrt(a.r.Num()), new(big.Int).Sqrt(a.r.Denom())
		if new(big.Int).Mul(n, n).Cmp(a.r.Num()) == 0 && new(big.Int).Mul(d, d).Cmp(a.r.Denom()) == 0 {
			return lrRat(new(big.Rat).SetFrac(n, d))
		}
	}
	return lrs{e: ast.NewCall("sqrt", a.ast())}
}
