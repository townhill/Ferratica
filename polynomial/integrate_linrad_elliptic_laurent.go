package polynomial

// Laurent reading for the linear-radical route: a sum with negative powers of the variable, as in
// sqrt(-1+1/x) = sqrt((1-x)/x), is p(x)/x^k with p a polynomial.

import (
	"ferratica/ast"
)

type lrLaurent struct {
	p lrPoly
	k int // value = p(x)/x^k
}

func lrLaurentOf(e ast.Expr, variable string) (lrLaurent, bool) {
	if !containsVariable(e, variable) {
		return lrLaurent{p: lrPoly{lrConst(e)}}, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return lrLaurent{p: lrPoly{lrInt(0), lrInt(1)}}, true
		}
	case *ast.UnaryExpr:
		l, ok := lrLaurentOf(n.Expr, variable)
		if !ok {
			return l, false
		}
		if n.Op == ast.UnaryMinus {
			return lrLaurent{p: lrPolyScale(l.p, lrInt(-1)), k: l.k}, true
		}
		return l, n.Op == ast.UnaryPlus
	case *ast.BinaryExpr:
		return lrLaurentBinary(n, variable)
	}
	return lrLaurent{}, false
}

func lrLaurentBinary(n *ast.BinaryExpr, variable string) (lrLaurent, bool) {
	if n.Op == ast.BinaryPow {
		k, ok := sfbpSmallInteger(n.Right)
		if !ok || k < -12 || k > 12 {
			return lrLaurent{}, false
		}
		b, ok := lrLaurentOf(n.Left, variable)
		if !ok {
			return b, false
		}
		if k >= 0 {
			return lrLaurent{p: lrPolyPow(b.p, int(k)), k: b.k * int(k)}, true
		}
		return lrLaurentInv(b, int(-k))
	}
	l, okL := lrLaurentOf(n.Left, variable)
	if !okL {
		return l, false
	}
	r, okR := lrLaurentOf(n.Right, variable)
	if !okR {
		return r, false
	}
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		return lrLaurentAdd(l, r, n.Op == ast.BinarySub), true
	case ast.BinaryMul:
		return lrLaurent{p: lrPolyMul(l.p, r.p), k: l.k + r.k}, true
	case ast.BinaryDiv:
		inv, ok := lrLaurentInv(r, 1)
		if !ok {
			return inv, false
		}
		return lrLaurent{p: lrPolyMul(l.p, inv.p), k: l.k + inv.k}, true
	}
	return lrLaurent{}, false
}

// lrLaurentInv is b^(-n) for a monomial c*x^j (j of either sign) or an x-free value.
func lrLaurentInv(b lrLaurent, n int) (lrLaurent, bool) {
	p := lrPolyTrim(b.p)
	nz, at := 0, 0
	for i, c := range p {
		if !c.isZero() {
			nz++
			at = i
		}
	}
	if nz != 1 {
		return lrLaurent{}, false
	}
	inv := lrPow(lrDiv(lrInt(1), p[at]), n)
	// (c x^(at-k))^(-n) = c^-n x^(n(k-at)): positive exponent e -> poly, negative -> k
	e := n * (b.k - at)
	if e >= 0 {
		out := make(lrPoly, e+1)
		for i := range out {
			out[i] = lrInt(0)
		}
		out[e] = inv
		return lrLaurent{p: out}, true
	}
	return lrLaurent{p: lrPoly{inv}, k: -e}, true
}

func lrLaurentAdd(l, r lrLaurent, sub bool) lrLaurent {
	k := l.k
	if r.k > k {
		k = r.k
	}
	shift := func(a lrLaurent) lrPoly {
		out := make(lrPoly, 0, len(a.p)+k-a.k)
		for i := 0; i < k-a.k; i++ {
			out = append(out, lrInt(0))
		}
		return append(out, a.p...)
	}
	rp := shift(r)
	if sub {
		rp = lrPolyScale(rp, lrInt(-1))
	}
	return lrLaurent{p: lrPolyAdd(shift(l), rp), k: k}
}
