package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// omegaCallIndices reads the display constant omega(n, k) that root_expressions.go prints for the
// n-th roots c^(1/n)*omega(n, k), k = 0..n-1, of z^n = c with n >= 5: omega(n, k) = exp(2*pi*i*k/n).
// Only that exact shape, two integer literals with n >= 1, is the constant; omega(x) or a symbolic
// index stays an unsupported call.
func omegaCallIndices(n *ast.CallExpr) (deg, k int64, ok bool) {
	if n == nil || n.Callee == nil || len(n.Args) != 2 || !strings.EqualFold(n.Callee.Name, "omega") {
		return 0, 0, false
	}
	deg, ok = omegaIntegerLiteral(n.Args[0])
	if !ok || deg < 1 {
		return 0, 0, false
	}
	k, ok = omegaIntegerLiteral(n.Args[1])
	if !ok {
		return 0, 0, false
	}
	return deg, ((k % deg) + deg) % deg, true
}

func omegaIntegerLiteral(e ast.Expr) (int64, bool) {
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		v, ok := omegaIntegerLiteral(u.Expr)
		return -v, ok
	}
	lit, ok := e.(*ast.NumberLiteral)
	if !ok || lit.Value == nil || !lit.Value.IsInt() || !lit.Value.Num().IsInt64() {
		return 0, false
	}
	return lit.Value.Num().Int64(), true
}

// omegaValue is exp(2*pi*i*k/deg) for 0 <= k < deg, with the fourth roots of unity exact so that a
// real or imaginary root stays on its axis (a rounding residue would put it on a principal cut).
func omegaValue(deg, k int64) complex128 {
	switch {
	case k == 0:
		return 1
	case 2*k == deg:
		return -1
	case 4*k == deg:
		return complex(0, 1)
	case 4*k == 3*deg:
		return complex(0, -1)
	}
	return cmplx.Rect(1, 2*math.Pi*float64(k)/float64(deg))
}

// rsBigOmega is omegaValue at 256 bits, for the arbiter's re-evaluation of a flagged sample.
func rsBigOmega(deg, k int64) (rsBigComplex, bool) {
	switch {
	case k == 0:
		return rsBigOne(), true
	case 2*k == deg:
		return rsBigNeg(rsBigOne()), true
	case 4*k == deg:
		return rsBigComplex{rsBFloat(), rsBFloat().SetInt64(1)}, true
	case 4*k == 3*deg:
		return rsBigComplex{rsBFloat(), rsBFloat().SetInt64(-1)}, true
	}
	angle := rsWF().Mul(rsTransConsts().pi, rsWF().SetRat(big.NewRat(2*k, deg)))
	sin, cos, ok := rsBigExactSinCos(rsBigComplex{angle, rsBFloat()})
	if !ok {
		return rsBigComplex{}, false
	}
	return rsBigComplex{cos.re, sin.re}, true
}
