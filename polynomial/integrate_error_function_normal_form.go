package polynomial

// Normal form of an error function whose argument carries a square root of a constant
// (Ferratica-rz05c, RUBI 8.1 rows of batch 19).
//
// The Gaussian routes answer int exp(-b^2*x^2) dx as sqrt(pi)/(2*sqrt(-(b^2)))*erfi(sqrt(-(b^2))*x). That is the
// function sqrt(pi)/(2*b)*erf(b*x), but as an expression it is another atom, and integration by parts over
// erf(b*x) (integrate_special_function_by_parts.go) could not recombine its remainder: erf(b*x)^2/x^3 and
// erf(b*x)*exp(-b^2*x^2)/x^2 were declined.
//
// IDENTITY. Let r be EITHER square root of S and rho either square root of K.
//
//	K = -S:  erfi(r*L) = (r/rho)*erf(rho*L),   erf(r*L) = (r/rho)*erfi(rho*L)
//	K =  S:  erfi(r*L) = (r/rho)*erfi(rho*L),  erf(r*L) = (r/rho)*erf(rho*L)
//
// Proof. erf is entire (DLMF 7.2.1) and odd (its Maclaurin series 7.6.1 has odd powers only), and
// erfi(z) = -i*erf(i*z), so erfi(i*z) = i*erf(z) and erf(i*z) = i*erfi(z). For K = -S, r = eps*i*rho with
// eps = +1 or -1, hence erfi(r*L) = eps*i*erf(rho*L) = (r/rho)*erf(rho*L) by oddness, and likewise for erf.
// For K = S, r = eps*rho and oddness alone gives the second line. No branch of a root is chosen anywhere: the
// factor r/rho carries whichever values the two roots have, so the rewrite is an identity of values wherever
// rho is nonzero (at rho = 0 the Gaussian primitive it comes from, with its 1/r, is undefined already).
//
// It is applied when it removes a visibly negative radicand (K = -S) or extracts a perfect square (S = q*m^2
// with q a positive rational and m a product of even powers, rho = sqrt(q)*m). The factor r/rho then cancels
// against the 1/r of the Gaussian primitive in the caller's rational normalisation.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// sfbpSquareRootRadicand returns S for sqrt(S) or S^(1/2).
func sfbpSquareRootRadicand(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := evalNumericRationalConstant(n.Right); ok && r.Cmp(big.NewRat(1, 2)) == 0 {
				return n.Left, true
			}
		}
	}
	return nil, false
}

// sfbpEvenPowerRoot returns m with f = m^2 for a factor written as an even power.
func sfbpEvenPowerRoot(f ast.Expr) (ast.Expr, bool) {
	p, ok := f.(*ast.BinaryExpr)
	if !ok || p.Op != ast.BinaryPow {
		return nil, false
	}
	r, okR := evalNumericRationalConstant(p.Right)
	if !okR || !r.IsInt() || r.Sign() <= 0 || r.Num().Bit(0) != 0 {
		return nil, false
	}
	half := new(big.Rat).Quo(r, big.NewRat(2, 1))
	if half.Cmp(big.NewRat(1, 1)) == 0 {
		return cloneExprAST(p.Left), true
	}
	return ast.NewPower(cloneExprAST(p.Left), ast.NewNumberLiteral(half)), true
}

// sfbpRationalSquareRoot returns the exact rational square root of a positive q, if it has one.
func sfbpRationalSquareRoot(q *big.Rat) (*big.Rat, bool) {
	num, den := new(big.Int).Sqrt(q.Num()), new(big.Int).Sqrt(q.Denom())
	if new(big.Int).Mul(num, num).Cmp(q.Num()) != 0 || new(big.Int).Mul(den, den).Cmp(q.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(num, den), true
}

// sfbpRadicandRoot reads S and returns rho with rho^2 = K, K = -S (swap) or K = S, when the rewrite of this
// file applies. S is a product: its rational coefficient q and the other factors.
func sfbpRadicandRoot(radicand ast.Expr) (rho ast.Expr, swap, ok bool) {
	nums, dens, sign := collectMulFactors(radicand)
	q := big.NewRat(int64(sign), 1)
	var restNum, restDen []ast.Expr
	for _, f := range nums {
		if r, isNum := evalNumericRationalConstant(f); isNum {
			q.Mul(q, r)
			continue
		}
		restNum = append(restNum, f)
	}
	for _, f := range dens {
		if r, isNum := evalNumericRationalConstant(f); isNum {
			if r.Sign() == 0 {
				return nil, false, false
			}
			q.Quo(q, r)
			continue
		}
		restDen = append(restDen, f)
	}
	if q.Sign() == 0 {
		return nil, false, false
	}
	swap = q.Sign() < 0
	absQ := new(big.Rat).Abs(q)
	// The other factors as a perfect square m^2, or not at all.
	square := len(restNum)+len(restDen) > 0
	var rootNum, rootDen []ast.Expr
	for _, f := range restNum {
		m, okM := sfbpEvenPowerRoot(f)
		if !okM {
			square = false
			break
		}
		rootNum = append(rootNum, m)
	}
	for _, f := range restDen {
		m, okM := sfbpEvenPowerRoot(f)
		if !okM {
			square = false
			break
		}
		rootDen = append(rootDen, m)
	}
	qRoot, qSquare := sfbpRationalSquareRoot(absQ)
	if !swap && !square && !(qSquare && absQ.Cmp(big.NewRat(1, 1)) != 0) {
		return nil, false, false // a positive radicand with nothing to extract
	}
	if !square {
		// rho = sqrt(K) with K = |q| * (the other factors as written).
		k := ast.Expr(nil)
		for _, f := range restNum {
			if k == nil {
				k = cloneExprAST(f)
			} else {
				k = ast.NewMul(k, cloneExprAST(f))
			}
		}
		for _, f := range restDen {
			if k == nil {
				k = sfbpOne()
			}
			k = ast.NewDiv(k, cloneExprAST(f))
		}
		switch {
		case k == nil && qSquare:
			return sfbpRat(qRoot), swap, true
		case k == nil:
			return ast.NewCall("sqrt", sfbpRat(absQ)), swap, true
		case qSquare:
			rho = ast.NewCall("sqrt", k)
			if qRoot.Cmp(big.NewRat(1, 1)) != 0 {
				rho = ast.NewMul(sfbpRat(qRoot), rho)
			}
			return rho, swap, true
		}
		return ast.NewCall("sqrt", ast.NewMul(sfbpRat(absQ), k)), swap, true
	}
	for _, m := range rootNum {
		if rho == nil {
			rho = m
		} else {
			rho = ast.NewMul(rho, m)
		}
	}
	if rho == nil {
		rho = sfbpOne()
	}
	switch {
	case qSquare && qRoot.Cmp(big.NewRat(1, 1)) != 0:
		rho = ast.NewMul(sfbpRat(qRoot), rho)
	case !qSquare:
		rho = ast.NewMul(ast.NewCall("sqrt", sfbpRat(absQ)), rho)
	}
	for _, m := range rootDen {
		rho = ast.NewDiv(rho, m)
	}
	return rho, swap, true
}

// sfbpErrorAtomNormalForm applies the identity of this file to every erf and erfi call of e whose argument
// is a product with exactly one square-root factor that it can improve. Other expressions come back as they were.
func sfbpErrorAtomNormalForm(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: sfbpErrorAtomNormalForm(n.Left), Right: sfbpErrorAtomNormalForm(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: sfbpErrorAtomNormalForm(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = sfbpErrorAtomNormalForm(a)
		}
		call := &ast.CallExpr{Callee: n.Callee, Args: args}
		if rewritten, ok := sfbpErrorCallNormalForm(call); ok {
			return rewritten
		}
		return call
	}
	return e
}

func sfbpErrorCallNormalForm(call *ast.CallExpr) (ast.Expr, bool) {
	if call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "erf" && name != "erfi" {
		return nil, false
	}
	nums, dens, sign := collectMulFactors(call.Args[0])
	at := -1
	var radicand ast.Expr
	for i, f := range nums {
		if s, ok := sfbpSquareRootRadicand(f); ok {
			if at >= 0 {
				return nil, false
			}
			at, radicand = i, s
		}
	}
	if at < 0 {
		return nil, false
	}
	for _, f := range dens {
		if _, ok := sfbpSquareRootRadicand(f); ok {
			return nil, false
		}
	}
	rho, swap, ok := sfbpRadicandRoot(radicand)
	if !ok {
		return nil, false
	}
	root := nums[at]
	// The argument with rho in place of r, and the factor r/rho outside.
	arg := cloneExprAST(rho)
	for i, f := range nums {
		if i != at {
			arg = ast.NewMul(arg, cloneExprAST(f))
		}
	}
	for _, f := range dens {
		arg = ast.NewDiv(arg, cloneExprAST(f))
	}
	if sign < 0 {
		arg = sfbpNegate(arg)
	}
	if swap {
		if name == "erf" {
			name = "erfi"
		} else {
			name = "erf"
		}
	}
	return ast.NewMul(ast.NewDiv(cloneExprAST(root), cloneExprAST(rho)), ast.NewCall(name, arg)), true
}
