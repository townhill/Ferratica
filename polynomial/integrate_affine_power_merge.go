package polynomial

// Integer powers of an affine factor merged into the symbolic power of a proportional affine base, for the
// binomial special-function builders (RUBI 7.1.5 line 49, (d+e*x)^m*(a+b*asinh(c*x)); Ferratica-69lb9):
//
//	L^j * B^p = k^j * B^(p+j),   B = A + D*x with A != 0,  L = k*B,  k free of x,  j an INTEGER,  p not a number.
//
// EXACT for principal powers, with no unit. L^j = k^j*B^j for an integer j is field arithmetic (Corless-Jeffrey,
// The Unwinding Number, SIGSAM Bulletin 1996, Thm 5(b) p.31: the correction exp(2*pi*i*w*K(ln k + ln B)) is 1 for
// an integer w), and B^j*B^p = exp(j*ln B)*exp(p*ln B) = exp((p+j)*ln B) = B^(p+j) by the definition a^b =
// exp(b*ln a) on which Thm 5 is written (p.31). B is respelled A + D*x from its constant term and slope: the same
// element of K(x), so B^p is the same function.
//
// WHY. The special-function by-parts engine integrates (d+e*x)^m*asinh(c*x) in t = c*x, where the power is
// ((d*c+t*e)/c)^m, and the pipeline's primitive of it keeps a linear factor apart, (c*d+t*e)*((d*c+t*e)/c)^m. The
// by-parts remainder is that primitive times D asinh(t) = 1/sqrt(1+t^2) (NIST Handbook 4.38.9; for acosh the
// engine's 1/(sqrt(t-1)*sqrt(t+1)), sfbpAtomDerivative), and the Appell F1 reader, which takes one power per base
// and polynomial bases, refused both the separate linear factor and the quotient base. After the merge it reads
// (d + (e/c)*t)^(m+1)/sqrt(1+t^2), the linear-quadratic F1 of integrate_binomial_hypergeometric.go, certified
// there against that (equal) integrand; the by-parts route checks the assembled answer against the original
// integrand.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// sfbpHasAppellOfVariable reports an Appell F1 call of the variable. In the by-parts engine a V = int c carrying
// one is no reduction, like a logarithm (sfbpHasLogOfVariable): the remainder V*D(A)*A^(j-1) holds F1 times an
// algebraic function, which no route integrates. The merge below made the first remainder of
// (d+e*x)^m*(a+b*asinh(c*x))^2 (RUBI 7.1.5, which RUBI leaves unintegrated) an F1, and the pipeline then ground
// for minutes on F1(...)/sqrt(1+t^2) where it had declined in 11 s.
func sfbpHasAppellOfVariable(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return sfbpHasAppellOfVariable(n.Left, variable) || sfbpHasAppellOfVariable(n.Right, variable)
	case *ast.UnaryExpr:
		return sfbpHasAppellOfVariable(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "AppellF1") && containsVariable(n, variable) {
			return true
		}
		for _, a := range n.Args {
			if sfbpHasAppellOfVariable(a, variable) {
				return true
			}
		}
	}
	return false
}

// sfbpMergeAffinePowers returns e with every integer power of an affine factor proportional to the base of a
// symbolic power merged into that power, and every such base respelled A + D*x; ok=false when nothing changed.
func sfbpMergeAffinePowers(e ast.Expr, variable string) (ast.Expr, bool) {
	eng := &sfbpEngine{variable: variable}
	factors := spFlatten(cloneExprAST(e), false, nil)
	type affineBase struct {
		index int
		a, d  ast.Expr
	}
	var bases []affineBase
	isBase := map[int]bool{}
	changed := false
	for i, f := range factors {
		if f.exp == nil || !containsVariable(f.base, variable) || containsVariable(f.exp, variable) {
			continue
		}
		if _, numeric := evalNumericRationalConstant(f.exp); numeric {
			continue
		}
		a, d, ok := spLinearParts(f.base, variable, eng)
		// A zero constant term is a scaled power (k*x)^p, which sfbpScaledPowerUnits owns.
		if !ok || sfbpIsZero(a) {
			continue
		}
		respelled := ast.NewAdd(cloneExprAST(a), ast.NewMul(cloneExprAST(d), ast.NewVar(variable)))
		if sfbpKey(respelled) != sfbpKey(f.base) {
			changed = true
		}
		factors[i] = spFactor{base: respelled, exp: cloneExprAST(f.exp)}
		bases = append(bases, affineBase{index: i, a: a, d: d})
		isBase[i] = true
	}
	if len(bases) == 0 {
		return nil, false
	}
	delta := map[int]int64{}
	absorbed := map[int]bool{}
	var constants []spFactor
	for i, f := range factors {
		if isBase[i] || !containsVariable(f.base, variable) {
			continue
		}
		j, isInt := sfbpSmallInteger(f.exponent())
		if !isInt || j == 0 {
			continue
		}
		a1, d1, ok := spLinearParts(f.base, variable, eng)
		if !ok {
			continue
		}
		for _, b := range bases {
			// L = k*B: k = D1/D, and A1 - k*A must be the zero element of K.
			k := eng.tidy(ast.NewDiv(cloneExprAST(d1), cloneExprAST(b.d)))
			if containsVariable(k, variable) || sfbpIsZero(k) {
				continue
			}
			if !sfbpIsZero(eng.tidy(ast.NewSub(cloneExprAST(a1), ast.NewMul(cloneExprAST(k), cloneExprAST(b.a))))) {
				continue
			}
			delta[b.index] += j
			absorbed[i] = true
			if j == 1 {
				constants = append(constants, spFactor{base: k})
			} else {
				constants = append(constants, spFactor{base: k, exp: ast.NewInteger(big.NewInt(j))})
			}
			break
		}
	}
	out := constants
	for i, f := range factors {
		if absorbed[i] {
			continue
		}
		if j := delta[i]; j != 0 {
			f = spFactor{base: f.base, exp: sfbpCanonicalOrder(eng.tidy(ast.NewAdd(cloneExprAST(f.exp), ast.NewInteger(big.NewInt(j)))))}
			changed = true
		}
		out = append(out, f)
	}
	if !changed {
		return nil, false
	}
	return spProduct(out), true
}
