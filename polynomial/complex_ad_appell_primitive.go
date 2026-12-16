package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// cdAppellProductTail cheaply recognizes the usual multiplicative presentation
// of an Appell block, without scanning every ordinary product in the evaluator.
func cdAppellProductTail(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return n.Callee != nil && strings.EqualFold(n.Callee.Name, "AppellF1") && len(n.Args) == 6
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			return cdAppellProductTail(n.Right)
		}
		if n.Op == ast.BinaryDiv {
			return cdAppellProductTail(n.Left)
		}
	}
	return false
}

// cdAppellPrimitiveProduct differentiates c(x)*u^alpha*F1(alpha,b,bp;alpha+1;k*u,l*u)
// as a block. NIST Handbook 16.13.1 (printed p.413, visually checked) gives
// D[u^alpha F1] = alpha*u^(alpha-1)*(1-k*u)^(-b)*(1-l*u)^(-bp)*u'.
// This exact identity avoids cancellation between the monomial derivative and
// the two Appell gradients near a high-order pole (Ferratica-p7n1z).
// Only exact literal parameter relations and syntactically constant argument
// ratios qualify. The remaining coefficient is differentiated normally; an
// incorrect coefficient or argument therefore still refutes the candidate.
func cdAppellPrimitiveProduct(e ast.Expr, variable string, env map[string]complex128) (cdual, bool, error) {
	nums, dens, sign := collectMulFactors(e)
	var call *ast.CallExpr
	callIndex := -1
	for i, factor := range nums {
		if c, ok := factor.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "AppellF1") && len(c.Args) == 6 {
			if call != nil {
				return cdual{}, false, nil
			}
			call, callIndex = c, i
		}
	}
	if call == nil {
		return cdual{}, false, nil
	}
	var parameters [4]*big.Rat
	for i := range parameters {
		p, ok := evalNumericRationalConstant(call.Args[i])
		if !ok {
			return cdual{}, false, nil
		}
		parameters[i] = p
	}
	if new(big.Rat).Sub(parameters[3], parameters[0]).Cmp(big.NewRat(1, 1)) != 0 {
		return cdual{}, false, nil
	}
	constantMultiple := func(arg, u ast.Expr) bool {
		constant := func(factor ast.Expr) bool {
			// cdEval treats the differentiation variable case-insensitively.
			// Match that discipline when proving the argument ratios constant.
			symbols := map[string]bool{}
			collectFreeSymbols(factor, symbols)
			for name := range symbols {
				if strings.EqualFold(name, variable) {
					return false
				}
			}
			return true
		}
		if zero, ok := evalNumericRationalConstant(arg); ok && zero.Sign() == 0 {
			return true
		}
		n, d, _ := collectMulFactors(arg)
		found := false
		for _, factor := range n {
			if !found && sameExprKey(factor, u) {
				found = true
			} else if !constant(factor) {
				return false
			}
		}
		for _, factor := range d {
			if !constant(factor) {
				return false
			}
		}
		return found
	}
	for side, factors := range [][]ast.Expr{nums, dens} {
		for index, factor := range factors {
			power, ok := factor.(*ast.BinaryExpr)
			if !ok || power.Op != ast.BinaryPow || !containsVariable(power.Left, variable) {
				continue
			}
			exponent, ok := evalNumericRationalConstant(power.Right)
			if !ok {
				continue
			}
			if side == 1 {
				exponent = new(big.Rat).Neg(exponent)
			}
			if exponent.Cmp(parameters[0]) != 0 || !constantMultiple(call.Args[4], power.Left) || !constantMultiple(call.Args[5], power.Left) {
				continue
			}
			var cn, cd []ast.Expr
			for i, f := range nums {
				if i != callIndex && !(side == 0 && i == index) {
					cn = append(cn, f)
				}
			}
			for i, f := range dens {
				if !(side == 1 && i == index) {
					cd = append(cd, f)
				}
			}
			coefficient := ast.Expr(ast.NewDiv(buildMulFromFactors(cn), buildMulFromFactors(cd)))
			if sign < 0 {
				coefficient = negateExprAST(coefficient)
			}
			c, err := cdEval(coefficient, variable, env)
			if err != nil {
				return cdual{}, true, err
			}
			u, err := cdEval(power.Left, variable, env)
			if err != nil {
				return cdual{}, true, err
			}
			x, err := cdEval(call.Args[4], variable, env)
			if err != nil {
				return cdual{}, true, err
			}
			y, err := cdEval(call.Args[5], variable, env)
			if err != nil {
				return cdual{}, true, err
			}
			var p [4]float64
			for i := range p {
				p[i], _ = parameters[i].Float64()
			}
			value, ok := cmplxAppellF1Gamma1(p[0], p[1], p[2], x.v, y.v)
			if !ok {
				return cdual{}, true, cdUndefined{"Appell primitive value outside evaluator range"}
			}
			up, err := cdPowConst(u, complex(p[0], 0))
			if err != nil {
				return cdual{}, true, err
			}
			first, err := cdPowConst(cdual{1 - x.v, 0}, complex(-p[1], 0))
			if err != nil {
				return cdual{}, true, err
			}
			second, err := cdPowConst(cdual{1 - y.v, 0}, complex(-p[2], 0))
			if err != nil {
				return cdual{}, true, err
			}
			derivative := c.d*up.v*value + c.v*complex(p[0], 0)*cmplxPowExactPhase(u.v, complex(p[0]-1, 0))*first.v*second.v*u.d
			return cdual{c.v * up.v * value, derivative}, true, nil
		}
	}
	return cdual{}, false, nil
}
