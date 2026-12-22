package polynomial

import (
	"fmt"
	"slices"
	"strings"

	"ferratica/ast"
)

// The derivative of |u(x)| for a real x and a complex-valued u (Ferratica-c0dff).
//
// |u|^2 = u*conjugate(u) gives D|u| = re(conjugate(u)*u')/|u|, because conjugation commutes with the
// derivative by a real variable. The familiar u*u'/|u| is its case of a real u: log(x) is not real for
// x < 0, where that rule gave a complex derivative of the real function abs(log(x)).

// absDerivativeAST is D|u| for u and du = u'.
func absDerivativeAST(u, du ast.Expr, variable string) ast.Expr {
	vars := []string{variable}
	size := ast.NewCall("abs", cloneExprAST(u))
	if realOnRealLine(u, vars) {
		return ast.NewMul(du, ast.NewDiv(cloneExprAST(u), size))
	}
	du = rewriteNeutralElements(du)
	if realOnRealLine(du, vars) {
		return ast.NewMul(du, ast.NewDiv(realPartAST(u, vars), size))
	}
	product := ast.NewMul(ast.NewCall("conjugate", cloneExprAST(u)), du)
	return ast.NewDiv(ast.NewCall("re", product), size)
}

// realPartAST is re(e), taken inside sums, real factors and logarithms: re(log(v)) = log(abs(v)).
func realPartAST(e ast.Expr, vars []string) ast.Expr {
	if realOnRealLine(e, vars) {
		return cloneExprAST(e)
	}
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		re, _ := n.Real.Rat(nil)
		return ast.NewNumberLiteral(re)
	case *ast.Symbol:
		return zeroExprAST() // i is the only symbol that is not real
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: realPartAST(n.Expr, vars)}
	case *ast.BinaryExpr:
		switch {
		case n.Op == ast.BinaryAdd || n.Op == ast.BinarySub:
			return &ast.BinaryExpr{Op: n.Op, Left: realPartAST(n.Left, vars), Right: realPartAST(n.Right, vars)}
		case n.Op == ast.BinaryMul && realOnRealLine(n.Left, vars):
			return ast.NewMul(cloneExprAST(n.Left), realPartAST(n.Right, vars))
		case (n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv) && realOnRealLine(n.Right, vars):
			return &ast.BinaryExpr{Op: n.Op, Left: realPartAST(n.Left, vars), Right: cloneExprAST(n.Right)}
		}
	case *ast.CallExpr:
		if isPrincipalLogCall(n) {
			return ast.NewCall("log", ast.NewCall("abs", cloneExprAST(n.Args[0])))
		}
	}
	return ast.NewCall("re", cloneExprAST(e))
}

// moreRealToRealCalls are real at every real argument where they are defined, beside realToRealCalls.
var moreRealToRealCalls = []string{
	"gamma", "digamma", "psi", "trigamma", "floor", "ceil", "ceiling", "heaviside", "sgn", "modulus",
	"si", "shi", "fresnels", "fresnelc",
}

// realOnRealLine certifies that e is real wherever it is defined, for real values of its symbols.
// False means "not certified".
func realOnRealLine(e ast.Expr, vars []string) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.ComplexLiteral:
		return n.Imag.Sign() == 0
	case *ast.Symbol:
		return !isImaginaryUnitSymbolExpr(n)
	case *ast.UnaryExpr:
		return realOnRealLine(n.Expr, vars)
	case *ast.BinaryExpr:
		if !realOnRealLine(n.Left, vars) || !realOnRealLine(n.Right, vars) {
			return false
		}
		if n.Op != ast.BinaryPow {
			return true
		}
		exponent, rational := evalNumericRationalConstant(n.Right)
		return rational && exponent.IsInt() || nonnegativeOnRealLine(n.Left, vars)
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		switch name := strings.ToLower(n.Callee.Name); {
		case isAbsLikeName(name), name == "re", name == "im", name == "arg":
			return true
		case positiveRealCalls[name]:
			return nonnegativeOnRealLine(n.Args[0], vars)
		case realToRealCalls[name], slices.Contains(moreRealToRealCalls, name):
			return realOnRealLine(n.Args[0], vars)
		}
	}
	return false
}

// nonnegativeOnRealLine certifies that e is real and >= 0 wherever it is defined. Zero is enough for a
// real root, logarithm or power, which is then 0 or undefined.
func nonnegativeOnRealLine(e ast.Expr, vars []string) bool {
	if isProvablyPositiveConstantExpr(e) || positiveDomain(e, vars) != domainUnknown {
		return true
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			name := strings.ToLower(n.Callee.Name)
			return isAbsLikeName(name) || name == "sqrt" && nonnegativeOnRealLine(n.Args[0], vars) ||
				(name == "exp" || name == "cosh") && realOnRealLine(n.Args[0], vars)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinaryMul, ast.BinaryDiv:
			if nonnegativeOnRealLine(n.Left, vars) && nonnegativeOnRealLine(n.Right, vars) {
				return true
			}
		case ast.BinaryPow:
			if k, ok := evalNumericRationalConstant(n.Right); ok && k.IsInt() && k.Num().Bit(0) == 0 {
				return realOnRealLine(n.Left, vars)
			}
			return nonnegativeOnRealLine(n.Left, vars) && realOnRealLine(n.Right, vars)
		}
	}
	if standaloneExprHasFreeSymbols(e) {
		return false
	}
	sign, err := realExprSign(e)
	return err == nil && sign >= 0
}

// needsRealVariableRules reports a call that only this file differentiates: an |u| whose u is not
// certified real, or re, im or conjugate. The field builder has no such functions, and the text rules
// of derivativeOfCall write D|u| with sgn(u).
func needsRealVariableRules(e ast.Expr, variable string) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if ok && len(call.Args) == 1 && containsVariable(n, variable) {
			found = found || isComplexPartCall(call) || isAbsLikeCall(n) && !realOnRealLine(call.Args[0], []string{variable})
		}
		return n
	})
	return found
}

func isComplexPartCall(call *ast.CallExpr) bool {
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	switch strings.ToLower(call.Callee.Name) {
	case "re", "im", "conjugate", "conj":
		return true
	}
	return false
}

// callOverRealVariableRules differentiates f(u), where u contains such a call, by the chain rule: f'(t) at
// t = u times u', which this differentiator finds. The other arguments of f must be free of the
// variable, and sgn, whose derivative is a distribution, needs a real u.
func (d standaloneRealDiff) callOverRealVariableRules(call *ast.CallExpr, variable string) (ast.Expr, error) {
	const slot = "chainruleslot"
	args, position := slices.Clone(call.Args), -1
	for k, arg := range args {
		if !containsVariable(arg, variable) {
			continue
		}
		if position >= 0 {
			return nil, fmt.Errorf("the derivative of %s in two arguments with re, im, conjugate or a complex-valued abs is not supported", call.Callee.Name)
		}
		position = k
	}
	u := call.Args[position]
	if isSignLikeName(call.Callee.Name) && !realOnRealLine(u, []string{variable}) {
		return nil, fmt.Errorf("derivative of sgn is only supported under real distribution semantics")
	}
	args[position] = &ast.Symbol{Name: slot}
	outer, err := d.diff(&ast.CallExpr{Callee: call.Callee, Args: args}, slot)
	if err != nil {
		return nil, err
	}
	inner, err := d.diff(u, variable)
	if err != nil {
		return nil, err
	}
	return ast.NewMul(inner, substituteSymbolAST(outer, slot, u)), nil
}

// complexPartDerivativeAST is D re(u) = re(u'), and likewise im and conjugate, for a real variable.
func complexPartDerivativeAST(name string, du ast.Expr, variable string) ast.Expr {
	du = rewriteNeutralElements(du)
	if realOnRealLine(du, []string{variable}) {
		if name == "im" {
			return zeroExprAST()
		}
		return du
	}
	return ast.NewCall(name, du)
}
