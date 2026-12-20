package polynomial

// Poles of the circular functions and of exp-quotients away from the origin
// (Ferratica-utlly, Ferratica-pidcf).
//
// tan, sec and 1/cos at pi/2, and 1/(exp(z)-1) at 2*pi*i, were expanded by substituting the point:
// cos(pi/2) and exp(2*pi*i) - 1 are opaque constants there, never 0, so the pole was missed and
// the Taylor route printed quotients by zero. The expansions at the origin are sound (cot, csc,
// 1/(exp(z)-1) at 0), so the request is moved there by the addition theorems, with the values at
// multiples of pi/12 exact:
//
//	sin(d + r*pi) = sin(d)*cos(r*pi) + cos(d)*sin(r*pi)
//	cos(d + r*pi) = cos(d)*cos(r*pi) - sin(d)*sin(r*pi)
//	exp(d + i*r*pi) = exp(i*r*pi)*exp(d)
//
// A last guard (laurentGuardCoefficients) refuses any answer with a coefficient that divides by an
// exact zero or evaluates a function at one of its poles.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

var laurentCircularFunctions = map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}

// laurentShiftSpecialArguments returns the expression in the new variable s = variable - point when
// some sin, cos, tan, cot, sec, csc or exp of an argument affine in the variable takes, at the
// point, an argument with a nonzero part r*pi (i*r*pi for exp), 12*r an integer. It reports false
// when no call qualifies; the caller then keeps its ordinary route.
func laurentShiftSpecialArguments(parsed ast.Expr, variable string, point ast.Expr) (ast.Expr, string, bool) {
	if isZeroLiteralAST(point) {
		return nil, "", false
	}
	shifter := &specialArgumentShifter{
		variable: variable,
		point:    laurentFoldExactConstants(point),
		shiftVar: chooseFreshAuxVar(ast.NewAdd(parsed, point), "s"),
	}
	rewritten := shifter.rewrite(parsed)
	if !shifter.fired {
		return nil, "", false
	}
	shifted := substituteSymbolAST(rewritten, variable, ast.NewAdd(ast.NewVariable(shifter.shiftVar), cloneExprAST(point)))
	return normalizeStandaloneExpr(shifted, shifter.shiftVar), shifter.shiftVar, true
}

type specialArgumentShifter struct {
	variable string
	point    ast.Expr
	shiftVar string
	fired    bool
}

func (s *specialArgumentShifter) rewrite(expr ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: s.rewrite(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		return &ast.BinaryExpr{Op: n.Op, Left: s.rewrite(n.Left), Right: s.rewrite(n.Right)}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		if len(n.Args) == 1 {
			if replaced, ok := s.rewriteCall(strings.ToLower(strings.TrimSpace(n.Callee.Name)), n.Args[0]); ok {
				s.fired = true
				return replaced
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = s.rewrite(arg)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return expr
}

// rewriteCall rewrites name(arg) for arg = alpha*variable + beta, alpha and beta constants.
func (s *specialArgumentShifter) rewriteCall(name string, arg ast.Expr) (ast.Expr, bool) {
	if (!laurentCircularFunctions[name] && name != "exp") || !containsVariable(arg, s.variable) {
		return nil, false
	}
	slope, ok := affineSlope(arg, s.variable)
	if !ok {
		return nil, false
	}
	atPoint, ok := evalPiLinear(substituteSymbolAST(cloneExprAST(arg), s.variable, cloneExprAST(s.point)))
	if !ok {
		return nil, false
	}
	local := ast.NewMul(slope, ast.NewVariable(s.shiftVar))
	if name == "exp" {
		unit, ok := exactUnitExponential(atPoint.d)
		if !ok || atPoint.d.Sign() == 0 {
			return nil, false
		}
		rest := piLinear{a: atPoint.a, b: atPoint.b, c: atPoint.c, d: new(big.Rat)}
		return ast.NewMul(unit, ast.NewCall("exp", addConstantAST(local, rest))), true
	}
	if atPoint.b.Sign() == 0 || atPoint.c.Sign() != 0 || atPoint.d.Sign() != 0 {
		return nil, false
	}
	cosValue, okCos := exactCosPiMultiple(atPoint.b)
	sinValue, okSin := exactSinPiMultiple(atPoint.b)
	if !okCos || !okSin {
		return nil, false
	}
	rest := piLinear{a: atPoint.a, b: new(big.Rat), c: new(big.Rat), d: new(big.Rat)}
	return shiftedCircularCall(name, addConstantAST(local, rest), cosValue, sinValue)
}

func addConstantAST(expr ast.Expr, constant piLinear) ast.Expr {
	if constant.a.Sign() == 0 && constant.b.Sign() == 0 && constant.c.Sign() == 0 && constant.d.Sign() == 0 {
		return expr
	}
	return ast.NewAdd(expr, constant.toAST())
}

// affineSlope returns d(arg)/d(variable) when it is free of the variable.
func affineSlope(arg ast.Expr, variable string) (ast.Expr, bool) {
	derivative, err := DifferentiateString(ast.Format(arg), variable)
	if err != nil {
		return nil, false
	}
	slope, err := parseStandaloneExpr(derivative)
	if err != nil || containsVariable(slope, variable) || isZeroLiteralAST(slope) {
		return nil, false
	}
	return slope, true
}

// shiftedCircularCall writes name(d + r*pi) through sin(d) and cos(d), given cos(r*pi) and
// sin(r*pi).
func shiftedCircularCall(name string, d, cosValue, sinValue ast.Expr) (ast.Expr, bool) {
	sinD := func() ast.Expr { return ast.NewCall("sin", cloneExprAST(d)) }
	cosD := func() ast.Expr { return ast.NewCall("cos", cloneExprAST(d)) }
	sinSum := sumOfProducts(sinD(), cosValue, cosD(), sinValue, false)
	cosSum := sumOfProducts(cosD(), cosValue, sinD(), sinValue, true)
	one := pidcfRat(1, 1)
	switch name {
	case "sin":
		return sinSum, true
	case "cos":
		return cosSum, true
	case "tan":
		return ast.NewDiv(sinSum, cosSum), true
	case "cot":
		return ast.NewDiv(cosSum, sinSum), true
	case "sec":
		return ast.NewDiv(one, cosSum), true
	case "csc":
		return ast.NewDiv(one, sinSum), true
	}
	return nil, false
}

// sumOfProducts is x*a + y*b, or x*a - y*b with subtract, leaving out a product by a literal 0.
func sumOfProducts(x, a, y, b ast.Expr, subtract bool) ast.Expr {
	var left, right ast.Expr
	if !isZeroLiteralAST(a) {
		left = ast.NewMul(x, cloneExprAST(a))
	}
	if !isZeroLiteralAST(b) {
		right = ast.NewMul(y, cloneExprAST(b))
	}
	switch {
	case left == nil && right == nil:
		return pidcfRat(0, 1)
	case right == nil:
		return left
	case left == nil && subtract:
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}
	case left == nil:
		return right
	case subtract:
		return ast.NewSub(left, right)
	}
	return ast.NewAdd(left, right)
}

// laurentGuardVariable is a variable name no request contains; the guarded expressions are constants.
const laurentGuardVariable = "pidcfGuardVariable"

// constantProvablyZero reports whether the expression is 0 as an element of the builder's field
// after its exactly known constants are written in radicals. A formal zero is a true zero whatever
// the generators are; "false" is not a claim that the value is nonzero.
func constantProvablyZero(expr ast.Expr) bool {
	if isZeroLiteralAST(expr) {
		return true
	}
	rf, builder, err := parseStandaloneRational(ast.Format(laurentFoldExactConstants(expr)), laurentGuardVariable)
	if err != nil {
		return false
	}
	if rf == nil || rf.IsZero() {
		return true
	}
	if builder == nil || !fieldHasAlgebraicGenerators(builder.Field) {
		return false
	}
	reduced, err := CanonicalizeRationalFuncInConstantField(rf, builder.Field)
	return err == nil && (reduced == nil || reduced.Simplify().IsZero())
}

// laurentConstantUndefined reports whether the expression provably divides by zero or evaluates a
// function at one of its poles: a quotient or negative power of an exact zero, tan and sec at an
// odd multiple of pi/2, cot and csc at a multiple of pi, log of 0, and the Gamma family at a
// non-positive integer.
func laurentConstantUndefined(expr ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && laurentConstantUndefined(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if laurentConstantUndefined(n.Left) || laurentConstantUndefined(n.Right) {
			return true
		}
		switch n.Op {
		case ast.BinaryDiv:
			return constantProvablyZero(n.Right)
		case ast.BinaryPow:
			exponent, ok := evalNumericRationalConstant(n.Right)
			return ok && exponent.Sign() < 0 && constantProvablyZero(n.Left)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		for _, arg := range n.Args {
			if laurentConstantUndefined(arg) {
				return true
			}
		}
		return callAtKnownPole(n)
	}
	return false
}

func callAtKnownPole(n *ast.CallExpr) bool {
	if _, _, pole := limitGammaFamilyPoleAtPoint(n, laurentGuardVariable, pidcfRat(0, 1)); pole {
		return true
	}
	if len(n.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
	switch name {
	case "log", "ln":
		return constantProvablyZero(n.Args[0])
	case "tan", "sec", "cot", "csc":
		lin, ok := evalPiLinear(n.Args[0])
		if !ok || lin.a.Sign() != 0 || lin.c.Sign() != 0 || lin.d.Sign() != 0 {
			return false
		}
		if name == "cot" || name == "csc" {
			return lin.b.IsInt()
		}
		twice := new(big.Rat).Mul(lin.b, big.NewRat(2, 1))
		return twice.IsInt() && twice.Num().Bit(0) == 1
	}
	return false
}

// laurentGuardText refuses a result that contains a provably undefined constant.
func laurentGuardText(text string) error {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil
	}
	if laurentConstantUndefined(parsed) {
		return fmt.Errorf("the expansion point is a singularity that the expansion did not resolve: a coefficient divides by zero or evaluates a function at a pole")
	}
	return nil
}

// laurentGuardCoefficients applies laurentGuardText to every coefficient.
func laurentGuardCoefficients(coeffs map[int]string) error {
	for _, coeff := range coeffs {
		if err := laurentGuardText(coeff); err != nil {
			return err
		}
	}
	return nil
}
