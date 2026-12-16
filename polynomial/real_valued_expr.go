package polynomial

// Syntactic proofs that an expression is real-valued, for the principal-branch guard of
// log(exp(u)) -> u (Ferratica-ve7d1).
//
// Source: Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), pdf/Corless_Jeffrey_*.pdf
// (PDF page N = journal page 27+N). Eq. (5), p.29: ln(e^z) = z + 2*pi*i*K(z). Section 3, p.30:
// K(f) = 0 iff -pi < Im f <= pi, and a function that is real on a real set D has D inside
// clearcut(f). Theorem 2, p.30: K(ln z) = 0 for every z.
//
// Semantics: variables and parameters are real, functions take their principal complex values.
// log(exp(u)) = u is therefore proved when u is real for every real value of every symbol where
// it is defined (Im u = 0), or when u is itself a principal logarithm (Im u = arg w in (-pi, pi]).

import (
	"strings"

	"ferratica/ast"
)

// realToRealCalls are the single-argument functions that map real arguments to real values
// wherever they are defined: entire or meromorphic functions real on the real axis. sqrt, cbrt,
// log and ln are real only on a positive argument; asin, acos, acosh, atanh, asec, arg and the
// like leave the reals, and are not listed.
var realToRealCalls = map[string]bool{
	"exp": true, "sin": true, "cos": true, "tan": true, "sec": true, "csc": true, "cot": true,
	"sinh": true, "cosh": true, "tanh": true, "sech": true, "csch": true, "coth": true,
	"atan": true, "arctan": true, "acot": true, "arccot": true,
	"asinh": true, "arcsinh": true, "arsinh": true,
	"abs": true, "sign": true, "erf": true, "erfc": true, "erfi": true,
}

// positiveRealCalls are real exactly when their argument is a positive real.
var positiveRealCalls = map[string]bool{"sqrt": true, "cbrt": true, "log": true, "ln": true}

// isProvablyRealValuedExpr reports whether expr is real for every real value of every symbol
// where it is defined. The test is syntactic and one-sided: false means "not proved".
func isProvablyRealValuedExpr(expr ast.Expr) bool {
	return realValuedWith(expr, isProvablyPositiveConstantExpr)
}

// realValuedWith is isProvablyRealValuedExpr with the caller's proof that a root, logarithm or
// non-integer power has a positive real base. The FieldBuilder supplies a positivity test that
// also knows the arguments of the logarithms already in its tower.
func realValuedWith(expr ast.Expr, positive func(ast.Expr) bool) bool {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return e != nil && e.Value != nil
	case *ast.Symbol:
		return e != nil && !isImaginaryUnitSymbolName(e.Name)
	case *ast.UnaryExpr:
		return e != nil && (e.Op == ast.UnaryPlus || e.Op == ast.UnaryMinus) && realValuedWith(e.Expr, positive)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return realValuedWith(e.Left, positive) && realValuedWith(e.Right, positive)
		case ast.BinaryPow:
			// A real base to an integer power is real; a non-integer power is real only for a
			// positive base ((-8)^(1/3) and x^(1/2) leave the reals).
			if isIntegerLiteralExpr(e.Right) {
				return realValuedWith(e.Left, positive)
			}
			return positive(e.Left) && realValuedWith(e.Right, positive)
		}
		return false
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		switch {
		case realToRealCalls[name]:
			return realValuedWith(e.Args[0], positive)
		case positiveRealCalls[name]:
			return positive(e.Args[0])
		}
		return false
	}
	return false
}

// isProvablyPositiveConstantExpr reports whether expr is positive real for every real value of
// its symbols: a positive literal, pi, e, a sum, product, quotient or root of these, a positive
// base to a real power (2^x), or exp of a real expression (exp(x)). A bare free symbol is never
// one: it is real, not positive. Despite the name, symbols may occur under exp or in an exponent.
func isProvablyPositiveConstantExpr(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return e != nil && e.Value != nil && e.Value.Sign() > 0
	case *ast.Symbol:
		if e == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(e.Name))
		return name == "pi" || name == "e"
	case *ast.UnaryExpr:
		return e != nil && e.Op == ast.UnaryPlus && isProvablyPositiveConstantExpr(e.Expr)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.BinaryAdd, ast.BinaryMul, ast.BinaryDiv:
			return isProvablyPositiveConstantExpr(e.Left) && isProvablyPositiveConstantExpr(e.Right)
		case ast.BinaryPow:
			return isProvablyPositiveConstantExpr(e.Left) && isProvablyRealValuedExpr(e.Right)
		}
		return false
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(e.Callee.Name)) {
		case "sqrt", "cbrt":
			return isProvablyPositiveConstantExpr(e.Args[0])
		case "exp":
			return isProvablyRealValuedExpr(e.Args[0])
		}
		return false
	}
	return false
}

// isImaginaryUnitSymbolName reports the spellings of the imaginary unit that survive as symbols.
func isImaginaryUnitSymbolName(name string) bool {
	return strings.EqualFold(strings.TrimSpace(name), "i")
}

// isIntegerLiteralExpr reports whether expr is an integer literal, possibly signed.
func isIntegerLiteralExpr(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return e != nil && e.Value != nil && e.Value.IsInt()
	case *ast.UnaryExpr:
		return e != nil && (e.Op == ast.UnaryPlus || e.Op == ast.UnaryMinus) && isIntegerLiteralExpr(e.Expr)
	}
	return false
}

// isPrincipalLogCall reports whether expr is exactly log(w) or ln(w): Im log(w) = arg w lies in
// (-pi, pi] for every w, so K(log w) = 0 (Corless-Jeffrey Thm 2, p.30) and log(exp(log w)) = log w.
func isPrincipalLogCall(expr ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	return name == "log" || name == "ln"
}
