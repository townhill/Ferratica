package polynomial

import (
	"strings"

	"ferratica/ast"
)

// What the language of the shell (internal/program) uses of the exact arithmetic of this package.

// FoldNumbers is e with the operations between its rational numbers carried out: a/b, a^n and their like at the top of e only, since
// the parts of e have been folded before.
func FoldNumbers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if IsNumberForm(n.Expr) && n.Op == ast.UnaryMinus {
			if z, _, ok := evalGaussianConstant(n); ok {
				return numberAST(z)
			}
		}
		if n.Op == ast.UnaryPlus {
			return n.Expr
		}
	case *ast.BinaryExpr:
		l, okL := programNumber(n.Left)
		r, okR := programNumber(n.Right)
		if okL && okR {
			if z, ok := numberOperation(n.Op, l, r); ok {
				return numberAST(z)
			}
		}
	}
	return e
}

// programNumber reads a number as numberAST writes one.
func programNumber(e ast.Expr) (gaussianRat, bool) {
	if !IsNumberForm(e) {
		return gaussianRat{}, false
	}
	z, _, ok := evalGaussianConstant(e)
	return z, ok
}

// IsNumberForm reports a rational number in lowest terms, as a number is written: 3, -3, 2/3 or -2/3.
func IsNumberForm(e ast.Expr) bool {
	if q, ok := e.(*ast.BinaryExpr); ok && q.Op == ast.BinaryDiv {
		_, whole := q.Right.(*ast.NumberLiteral)
		if !whole {
			return false
		}
		e = q.Left
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		e = u.Expr
	}
	_, ok := e.(*ast.NumberLiteral)
	return ok
}

// Truth is what DecideCondition finds.
type Truth int

const (
	TruthOpen Truth = iota // it depends on a symbol, or the engine does not decide it
	TruthTrue
	TruthFalse
	TruthNone // a side has no value
)

// DecideCondition decides a comparison, or comparisons joined by and and or, from exact constants and from what is assumed about
// symbols.
func DecideCondition(c ast.Expr) Truth {
	_, truth := reduceCondition(c, decideConstants)
	switch truth {
	case pwTrue:
		return TruthTrue
	case pwFalse:
		return TruthFalse
	case pwNone:
		return TruthNone
	}
	return TruthOpen
}

// IsEngineFunction reports whether name has a meaning of its own in expressions.
func IsEngineFunction(name string) bool { return diffProgramFunctions[strings.ToLower(name)] }

// IsEngineConstant reports the names of constants: pi, e and i.
func IsEngineConstant(name string) bool { return diffConstantName(name) }
