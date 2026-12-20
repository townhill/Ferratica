package polynomial

import (
	"errors"
	"fmt"

	"ferratica/ast"
)

// Inputs with no value anywhere (Ferratica-ptw84).
//
// 0/0, 0/(x - x), (x - x)/(x - x) and 0*(1/0) divide by zero at every point, so they denote no
// function: there is nothing to integrate, differentiate, simplify or take a limit of. The
// commands used to cancel the zero numerator first and answer 0 (the integrator with a verified
// antiderivative), while 1/0 was already an error.
//
// The test is exact and one-sided. A divisor, the base of a negative rational power, or the
// argument of log is expanded as a polynomial in its symbols and kernels (spFromAST, where
// sin(x), sqrt(x), ... are independent generators); when every coefficient cancels, the
// subexpression is zero wherever it is defined, and the input is rejected. A zero that needs an
// identity between kernels (sin(x)^2 + cos(x)^2 - 1) is not detected here, and nothing is
// concluded from that: the commands treat such an input as before.

// ErrUndefinedInput reports an input that has no value at any point.
var ErrUndefinedInput = errors.New("undefined input")

// exprIsIdenticallyZero reports whether e expands to the zero polynomial in its symbols and
// kernels. false means "not proved zero".
func exprIsIdenticallyZero(e ast.Expr) bool {
	g := newSpGens()
	p, err := spFromAST(e, g, true)
	if err != nil {
		return false
	}
	if gi, ok := g.index["i"]; ok {
		p = p.reduceImaginaryUnit(gi)
	}
	return p.isZero()
}

// exprIsNegativeRational reports whether e is a negative rational constant (-1, -(1/2), 1 - 3).
func exprIsNegativeRational(e ast.Expr) bool {
	p, err := spFromAST(e, newSpGens(), false)
	if err != nil || len(p.terms) != 1 || p.terms[""] == nil {
		return false
	}
	return p.terms[""].Sign() < 0
}

// checkExprDefinedSomewhere returns an ErrUndefinedInput naming the first subexpression of e that
// divides by an identically zero expression or takes the logarithm of one, and nil otherwise.
func checkExprDefinedSomewhere(e ast.Expr) error {
	var found error
	var walk func(n ast.Expr)
	walk = func(n ast.Expr) {
		if found != nil || n == nil {
			return
		}
		switch node := n.(type) {
		case *ast.UnaryExpr:
			walk(node.Expr)
		case *ast.BinaryExpr:
			walk(node.Left)
			walk(node.Right)
			if found != nil {
				return
			}
			switch node.Op {
			case ast.BinaryDiv:
				// The second test reads the exact zeros of sin and cos at multiples of pi/2:
				// 1 + cos(pi) is 0 (foldKnownZeroValues; Ferratica-3cyz1).
				if exprIsIdenticallyZero(node.Right) || exprIsIdenticallyZero(foldKnownZeroValues(node.Right)) {
					found = fmt.Errorf("%w: division by zero in %s", ErrUndefinedInput, ast.Format(node))
				}
			case ast.BinaryPow:
				if exprIsNegativeRational(node.Right) && exprIsIdenticallyZero(node.Left) {
					found = fmt.Errorf("%w: division by zero in %s", ErrUndefinedInput, ast.Format(node))
				}
			}
		case *ast.CallExpr:
			for _, a := range node.Args {
				walk(a)
			}
			if found != nil || node.Callee == nil || len(node.Args) != 1 {
				return
			}
			switch node.Callee.Name {
			case "log", "ln":
				if exprIsIdenticallyZero(node.Args[0]) {
					found = fmt.Errorf("%w: %s is the logarithm of zero", ErrUndefinedInput, ast.Format(node))
				}
			default:
				// tan(pi/2), cot(0), ...: a pole at a rational multiple of pi, decided exactly
				// (trig_constant_poles_3cyz1.go, Ferratica-3cyz1).
				if trigPoleAtPiMultiple(node.Callee.Name, node.Args[0]) {
					found = fmt.Errorf("%w: %s is at a pole of %s", ErrUndefinedInput, ast.Format(node), node.Callee.Name)
				}
			}
		}
	}
	walk(e)
	return found
}

// CheckExpressionDefinedString parses expr and reports ErrUndefinedInput when it has no value at
// any point (see above). Text that does not parse is not this function's concern: it returns nil.
func CheckExpressionDefinedString(expr string) error {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil || parsed == nil {
		return nil
	}
	return checkExprDefinedSomewhere(parsed)
}
