package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Where the function of the command critical has a value, and where it is real (critical_points.go).
//
// Collecting terms cancels x/x, so the domain is read off the expression as given (definedAt). And
// the Hessian test is one for real functions: a real value at the point does not make the function
// real around it, as (1 + sqrt(-1))*x^2 shows, so that is established from its form (realNear). Then
// the value and all the derivatives at the point are real as well.

// definedAt reports whether the function, as given, has a value at a point: nothing that it divides
// by, and no argument of a logarithm, is zero there. For a value with symbols in it, that is a
// condition. The error is that it is not decided.
func (f *vectorField) definedAt(bindings map[string]ast.Expr) (defined bool, conditions []string, err error) {
	defined = true
	nonzero := func(e ast.Expr) error {
		if !containsAnyVariable(e, f.vars...) {
			return nil
		}
		s := f.c.read(e)
		if _, strict := s.signForm(); strict {
			return nil
		}
		value, err := f.c.at(s, bindings)
		if err != nil {
			return err
		}
		if value.isZero() {
			defined = false
			return nil
		}
		if live := value.live(); len(live) > 0 && live[0].coef.Sign() < 0 {
			negated := &dcSum{}
			negated.addScaled(value, big.NewRat(-1, 1))
			value = negated // a != 0, not -a != 0
		}
		text := tidySystemText(ast.Format(value.expr()))
		if len(value.symbols()) > 0 {
			if _, strict := value.signForm(); !strict {
				conditions = append(conditions, text+" != 0")
			}
			return nil
		}
		zero, err := solveDecideZero(text)
		if err != nil {
			return fmt.Errorf("whether %s is zero is not decided", text)
		}
		defined = defined && !zero
		return nil
	}
	var walk func(e ast.Expr) error
	walk = func(e ast.Expr) error {
		if !defined {
			return nil
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return walk(n.Expr)
		case *ast.BinaryExpr:
			if err := walk(n.Left); err != nil {
				return err
			}
			if err := walk(n.Right); err != nil || !defined {
				return err
			}
			switch n.Op {
			case ast.BinaryDiv:
				return nonzero(n.Right)
			case ast.BinaryPow:
				q, isNumber := constantRat(n.Right)
				if isNumber && q.Sign() > 0 {
					return nil
				}
				err := nonzero(n.Left)
				if err == nil && !defined && !isNumber {
					return fmt.Errorf("the base of %s is zero, and the sign of the exponent is not decided", ast.Format(n))
				}
				return err
			}
			return nil
		case *ast.CallExpr:
			for _, a := range n.Args {
				if err := walk(a); err != nil {
					return err
				}
			}
			if !defined || !containsAnyVariable(n, f.vars...) {
				return nil
			}
			if n.Callee != nil && len(n.Args) == 1 {
				u := n.Args[0]
				switch strings.ToLower(n.Callee.Name) {
				case "log", "ln", "asec", "acsc", "asech", "acsch", "arcsec", "arccsc", "arcsech", "arccsch":
					return nonzero(u)
				case "tan", "sec":
					return nonzero(ast.NewCall("cos", u))
				case "cot", "csc":
					return nonzero(ast.NewCall("sin", u))
				case "coth", "csch":
					return nonzero(ast.NewCall("sinh", u))
				case "atanh", "arctanh", "artanh", "acoth", "arccoth", "arcoth":
					return nonzero(criticalOneMinusSquare(u))
				}
				if criticalRealFunctions[strings.ToLower(n.Callee.Name)] || criticalDefinedFunctions[strings.ToLower(n.Callee.Name)] {
					return nil
				}
			}
			value, err := f.c.at(f.c.read(n), bindings)
			if err != nil {
				return err
			}
			if _, ok := systemValue(ast.Format(value.expr()), nil); !ok {
				return fmt.Errorf("whether %s has a value is not decided", ast.Format(n))
			}
		}
		return nil
	}
	err = walk(f.source)
	return defined, conditions, err
}

func criticalOneMinusSquare(u ast.Expr) ast.Expr {
	return &ast.BinaryExpr{Op: ast.BinarySub, Left: ast.NewNumberLiteral(big.NewRat(1, 1)), Right: ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(2, 1)))}
}

// criticalRealFunctions have a real value at every real argument.
var criticalRealFunctions = map[string]bool{
	"exp": true, "sin": true, "cos": true, "sinh": true, "cosh": true, "tanh": true, "sech": true,
	"atan": true, "arctan": true, "asinh": true, "arcsinh": true, "arsinh": true,
	"abs": true, "erf": true, "erfc": true, "erfi": true,
}

// criticalDefinedFunctions have a value at every number, but not always a real one.
var criticalDefinedFunctions = map[string]bool{
	"sqrt": true, "cbrt": true, "asin": true, "acos": true, "arcsin": true, "arccos": true,
	"acosh": true, "arccosh": true, "arcosh": true,
}

// criticalPoleFunctions are real at every real argument at which they have a value.
var criticalPoleFunctions = map[string]bool{
	"tan": true, "cot": true, "sec": true, "csc": true, "coth": true, "csch": true,
}

// notReal finds a constant in the function that is not real: such a function has no critical points
// in the sense of this command.
func (f *vectorField) notReal(e ast.Expr) error {
	if !containsAnyVariable(e, f.vars...) {
		if standaloneExprHasFreeSymbols(e) {
			return nil // realNear decides, at a point
		}
		if isReal, err := criticalIsReal(ast.Format(e)); err == nil && !isReal {
			return fmt.Errorf("the function has the constant %s in it, which is not real: critical points are those of a real function", ast.Format(e))
		}
		return nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return f.notReal(n.Expr)
	case *ast.BinaryExpr:
		if err := f.notReal(n.Left); err != nil {
			return err
		}
		return f.notReal(n.Right)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if err := f.notReal(a); err != nil {
				return err
			}
		}
	}
	return nil
}

// realNear establishes that e is real around a point, for real values of its symbols: every radicand
// and every argument of a logarithm is positive there, and so on. inside is false when one of them
// is zero, so that e may be real on one side of the point only. The error is that a part of e is not
// real, or not known to be.
func (f *vectorField) realNear(e ast.Expr, bindings map[string]ast.Expr) (inside bool, err error) {
	if criticalPlainlyReal(e) {
		return true, nil
	}
	if !containsAnyVariable(e, f.vars...) && !standaloneExprHasFreeSymbols(e) {
		if isReal, err := criticalIsReal(ast.Format(e)); err == nil {
			if isReal {
				return true, nil
			}
			return false, fmt.Errorf("%s is not real", ast.Format(e))
		}
	}
	undecided := func(u ast.Expr) error {
		return fmt.Errorf("%s is not known to be positive in %s", ast.Format(u), ast.Format(e))
	}
	// above establishes u > 0 at the point, or u >= 0 everywhere when zero is allowed.
	above := func(u ast.Expr, zeroAllowed bool) (bool, error) {
		s := f.c.read(u)
		nonnegative, strict := s.signForm()
		if strict || nonnegative && zeroAllowed {
			return true, nil
		}
		value, err := f.c.at(s, bindings)
		if err != nil {
			return false, err
		}
		nonnegative, strict = value.signForm()
		if strict {
			return true, nil
		}
		if len(value.symbols()) > 0 {
			// The same symbols everywhere, so u >= 0 holds around the point only if u is constant.
			if nonnegative && zeroAllowed && !containsAnyVariable(u, f.vars...) {
				return true, nil
			}
			return false, undecided(u)
		}
		sign, ok := criticalSign(tidySystemText(ast.Format(value.expr())))
		if !ok || sign < 0 || sign == 0 && !zeroAllowed {
			return false, undecided(u)
		}
		return sign > 0, nil
	}
	both := func(a, b ast.Expr) (bool, error) {
		left, err := f.realNear(a, bindings)
		if err != nil {
			return false, err
		}
		right, err := f.realNear(b, bindings)
		return left && right, err
	}
	with := func(arg, u ast.Expr, zeroAllowed bool) (bool, error) {
		inner, err := f.realNear(arg, bindings)
		if err != nil {
			return false, err
		}
		outer, err := above(u, zeroAllowed)
		return inner && outer, err
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return f.realNear(n.Expr, bindings)
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return both(n.Left, n.Right)
		}
		if q, ok := constantRat(n.Right); ok {
			if q.IsInt() {
				return f.realNear(n.Left, bindings)
			}
			return with(n.Left, n.Left, q.Sign() > 0)
		}
		inside, err := both(n.Left, n.Right)
		if err != nil {
			return false, err
		}
		positive, err := above(n.Left, false)
		return inside && positive, err
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			break
		}
		name, u := strings.ToLower(n.Callee.Name), n.Args[0]
		switch {
		case criticalRealFunctions[name], criticalPoleFunctions[name]:
			return f.realNear(u, bindings)
		}
		switch name {
		case "sqrt", "cbrt":
			return with(u, u, true)
		case "log", "ln":
			return with(u, u, false)
		case "asin", "acos", "arcsin", "arccos", "atanh", "arctanh", "artanh":
			return with(u, criticalOneMinusSquare(u), false)
		case "acosh", "arccosh", "arcosh":
			return with(u, &ast.BinaryExpr{Op: ast.BinarySub, Left: u, Right: ast.NewNumberLiteral(big.NewRat(1, 1))}, false)
		}
	}
	return false, fmt.Errorf("%s is not known to be real", ast.Format(e))
}
