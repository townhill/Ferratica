package polynomial

// Branch points and corners in the Laurent commands (Ferratica-4swst).
//
// The pole search reads a finite limit of (z-p)^k*f as a pole of order k, and k = 0 as "analytic" or
// "removable". That is Riemann's theorem, which needs f single-valued and holomorphic on a punctured
// disk. sqrt(z) at 0, arcsin(z) at 1 and |z| at 0 have finite limits and no Laurent expansion.
//
// laurentBranchPoint finds the radicals, logarithms, inverse functions and absolute values whose
// argument takes a branch value at the point, and declines. One case is certified single-valued:
// when every such atom is a power u^(k/2) of a u with a SIMPLE zero at the point, a loop round the
// point changes the sign of every sqrt(u). An expression that does not change under that is
// single-valued: cos(sqrt(z)), sin(sqrt(z))/sqrt(z).

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

type laurentBranchAtom struct {
	node     ast.Expr
	argument ast.Expr
	// halfPower is the odd k of argument^(k/2), 0 for any other atom.
	halfPower int64
}

func gaussianUnits(res, ims []int64) []ast.Expr {
	var out []ast.Expr
	for _, r := range res {
		out = append(out, ast.NewNumberLiteral(big.NewRat(r, 1)))
	}
	for _, i := range ims {
		out = append(out, ast.NewMul(ast.NewNumberLiteral(big.NewRat(i, 1)), &ast.Symbol{Name: "i"}))
	}
	return out
}

// branchValuesOfFunction are the finite arguments at which the function is not holomorphic on any
// sheet. NIST Handbook 4.2(i), 4.23(ii), 4.37(ii).
func branchValuesOfFunction(name string) []ast.Expr {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "sqrt", "cbrt", "log", "ln", "abs", "modulus", "sgn", "sign", "signum":
		return gaussianUnits([]int64{0}, nil)
	case "asin", "arcsin", "acos", "arccos", "acosh", "arccosh", "arcosh", "atanh", "arctanh", "artanh", "acoth", "arccoth", "arcoth":
		return gaussianUnits([]int64{1, -1}, nil)
	case "atan", "arctan", "acot", "arccot", "asinh", "arcsinh", "arsinh":
		return gaussianUnits(nil, []int64{1, -1})
	case "asec", "arcsec", "acsc", "arccsc", "asech", "arcsech", "arsech":
		return gaussianUnits([]int64{0, 1, -1}, nil)
	case "acsch", "arccsch", "arcsch":
		return gaussianUnits([]int64{0}, []int64{1, -1})
	}
	return nil
}

// laurentBranchPoint reports why expr was not certified single-valued on a punctured disk about the
// point.
func laurentBranchPoint(expr ast.Expr, variable string, point ast.Expr) (why string, found bool) {
	expr = exponentialsOfLogarithmsAsPowers(expr)
	atoms := laurentBranchAtomsAt(expr, variable, point)
	if len(atoms) == 0 || squareRootSheetsAgree(expr, atoms, variable, point) {
		return "", false
	}
	return fmt.Sprintf("%s is not certified single-valued near %s = %s", ast.Format(atoms[0].node), variable, ast.Format(point)), true
}

// exponentialsOfLogarithmsAsPowers writes exp(q*log(u)) as u^q for a rational q, the definition of
// the principal power: exp(2*log(z)) = z^2 has no branch point.
func exponentialsOfLogarithmsAsPowers(expr ast.Expr) ast.Expr {
	logArgument := func(e ast.Expr) (ast.Expr, bool) {
		call, ok := e.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "log") && !strings.EqualFold(call.Callee.Name, "ln") {
			return nil, false
		}
		return call.Args[0], true
	}
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "exp") {
			return n
		}
		if u, ok := logArgument(call.Args[0]); ok {
			return u
		}
		product, ok := call.Args[0].(*ast.BinaryExpr)
		if !ok || product.Op != ast.BinaryMul {
			return n
		}
		for _, sides := range [][2]ast.Expr{{product.Left, product.Right}, {product.Right, product.Left}} {
			q, rational := evalNumericRationalConstant(sides[0])
			if u, ok := logArgument(sides[1]); ok && rational {
				return ast.NewPower(u, ast.NewNumberLiteral(q))
			}
		}
		return n
	})
}

func laurentBranchAtomsAt(expr ast.Expr, variable string, point ast.Expr) []laurentBranchAtom {
	if expr == nil || !containsVariable(expr, variable) {
		return nil
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return laurentBranchAtomsAt(n.Expr, variable, point)
	case *ast.BinaryExpr:
		out := append(laurentBranchAtomsAt(n.Left, variable, point), laurentBranchAtomsAt(n.Right, variable, point)...)
		if n.Op != ast.BinaryPow || !containsVariable(n.Left, variable) {
			return out
		}
		exponent, rational := evalNumericRationalConstant(n.Right)
		if rational && exponent.IsInt() || !takesValueAt(n.Left, gaussianUnits([]int64{0}, nil), variable, point) {
			return out
		}
		atom := laurentBranchAtom{node: n, argument: n.Left}
		if rational && exponent.Denom().Cmp(big.NewInt(2)) == 0 && exponent.Num().IsInt64() {
			atom.halfPower = exponent.Num().Int64()
		}
		return append(out, atom)
	case *ast.CallExpr:
		var out []laurentBranchAtom
		for _, arg := range n.Args {
			out = append(out, laurentBranchAtomsAt(arg, variable, point)...)
		}
		if n.Callee == nil || len(n.Args) != 1 || !takesValueAt(n.Args[0], branchValuesOfFunction(n.Callee.Name), variable, point) {
			return out
		}
		atom := laurentBranchAtom{node: n, argument: n.Args[0]}
		if strings.EqualFold(n.Callee.Name, "sqrt") {
			atom.halfPower = 1
		}
		return append(out, atom)
	}
	return nil
}

// takesValueAt reports that expr is one of values at the point, or too close to one to tell.
func takesValueAt(expr ast.Expr, values []ast.Expr, variable string, point ast.Expr) bool {
	if len(values) == 0 {
		return false
	}
	at := substituteSymbolAST(cloneExprAST(expr), variable, point)
	if laurentConstantUndefined(at) {
		// A pole of the argument is left to the pole search: sqrt(1+1/t^2)/sqrt(4+1/t^2), the image of
		// a limit at infinity, is meromorphic at t = 0.
		return false
	}
	for _, value := range values {
		difference := ast.NewSub(at, value)
		if constantProvablyZero(difference) {
			return true
		}
		cc, err := evalStandaloneComplexConstExpr(normalizeStandaloneExpr(difference, variable))
		if err != nil {
			continue // a symbolic parameter: generically not a branch value
		}
		zero, err := complexExprIsZero(cc)
		if zero || errors.Is(err, errConstantSignUndecided) {
			return true
		}
	}
	return false
}

// squareRootSheetsAgree certifies that expr is unchanged when all sqrt(u) of the atoms change sign.
func squareRootSheetsAgree(expr ast.Expr, atoms []laurentBranchAtom, variable string, point ast.Expr) bool {
	roots := map[string]ast.Expr{}
	for _, atom := range atoms {
		if atom.halfPower == 0 || len(laurentBranchAtomsAt(atom.argument, variable, point)) > 0 || !hasSimpleZeroAt(atom.argument, variable, point) {
			return false
		}
		key := ast.Format(atom.argument)
		if roots[key] == nil {
			roots[key] = &ast.Symbol{Name: fmt.Sprintf("branchSheetRoot%d", len(roots))}
		}
	}
	if len(roots) != 1 {
		// Parity would prove a product of different roots single-valued on its Riemann surface, not on
		// the principal branch: sqrt(z)*sqrt(-z) is -i*z above the real axis and i*z below it.
		return false
	}
	inRoots := mapExprAST(expr, func(n ast.Expr) ast.Expr {
		for _, atom := range atoms {
			if sameExprAST(n, atom.node) {
				return ast.NewPower(roots[ast.Format(atom.argument)], ast.NewNumberLiteral(big.NewRat(atom.halfPower, 1)))
			}
		}
		return n
	})
	names := make([]string, 0, len(roots))
	for _, root := range roots {
		names = append(names, root.(*ast.Symbol).Name)
	}
	return parityUnderSignChange(inRoots, names) == parityEven
}

type signParity int

const (
	parityUnknown signParity = iota
	parityEven
	parityOdd
)

// parityUnderSignChange is the parity of expr when all names change sign together, read off its
// structure.
func parityUnderSignChange(expr ast.Expr, names []string) signParity {
	if !containsAnyVariable(expr, names...) {
		return parityEven
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return parityOdd
	case *ast.UnaryExpr:
		return parityUnderSignChange(n.Expr, names)
	case *ast.BinaryExpr:
		left := parityUnderSignChange(n.Left, names)
		if n.Op == ast.BinaryPow {
			exponent, ok := evalNumericRationalConstant(n.Right)
			switch {
			case left == parityEven && !containsAnyVariable(n.Right, names...):
				return parityEven
			case left == parityOdd && ok && exponent.IsInt():
				if exponent.Num().Bit(0) == 0 {
					return parityEven
				}
				return parityOdd
			}
			return parityUnknown
		}
		right := parityUnderSignChange(n.Right, names)
		if left == parityUnknown || right == parityUnknown {
			return parityUnknown
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			if left == right {
				return left
			}
		case ast.BinaryMul, ast.BinaryDiv:
			if left == right {
				return parityEven
			}
			return parityOdd
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return parityUnknown
		}
		argument := parityUnderSignChange(n.Args[0], names)
		if argument != parityOdd {
			return argument
		}
		switch strings.ToLower(n.Callee.Name) {
		case "cos", "sec", "cosh", "sech":
			return parityEven
		case "sin", "tan", "csc", "cot", "sinh", "tanh", "csch", "coth", "asin", "arcsin", "atan", "arctan", "erf", "erfi":
			return parityOdd
		}
	}
	return parityUnknown
}

func hasSimpleZeroAt(expr ast.Expr, variable string, point ast.Expr) bool {
	derivative, err := DifferentiateString(ast.Format(expr), variable)
	if err != nil {
		return false
	}
	parsed, err := parseStandaloneExpr(derivative)
	if err != nil {
		return false
	}
	at := substituteSymbolAST(parsed, variable, point)
	if laurentConstantUndefined(at) {
		return false
	}
	cc, err := evalStandaloneComplexConstExpr(normalizeStandaloneExpr(at, variable))
	if err != nil {
		return false
	}
	zero, err := complexExprIsZero(cc)
	return err == nil && !zero
}
