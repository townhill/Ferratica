package polynomial

// The normal form of the complex commands, and the jump of a function across a branch cut
// (Ferratica-xgoou).
//
// normalizeStandaloneExpr reads every symbol as a real number: log(exp(x)) = x, sqrt(x)*sqrt(x-1) and
// sqrt(1-sin(x)^2) lose their cuts. A complex variable has no such rewrites. log(exp(z)) is
// z + 2*pi*i*K(z), which jumps on the lines Im z = pi + 2*n*pi (Corless-Jeffrey 1996, eq. (5)-(6), p.29).

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// normalizeComplexFunctionExpr is normalizeStandaloneExpr for a complex variable. Every logarithm and
// non-integer power of the variable is hidden behind a name while the rules for real numbers run.
func normalizeComplexFunctionExpr(parsed ast.Expr, variable string) ast.Expr {
	visible, hidden := hideComplexBranchAtoms(mapExprAST(exponentialsOfLogarithmsAsPowers(parsed), exactComplexBranchRewrite), variable)
	return revealSymbols(normalizeStandaloneExpr(visible, variable), hidden)
}

// hideComplexBranchAtoms replaces every such call or power of the variable by a fresh name.
func hideComplexBranchAtoms(parsed ast.Expr, variable string) (visible ast.Expr, hidden map[string]ast.Expr) {
	taken := map[string]bool{variable: true}
	collectSymbolNames(parsed, taken)
	hidden = map[string]ast.Expr{}
	visible = mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		if !dependsOnVariableOrNames(n, variable, hidden) || !hasPrincipalBranchCut(n) {
			return n
		}
		atom := normalizedBranchAtom(n, variable)
		for name, known := range hidden {
			if sameExprAST(known, atom) {
				return &ast.Symbol{Name: name}
			}
		}
		name := freshIndeterminateNameAvoiding(parsed, "branchAtom", taken)
		taken[name] = true
		hidden[name] = atom
		return &ast.Symbol{Name: name}
	})
	return visible, hidden
}

// exactComplexBranchRewrite applies the identities that hold on every principal branch.
func exactComplexBranchRewrite(n ast.Expr) ast.Expr {
	switch e := n.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && len(e.Args) == 1 {
			switch strings.ToLower(e.Callee.Name) {
			case "ln":
				return ast.NewCall("log", e.Args[0])
			case "cbrt":
				return ast.NewPower(e.Args[0], ast.NewNumberLiteral(big.NewRat(1, 3)))
			}
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			exponent, ok := evalNumericRationalConstant(e.Right)
			if u, isRoot := squareRootArgument(e.Left); ok && isRoot && exponent.IsInt() && exponent.Num().Bit(0) == 0 {
				return ast.NewPower(u, ast.NewNumberLiteral(new(big.Rat).Quo(exponent, big.NewRat(2, 1))))
			}
		}
		if e.Op == ast.BinaryMul && sameExprAST(e.Left, e.Right) {
			if u, isRoot := squareRootArgument(e.Left); isRoot {
				return u
			}
		}
	}
	return n
}

func squareRootArgument(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if exponent, ok := evalNumericRationalConstant(n.Right); n.Op == ast.BinaryPow && ok && exponent.Cmp(big.NewRat(1, 2)) == 0 {
			return n.Left, true
		}
	}
	return nil, false
}

// hasPrincipalBranchCut reports a function that the rules for real numbers may rewrite wrongly for
// complex values. abs has no cut, but abs(u)^2 = u^2 holds for real u only.
func hasPrincipalBranchCut(n ast.Expr) bool {
	switch e := n.(type) {
	case *ast.CallExpr:
		if e.Callee == nil || len(e.Args) != 1 {
			return false
		}
		switch strings.ToLower(e.Callee.Name) {
		case "log", "sqrt", "arg", "abs", "modulus":
			return true
		}
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryPow {
			return false
		}
		exponent, ok := evalNumericRationalConstant(e.Right)
		return !ok || !exponent.IsInt()
	}
	return false
}

func normalizedBranchAtom(n ast.Expr, variable string) ast.Expr {
	switch e := n.(type) {
	case *ast.CallExpr:
		return ast.NewCall(strings.ToLower(e.Callee.Name), normalizeStandaloneExpr(e.Args[0], variable))
	case *ast.BinaryExpr:
		return ast.NewPower(normalizeStandaloneExpr(e.Left, variable), normalizeStandaloneExpr(e.Right, variable))
	}
	return n
}

func dependsOnVariableOrNames(n ast.Expr, variable string, names map[string]ast.Expr) bool {
	if containsVariable(n, variable) {
		return true
	}
	for name := range names {
		if containsVariable(n, name) {
			return true
		}
	}
	return false
}

func revealSymbols(e ast.Expr, hidden map[string]ast.Expr) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		if symbol, ok := n.(*ast.Symbol); ok && hidden[symbol.Name] != nil {
			return revealSymbols(cloneExprAST(hidden[symbol.Name]), hidden)
		}
		return n
	})
}

// jumpsAcrossCutAt certifies that expr has two different limits, or none, at the point: it holds one
// function g(u) with u(point) on the cut of g and u a non-constant holomorphic function there. By the
// open mapping theorem u takes values on both sides of the cut, so g(u) has the jump of g. That jump
// survives adding a function continuous at the point, and a product or quotient with one that is
// also not zero there.
func jumpsAcrossCutAt(expr ast.Expr, variable string, point ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return jumpsAcrossCutAt(n.Expr, variable, point)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			exponent, ok := evalNumericRationalConstant(n.Right)
			return ok && !exponent.IsInt() && crossesNegativeRealAxisAt(n.Left, variable, point)
		}
		for _, sides := range [][2]ast.Expr{{n.Left, n.Right}, {n.Right, n.Left}} {
			jumping, other := sides[0], sides[1]
			if !containsVariable(jumping, variable) || !continuousAt(other, variable, point) {
				continue
			}
			if n.Op != ast.BinaryAdd && n.Op != ast.BinarySub && !nonzeroAt(other, variable, point) {
				continue
			}
			if jumpsAcrossCutAt(jumping, variable, point) {
				return true
			}
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "log", "ln", "sqrt", "cbrt", "arg":
			return crossesNegativeRealAxisAt(n.Args[0], variable, point)
		}
	}
	return false
}

func crossesNegativeRealAxisAt(u ast.Expr, variable string, point ast.Expr) bool {
	value, err := evaluateConditionExprAtPoint(u, variable, point)
	if err != nil {
		return false
	}
	if onCut, err := complexExprIsOnNegativeRealAxis(value); err != nil || !onCut {
		return false
	}
	return nonconstantHolomorphicAt(u, value, variable, point)
}

func nonconstantHolomorphicAt(u ast.Expr, value *complexConstExpr, variable string, point ast.Expr) bool {
	analysis, err := analyzeComplexHolomorphic(u, variable)
	if err != nil || analysis.reason != "" {
		return false
	}
	if ok, _, err := analysis.region.containsPoint(point); err != nil || !ok {
		return false
	}
	if derivative, err := complexDerivativeAST(u, variable); err == nil && certifiedNonzeroAt(derivative, variable, point) {
		return true
	}
	// Without a cut u is meromorphic on the whole plane, so one other value proves it not constant.
	for _, restriction := range analysis.region.restrictions {
		if restriction.kind != restrictNonZero {
			return false
		}
	}
	elsewhere := ast.NewAdd(cloneExprAST(point), oneExprAST())
	if ok, _, err := analysis.region.containsPoint(elsewhere); err != nil || !ok {
		return false
	}
	other, err := evaluateConditionExprAtPoint(u, variable, elsewhere)
	if err != nil {
		return false
	}
	zero, err := complexExprIsZero(complexSub(other, value))
	return err == nil && !zero
}

func continuousAt(expr ast.Expr, variable string, point ast.Expr) bool {
	_, continuity, err := analyzeComplexDomainAndContinuity(expr, variable)
	if err != nil {
		return false
	}
	ok, _, err := continuity.containsPoint(point)
	return err == nil && ok
}

func nonzeroAt(expr ast.Expr, variable string, point ast.Expr) bool {
	if !containsVariable(expr, variable) {
		return constantCertifiedNonzero(expr)
	}
	return certifiedNonzeroAt(expr, variable, point)
}

func certifiedNonzeroAt(expr ast.Expr, variable string, point ast.Expr) bool {
	value, err := evaluateConditionExprAtPoint(expr, variable, point)
	if err != nil {
		return false
	}
	zero, err := complexExprIsZero(value)
	return err == nil && !zero
}

// discontinuousAt certifies that expr has no continuous value at the point.
func discontinuousAt(expr ast.Expr, variable string, point ast.Expr) bool {
	return jumpsAcrossCutAt(expr, variable, point) ||
		laurentConstantUndefined(substituteSymbolAST(cloneExprAST(expr), variable, point))
}

func isExponentialCall(e ast.Expr) bool {
	call, ok := e.(*ast.CallExpr)
	return ok && call.Callee != nil && len(call.Args) == 1 && strings.EqualFold(call.Callee.Name, "exp")
}
