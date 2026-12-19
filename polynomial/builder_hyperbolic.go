package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// buildSymbolicHyperbolic creates a symbolic variable for a hyperbolic function call.
// All hyperbolic builders share the same logic: validate arity, build the argument,
// format the display name, and return a fresh variable.
func (fb *FieldBuilder) buildSymbolicHyperbolic(funcName string, c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("%s requires exactly 1 argument, got %d", funcName, len(c.Args))
	}
	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("%s argument: %w", funcName, err)
	}
	argStr := fb.FormatWithSubstitution(argRat.String())
	// The symbol below is an indeterminate with derivative 0 until RewriteHyperbolicToExponential
	// replaces it, and that rewrite handles k*x only (parseAffineArg, normalizeHyperbolicArgs). For
	// any other argument depending on the variable (2+3*x, a+b*x, x^2) the symbol stayed a CONSTANT:
	// x^2*sinh(2+3*x) got the candidate x^3*sinh(2+3*x)/3, and (c+d*x)^2*sinh(a+b*x) a false
	// non-elementary verdict (Ferratica-egnyy). Build those from the definitions instead,
	// sinh u = (e^u - e^-u)/2, cosh u = (e^u + e^-u)/2, tanh, csch, sech, coth from them (NIST
	// Handbook 4.28.1-4.28.7).
	if fb.baseVar != "" && containsVariable(c.Args[0], fb.baseVar) {
		if _, _, ok := parseAffineArg(argStr, fb.baseVar); !ok {
			if def, okDef := hyperbolicDefinitionAST(funcName, c.Args[0]); okDef {
				return fb.Build(def)
			}
		}
		fb.baseVarHyperbolicPlaceholders++
	}
	varName := fmt.Sprintf("%s(%s)", funcName, argStr)
	return NewRationalFunc(NewPolyVar(varName), polyOne), nil
}

// hyperbolicDefinitionAST writes a hyperbolic function of u through exp(u) (NIST Handbook
// 4.28.1-4.28.7).
func hyperbolicDefinitionAST(funcName string, u ast.Expr) (ast.Expr, bool) {
	ep := func() ast.Expr { return ast.NewCall("exp", cloneExprAST(u)) }
	em := func() ast.Expr {
		return ast.NewCall("exp", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(u)})
	}
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	switch funcName {
	case "sinh":
		return ast.NewDiv(ast.NewSub(ep(), em()), two), true
	case "cosh":
		return ast.NewDiv(ast.NewAdd(ep(), em()), two), true
	case "tanh":
		return ast.NewDiv(ast.NewSub(ep(), em()), ast.NewAdd(ep(), em())), true
	case "coth":
		return ast.NewDiv(ast.NewAdd(ep(), em()), ast.NewSub(ep(), em())), true
	case "sech":
		return ast.NewDiv(two, ast.NewAdd(ep(), em())), true
	case "csch":
		return ast.NewDiv(two, ast.NewSub(ep(), em())), true
	}
	return nil, false
}

// expandBaseVarHyperbolicCalls returns expr with every hyperbolic call whose argument depends on the
// base variable replaced by its exp definition (hyperbolicDefinitionAST), and reports whether anything
// changed. Calls whose argument is free of the base variable are left alone: for those the symbol
// built by buildSymbolicHyperbolic really is a constant.
//
// WHY THIS EXISTS. For an argument k*x, buildSymbolicHyperbolic returns an indeterminate with
// derivative 0 and relies on RewriteHyperbolicToExponential to substitute it later, when it also
// recomputes the derivation of every exp/log/tan/algebraic extension from the rewritten operand. A
// CONSTANT SYMBOL minted from the placeholder is not repaired by that rewrite. buildLog decides
// "this argument is a constant" with IsConstantInField, which asks for D = 0, so log(cosh(x)) became
// the constant clog1 (D = 0, the truth is tanh(x)); cosh(x)^x = exp(x*log(cosh(x))) became
// exp(x*clog1) with D = t*clog1 (the truth adds x*tanh(x)*t); and log(x*cosh(x)) split into log(x)
// plus a locally constant symbol. The integral of cosh(x)^x*(log(cosh(x))+x*tanh(x)) was lost to it
// (RUBI batch 16).
//
// buildLog therefore builds its argument from the definitions
// sinh u = (e^u - e^-u)/2, ... (NIST Handbook 4.28.1-4.28.7). The tower is then the one the rewrite
// would produce afterwards (E = exp(x), cosh x = (E^2+1)/(2E)), and the logarithmic monomial
// satisfies its defining relation for the ACTUAL operand, D(log u) = Du/u (Bronstein, Symbolic
// Integration I, §5.1 Def. 5.1.3, printed p.133). The later rewrite finds the exp generator already
// in the field and reuses it (findReusableHyperbolicExp).
//
// buildExp applies it too (Ferratica-il1w7): exp(n*cosh(x)) had become the constant cexp1,
// and the core answered x*exp(n*cosh(x)) with x^2*exp(n*cosh(x))/2, a wrong success only the final
// refutation veto withheld. The inverse trigonometric builders apply it (inverseTrigExpandedCall).
//
// NOT YET COVERED (CLAUDE.md section 7: partial by design). The radical builders still take the
// placeholder: sqrt(cosh(x)) and cosh(x)^(1/3) are algebraic generators whose derivative the core
// reads as 0, so x*sqrt(cosh(x)) gets the core candidate x^2*sqrt(cosh(x))/2, again withheld only by
// the final veto. Expanding there makes the radicand a function of E = exp(x), an algebraic
// extension of a transcendental tower, which is a separate change (Ferratica-z8gxg).
func (fb *FieldBuilder) expandBaseVarHyperbolicCalls(expr ast.Expr) (ast.Expr, bool) {
	if fb == nil || fb.baseVar == "" || expr == nil {
		return expr, false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		inner, changed := fb.expandBaseVarHyperbolicCalls(e.Expr)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, leftChanged := fb.expandBaseVarHyperbolicCalls(e.Left)
		right, rightChanged := fb.expandBaseVarHyperbolicCalls(e.Right)
		if !leftChanged && !rightChanged {
			return expr, false
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, true
	case *ast.CallExpr:
		if e.Callee == nil {
			return expr, false
		}
		args := make([]ast.Expr, len(e.Args))
		changed := false
		for i, arg := range e.Args {
			expanded, argChanged := fb.expandBaseVarHyperbolicCalls(arg)
			args[i] = expanded
			changed = changed || argChanged
		}
		if len(args) == 1 && containsVariable(args[0], fb.baseVar) {
			name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
			if def, ok := hyperbolicDefinitionAST(name, args[0]); ok {
				return def, true
			}
		}
		if !changed {
			return expr, false
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}, true
	default:
		return expr, false
	}
}

// showExpGeneratorWithWrittenOperand displays the exp generator buildExp made from an expanded
// operand under the operand as written: exp(n*cosh(x)) rather than
// exp(((exp(2*x) + 1)*n)/(2*exp(x))). The two operands are the same function (NIST Handbook
// 4.28.1-4.28.7), so the display and anything parsed back from ArgStr (extensionArgAST) denote the
// generator's own operand. Only a bare generator is relabelled: a product such as c*exp(b) from
// reuseDependentExp, or a power, carries its own factors.
func (fb *FieldBuilder) showExpGeneratorWithWrittenOperand(res *RationalFunc, operand ast.Expr) {
	if fb == nil || operand == nil {
		return
	}
	v, ok := rationalFuncAsSingleGeneratorVar(res)
	if !ok {
		return
	}
	info, ok := fb.VarToExpr[v]
	if !ok || info.FuncName != "exp" {
		return
	}
	written := strings.TrimSpace(formatExpr(operand))
	if written == "" {
		return
	}
	info.ArgStr = written
	fb.VarToExpr[v] = info
}

// buildSinh handles sinh(f) by creating a symbolic variable.
// The preprocessing phase will rewrite this to exponential form.
func (fb *FieldBuilder) buildSinh(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSymbolicHyperbolic("sinh", c)
}

// buildCosh handles cosh(f) by creating a symbolic variable.
func (fb *FieldBuilder) buildCosh(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSymbolicHyperbolic("cosh", c)
}

// buildTanh handles tanh(f) by creating a symbolic variable.
func (fb *FieldBuilder) buildTanh(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSymbolicHyperbolic("tanh", c)
}

// buildCoth handles coth(f) by creating a symbolic variable.
func (fb *FieldBuilder) buildCoth(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSymbolicHyperbolic("coth", c)
}

// buildSech handles sech(f) by creating a symbolic variable.
func (fb *FieldBuilder) buildSech(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSymbolicHyperbolic("sech", c)
}

// buildCsch handles csch(f) by creating a symbolic variable.
func (fb *FieldBuilder) buildCsch(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSymbolicHyperbolic("csch", c)
}
