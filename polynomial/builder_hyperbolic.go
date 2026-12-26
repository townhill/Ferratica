package polynomial

import (
	"fmt"
	"math/big"
	"sort"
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
	return hyperbolicFromExponentials(funcName, ep, em)
}

// hyperbolicFromExponentials writes a hyperbolic function of w through ep() = e^w and em() = e^-w
// (NIST Handbook 4.28.1-4.28.7). Each call of ep or em makes a fresh tree.
func hyperbolicFromExponentials(funcName string, ep, em func() ast.Expr) (ast.Expr, bool) {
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
// buildCall applies it to the arguments of every function that does not deal with them itself
// (buildsItsOwnHyperbolicArguments, Ferratica-ouwe9). Each special-function builder mints
// a constant for an argument with derivative 0, or stores a derivative with the factor D(argument)
// in it: LambertW(cosh(x)) had become the constant cW1 and x*LambertW(cosh(x)) was answered
// (1/2)*x^2*LambertW(cosh(x)), verified, and FresnelC(tanh(x)) was a generator with derivative 0.
//
// ensureTanExtension applies it to the argument of the tangent generator, on which sin, cos, tan,
// sec, csc and cot are all built (Ferratica-ouwe9): tan(cosh(x)) had been adjoined as the
// tangent of a constant, and sinh(x)*tan(cosh(x)) was not integrated by the core.
//
// NOT YET COVERED (CLAUDE.md section 7: partial by design). The radical builders still take the
// placeholder: sqrt(cosh(x)) and cosh(x)^(1/3) are algebraic generators whose derivative is read
// as 0. Integrate declines in a field where such a symbol is left after its hyperbolic phase
// (hyperbolicPlaceholderDecline, Ferratica-ouwe9), so the exact core returns neither a
// candidate nor a proof there; the routes after it still answer (sqrt(a+b*sinh(x)^2) in elliptic
// integrals). Expanding in the radical builders makes the radicand a function of E = exp(x), an
// algebraic extension of a transcendental tower, which is a separate change
// (Ferratica-z8gxg).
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

// buildsItsOwnHyperbolicArguments lists the functions whose builders deal with a hyperbolic call
// of the base variable in their argument themselves. buildCall builds every other function over
// arguments with those calls written through exp (expandBaseVarHyperbolicCalls), so a function
// added to the dispatch is safe without being listed anywhere.
//
//   - exp, log and the inverse trigonometric and hyperbolic functions expand the argument
//     themselves, after their own canonicalizations and with their own display.
//   - sinh, cosh, ... make the placeholder (an argument k*x) or build from the exp definitions.
//   - sin, cos, tan, sec, csc and cot are built on a tangent generator, and ensureTanExtension
//     expands its argument.
//   - sqrt keeps the placeholder under the radical; it stays in sight there and Integrate declines
//     (hyperbolicPlaceholderDecline). Expanding under a radical is Ferratica-z8gxg.
//   - rootof takes a polynomial, not a function of the variable.
var buildsItsOwnHyperbolicArguments = map[string]bool{
	"exp": true, "log": true, "ln": true,
	"sinh": true, "cosh": true, "tanh": true, "coth": true, "sech": true, "csch": true,
	"asinh": true, "arcsinh": true, "arsinh": true,
	"acosh": true, "arccosh": true, "arcosh": true,
	"atanh": true, "arctanh": true, "artanh": true,
	"acoth": true, "arccoth": true, "arcoth": true,
	"asech": true, "arcsech": true, "arsech": true,
	"acsch": true, "arccsch": true, "arcsch": true,
	"arctan": true, "atan": true, "arcsin": true, "asin": true, "arccos": true, "acos": true,
	"arcsec": true, "asec": true, "arccsc": true, "acsc": true, "arccot": true, "acot": true,
	"sqrt": true,
	"sin":  true, "cos": true, "tan": true, "sec": true, "csc": true, "cot": true,
	"rootof": true,
}

// visitExpandedHyperbolicArguments calls visit on every argument, with a hyperbolic call of variable
// in it, of a function that is built over the expanded argument: sin, cos, tan, sec, csc and cot
// through ensureTanExtension, and the functions buildCall expands itself. exp, log and the inverse
// functions expand their own argument and are only searched for such functions inside.
func visitExpandedHyperbolicArguments(expr ast.Expr, variable string, visit func(arg ast.Expr)) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		visitExpandedHyperbolicArguments(e.Expr, variable, visit)
	case *ast.BinaryExpr:
		visitExpandedHyperbolicArguments(e.Left, variable, visit)
		visitExpandedHyperbolicArguments(e.Right, variable, visit)
	case *ast.CallExpr:
		name := ""
		if e.Callee != nil {
			name = strings.ToLower(strings.TrimSpace(e.Callee.Name))
		}
		expands := isCircularTrigName(name) || !buildsItsOwnHyperbolicArguments[name]
		for _, arg := range e.Args {
			if expands && exprHasVariableHyperbolicCall(arg, variable) {
				visit(arg)
				continue
			}
			visitExpandedHyperbolicArguments(arg, variable, visit)
		}
	}
}

// exprHasFunctionOfHyperbolicCall reports whether expr applies one of the functions of
// visitExpandedHyperbolicArguments to an argument with a hyperbolic call of variable in it.
func exprHasFunctionOfHyperbolicCall(expr ast.Expr, variable string) bool {
	found := false
	visitExpandedHyperbolicArguments(expr, variable, func(ast.Expr) { found = true })
	return found
}

// visitHyperbolicCalls calls visit on every hyperbolic call of variable in expr, with its definition
// through exp (hyperbolicDefinitionAST).
func visitHyperbolicCalls(expr ast.Expr, variable string, visit func(definition ast.Expr)) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		visitHyperbolicCalls(e.Expr, variable, visit)
	case *ast.BinaryExpr:
		visitHyperbolicCalls(e.Left, variable, visit)
		visitHyperbolicCalls(e.Right, variable, visit)
	case *ast.CallExpr:
		if e.Callee != nil && len(e.Args) == 1 && containsVariable(e.Args[0], variable) {
			if def, ok := hyperbolicDefinitionAST(strings.ToLower(strings.TrimSpace(e.Callee.Name)), e.Args[0]); ok {
				visit(def)
			}
		}
		for _, arg := range e.Args {
			visitHyperbolicCalls(arg, variable, visit)
		}
	}
}

// rewriteExpWithHyperbolicArguments is rewriteExpToPrimitiveGenerator for an expression in which
// tan(cosh(x)) will adjoin exp(x) when it is built. The exponentials that its hyperbolic calls stand
// for join the families of the written ones, and their generators are adjoined here, before anything
// else (Ferratica-ouwe9). Three things went wrong without it:
//
//   - tan(cosh(x))*exp(x/2) adjoined exp(x), over which exp(x/2) is algebraic, and the request ended
//     with an error;
//   - so did sin(cosh(x))*cosh(x/2), where the hyperbolic phase adjoins exp(x/2) for the call that
//     stands outside a function;
//   - log(x)*cos(tanh(x)) adjoined log(x) below exp(x), an order in which the integrator does not
//     decide what it decides for the exponential spelling.
//
// The same error met a written exponential beside a finer hyperbolic call, sin(exp(x))*cosh(x/2)*exp(x).
// Otherwise the hyperbolic phase chooses the one exponential itself (RewriteHyperbolicToExponential),
// and expr is treated as if it had no hyperbolic call.
func (fb *FieldBuilder) rewriteExpWithHyperbolicArguments(expr ast.Expr) (ast.Expr, error) {
	// exp(x+1) and cosh(x+1) are first written over exp(1), exp(x) and exp(-x)
	// (hyperbolic_constant_offsets.go).
	expr = fb.splitConstantOffsetsBesideHyperbolicCalls(expr)
	var definitions ast.Expr
	visitHyperbolicCalls(expr, fb.baseVar, func(definition ast.Expr) {
		if definitions == nil {
			definitions = definition
			return
		}
		definitions = ast.NewAdd(definitions, definition)
	})
	if definitions == nil {
		return fb.rewriteExpToPrimitiveGenerator(expr), nil
	}
	refinesWritten := fb.hyperbolicCallsRefineExponentials(expr, definitions)
	if !refinesWritten && !exprHasFunctionOfHyperbolicCall(expr, fb.baseVar) {
		return fb.rewriteExpToPrimitiveGenerator(expr), nil
	}
	joint, ok := fb.rewriteExpToPrimitiveGenerator(ast.NewAdd(definitions, expr)).(*ast.BinaryExpr)
	if !ok || joint.Op != ast.BinaryAdd {
		return nil, fmt.Errorf("the rewrite over exponential generators changed the sum it was given")
	}
	// Look at the powers introduced on the definition side and at changes
	// to the written generators. A power already in the input, such as
	// exp(x^2)^2 next to tan(sinh(x)), says nothing about refinement.
	if refinesWritten || hasProperPowerOfExp(joint.Left) {
		fb.refinedHyperbolicExponentials = true
	}
	// The values built here are dropped, so they do not count as returned: a returned value forbids
	// re-basing a tangent (rebaseTangentGenerator), which tan(cosh(2*x)) beside tan(cosh(x)^2) needs.
	returned := fb.topLevelBuildsReturned
	defer func() { fb.topLevelBuildsReturned = returned }()
	var err error
	collectExpArguments(joint.Left, func(arg ast.Expr) {
		if err == nil && containsVariable(arg, fb.baseVar) {
			_, err = fb.Build(ast.NewCall("exp", cloneExprAST(arg)))
		}
	})
	if err != nil {
		return nil, fmt.Errorf("exponential of a hyperbolic call: %w", err)
	}
	return joint.Right, nil
}

// hyperbolicCallsRefineExponentials reports whether an exponential generator of expr is no longer one
// once the exponentials in definitions, those of expr's hyperbolic calls, join its family: exp(x)
// beside cosh(x/2) is exp(x/2)^2. exp(-x) beside sinh(x) is exp(x)^(-1), the same generator, and expr
// keeps its spelling. It asks a builder of its own, so nothing is recorded in fb.
func (fb *FieldBuilder) hyperbolicCallsRefineExponentials(expr, definitions ast.Expr) bool {
	params := make([]string, 0, len(fb.Parameters))
	for p := range fb.Parameters {
		params = append(params, p)
	}
	sort.Strings(params)
	probe := NewFieldBuilderWithParams(fb.baseVar, params)

	var generators ast.Expr
	written := map[string]bool{}
	collectExpArguments(probe.rewriteExpToPrimitiveGenerator(expr), func(arg ast.Expr) {
		key := formatExprKey(arg)
		if written[key] || !containsVariable(arg, fb.baseVar) {
			return
		}
		written[key] = true
		generator := ast.NewCall("exp", cloneExprAST(arg))
		if generators == nil {
			generators = generator
			return
		}
		generators = ast.NewAdd(generators, generator)
	})
	if generators == nil {
		return false
	}
	// The written generators come first: the rewrite leaves a family alone when its members are
	// multiples of the first one.
	joint, ok := probe.rewriteExpToPrimitiveGenerator(ast.NewAdd(generators, definitions)).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	factors := 0
	collectExpArguments(joint.Left, func(arg ast.Expr) {
		if containsVariable(arg, fb.baseVar) {
			factors++
		}
	})
	return factors != len(written) || hasProperPowerOfExp(joint.Left)
}

// hasProperPowerOfExp reports whether exp(u)^n with a rational n other than 1 and -1 occurs in a sum
// or product e.
func hasProperPowerOfExp(e ast.Expr) bool {
	b, ok := e.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if b.Op == ast.BinaryPow {
		_, isExp := expCallArgument(b.Left)
		n, rational := evalNumericRationalConstant(b.Right)
		return isExp && rational && new(big.Rat).Abs(n).Cmp(big.NewRat(1, 1)) != 0
	}
	return hasProperPowerOfExp(b.Left) || hasProperPowerOfExp(b.Right)
}

// callWithExpandedHyperbolicArguments returns c with expandBaseVarHyperbolicCalls applied to every
// argument, and reports whether anything changed.
func (fb *FieldBuilder) callWithExpandedHyperbolicArguments(c *ast.CallExpr) (*ast.CallExpr, bool) {
	args := make([]ast.Expr, len(c.Args))
	changed := false
	for i, arg := range c.Args {
		expanded, argChanged := fb.expandBaseVarHyperbolicCalls(arg)
		args[i] = expanded
		changed = changed || argChanged
	}
	if !changed {
		return c, false
	}
	return &ast.CallExpr{Callee: c.Callee, Args: args}, true
}

// showGeneratorWithWrittenArgument displays the generator built for a one-argument call from an
// expanded argument under the argument as written: FresnelS(cosh(x)) rather than
// FresnelS((exp(2*x) + 1)/(2*exp(x))). The two arguments are the same function (NIST Handbook
// 4.28.1-4.28.7). Only a bare generator whose label is exactly the expanded argument is relabelled:
// a function built from other generators (erfc as 1 - erf), or labelled in its own form, keeps its
// label.
func (fb *FieldBuilder) showGeneratorWithWrittenArgument(res *RationalFunc, written, expanded *ast.CallExpr) {
	if fb == nil || written == nil || expanded == nil || len(written.Args) != 1 || len(expanded.Args) != 1 {
		return
	}
	v, ok := rationalFuncAsSingleGeneratorVar(res)
	if !ok {
		return
	}
	info, ok := fb.VarToExpr[v]
	if !ok {
		return
	}
	argRat, err := fb.Build(expanded.Args[0])
	if err != nil || argRat == nil || info.ArgStr != fb.FormatWithSubstitution(argRat.String()) {
		return
	}
	text := strings.TrimSpace(formatExpr(written.Args[0]))
	if text == "" {
		return
	}
	info.ArgStr = text
	fb.VarToExpr[v] = info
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
