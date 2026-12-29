package polynomial

import (
	"fmt"

	"ferratica/ast"
)

// cofunctionOf returns the cofunction of an inverse trig function, if any: the function whose sum with
// it has derivative 0. arccos(x) + arcsin(x) = π/2 and arccsc(x) + arcsec(x) = π/2 hold for every x
// (principal branches). arccot(x) + arctan(x) does NOT equal π/2 everywhere: arccot(x) = arctan(1/x)
// (NIST Handbook 4.23.9, the repo's convention, user decision 2026-11-07), so the sum is π/2 for x > 0
// and −π/2 for x < 0, a locally constant function (cofunctionSumIsPiHalf).
func cofunctionOf(name string) (string, bool) {
	switch name {
	case "arccos":
		return "arcsin", true
	case "arcsin":
		return "arccos", true
	case "arccot":
		return "arctan", true
	case "arctan":
		return "arccot", true
	case "arccsc":
		return "arcsec", true
	case "arcsec":
		return "arccsc", true
	default:
		return "", false
	}
}

// cofunctionSumIsPiHalf reports whether name(u) + cofunction(u) is the constant π/2 for every u, which holds
// for arcsin/arccos and arcsec/arccsc and fails for arctan/arccot (cofunctionOf). Ferratica-hei75.
func cofunctionSumIsPiHalf(name string) bool {
	return name != "arctan" && name != "arccot"
}

// resolveCofunctionDependency checks if the inverse trig function being built is the
// cofunction of an already-existing extension. If so, it rewrites using the identity:
//
//	arccos(x) = π/2 − arcsin(x)
//	arccsc(x) = π/2 − arcsec(x)
//	arccot(x) = c − arctan(x),  c = arctan(x) + arccot(x)
//
// (and vice versa). This avoids the "algebraically dependent" error from
// AddPrimitiveExtension when both a function and its cofunction appear in the integrand.
//
// For arctan/arccot, c is π/2 only where x > 0 and −π/2 where x < 0 (cofunctionOf). Taking c = π/2 answered
// arctan(x) + arccot(x) with π/2*x, wrong for every x < 0 (Ferratica-hei75). c is a new constant
// of the field (Dc = 0), printed as the sum itself: an antiderivative computed for a symbolic constant c
// stays one when the locally constant sum is put in its place, because the derivative is taken on each
// interval where the sum is constant (Corless-Jeffrey, the transport of a locally constant factor). That holds
// where the answer is defined at the sum's value, which cofunction_sum_divisor.go checks; a proof for the symbolic c
// says nothing about the value (algebraic_proof_constants.go). c stays symbolic even for an argument that is positive on
// the real line, such as x^2: at x = i the sum is -π/2, and an answer with π/2 would be wrong at such points.
func (fb *FieldBuilder) resolveCofunctionDependency(canonicalName string, argRat *RationalFunc) (*RationalFunc, bool) {
	target, ok := cofunctionOf(canonicalName)
	if !ok {
		return nil, false
	}
	if fb.Field == nil || argRat == nil {
		return nil, false
	}
	argSimp := argRat.Simplify()
	argStr := fb.FormatWithSubstitution(argSimp.String())

	// Look for an existing primitive extension representing the matching cofunction
	// with the same operand argument.
	//
	// This direct metadata match is both mathematically precise and much cheaper
	// than scanning all extensions via IsZeroInField on derivative sums.
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		info, ok := fb.VarToExpr[ext.Var]
		if !ok || info.FuncName != target {
			continue
		}

		operandMatches := false
		if ext.Operand != nil {
			operandMatches = rationalFuncEqual(ext.Operand.Simplify(), argSimp)
		} else if info.ArgStr != "" {
			operandMatches = info.ArgStr == argStr
		}
		if !operandMatches {
			continue
		}

		// Found the cofunction pair with the same argument:
		// canonicalName(arg) = c − cofunction(arg), c = π/2 or the locally constant sum.
		var sum *RationalFunc
		if cofunctionSumIsPiHalf(canonicalName) {
			sum = fb.ensurePiHalfConstant()
		} else {
			sum = fb.ensureNamedConstant("(arctan(" + info.ArgStr + ") + arccot(" + info.ArgStr + "))")
		}
		extVar := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
		return sum.Sub(extVar), true
	}

	return nil, false
}

// ensurePiHalfConstant creates (or retrieves from cache) a constant field variable
// representing π/2. The variable has D(π/2) = 0 and is displayed as "π/2" in output.
func (fb *FieldBuilder) ensurePiHalfConstant() *RationalFunc {
	if fb.piHalfVar != "" {
		return NewRationalFunc(NewPolyVar(fb.piHalfVar), polyOne)
	}

	name := fb.NextVarName("C")
	for fb.Field != nil && fb.Field.Contains(name) {
		name = fb.NextVarName("C")
	}

	// Mark as a constant: D(π/2) = 0.
	if fb.Field != nil && fb.Field.DerivOp != nil {
		if fb.Field.DerivOp.ConstantVars == nil {
			fb.Field.DerivOp.ConstantVars = make(map[string]bool)
		}
		fb.Field.DerivOp.ConstantVars[name] = true
	}

	fb.piHalfVar = name
	fb.VarToExpr[name] = ExtensionInfo{
		FuncName: "const",
		ArgStr:   "π/2",
	}

	return NewRationalFunc(NewPolyVar(name), polyOne)
}

// ensureNamedConstant returns the constant field variable displayed as display, creating it on first use:
// D(c) = 0, and the display is substituted for the variable in the answer. Unlike ensurePiHalfConstant,
// nothing reads it as a multiple of π (builder_tangent.go).
func (fb *FieldBuilder) ensureNamedConstant(display string) *RationalFunc {
	for name, info := range fb.VarToExpr {
		if info.FuncName == "const" && info.ArgStr == display {
			return NewRationalFunc(NewPolyVar(name), polyOne)
		}
	}
	name := fb.NextVarName("C")
	for fb.Field != nil && fb.Field.Contains(name) {
		name = fb.NextVarName("C")
	}
	if fb.Field != nil && fb.Field.DerivOp != nil {
		if fb.Field.DerivOp.ConstantVars == nil {
			fb.Field.DerivOp.ConstantVars = make(map[string]bool)
		}
		fb.Field.DerivOp.ConstantVars[name] = true
	}
	fb.VarToExpr[name] = ExtensionInfo{FuncName: "const", ArgStr: display}
	return NewRationalFunc(NewPolyVar(name), polyOne)
}

// buildInverseTrigPrimitive builds an inverse trig primitive extension with the provided
// derivative and metadata.
func (fb *FieldBuilder) buildInverseTrigPrimitive(c *ast.CallExpr, canonicalName string, deriv *RationalFunc, argRat *RationalFunc) (*RationalFunc, error) {
	if deriv == nil {
		return nil, fmt.Errorf("%s derivative is nil", canonicalName)
	}

	exprKey := formatUnaryCallKey(canonicalName, c.Args[0])
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	// Check if this is a cofunction of an existing extension before trying
	// AddPrimitiveExtension (which would reject it as algebraically dependent).
	// Identity: arccos(x) = π/2 − arcsin(x), arccot(x) = (arctan(x) + arccot(x)) − arctan(x), etc.
	if result, ok := fb.resolveCofunctionDependency(canonicalName, argRat); ok {
		return result, nil
	}

	newVar := fb.NextVarName("a")
	if err := fb.Field.AddPrimitiveExtension(deriv.Simplify(), newVar); err != nil {
		return nil, fmt.Errorf("failed to add %s extension: %w", canonicalName, err)
	}

	if ext := fb.Field.GetExtension(newVar); ext != nil {
		switch canonicalName {
		case "arctan":
			ext.Type = ExtensionArctan
		case "arccot":
			ext.Type = ExtensionArccot
		case "arcsin":
			ext.Type = ExtensionArcsin
		case "arccos":
			ext.Type = ExtensionArccos
		case "arcsec":
			ext.Type = ExtensionArcsec
		case "arccsc":
			ext.Type = ExtensionArccsc
		default:
			ext.Type = ExtensionPrimitive
		}
		// Store operand to aid tracing/formatting
		ext.Operand = argRat
	}

	fb.ExprMap[exprKey] = newVar
	argStr := fb.FormatWithSubstitution(argRat.String())
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: canonicalName,
		ArgStr:   argStr,
	}

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

// inverseTrigExpandedCall returns c with every hyperbolic call of the base variable in its argument built
// from its exp definition, and whether anything changed. The inverse trigonometric builders take the
// derivative of their argument at build time, and a hyperbolic call left as buildSymbolicHyperbolic's
// placeholder has derivative 0 there: arccot(sinh(x)) became a constant extension (D a1 = 0) and the core
// answered x^2*arccot(sinh(x)) with x^3*arccot(sinh(x))/3, and arctan(sinh(x)) likewise (RUBI batch 25).
// buildLog has the same guard (expandBaseVarHyperbolicCalls).
func (fb *FieldBuilder) inverseTrigExpandedCall(c *ast.CallExpr) (*ast.CallExpr, bool) {
	if len(c.Args) != 1 {
		return c, false
	}
	expanded, changed := fb.expandBaseVarHyperbolicCalls(c.Args[0])
	if !changed {
		return c, false
	}
	return &ast.CallExpr{Callee: c.Callee, Args: []ast.Expr{expanded}}, true
}

func (fb *FieldBuilder) buildArctan(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("arctan requires exactly 1 argument, got %d", len(c.Args))
	}
	if expanded, ok := fb.inverseTrigExpandedCall(c); ok {
		return fb.buildArctan(expanded)
	}
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, fmt.Errorf("arctan: differential operator is nil")
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("arctan argument: %w", err)
	}

	df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	den := rationalOne.Add(argRat.Mul(argRat))
	deriv := df.Div(den)

	return fb.buildInverseTrigPrimitive(c, "arctan", deriv, argRat)
}

func (fb *FieldBuilder) buildArccot(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("arccot requires exactly 1 argument, got %d", len(c.Args))
	}
	if expanded, ok := fb.inverseTrigExpandedCall(c); ok {
		return fb.buildArccot(expanded)
	}
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, fmt.Errorf("arccot: differential operator is nil")
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("arccot argument: %w", err)
	}

	df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	den := rationalOne.Add(argRat.Mul(argRat))
	deriv := df.Neg().Div(den)

	return fb.buildInverseTrigPrimitive(c, "arccot", deriv, argRat)
}

// inverseTrigConstantArgumentError is the decline for an inverse trigonometric call whose argument
// squares to 1 (arcsin, arccos) or whose reciprocal does (arcsec, arccsc) IDENTICALLY in the field
// while its derivative is NOT zero, which cannot happen for a genuine field element (2u*Du = 0 with
// u != 0 forces Du = 0) and so marks an inconsistent argument. With Du = 0 the function is a
// constant and the builders add the constant primitive extension (Dt = 0), as arcsin(1) always did.
// Before sqrt(0) built as 0 (Ferratica-g85c4) the builder adjoined y with y^2 = 0 and
// divided by it; TestRubiBatch15Families reaches the zero radical through a degenerate binomial
// component of 1/(arcsin(sqrt(1+b*x^2))*sqrt(1+b*x^2)). An error here is a decline of the route
// that built the field, never a verdict.
func inverseTrigConstantArgumentError(name string, arg *RationalFunc) error {
	return fmt.Errorf("%s: argument %s squares to 1 identically, the function is a constant and has no differential extension", name, arg)
}

func (fb *FieldBuilder) buildArcsin(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("arcsin requires exactly 1 argument, got %d", len(c.Args))
	}
	if expanded, ok := fb.inverseTrigExpandedCall(c); ok {
		return fb.buildArcsin(expanded)
	}
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, fmt.Errorf("arcsin: differential operator is nil")
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("arcsin argument: %w", err)
	}

	df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	radicand := rationalOne.Sub(argRat.Mul(argRat))
	sqrtRat, err := fb.ensureSqrtOfRational(radicand, fmt.Sprintf("1-(%s)^2", fb.FormatWithSubstitution(argRat.String())))
	if err != nil {
		return nil, err
	}
	if sqrtRat.IsZero() {
		// u^2 = 1 identically: u is a constant, so is arcsin(u), and the primitive extension below
		// gets the zero derivative (a constant). A nonzero Du with u^2 = 1 is impossible (2u*Du = 0).
		if !df.IsZero() {
			return nil, inverseTrigConstantArgumentError("arcsin", argRat)
		}
		return fb.buildInverseTrigPrimitive(c, "arcsin", NewRationalZero(), argRat)
	}
	deriv := df.Div(sqrtRat)

	return fb.buildInverseTrigPrimitive(c, "arcsin", deriv, argRat)
}

func (fb *FieldBuilder) buildArccos(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("arccos requires exactly 1 argument, got %d", len(c.Args))
	}
	if expanded, ok := fb.inverseTrigExpandedCall(c); ok {
		return fb.buildArccos(expanded)
	}
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, fmt.Errorf("arccos: differential operator is nil")
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("arccos argument: %w", err)
	}

	df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	radicand := rationalOne.Sub(argRat.Mul(argRat))
	sqrtRat, err := fb.ensureSqrtOfRational(radicand, fmt.Sprintf("1-(%s)^2", fb.FormatWithSubstitution(argRat.String())))
	if err != nil {
		return nil, err
	}
	if sqrtRat.IsZero() {
		// u^2 = 1 identically: u is a constant, so is arccos(u), and the primitive extension below
		// gets the zero derivative (a constant). A nonzero Du with u^2 = 1 is impossible (2u*Du = 0).
		if !df.IsZero() {
			return nil, inverseTrigConstantArgumentError("arccos", argRat)
		}
		return fb.buildInverseTrigPrimitive(c, "arccos", NewRationalZero(), argRat)
	}
	deriv := df.Neg().Div(sqrtRat)

	return fb.buildInverseTrigPrimitive(c, "arccos", deriv, argRat)
}

func (fb *FieldBuilder) buildArcsec(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("arcsec requires exactly 1 argument, got %d", len(c.Args))
	}
	if expanded, ok := fb.inverseTrigExpandedCall(c); ok {
		return fb.buildArcsec(expanded)
	}
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, fmt.Errorf("arcsec: differential operator is nil")
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("arcsec argument: %w", err)
	}

	df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	// D arcsec(u) = +u'/(u^2*sqrt(1-1/u^2)) on the principal branch for every u (NIST Handbook
	// 4.23.7-4.23.8 with 4.24.7-4.24.8). The form u'/(u*sqrt(u^2-1)) holds only for Re u > 0 (4.24.10-4.24.11
	// carry a sign by half-plane), so an answer built on it and printed with the principal sqrt(u^2-1) was
	// wrong for u < -1: x^2*(a+b*arcsec(c*x)) shipped -sqrt((c*x)^2-1)*x/(6*c^2) where the antiderivative
	// has -x^2*sqrt(1-1/(c*x)^2)/(6*c) (Ferratica-egnyy).
	radicand := rationalOne.Sub(rationalOne.Div(argRat.Mul(argRat)))
	sqrtRat, err := fb.ensureSqrtOfRational(radicand, fmt.Sprintf("1-1/(%s)^2", fb.FormatWithSubstitution(argRat.String())))
	if err != nil {
		return nil, err
	}
	if sqrtRat.IsZero() {
		// 1/u^2 = 1 identically: u is a constant, so is arcsec(u); see buildArcsin.
		if !df.IsZero() {
			return nil, inverseTrigConstantArgumentError("arcsec", argRat)
		}
		return fb.buildInverseTrigPrimitive(c, "arcsec", NewRationalZero(), argRat)
	}
	deriv := df.Div(argRat.Mul(argRat).Mul(sqrtRat))

	return fb.buildInverseTrigPrimitive(c, "arcsec", deriv, argRat)
}

func (fb *FieldBuilder) buildArccsc(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("arccsc requires exactly 1 argument, got %d", len(c.Args))
	}
	if expanded, ok := fb.inverseTrigExpandedCall(c); ok {
		return fb.buildArccsc(expanded)
	}
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, fmt.Errorf("arccsc: differential operator is nil")
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("arccsc argument: %w", err)
	}

	df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	// D arccsc(u) = -u'/(u^2*sqrt(1-1/u^2)) on the principal branch for every u (NIST Handbook
	// 4.23.7-4.23.8 with 4.24.7-4.24.8). The form u'/(u*sqrt(u^2-1)) holds only for Re u > 0 (4.24.10-4.24.11
	// carry a sign by half-plane), so an answer built on it and printed with the principal sqrt(u^2-1) was
	// wrong for u < -1: x^2*(a+b*arcsec(c*x)) shipped -sqrt((c*x)^2-1)*x/(6*c^2) where the antiderivative
	// has -x^2*sqrt(1-1/(c*x)^2)/(6*c) (Ferratica-egnyy).
	radicand := rationalOne.Sub(rationalOne.Div(argRat.Mul(argRat)))
	sqrtRat, err := fb.ensureSqrtOfRational(radicand, fmt.Sprintf("1-1/(%s)^2", fb.FormatWithSubstitution(argRat.String())))
	if err != nil {
		return nil, err
	}
	if sqrtRat.IsZero() {
		// 1/u^2 = 1 identically: u is a constant, so is arccsc(u); see buildArcsin.
		if !df.IsZero() {
			return nil, inverseTrigConstantArgumentError("arccsc", argRat)
		}
		return fb.buildInverseTrigPrimitive(c, "arccsc", NewRationalZero(), argRat)
	}
	deriv := df.Neg().Div(argRat.Mul(argRat).Mul(sqrtRat))

	return fb.buildInverseTrigPrimitive(c, "arccsc", deriv, argRat)
}
