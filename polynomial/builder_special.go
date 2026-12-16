package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

func (fb *FieldBuilder) buildSpecialPrimitiveUnary(
	c *ast.CallExpr,
	canonicalName string,
	extType ExtensionType,
	derivFn func(arg ast.Expr, argRat *RationalFunc) (*RationalFunc, error),
) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("%s requires exactly 1 argument, got %d", canonicalName, len(c.Args))
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("%s argument: %w", canonicalName, err)
	}

	exprKey := formatUnaryCallKey(canonicalName, c.Args[0])
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	deriv, err := derivFn(c.Args[0], argRat)
	if err != nil {
		return nil, err
	}
	if deriv == nil {
		return nil, fmt.Errorf("%s derivative is nil", canonicalName)
	}
	if deriv.IsZero() {
		if knownConst, ok := specialPrimitiveKnownConstant(canonicalName, argRat); ok {
			return knownConst, nil
		}
	}

	newVar := fb.NextVarName("s")
	if err := fb.Field.AddPrimitiveExtension(deriv.Simplify(), newVar); err != nil {
		return nil, fmt.Errorf("failed to add %s extension: %w", canonicalName, err)
	}

	if ext := fb.Field.GetExtension(newVar); ext != nil {
		ext.Type = extType
		ext.Operand = argRat
	}

	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: canonicalName,
		ArgStr:   fb.FormatWithSubstitution(argRat.String()),
	}

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

// specialPrimitiveKnownConstant returns exact known values for standard special
// functions at selected constant arguments. This avoids introducing derivative-zero
// extension symbols for values that should simplify to constants in user output.
func specialPrimitiveKnownConstant(canonicalName string, argRat *RationalFunc) (*RationalFunc, bool) {
	if argRat == nil {
		return nil, false
	}
	argRat = argRat.Simplify()
	if !argRat.IsZero() {
		return nil, false
	}

	switch strings.ToLower(canonicalName) {
	case "erf", "fresnels", "fresnelc", "si":
		return rationalZero, true
	default:
		return nil, false
	}
}

func (fb *FieldBuilder) buildErf(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "erf", ExtensionErf, func(_ ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}
		negArgSqExpr := &ast.UnaryExpr{
			Op: ast.UnaryMinus,
			Expr: ast.NewPower(
				c.Args[0],
				ast.NewNumberLiteral(big.NewRat(2, 1)),
			),
		}
		expNegArgSq, err := fb.buildExp(&ast.CallExpr{
			Callee: &ast.Symbol{Name: "exp"},
			Args:   []ast.Expr{negArgSqExpr},
		})
		if err != nil {
			return nil, fmt.Errorf("erf: failed to build exp(-u^2): %w", err)
		}
		// Standard CAS convention: D(erf(u)) = (2/sqrt(pi))*exp(-u^2)*u'.
		scaleExpr := ast.NewDiv(
			ast.NewNumberLiteral(big.NewRat(2, 1)),
			ast.NewCall("sqrt", &ast.Symbol{Name: "pi"}),
		)
		scaleRF, err := fb.Build(normalizeForVerification(scaleExpr, fb.baseVar))
		if err != nil {
			return nil, fmt.Errorf("erf: failed to build 2/sqrt(pi) scale: %w", err)
		}
		return expNegArgSq.Mul(dArg).Mul(scaleRF).Simplify(), nil
	})
}

func (fb *FieldBuilder) buildErfc(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("erfc requires exactly 1 argument, got %d", len(c.Args))
	}
	erfCall := &ast.CallExpr{
		Callee: &ast.Symbol{Name: "erf"},
		Args:   []ast.Expr{c.Args[0]},
	}
	erfRF, err := fb.buildErf(erfCall)
	if err != nil {
		return nil, fmt.Errorf("erfc: failed to build erf argument: %w", err)
	}
	return NewRationalOne().Sub(erfRF).Simplify(), nil
}

func (fb *FieldBuilder) buildEi(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "Ei", ExtensionEi, func(_ ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}
		if argRat.IsZero() {
			return nil, fmt.Errorf("Ei derivative undefined at argument 0")
		}
		expArg, err := fb.buildExp(&ast.CallExpr{Callee: &ast.Symbol{Name: "exp"}, Args: []ast.Expr{c.Args[0]}})
		if err != nil {
			return nil, fmt.Errorf("Ei: failed to build exp(u): %w", err)
		}
		return expArg.Div(argRat).Mul(dArg), nil
	})
}

func (fb *FieldBuilder) buildLi(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "li", ExtensionLi, fb.liDerivative)
}

func (fb *FieldBuilder) liDerivative(arg ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
	dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
	if dArg.IsZero() {
		return rationalZero, nil
	}
	logArg, err := fb.buildLog(&ast.CallExpr{Callee: &ast.Symbol{Name: "log"}, Args: []ast.Expr{arg}})
	if err != nil {
		return nil, fmt.Errorf("li: failed to build log(u): %w", err)
	}
	if logArg.IsZero() {
		return nil, fmt.Errorf("li derivative undefined when log(argument)=0")
	}
	return dArg.Div(logArg), nil
}

func (fb *FieldBuilder) buildSi(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "Si", ExtensionSi, func(_ ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}
		if argRat.IsZero() {
			return nil, fmt.Errorf("Si derivative undefined at argument 0")
		}
		sinArg, err := fb.buildSin(&ast.CallExpr{Callee: &ast.Symbol{Name: "sin"}, Args: []ast.Expr{c.Args[0]}})
		if err != nil {
			return nil, fmt.Errorf("Si: failed to build sin(u): %w", err)
		}
		return sinArg.Div(argRat).Mul(dArg), nil
	})
}

func (fb *FieldBuilder) buildCi(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "Ci", ExtensionCi, func(_ ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}
		if argRat.IsZero() {
			return nil, fmt.Errorf("Ci derivative undefined at argument 0")
		}
		cosArg, err := fb.buildCos(&ast.CallExpr{Callee: &ast.Symbol{Name: "cos"}, Args: []ast.Expr{c.Args[0]}})
		if err != nil {
			return nil, fmt.Errorf("Ci: failed to build cos(u): %w", err)
		}
		return cosArg.Div(argRat).Mul(dArg), nil
	})
}

func (fb *FieldBuilder) buildLi2(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "Li_2", ExtensionLi2, fb.li2Derivative)
}

func (fb *FieldBuilder) li2Derivative(arg ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
	dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
	if dArg.IsZero() {
		return rationalZero, nil
	}
	if argRat.IsZero() {
		return nil, fmt.Errorf("Li_2 derivative undefined at argument 0")
	}
	oneMinusArg := ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), arg)
	logOneMinusArg, err := fb.buildLog(&ast.CallExpr{Callee: &ast.Symbol{Name: "log"}, Args: []ast.Expr{oneMinusArg}})
	if err != nil {
		return nil, fmt.Errorf("Li_2: failed to build log(1-u): %w", err)
	}
	return logOneMinusArg.Neg().Div(argRat).Mul(dArg), nil
}

func (fb *FieldBuilder) buildTi2(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "Ti_2", ExtensionTi2, func(arg ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}
		if argRat.IsZero() {
			return nil, fmt.Errorf("Ti_2 derivative undefined at argument 0")
		}
		atanArg, err := fb.buildArctan(&ast.CallExpr{Callee: &ast.Symbol{Name: "arctan"}, Args: []ast.Expr{arg}})
		if err != nil {
			return nil, fmt.Errorf("Ti_2: failed to build arctan(u): %w", err)
		}
		return atanArg.Div(argRat).Mul(dArg), nil
	})
}

func (fb *FieldBuilder) buildClausen2(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "Cl_2", ExtensionClausen2, func(arg ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}

		halfArg := ast.NewDiv(arg, ast.NewNumberLiteral(big.NewRat(2, 1)))
		sinHalfArg := &ast.CallExpr{
			Callee: &ast.Symbol{Name: "sin"},
			Args:   []ast.Expr{halfArg},
		}
		logSinHalfArg, err := fb.buildLog(&ast.CallExpr{
			Callee: &ast.Symbol{Name: "log"},
			Args:   []ast.Expr{sinHalfArg},
		})
		if err != nil {
			return nil, fmt.Errorf("Cl_2: failed to build log(sin(u/2)): %w", err)
		}
		logTwo, err := fb.buildLog(&ast.CallExpr{
			Callee: &ast.Symbol{Name: "log"},
			Args:   []ast.Expr{ast.NewNumberLiteral(big.NewRat(2, 1))},
		})
		if err != nil {
			return nil, fmt.Errorf("Cl_2: failed to build log(2): %w", err)
		}

		return logSinHalfArg.Add(logTwo).Neg().Mul(dArg).Simplify(), nil
	})
}

func (fb *FieldBuilder) buildLambertW(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("LambertW requires exactly 1 argument, got %d", len(c.Args))
	}

	exprKey := formatUnaryCallKey("LambertW", c.Args[0])
	if cached, ok := fb.getCachedExprResult(exprKey); ok {
		return cached, nil
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("LambertW argument: %w", err)
	}
	argRat = argRat.Simplify()
	if argRat == nil {
		return nil, fmt.Errorf("LambertW argument simplified to nil")
	}
	if argRat.IsZero() {
		return rationalZero, nil
	}

	argDisplay := fb.FormatWithSubstitution(argRat.String())
	if IsConstantInField(argRat, fb.Field) {
		name := fb.ensureSymbolicConstant(
			"lambertwconst:"+argRat.CanonicalKey(),
			"cW",
			ExtensionInfo{FuncName: "LambertW", ArgStr: argDisplay},
		)
		return NewRationalFunc(NewPolyVar(name), polyOne), nil
	}

	semKey := fb.semanticFuncKey("LambertW", argRat)
	if cached, ok := fb.getCachedExprResult(semKey); ok {
		fb.setCachedExprResult(exprKey, cached)
		return cached, nil
	}
	if varName, ok := fb.getCachedVarName(semKey); ok {
		fb.ExprMap[exprKey] = varName
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}
	if varName, ok := fb.getCachedVarName(exprKey); ok {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	dArg := fb.Field.DerivOp.DerivRationalFunc(argRat)
	if dArg == nil {
		return nil, fmt.Errorf("LambertW argument derivative is nil")
	}
	if dArg.IsZero() {
		name := fb.ensureSymbolicConstant(
			"lambertwconst:"+argRat.CanonicalKey(),
			"cW",
			ExtensionInfo{FuncName: "LambertW", ArgStr: argDisplay},
		)
		return NewRationalFunc(NewPolyVar(name), polyOne), nil
	}

	newVar := fb.NextVarName("w")
	wRF := NewRationalFunc(NewPolyVar(newVar), polyOne)
	onePlusW := NewRationalFunc(NewPolyVar(newVar).Add(polyOne), polyOne)
	deriv := wRF.Mul(dArg).Div(argRat).Div(onePlusW).Simplify()

	// Lambert W is not primitive in the strict structure-theorem sense: its
	// derivative depends on W itself. Store it as a generic differential
	// extension so the non-monomial Ch.10 parallel integration pipeline can use
	// D(w)=w*g'/(g*(1+w)) exactly.
	fb.Field.Extensions = append(fb.Field.Extensions, &Extension{
		Var:     newVar,
		Type:    ExtensionPrimitive,
		Operand: argRat,
		Deriv:   deriv,
	})
	fb.Field.DerivOp.VarDeriv[newVar] = deriv

	result := NewRationalFunc(NewPolyVar(newVar), polyOne)
	fb.ExprMap[exprKey] = newVar
	fb.ExprMap[semKey] = newVar
	fb.setCachedExprResult(exprKey, result)
	fb.setCachedExprResult(semKey, result)
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "LambertW",
		ArgStr:   argDisplay,
	}
	return result, nil
}

func (fb *FieldBuilder) ensureSpecialPlaceholderSymbol(exprKey, funcName, argStr string) *RationalFunc {
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne)
	}
	newVar := fb.NextVarName("s")
	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: funcName,
		ArgStr:   argStr,
	}
	if fb.Field != nil {
		if ext := fb.Field.GetExtension(newVar); ext == nil {
			fb.Field.Extensions = append(fb.Field.Extensions, &Extension{
				Var:   newVar,
				Type:  ExtensionPrimitive,
				Deriv: rationalZero,
				// The function's derivative is not in the field until a call of it is built
				// (promotePlaceholderToPrimitive); see Extension.OpenDerivative.
				OpenDerivative: true,
			})
		}
		if fb.Field.DerivOp == nil {
			fb.Field.DerivOp = &DiffOperator{VarDeriv: make(map[string]*RationalFunc)}
		}
		if fb.Field.DerivOp.VarDeriv == nil {
			fb.Field.DerivOp.VarDeriv = make(map[string]*RationalFunc)
		}
		if _, ok := fb.Field.DerivOp.VarDeriv[newVar]; !ok {
			fb.Field.DerivOp.VarDeriv[newVar] = rationalZero
		}
	}
	return NewRationalFunc(NewPolyVar(newVar), polyOne)
}

func (fb *FieldBuilder) promotePlaceholderToPrimitive(varName string, deriv *RationalFunc, extType ExtensionType, operand *RationalFunc) error {
	if fb == nil || fb.Field == nil {
		return fmt.Errorf("field builder is not initialized")
	}
	if deriv == nil {
		deriv = rationalZero
	}
	deriv = deriv.Simplify()
	if ext := fb.Field.GetExtension(varName); ext != nil {
		ext.Type = extType
		ext.Operand = operand
		ext.Deriv = deriv
		ext.OpenDerivative = false
	} else {
		fb.Field.Extensions = append(fb.Field.Extensions, &Extension{
			Var:     varName,
			Type:    extType,
			Operand: operand,
			Deriv:   deriv,
		})
	}
	if fb.Field.DerivOp == nil {
		fb.Field.DerivOp = &DiffOperator{VarDeriv: make(map[string]*RationalFunc)}
	}
	if fb.Field.DerivOp.VarDeriv == nil {
		fb.Field.DerivOp.VarDeriv = make(map[string]*RationalFunc)
	}
	fb.Field.DerivOp.VarDeriv[varName] = deriv
	return nil
}

func (fb *FieldBuilder) extractNonNegativeIntegerConstant(arg ast.Expr) (*big.Int, error) {
	argRF, err := fb.Build(arg)
	if err != nil {
		return nil, err
	}
	if !fb.Field.IsInConstantField(argRF) {
		return nil, fmt.Errorf("order must lie in Const(K)")
	}
	argRat, ok := rationalFuncAsRat(argRF.Simplify())
	if !ok || !argRat.IsInt() {
		return nil, fmt.Errorf("order must be a non-negative integer")
	}
	if argRat.Sign() < 0 {
		return nil, fmt.Errorf("order must be a non-negative integer")
	}
	return new(big.Int).Set(argRat.Num()), nil
}

func (fb *FieldBuilder) buildDigamma(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("Digamma requires exactly 1 argument, got %d", len(c.Args))
	}

	argExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	argRat, err := fb.Build(argExpr)
	if err != nil {
		return nil, fmt.Errorf("Digamma argument: %w", err)
	}
	dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()

	argKey := formatExprKey(argExpr)
	exprKey := fmt.Sprintf("Digamma(%s)", argKey)
	argStr := fb.FormatWithSubstitution(argRat.String())

	polyKey := fmt.Sprintf("PolyGamma(1,%s)", argKey)
	polyArgStr := fmt.Sprintf("1, %s", argStr)
	// Keep Digamma -> PolyGamma(1, u) linkage via a placeholder symbol so
	// alias-heavy expressions can deduplicate and promote PolyGamma later.
	polyGamma1 := fb.ensureSpecialPlaceholderSymbol(polyKey, "PolyGamma", polyArgStr)
	deriv := polyGamma1.Mul(dArg).Simplify()

	digammaRF := fb.ensureSpecialPlaceholderSymbol(exprKey, "Digamma", argStr)
	varName := fb.ExprMap[exprKey]
	if err := fb.promotePlaceholderToPrimitive(varName, deriv, ExtensionDigamma, argRat); err != nil {
		return nil, fmt.Errorf("failed to promote Digamma placeholder: %w", err)
	}
	if _, ok := fb.VarToExpr[varName]; !ok {
		fb.VarToExpr[varName] = ExtensionInfo{
			FuncName: "Digamma",
			ArgStr:   argStr,
		}
	}
	return digammaRF, nil
}

func (fb *FieldBuilder) buildPolyGamma(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 2 {
		return nil, fmt.Errorf("PolyGamma requires exactly 2 arguments, got %d", len(c.Args))
	}

	orderExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	argExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	orderInt, err := fb.extractNonNegativeIntegerConstant(orderExpr)
	if err != nil {
		return nil, fmt.Errorf("PolyGamma order argument: %w", err)
	}

	argRat, err := fb.Build(argExpr)
	if err != nil {
		return nil, fmt.Errorf("PolyGamma variable argument: %w", err)
	}
	dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()

	orderStr := orderInt.String()
	argKey := formatExprKey(argExpr)
	exprKey := fmt.Sprintf("PolyGamma(%s,%s)", orderStr, argKey)
	successorOrder := new(big.Int).Add(orderInt, big.NewInt(1)).String()
	successorKey := fmt.Sprintf("PolyGamma(%s,%s)", successorOrder, argKey)
	successorArgStr := fmt.Sprintf("%s, %s", successorOrder, fb.FormatWithSubstitution(argRat.String()))
	successorRF := fb.ensureSpecialPlaceholderSymbol(successorKey, "PolyGamma", successorArgStr)
	deriv := successorRF.Mul(dArg).Simplify()

	if varName, exists := fb.ExprMap[exprKey]; exists {
		if err := fb.promotePlaceholderToPrimitive(varName, deriv, ExtensionPolyGamma, argRat); err != nil {
			return nil, fmt.Errorf("failed to promote PolyGamma placeholder: %w", err)
		}
		if _, ok := fb.VarToExpr[varName]; !ok {
			fb.VarToExpr[varName] = ExtensionInfo{
				FuncName: "PolyGamma",
				ArgStr:   fmt.Sprintf("%s, %s", orderStr, fb.FormatWithSubstitution(argRat.String())),
			}
		}
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	polyRF := fb.ensureSpecialPlaceholderSymbol(exprKey, "PolyGamma", fmt.Sprintf("%s, %s", orderStr, fb.FormatWithSubstitution(argRat.String())))
	varName := fb.ExprMap[exprKey]
	if err := fb.promotePlaceholderToPrimitive(varName, deriv, ExtensionPolyGamma, argRat); err != nil {
		return nil, fmt.Errorf("failed to promote PolyGamma placeholder: %w", err)
	}
	fb.VarToExpr[varName] = ExtensionInfo{
		FuncName: "PolyGamma",
		ArgStr:   fmt.Sprintf("%s, %s", orderStr, fb.FormatWithSubstitution(argRat.String())),
	}
	return polyRF, nil
}

func (fb *FieldBuilder) buildEllipticF(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 2 {
		return nil, fmt.Errorf("EllipticF requires exactly 2 arguments, got %d", len(c.Args))
	}

	phiExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	modulusExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	exprKey := fmt.Sprintf("EllipticF(%s,%s)", formatExprKey(phiExpr), formatExprKey(modulusExpr))
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	phiRat, err := fb.Build(phiExpr)
	if err != nil {
		return nil, fmt.Errorf("EllipticF phase argument: %w", err)
	}
	modulusRat, err := fb.Build(modulusExpr)
	if err != nil {
		return nil, fmt.Errorf("EllipticF modulus argument: %w", err)
	}
	if !fb.Field.IsInConstantField(modulusRat) {
		return nil, fmt.Errorf("EllipticF modulus must lie in Const(K)")
	}

	dPhi := fb.Field.DerivOp.DerivRationalFunc(phiRat).Simplify()
	if dPhi.IsZero() {
		varName := fb.ensureSymbolicConstant(exprKey, "C", ExtensionInfo{
			FuncName: "EllipticF",
			ArgStr: fmt.Sprintf("%s, %s",
				fb.FormatWithSubstitution(phiRat.String()),
				fb.FormatWithSubstitution(modulusRat.String())),
		})
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	sinPhiSqExpr := ast.NewPower(ast.NewCall("sin", phiExpr), ast.NewNumberLiteral(big.NewRat(2, 1)))
	radicandExpr := ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(modulusExpr, sinPhiSqExpr))
	denominatorExpr := ast.NewCall("sqrt", radicandExpr)
	denominatorRat, err := fb.Build(normalizeForVerification(denominatorExpr, fb.baseVar))
	if err != nil {
		return nil, fmt.Errorf("EllipticF denominator sqrt construction failed: %w", err)
	}
	if denominatorRat.IsZero() {
		return nil, fmt.Errorf("EllipticF denominator is zero")
	}

	deriv := dPhi.Div(denominatorRat).Simplify()
	newVar := fb.NextVarName("s")
	if err := fb.Field.AddPrimitiveExtension(deriv, newVar); err != nil {
		return nil, fmt.Errorf("failed to add EllipticF extension: %w", err)
	}

	if ext := fb.Field.GetExtension(newVar); ext != nil {
		ext.Type = ExtensionEllipticF
		ext.Operand = phiRat
	}

	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "EllipticF",
		ArgStr: fmt.Sprintf("%s, %s",
			fb.FormatWithSubstitution(phiRat.String()),
			fb.FormatWithSubstitution(modulusRat.String())),
	}

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

func (fb *FieldBuilder) buildEllipticE(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 2 {
		return nil, fmt.Errorf("EllipticE requires exactly 2 arguments, got %d", len(c.Args))
	}

	phiExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	modulusExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	exprKey := fmt.Sprintf("EllipticE(%s,%s)", formatExprKey(phiExpr), formatExprKey(modulusExpr))
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	phiRat, err := fb.Build(phiExpr)
	if err != nil {
		return nil, fmt.Errorf("EllipticE phase argument: %w", err)
	}
	modulusRat, err := fb.Build(modulusExpr)
	if err != nil {
		return nil, fmt.Errorf("EllipticE modulus argument: %w", err)
	}
	if !fb.Field.IsInConstantField(modulusRat) {
		return nil, fmt.Errorf("EllipticE modulus must lie in Const(K)")
	}

	dPhi := fb.Field.DerivOp.DerivRationalFunc(phiRat).Simplify()
	if dPhi.IsZero() {
		varName := fb.ensureSymbolicConstant(exprKey, "C", ExtensionInfo{
			FuncName: "EllipticE",
			ArgStr: fmt.Sprintf("%s, %s",
				fb.FormatWithSubstitution(phiRat.String()),
				fb.FormatWithSubstitution(modulusRat.String())),
		})
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	sinPhiSqExpr := ast.NewPower(ast.NewCall("sin", phiExpr), ast.NewNumberLiteral(big.NewRat(2, 1)))
	radicandExpr := ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(modulusExpr, sinPhiSqExpr))
	sqrtExpr := ast.NewCall("sqrt", radicandExpr)
	sqrtRat, err := fb.Build(normalizeForVerification(sqrtExpr, fb.baseVar))
	if err != nil {
		return nil, fmt.Errorf("EllipticE radicand sqrt construction failed: %w", err)
	}

	deriv := dPhi.Mul(sqrtRat).Simplify()
	newVar := fb.NextVarName("s")
	if err := fb.Field.AddPrimitiveExtension(deriv, newVar); err != nil {
		return nil, fmt.Errorf("failed to add EllipticE extension: %w", err)
	}

	if ext := fb.Field.GetExtension(newVar); ext != nil {
		ext.Type = ExtensionEllipticE
		ext.Operand = phiRat
	}

	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "EllipticE",
		ArgStr: fmt.Sprintf("%s, %s",
			fb.FormatWithSubstitution(phiRat.String()),
			fb.FormatWithSubstitution(modulusRat.String())),
	}

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

func (fb *FieldBuilder) buildHypergeometric1F1(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 3 {
		return nil, fmt.Errorf("Hypergeometric1F1 requires exactly 3 arguments, got %d", len(c.Args))
	}

	aExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	bExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	zExpr := normalizeForVerification(c.Args[2], fb.baseVar)
	exprKey := fmt.Sprintf("Hypergeometric1F1(%s,%s,%s)", formatExprKey(aExpr), formatExprKey(bExpr), formatExprKey(zExpr))
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	aRat, err := fb.Build(aExpr)
	if err != nil {
		return nil, fmt.Errorf("Hypergeometric1F1 first argument: %w", err)
	}
	if !fb.Field.IsInConstantField(aRat) {
		return nil, fmt.Errorf("Hypergeometric1F1 first argument must lie in Const(K)")
	}

	bRat, err := fb.Build(bExpr)
	if err != nil {
		return nil, fmt.Errorf("Hypergeometric1F1 second argument: %w", err)
	}
	if !fb.Field.IsInConstantField(bRat) {
		return nil, fmt.Errorf("Hypergeometric1F1 second argument must lie in Const(K)")
	}
	if bRat.IsZero() {
		return nil, fmt.Errorf("Hypergeometric1F1 second argument must be nonzero")
	}

	zRat, err := fb.Build(zExpr)
	if err != nil {
		return nil, fmt.Errorf("Hypergeometric1F1 third argument: %w", err)
	}
	dZ := fb.Field.DerivOp.DerivRationalFunc(zRat).Simplify()
	if dZ.IsZero() {
		varName := fb.ensureSymbolicConstant(exprKey, "C", ExtensionInfo{
			FuncName: "Hypergeometric1F1",
			ArgStr: fmt.Sprintf("%s, %s, %s",
				fb.FormatWithSubstitution(aRat.String()),
				fb.FormatWithSubstitution(bRat.String()),
				fb.FormatWithSubstitution(zRat.String())),
		})
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	shiftedKey := fmt.Sprintf(
		"Hypergeometric1F1(%s,%s,%s)",
		formatExprKey(ast.NewAdd(aExpr, ast.NewNumberLiteral(big.NewRat(1, 1)))),
		formatExprKey(ast.NewAdd(bExpr, ast.NewNumberLiteral(big.NewRat(1, 1)))),
		formatExprKey(zExpr),
	)
	shiftedRF := fb.ensureSpecialPlaceholderSymbol(
		shiftedKey,
		"Hypergeometric1F1",
		fmt.Sprintf(
			"%s, %s, %s",
			fb.FormatWithSubstitution(aRat.Add(NewRationalOne()).String()),
			fb.FormatWithSubstitution(bRat.Add(NewRationalOne()).String()),
			fb.FormatWithSubstitution(zRat.String()),
		),
	)

	deriv := aRat.Div(bRat).Mul(shiftedRF).Mul(dZ).Simplify()
	if varName, exists := fb.ExprMap[exprKey]; exists {
		if err := fb.promotePlaceholderToPrimitive(varName, deriv, ExtensionPrimitive, zRat); err != nil {
			return nil, fmt.Errorf("failed to promote Hypergeometric1F1 placeholder: %w", err)
		}
		if _, ok := fb.VarToExpr[varName]; !ok {
			fb.VarToExpr[varName] = ExtensionInfo{
				FuncName: "Hypergeometric1F1",
				ArgStr: fmt.Sprintf("%s, %s, %s",
					fb.FormatWithSubstitution(aRat.String()),
					fb.FormatWithSubstitution(bRat.String()),
					fb.FormatWithSubstitution(zRat.String())),
			}
		}
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	rf := fb.ensureSpecialPlaceholderSymbol(exprKey, "Hypergeometric1F1", fmt.Sprintf("%s, %s, %s",
		fb.FormatWithSubstitution(aRat.String()),
		fb.FormatWithSubstitution(bRat.String()),
		fb.FormatWithSubstitution(zRat.String())))
	varName := fb.ExprMap[exprKey]
	if err := fb.promotePlaceholderToPrimitive(varName, deriv, ExtensionPrimitive, zRat); err != nil {
		return nil, fmt.Errorf("failed to promote Hypergeometric1F1 placeholder: %w", err)
	}
	fb.VarToExpr[varName] = ExtensionInfo{
		FuncName: "Hypergeometric1F1",
		ArgStr: fmt.Sprintf("%s, %s, %s",
			fb.FormatWithSubstitution(aRat.String()),
			fb.FormatWithSubstitution(bRat.String()),
			fb.FormatWithSubstitution(zRat.String())),
	}

	return rf, nil
}

func (fb *FieldBuilder) buildHypergeometricU(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 3 {
		return nil, fmt.Errorf("HypergeometricU requires exactly 3 arguments, got %d", len(c.Args))
	}

	aExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	bExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	zExpr := normalizeForVerification(c.Args[2], fb.baseVar)
	exprKey := fmt.Sprintf("HypergeometricU(%s,%s,%s)", formatExprKey(aExpr), formatExprKey(bExpr), formatExprKey(zExpr))
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	aRat, err := fb.Build(aExpr)
	if err != nil {
		return nil, fmt.Errorf("HypergeometricU first argument: %w", err)
	}
	if !fb.Field.IsInConstantField(aRat) {
		return nil, fmt.Errorf("HypergeometricU first argument must lie in Const(K)")
	}

	bRat, err := fb.Build(bExpr)
	if err != nil {
		return nil, fmt.Errorf("HypergeometricU second argument: %w", err)
	}
	if !fb.Field.IsInConstantField(bRat) {
		return nil, fmt.Errorf("HypergeometricU second argument must lie in Const(K)")
	}

	zRat, err := fb.Build(zExpr)
	if err != nil {
		return nil, fmt.Errorf("HypergeometricU third argument: %w", err)
	}
	dZ := fb.Field.DerivOp.DerivRationalFunc(zRat).Simplify()
	if dZ.IsZero() {
		varName := fb.ensureSymbolicConstant(exprKey, "C", ExtensionInfo{
			FuncName: "HypergeometricU",
			ArgStr: fmt.Sprintf("%s, %s, %s",
				fb.FormatWithSubstitution(aRat.String()),
				fb.FormatWithSubstitution(bRat.String()),
				fb.FormatWithSubstitution(zRat.String())),
		})
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	shiftedKey := fmt.Sprintf(
		"HypergeometricU(%s,%s,%s)",
		formatExprKey(ast.NewAdd(aExpr, ast.NewNumberLiteral(big.NewRat(1, 1)))),
		formatExprKey(ast.NewAdd(bExpr, ast.NewNumberLiteral(big.NewRat(1, 1)))),
		formatExprKey(zExpr),
	)
	shiftedRF := fb.ensureSpecialPlaceholderSymbol(
		shiftedKey,
		"HypergeometricU",
		fmt.Sprintf(
			"%s, %s, %s",
			fb.FormatWithSubstitution(aRat.Add(NewRationalOne()).String()),
			fb.FormatWithSubstitution(bRat.Add(NewRationalOne()).String()),
			fb.FormatWithSubstitution(zRat.String()),
		),
	)

	deriv := aRat.Neg().Mul(shiftedRF).Mul(dZ).Simplify()
	if varName, exists := fb.ExprMap[exprKey]; exists {
		if err := fb.promotePlaceholderToPrimitive(varName, deriv, ExtensionPrimitive, zRat); err != nil {
			return nil, fmt.Errorf("failed to promote HypergeometricU placeholder: %w", err)
		}
		if _, ok := fb.VarToExpr[varName]; !ok {
			fb.VarToExpr[varName] = ExtensionInfo{
				FuncName: "HypergeometricU",
				ArgStr: fmt.Sprintf("%s, %s, %s",
					fb.FormatWithSubstitution(aRat.String()),
					fb.FormatWithSubstitution(bRat.String()),
					fb.FormatWithSubstitution(zRat.String())),
			}
		}
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	rf := fb.ensureSpecialPlaceholderSymbol(exprKey, "HypergeometricU", fmt.Sprintf("%s, %s, %s",
		fb.FormatWithSubstitution(aRat.String()),
		fb.FormatWithSubstitution(bRat.String()),
		fb.FormatWithSubstitution(zRat.String())))
	varName := fb.ExprMap[exprKey]
	if err := fb.promotePlaceholderToPrimitive(varName, deriv, ExtensionPrimitive, zRat); err != nil {
		return nil, fmt.Errorf("failed to promote HypergeometricU placeholder: %w", err)
	}
	fb.VarToExpr[varName] = ExtensionInfo{
		FuncName: "HypergeometricU",
		ArgStr: fmt.Sprintf("%s, %s, %s",
			fb.FormatWithSubstitution(aRat.String()),
			fb.FormatWithSubstitution(bRat.String()),
			fb.FormatWithSubstitution(zRat.String())),
	}

	return rf, nil
}

func (fb *FieldBuilder) buildWhittakerM(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 3 {
		return nil, fmt.Errorf("WhittakerM requires exactly 3 arguments, got %d", len(c.Args))
	}
	reduced := reduceWhittakerMDefinitionAST(
		normalizeForVerification(c.Args[0], fb.baseVar),
		normalizeForVerification(c.Args[1], fb.baseVar),
		normalizeForVerification(c.Args[2], fb.baseVar),
	)
	if reduced == nil {
		return nil, fmt.Errorf("failed to reduce WhittakerM to confluent hypergeometric definition")
	}
	return fb.Build(reduced)
}

func (fb *FieldBuilder) buildWhittakerW(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 3 {
		return nil, fmt.Errorf("WhittakerW requires exactly 3 arguments, got %d", len(c.Args))
	}
	kExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	mExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	zExpr := normalizeForVerification(c.Args[2], fb.baseVar)
	reduced := reduceWhittakerWToGammaIncAST(kExpr, mExpr, zExpr)
	if reduced == nil {
		reduced = reduceWhittakerWDefinitionAST(kExpr, mExpr, zExpr)
	}
	if reduced == nil {
		return nil, fmt.Errorf("failed to reduce WhittakerW to confluent hypergeometric definition")
	}
	return fb.Build(reduced)
}

func (fb *FieldBuilder) buildFresnelS(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "FresnelS", ExtensionFresnelS, func(_ ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}
		argSqExpr := ast.NewPower(c.Args[0], ast.NewNumberLiteral(big.NewRat(2, 1)))
		halfPiArgSqExpr := ast.NewMul(
			ast.NewDiv(&ast.Symbol{Name: "pi"}, ast.NewNumberLiteral(big.NewRat(2, 1))),
			argSqExpr,
		)
		sinArgSq, err := fb.buildSin(&ast.CallExpr{Callee: &ast.Symbol{Name: "sin"}, Args: []ast.Expr{halfPiArgSqExpr}})
		if err != nil {
			return nil, fmt.Errorf("FresnelS: failed to build sin(pi*u^2/2): %w", err)
		}
		return sinArgSq.Mul(dArg).Simplify(), nil
	})
}

func (fb *FieldBuilder) buildFresnelC(c *ast.CallExpr) (*RationalFunc, error) {
	return fb.buildSpecialPrimitiveUnary(c, "FresnelC", ExtensionFresnelC, func(_ ast.Expr, argRat *RationalFunc) (*RationalFunc, error) {
		dArg := fb.Field.DerivOp.DerivRationalFunc(argRat).Simplify()
		if dArg.IsZero() {
			return rationalZero, nil
		}
		argSqExpr := ast.NewPower(c.Args[0], ast.NewNumberLiteral(big.NewRat(2, 1)))
		halfPiArgSqExpr := ast.NewMul(
			ast.NewDiv(&ast.Symbol{Name: "pi"}, ast.NewNumberLiteral(big.NewRat(2, 1))),
			argSqExpr,
		)
		cosArgSq, err := fb.buildCos(&ast.CallExpr{Callee: &ast.Symbol{Name: "cos"}, Args: []ast.Expr{halfPiArgSqExpr}})
		if err != nil {
			return nil, fmt.Errorf("FresnelC: failed to build cos(pi*u^2/2): %w", err)
		}
		return cosArgSq.Mul(dArg).Simplify(), nil
	})
}

func (fb *FieldBuilder) buildGammaInc(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 2 {
		return nil, fmt.Errorf("GammaInc requires exactly 2 arguments, got %d", len(c.Args))
	}

	aExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	uExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	exprKey := fmt.Sprintf("GammaInc(%s,%s)", formatExprKey(aExpr), formatExprKey(uExpr))
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	aRat, err := fb.Build(aExpr)
	if err != nil {
		return nil, fmt.Errorf("GammaInc order argument: %w", err)
	}
	if !fb.Field.IsInConstantField(aRat) {
		return nil, fmt.Errorf("GammaInc first argument must lie in Const(K)")
	}

	uRat, err := fb.Build(uExpr)
	if err != nil {
		return nil, fmt.Errorf("GammaInc variable argument: %w", err)
	}

	dU := fb.Field.DerivOp.DerivRationalFunc(uRat).Simplify()
	if dU.IsZero() {
		varName := fb.ensureSymbolicConstant(exprKey, "C", ExtensionInfo{
			FuncName: "GammaInc",
			ArgStr: fmt.Sprintf("%s, %s",
				fb.FormatWithSubstitution(aRat.String()),
				fb.FormatWithSubstitution(uRat.String())),
		})
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	var aMinusOneExpr ast.Expr = ast.NewSub(aExpr, ast.NewNumberLiteral(big.NewRat(1, 1)))
	if aRatValue, ok := rationalFuncAsRat(aRat.Simplify()); ok {
		aMinusOneExpr = ast.NewNumberLiteral(new(big.Rat).Sub(aRatValue, big.NewRat(1, 1)))
	}
	uPowExpr := ast.NewPower(uExpr, aMinusOneExpr)
	uPowRat, err := fb.Build(normalizeForVerification(uPowExpr, fb.baseVar))
	if err != nil {
		return nil, fmt.Errorf("GammaInc: failed to build u^(a-1): %w", err)
	}

	negUExpr := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: uExpr}
	expNegURat, err := fb.buildExp(&ast.CallExpr{Callee: &ast.Symbol{Name: "exp"}, Args: []ast.Expr{negUExpr}})
	if err != nil {
		return nil, fmt.Errorf("GammaInc: failed to build exp(-u): %w", err)
	}

	deriv := expNegURat.Mul(uPowRat).Mul(dU).Neg().Simplify()

	newVar := fb.NextVarName("s")
	if err := fb.Field.AddPrimitiveExtension(deriv, newVar); err != nil {
		return nil, fmt.Errorf("failed to add GammaInc extension: %w", err)
	}

	if ext := fb.Field.GetExtension(newVar); ext != nil {
		ext.Type = ExtensionGammaInc
		ext.Operand = uRat
	}

	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "GammaInc",
		ArgStr: fmt.Sprintf("%s, %s",
			fb.FormatWithSubstitution(aRat.String()),
			fb.FormatWithSubstitution(uRat.String())),
	}

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

func (fb *FieldBuilder) buildIncompleteBeta(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 3 {
		return nil, fmt.Errorf("IncompleteBeta requires exactly 3 arguments, got %d", len(c.Args))
	}

	aExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	bExpr := normalizeForVerification(c.Args[1], fb.baseVar)
	uExpr := normalizeForVerification(c.Args[2], fb.baseVar)
	exprKey := fmt.Sprintf("IncompleteBeta(%s,%s,%s)", formatExprKey(aExpr), formatExprKey(bExpr), formatExprKey(uExpr))
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	aRat, err := fb.Build(aExpr)
	if err != nil {
		return nil, fmt.Errorf("IncompleteBeta first argument: %w", err)
	}
	if !fb.Field.IsInConstantField(aRat) {
		return nil, fmt.Errorf("IncompleteBeta first argument must lie in Const(K)")
	}
	bRat, err := fb.Build(bExpr)
	if err != nil {
		return nil, fmt.Errorf("IncompleteBeta second argument: %w", err)
	}
	if !fb.Field.IsInConstantField(bRat) {
		return nil, fmt.Errorf("IncompleteBeta second argument must lie in Const(K)")
	}

	uRat, err := fb.Build(uExpr)
	if err != nil {
		return nil, fmt.Errorf("IncompleteBeta variable argument: %w", err)
	}
	dU := fb.Field.DerivOp.DerivRationalFunc(uRat).Simplify()
	if dU.IsZero() {
		varName := fb.ensureSymbolicConstant(exprKey, "C", ExtensionInfo{
			FuncName: "IncompleteBeta",
			ArgStr: fmt.Sprintf("%s, %s, %s",
				fb.FormatWithSubstitution(aRat.String()),
				fb.FormatWithSubstitution(bRat.String()),
				fb.FormatWithSubstitution(uRat.String())),
		})
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	var aMinusOneExpr ast.Expr = ast.NewSub(aExpr, ast.NewNumberLiteral(big.NewRat(1, 1)))
	if aRatVal, ok := rationalFuncAsRat(aRat.Simplify()); ok {
		aMinusOneExpr = ast.NewNumberLiteral(new(big.Rat).Sub(aRatVal, big.NewRat(1, 1)))
	}
	var bMinusOneExpr ast.Expr = ast.NewSub(bExpr, ast.NewNumberLiteral(big.NewRat(1, 1)))
	if bRatVal, ok := rationalFuncAsRat(bRat.Simplify()); ok {
		bMinusOneExpr = ast.NewNumberLiteral(new(big.Rat).Sub(bRatVal, big.NewRat(1, 1)))
	}

	uPowExpr := ast.NewPower(uExpr, aMinusOneExpr)
	uPowRat, err := fb.Build(normalizeForVerification(uPowExpr, fb.baseVar))
	if err != nil {
		return nil, fmt.Errorf("IncompleteBeta: failed to build u^(a-1): %w", err)
	}
	oneMinusUExpr := ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), uExpr)
	oneMinusPowExpr := ast.NewPower(oneMinusUExpr, bMinusOneExpr)
	oneMinusPowRat, err := fb.Build(normalizeForVerification(oneMinusPowExpr, fb.baseVar))
	if err != nil {
		return nil, fmt.Errorf("IncompleteBeta: failed to build (1-u)^(b-1): %w", err)
	}

	deriv := uPowRat.Mul(oneMinusPowRat).Mul(dU).Simplify()

	newVar := fb.NextVarName("s")
	if err := fb.Field.AddPrimitiveExtension(deriv, newVar); err != nil {
		return nil, fmt.Errorf("failed to add IncompleteBeta extension: %w", err)
	}
	if ext := fb.Field.GetExtension(newVar); ext != nil {
		ext.Type = ExtensionIncompleteBeta
		ext.Operand = uRat
	}

	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "IncompleteBeta",
		ArgStr: fmt.Sprintf("%s, %s, %s",
			fb.FormatWithSubstitution(aRat.String()),
			fb.FormatWithSubstitution(bRat.String()),
			fb.FormatWithSubstitution(uRat.String())),
	}

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

func (fb *FieldBuilder) buildGammaLower(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 2 {
		return nil, fmt.Errorf("gamma (lower incomplete) requires exactly 2 arguments, got %d", len(c.Args))
	}

	gammaConstCall := &ast.CallExpr{
		Callee: &ast.Symbol{Name: "Gamma"},
		Args:   []ast.Expr{c.Args[0]},
	}
	gammaConst, err := fb.buildGammaConstant(gammaConstCall)
	if err != nil {
		return nil, fmt.Errorf("gamma: failed to build complete-gamma constant term: %w", err)
	}

	upperCall := &ast.CallExpr{
		Callee: &ast.Symbol{Name: "GammaInc"},
		Args:   []ast.Expr{c.Args[0], c.Args[1]},
	}
	upperRF, err := fb.buildGammaInc(upperCall)
	if err != nil {
		return nil, fmt.Errorf("gamma: failed to build upper incomplete gamma complement: %w", err)
	}
	return gammaConst.Sub(upperRF).Simplify(), nil
}

func (fb *FieldBuilder) buildGammaConstant(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("Gamma requires exactly 1 argument, got %d", len(c.Args))
	}
	argExpr := normalizeForVerification(c.Args[0], fb.baseVar)
	argRat, err := fb.Build(argExpr)
	if err != nil {
		return nil, fmt.Errorf("Gamma argument: %w", err)
	}
	if !fb.Field.IsInConstantField(argRat) {
		return nil, fmt.Errorf("Gamma argument must lie in Const(K)")
	}
	exprKey := fmt.Sprintf("Gamma(%s)", formatExprKey(argExpr))
	argStr := fb.FormatWithSubstitution(argRat.String())
	varName := fb.ensureSymbolicConstant(exprKey, "C", ExtensionInfo{
		FuncName: "Gamma",
		ArgStr:   argStr,
	})
	return NewRationalFunc(NewPolyVar(varName), polyOne), nil
}
