package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateAffineTrigWithParams integrates simple trig/hyperbolic calls where the argument is
// affine in the base variable with a *symbolic* constant slope (e.g. a*x+b, pi*x).
//
// This is a small, curated “kept pattern” set: it avoids heavy tower construction and prevents
// regressions when the full pipeline is conservative about symbolic constants.
func tryIntegrateAffineTrigWithParams(expr ast.Expr, variable string, params []string) (string, bool) {
	if out, ok := tryIntegrateAffineTrigPowerOrReciprocalWithParams(expr, variable, params); ok {
		return out, true
	}

	call, ok := expr.(*ast.CallExpr)
	outerCoeff := big.NewRat(1, 1)
	outerCoeffStr := "1"

	// Allow a constant coefficient in front: c*f(arg) where c is numeric or a declared parameter.
	if !ok {
		if mul, okMul := expr.(*ast.BinaryExpr); okMul && mul != nil && mul.Op == ast.BinaryMul {
			if cStr, okC := matchConstFactorString(mul.Left, variable, params); okC {
				if cRat, okNum := extractNumericConstant(mul.Left); okNum {
					outerCoeff = cRat
				} else {
					outerCoeff = nil
				}
				outerCoeffStr = cStr
				call, ok = mul.Right.(*ast.CallExpr)
			} else if cStr, okC := matchConstFactorString(mul.Right, variable, params); okC {
				if cRat, okNum := extractNumericConstant(mul.Right); okNum {
					outerCoeff = cRat
				} else {
					outerCoeff = nil
				}
				outerCoeffStr = cStr
				call, ok = mul.Left.(*ast.CallExpr)
			}
		}
	}

	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}

	fn := strings.ToLower(call.Callee.Name)
	argExpr := call.Args[0]
	argStr := formatExpr(argExpr)

	scaleExpr, scaleStr, scaleRat, ok := matchAffineSlope(argExpr, variable, params)
	if !ok || scaleStr == "" {
		return "", false
	}
	_ = scaleExpr

	type trigRule struct {
		fn        string
		resultFn  string
		sign      int  // +1 or -1
		isLogRule bool // tan/tanh-like
	}

	rules := []trigRule{
		{fn: "sin", resultFn: "cos", sign: -1},
		{fn: "cos", resultFn: "sin", sign: 1},
		{fn: "sinh", resultFn: "cosh", sign: 1},
		{fn: "cosh", resultFn: "sinh", sign: 1},
		// Use log(cos(...)) rather than log|cos(...)|: the latter is not parseable by
		// our expression grammar, and the former differentiates to -tan(...) exactly.
		{fn: "tan", resultFn: "log(cos)", sign: -1, isLogRule: true},
		{fn: "tanh", resultFn: "log(cosh)", sign: 1, isLogRule: true},
	}

	var rule *trigRule
	for i := range rules {
		if rules[i].fn == fn {
			rule = &rules[i]
			break
		}
	}
	if rule == nil {
		return "", false
	}

	coeffStr := combineOuterAndSlope(outerCoeffStr, outerCoeff, scaleStr, scaleRat, rule.sign)
	if coeffStr == "" {
		return "", false
	}

	var base string
	if rule.isLogRule {
		switch rule.resultFn {
		case "log(cos)":
			base = "log(cos(" + argStr + "))"
		case "log(cosh)":
			base = "log(cosh(" + argStr + "))"
		default:
			return "", false
		}
	} else {
		base = fmt.Sprintf("%s(%s)", rule.resultFn, argStr)
	}

	if coeffStr == "1" {
		return base, true
	}
	if coeffStr == "-1" {
		return "-" + base, true
	}
	return "(" + coeffStr + ")*" + base, true
}

func matchConstFactorString(expr ast.Expr, variable string, params []string) (string, bool) {
	if expr == nil {
		return "", false
	}
	if _, ok := extractNumericConstant(expr); ok {
		return formatExpr(expr), true
	}
	if sym, ok := expr.(*ast.Symbol); ok && sym != nil {
		for _, p := range params {
			if sym.Name == p {
				return sym.Name, true
			}
		}
	}
	if !exprContainsSymbol(expr, variable) {
		return formatExpr(expr), true
	}
	return "", false
}

func matchAffineSlope(arg ast.Expr, variable string, params []string) (ast.Expr, string, *big.Rat, bool) {
	if arg == nil {
		return nil, "", nil, false
	}

	// a*x + b or a*x - b
	if b, ok := arg.(*ast.BinaryExpr); ok && b != nil && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
		leftHasVar := exprContainsSymbol(b.Left, variable)
		rightHasVar := exprContainsSymbol(b.Right, variable)
		if leftHasVar == rightHasVar {
			return nil, "", nil, false
		}
		var lin ast.Expr
		if leftHasVar {
			lin = b.Left
		} else {
			lin = b.Right
		}
		scaleExpr, scaleStr, scaleRat, ok := matchAffineSlope(lin, variable, params)
		if !ok {
			return nil, "", nil, false
		}
		if b.Op == ast.BinarySub && rightHasVar {
			return negateAffineSlope(scaleExpr, scaleStr, scaleRat)
		}
		return scaleExpr, scaleStr, scaleRat, true
	}

	// a*x
	if m, ok := arg.(*ast.BinaryExpr); ok && m != nil && m.Op == ast.BinaryMul {
		if isSymbolNamed(m.Left, variable) && !exprContainsSymbol(m.Right, variable) {
			return m.Right, formatExpr(m.Right), numericOrNil(m.Right), true
		}
		if isSymbolNamed(m.Right, variable) && !exprContainsSymbol(m.Left, variable) {
			return m.Left, formatExpr(m.Left), numericOrNil(m.Left), true
		}
		return nil, "", nil, false
	}

	// (a*x)/c — division by a variable-free divisor is just the affine slope a/c. Without
	// this a half-angle argument (x/2, or pi/2 - x/2 after the cos -> sin(pi/2-u) rewrite)
	// is not recognized as affine at all, and callers needing the exact 1/slope Jacobian
	// fall through to a path that mis-scales it: log(cos(x/2)) shipped a Clausen primitive
	// wrong by a factor of 2, which skip-as-valid verification could not catch
	// (Ferratica-nt4u).
	if d, ok := arg.(*ast.BinaryExpr); ok && d != nil && d.Op == ast.BinaryDiv {
		if exprContainsSymbol(d.Left, variable) && !exprContainsSymbol(d.Right, variable) {
			innerExpr, _, innerRat, innerOK := matchAffineSlope(d.Left, variable, params)
			if innerOK && innerExpr != nil {
				if divRat := numericOrNil(d.Right); divRat != nil && divRat.Sign() != 0 {
					var slopeRat *big.Rat
					if innerRat != nil {
						slopeRat = new(big.Rat).Quo(innerRat, divRat)
					}
					if slopeRat != nil {
						lit := &ast.NumberLiteral{Value: slopeRat}
						return lit, formatExpr(lit), slopeRat, true
					}
				}
				scaleExpr := ast.NewDiv(innerExpr, cloneExprAST(d.Right))
				return scaleExpr, formatExpr(scaleExpr), nil, true
			}
		}
	}

	// x
	if isSymbolNamed(arg, variable) {
		return &ast.NumberLiteral{Value: big.NewRat(1, 1)}, "1", big.NewRat(1, 1), true
	}

	// (c)*x where c is a declared parameter
	if sym, ok := arg.(*ast.Symbol); ok && sym != nil {
		// Not linear in x.
		_ = sym
	}

	return nil, "", nil, false
}

func negateAffineSlope(expr ast.Expr, str string, rat *big.Rat) (ast.Expr, string, *big.Rat, bool) {
	if str == "" {
		return nil, "", nil, false
	}
	negExpr := negateExprAST(expr)
	negStr := strings.TrimSpace(formatExpr(negExpr))
	if negStr == "" {
		if strings.HasPrefix(str, "-") {
			negStr = strings.TrimPrefix(str, "-")
		} else {
			negStr = "-(" + str + ")"
		}
	}
	var negRat *big.Rat
	if rat != nil {
		negRat = new(big.Rat).Neg(rat)
	}
	return negExpr, negStr, negRat, true
}

func tryIntegrateAffineTrigPowerOrReciprocalWithParams(expr ast.Expr, variable string, params []string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryDiv {
		numStr, ok := matchConstFactorString(bin.Left, variable, params)
		if ok {
			if fn, arg, power, ok := matchTrigPowerExpr(bin.Right); ok {
				return integrateAffineTrigReciprocalPower(fn, arg, power, numStr, variable, params)
			}
		}
	}

	if fn, arg, power, ok := matchTrigPowerExpr(expr); ok {
		return integrateAffineTrigDirectPower(fn, arg, power, variable, params)
	}

	return "", false
}

func matchTrigPowerExpr(expr ast.Expr) (string, ast.Expr, int, bool) {
	call, ok := expr.(*ast.CallExpr)
	if ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		fn := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		return fn, call.Args[0], 1, true
	}

	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return "", nil, 0, false
	}
	call, ok = pow.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, 0, false
	}
	exp, ok := extractSimpleRationalLiteral(pow.Right)
	if !ok || exp == nil || !exp.IsInt() || exp.Sign() <= 0 {
		return "", nil, 0, false
	}
	n, err := bigIntToIntChecked(exp.Num(), "trig power")
	if err != nil || n <= 0 || n > 12 {
		return "", nil, 0, false
	}
	fn := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	return fn, call.Args[0], n, true
}

func integrateAffineTrigReciprocalPower(fn string, arg ast.Expr, power int, outerStr string, variable string, params []string) (string, bool) {
	argStr, slopeStr, slopeRat, ok := affineTrigArgStringAndSlope(arg, variable, params)
	if !ok {
		return "", false
	}
	outerRat := numericOrNilString(outerStr)

	switch fn {
	case "sin":
		switch power {
		case 1:
			return scaleAffineTrigBase(outerStr, outerRat, slopeStr, slopeRat, 1, "log(tan((1/2)*("+argStr+")))")
		case 2:
			return scaleAffineTrigBase(outerStr, outerRat, slopeStr, slopeRat, -1, "cot("+argStr+")")
		}
	case "cos":
		switch power {
		case 1:
			return scaleAffineTrigBase(outerStr, outerRat, slopeStr, slopeRat, 1, "log(sec("+argStr+") + tan("+argStr+"))")
		case 2:
			return scaleAffineTrigBase(outerStr, outerRat, slopeStr, slopeRat, 1, "tan("+argStr+")")
		}
	case "tan":
		switch power {
		case 1:
			return scaleAffineTrigBase(outerStr, outerRat, slopeStr, slopeRat, 1, "log(sin("+argStr+"))")
		case 2:
			first, ok := scaleAffineTrigBase(outerStr, outerRat, slopeStr, slopeRat, -1, "cot("+argStr+")")
			if !ok {
				return "", false
			}
			second := formatAffineTrigPrimitiveTerm(outerStr, outerRat, -1, variable)
			return joinSignedTerms([]string{first, second}), true
		}
	}
	return "", false
}

func integrateAffineTrigDirectPower(fn string, arg ast.Expr, power int, variable string, params []string) (string, bool) {
	argStr, slopeStr, slopeRat, ok := affineTrigArgStringAndSlope(arg, variable, params)
	if !ok {
		return "", false
	}

	switch fn {
	case "cot":
		if power == 1 {
			return scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, "log(sin("+argStr+"))")
		}
	case "sec":
		switch power {
		case 1:
			return scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, "log(sec("+argStr+") + tan("+argStr+"))")
		case 2:
			return scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, "tan("+argStr+")")
		}
	case "csc":
		switch power {
		case 1:
			return scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, "log(tan((1/2)*("+argStr+")))")
		case 2:
			return scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, -1, "cot("+argStr+")")
		}
	case "sin":
		switch power {
		case 2:
			osc, ok := scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, -1, "sin(2*("+argStr+"))")
			if !ok {
				return "", false
			}
			osc = "(" + osc + ")/4"
			return joinSignedTerms([]string{"(1/2)*" + variable, osc}), true
		case 3:
			base := "((1/3)*cos(" + argStr + ")^3 - cos(" + argStr + "))"
			return scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, base)
		}
	case "cos":
		switch power {
		case 2:
			osc, ok := scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, "sin(2*("+argStr+"))")
			if !ok {
				return "", false
			}
			osc = "(" + osc + ")/4"
			return joinSignedTerms([]string{"(1/2)*" + variable, osc}), true
		case 3:
			base := "(sin(" + argStr + ") - (1/3)*sin(" + argStr + ")^3)"
			return scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, base)
		}
	case "tan":
		if power == 2 {
			first, ok := scaleAffineTrigBase("1", big.NewRat(1, 1), slopeStr, slopeRat, 1, "tan("+argStr+")")
			if !ok {
				return "", false
			}
			return joinSignedTerms([]string{first, "-" + variable}), true
		}
	}

	return "", false
}

func affineTrigArgStringAndSlope(arg ast.Expr, variable string, params []string) (string, string, *big.Rat, bool) {
	argStr := strings.TrimSpace(formatExpr(arg))
	if argStr == "" {
		return "", "", nil, false
	}
	_, slopeStr, slopeRat, ok := matchAffineSlope(arg, variable, params)
	if !ok || slopeStr == "" {
		return "", "", nil, false
	}
	return argStr, slopeStr, slopeRat, true
}

func numericOrNilString(s string) *big.Rat {
	s = strings.TrimSpace(s)
	s = strings.TrimPrefix(strings.TrimSuffix(s, ")"), "(")
	if r, ok := new(big.Rat).SetString(s); ok {
		return r
	}
	return nil
}

func scaleAffineTrigBase(outerStr string, outerRat *big.Rat, slopeStr string, slopeRat *big.Rat, sign int, base string) (string, bool) {
	coeff := combineOuterAndSlope(outerStr, outerRat, slopeStr, slopeRat, sign)
	if coeff == "" {
		return "", false
	}
	return formatAffineTrigPrimitiveTerm(coeff, numericOrNilString(coeff), 1, base), true
}

func formatAffineTrigPrimitiveTerm(coeffStr string, coeffRat *big.Rat, sign int, base string) string {
	if coeffStr == "" {
		coeffStr = "1"
	}
	if sign < 0 {
		if coeffRat != nil {
			coeffRat = new(big.Rat).Neg(coeffRat)
			coeffStr = formatRational(coeffRat)
		} else if coeffStr == "1" {
			coeffStr = "-1"
		} else if strings.HasPrefix(coeffStr, "-") {
			coeffStr = strings.TrimPrefix(coeffStr, "-")
		} else {
			coeffStr = "-(" + coeffStr + ")"
		}
	}
	if coeffStr == "1" {
		return base
	}
	if coeffStr == "-1" {
		return "-" + base
	}
	return "(" + coeffStr + ")*" + base
}

func numericOrNil(expr ast.Expr) *big.Rat {
	if r, ok := extractNumericConstant(expr); ok {
		return r
	}
	return nil
}

func combineOuterAndSlope(outerStr string, outerRat *big.Rat, slopeStr string, slopeRat *big.Rat, sign int) string {
	if slopeStr == "" {
		return ""
	}
	if outerStr == "" {
		outerStr = "1"
	}

	// Fully numeric case.
	if outerRat != nil && slopeRat != nil && slopeRat.Sign() != 0 {
		coef := new(big.Rat).Quo(outerRat, slopeRat)
		if sign < 0 {
			coef.Neg(coef)
		}
		return formatRational(coef)
	}

	// Symbolic division.
	num := outerStr
	den := slopeStr
	if sign < 0 {
		if num == "1" {
			num = "-1"
		} else if strings.HasPrefix(num, "-") {
			num = strings.TrimPrefix(num, "-")
		} else {
			num = "-" + num
		}
	}

	// If denominator is 1, just return numerator.
	if den == "1" {
		return num
	}
	return num + "/(" + den + ")"
}

// tryIntegrateSqrtOneMinusCos returns a branch-free closed form for sqrt(1-cos(x))
// using the identity 1 - cos(x) = 2*sin(x/2)^2, ignoring absolute values.
func tryIntegrateSqrtOneMinusCos(expr ast.Expr, variable string) (string, bool) {
	call, ok := isSqrtCall(expr)
	if !ok || call == nil || len(call.Args) != 1 {
		return "", false
	}
	b, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || b == nil {
		return "", false
	}

	var cosArg ast.Expr
	opWasAdd := false
	switch b.Op {
	case ast.BinarySub:
		// 1 - cos(x)
		if !isOneLiteral(b.Left) {
			return "", false
		}
		cosArg = b.Right
	case ast.BinaryAdd:
		opWasAdd = true
		// 1 + (-cos(x)) or (-cos(x)) + 1
		if isOneLiteral(b.Left) {
			cosArg = b.Right
		} else if isOneLiteral(b.Right) {
			cosArg = b.Left
		} else {
			return "", false
		}
	default:
		return "", false
	}

	// Accept either cos(x) (when op is '-') or -cos(x) (when op is '+').
	negated := false
	if u, ok := cosArg.(*ast.UnaryExpr); ok && u != nil && u.Op == ast.UnaryMinus {
		negated = true
		cosArg = u.Expr
	}
	if m, ok := cosArg.(*ast.BinaryExpr); ok && m != nil && m.Op == ast.BinaryMul {
		// (-1)*cos(x)
		if n, ok := m.Left.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(-1, 1)) == 0 {
			negated = true
			cosArg = m.Right
		} else if n, ok := m.Right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Cmp(big.NewRat(-1, 1)) == 0 {
			negated = true
			cosArg = m.Left
		}
	}

	cosCall, ok := cosArg.(*ast.CallExpr)
	if !ok || cosCall == nil || cosCall.Callee == nil || strings.ToLower(cosCall.Callee.Name) != "cos" || len(cosCall.Args) != 1 {
		return "", false
	}
	if !isSymbolNamed(cosCall.Args[0], variable) {
		return "", false
	}
	if opWasAdd && !negated {
		// sqrt(1 + cos(x)) is not handled here.
		return "", false
	}
	if !opWasAdd && negated {
		return "", false
	}
	// sqrt(1-cos(x)) = sqrt(2)*sin(x/2) (up to sign), so integral is -2*sqrt(2)*cos(x/2).
	return "(-2*sqrt(2))*cos(" + variable + "/2)", true
}

func exprContainsSymbol(expr ast.Expr, name string) bool {
	if expr == nil || name == "" {
		return false
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		return e != nil && e.Name == name
	case *ast.NumberLiteral:
		return false
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return exprContainsSymbol(e.Expr, name)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		return exprContainsSymbol(e.Left, name) || exprContainsSymbol(e.Right, name)
	case *ast.CallExpr:
		if e == nil {
			return false
		}
		for _, a := range e.Args {
			if exprContainsSymbol(a, name) {
				return true
			}
		}
		return false
	default:
		return false
	}
}
