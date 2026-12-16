package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateConstantWrtVar integrates expressions independent of the base variable:
// ∫ c dx = c*x (with c possibly symbolic but D(c)=0).
func tryIntegrateConstantWrtVar(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !isConstantWrtVar(expr, variable) {
		return "", false
	}

	simplified := simplifyKnownPiTrigConstantAST(expr)
	simplified = simplifyKnownConstantCallsAST(simplified)
	simplified = simplifyOutputAST(simplified, variable)

	if lit, ok := simplified.(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil && lit.Value.Sign() == 0 {
		return "0", true
	}

	cStr := strings.TrimSpace(formatExpr(simplified))
	if cStr == "" || cStr == "0" {
		return "0", true
	}
	if cStr == "1" {
		return variable, true
	}
	if cStr == "-1" {
		return "-" + variable, true
	}
	if needsParens(cStr) {
		cStr = "(" + cStr + ")"
	}
	return cStr + "*" + variable, true
}

func simplifyKnownConstantCallsAST(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		inner := simplifyKnownConstantCallsAST(e.Expr)
		if n, ok := inner.(*ast.NumberLiteral); ok && n != nil && n.Value != nil {
			if e.Op == ast.UnaryMinus {
				return ast.NewNumberLiteral(new(big.Rat).Neg(n.Value))
			}
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		left := simplifyKnownConstantCallsAST(e.Left)
		right := simplifyKnownConstantCallsAST(e.Right)
		ln, lok := left.(*ast.NumberLiteral)
		rn, rok := right.(*ast.NumberLiteral)
		if e.Op == ast.BinaryPow && rok && rn != nil && rn.Value != nil && !rn.Value.IsInt() {
			right = explicitRationalExponentAST(rn.Value)
			rok = false
		}
		if lok && rok && ln != nil && rn != nil && ln.Value != nil && rn.Value != nil {
			switch e.Op {
			case ast.BinaryAdd:
				return ast.NewNumberLiteral(new(big.Rat).Add(ln.Value, rn.Value))
			case ast.BinarySub:
				return ast.NewNumberLiteral(new(big.Rat).Sub(ln.Value, rn.Value))
			case ast.BinaryMul:
				return ast.NewNumberLiteral(new(big.Rat).Mul(ln.Value, rn.Value))
			case ast.BinaryDiv:
				if rn.Value.Sign() != 0 {
					return ast.NewNumberLiteral(new(big.Rat).Quo(ln.Value, rn.Value))
				}
			}
		}
		// Lightweight zero/one cleanup for multiplicative/additive identities.
		if e.Op == ast.BinaryMul {
			if n, ok := left.(*ast.NumberLiteral); ok && n != nil && n.Value != nil {
				if n.Value.Sign() == 0 {
					return ast.NewNumberLiteral(big.NewRat(0, 1))
				}
				if n.Value.Cmp(big.NewRat(1, 1)) == 0 {
					return right
				}
			}
			if n, ok := right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil {
				if n.Value.Sign() == 0 {
					return ast.NewNumberLiteral(big.NewRat(0, 1))
				}
				if n.Value.Cmp(big.NewRat(1, 1)) == 0 {
					return left
				}
			}
		}
		if e.Op == ast.BinaryAdd || e.Op == ast.BinarySub {
			if n, ok := right.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Sign() == 0 {
				return left
			}
			if e.Op == ast.BinaryAdd {
				if n, ok := left.(*ast.NumberLiteral); ok && n != nil && n.Value != nil && n.Value.Sign() == 0 {
					return right
				}
			}
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = simplifyKnownConstantCallsAST(a)
		}
		if len(args) == 1 {
			if sym, ok := args[0].(*ast.Symbol); ok && sym != nil && sym.Name == "e" {
				name := strings.ToLower(e.Callee.Name)
				if name == "log" || name == "ln" {
					return ast.NewNumberLiteral(big.NewRat(1, 1))
				}
			}
			if lit, ok := args[0].(*ast.NumberLiteral); ok && lit != nil && lit.Value != nil {
				name := strings.ToLower(e.Callee.Name)
				switch name {
				case "log", "ln":
					if lit.Value.Cmp(big.NewRat(1, 1)) == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "exp":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(1, 1))
					}
				case "sin":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "cos":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(1, 1))
					}
				case "tan":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "sinh":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "cosh":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(1, 1))
					}
				case "tanh":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "erf":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "erfc":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(1, 1))
					}
				case "gamma":
					if lit.Value.IsInt() && lit.Value.Sign() > 0 && lit.Value.Num().IsInt64() {
						n := lit.Value.Num().Int64()
						// Large factorials are exact but not useful in the display simplifier.
						// Leaving them as Gamma(n) avoids turning simplification into bulk
						// integer rendering while preserving mathematical correctness.
						if n <= 1000 {
							return ast.NewNumberLiteral(new(big.Rat).SetInt(factorialBigInt(int(n - 1))))
						}
					}
				case "fresnels", "fresnel_s", "si":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "fresnelc", "fresnel_c":
					if lit.Value.Sign() == 0 {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
				case "sqrt":
					if sqrt, ok := sqrtRational(lit.Value); ok {
						return ast.NewNumberLiteral(sqrt)
					}
				}
			}
		}
		call := ast.NewCall(e.Callee.Name, args...)
		if reduced := simplifyConfluentHypergeometricConstantCall(call); reduced != nil {
			return reduced
		}
		return rewriteConfluentHypergeometricCallsAST(call)
	default:
		return expr
	}
}

func explicitRationalExponentAST(r *big.Rat) ast.Expr {
	if r == nil || r.IsInt() {
		return ast.NewNumberLiteral(r)
	}
	if r.Sign() < 0 {
		return ast.NewNumberLiteral(new(big.Rat).Set(r))
	}
	num := new(big.Int).Set(r.Num())
	den := new(big.Int).Set(r.Denom())
	if den.Sign() == 0 {
		return ast.NewNumberLiteral(r)
	}
	return ast.NewDiv(
		ast.NewNumberLiteral(new(big.Rat).SetInt(num)),
		ast.NewNumberLiteral(new(big.Rat).SetInt(den)),
	)
}

func simplifyKnownPiTrigConstantAST(expr ast.Expr) ast.Expr {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return expr
	}

	fn := strings.ToLower(call.Callee.Name)
	if fn != "sin" && fn != "cos" && fn != "tan" {
		return expr
	}

	n, ok := integerPiMultiple(call.Args[0])
	if !ok {
		return expr
	}

	switch fn {
	case "sin":
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	case "cos":
		if n.Bit(0) == 0 {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		return ast.NewNumberLiteral(big.NewRat(-1, 1))
	case "tan":
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	default:
		return expr
	}
}

// integerPiMultiple returns n when expr = n*pi and n is an integer.
func integerPiMultiple(expr ast.Expr) (*big.Int, bool) {
	if expr == nil {
		return nil, false
	}

	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == "pi" || e.Name == "π" {
			return big.NewInt(1), true
		}
		return nil, false
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			n, ok := integerPiMultiple(e.Expr)
			if !ok {
				return nil, false
			}
			return new(big.Int).Neg(n), true
		}
		return nil, false
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryMul {
			return nil, false
		}
		if n, ok := integerPiMultiple(e.Left); ok {
			if c, okC := extractNumericConstant(e.Right); okC && c.IsInt() {
				return new(big.Int).Mul(n, c.Num()), true
			}
		}
		if n, ok := integerPiMultiple(e.Right); ok {
			if c, okC := extractNumericConstant(e.Left); okC && c.IsInt() {
				return new(big.Int).Mul(n, c.Num()), true
			}
		}
	}
	return nil, false
}

func parseRationalLinearScale(arg ast.Expr, variable string) (*big.Rat, bool) {
	if isSymbolNamed(arg, variable) {
		return big.NewRat(1, 1), true
	}
	_, rat, ok := matchConstCoeffTimesVar(arg, variable)
	if !ok || rat == nil {
		return nil, false
	}
	return rat, true
}

func formatLinearScaleArg(k *big.Rat, variable string) string {
	if k == nil {
		return variable
	}
	if k.Sign() == 0 {
		return "0"
	}
	if k.Cmp(big.NewRat(1, 1)) == 0 {
		return variable
	}
	if k.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-" + variable
	}
	kStr := formatRational(k)
	if needsParens(kStr) {
		kStr = "(" + kStr + ")"
	}
	return kStr + "*" + variable
}

func applyOuterScale(scale *big.Rat, inner string) string {
	if scale == nil {
		return inner
	}
	scale = new(big.Rat).Set(scale)
	if scale.Sign() == 0 {
		return "0"
	}
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		return inner
	}
	if scale.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-(" + inner + ")"
	}
	return "(" + formatRational(scale) + ")*(" + inner + ")"
}

// tryIntegrateExpOfArcsinChain detects the elementary substitution family
//
//	c*exp(arcsin(g(x))) * g'(x)
//
// and returns
//
//	(c/2)*exp(arcsin(g(x))) * (g(x) + sqrt(1-g(x)^2)).
func tryIntegrateExpOfArcsinChain(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	nums, dens, ok := collectMulDivFactorsForCancellation(expr, false)
	if !ok || len(nums) == 0 {
		return "", false
	}

	for i, factor := range nums {
		expCall, ok := isUnaryCallNamed(factor, "exp")
		if !ok || expCall == nil || len(expCall.Args) != 1 {
			continue
		}
		asinCall, ok := isUnaryCallNamed(expCall.Args[0], "arcsin")
		if !ok || asinCall == nil || len(asinCall.Args) != 1 {
			continue
		}

		inner := asinCall.Args[0]
		innerDeriv := strings.TrimSpace(computeDerivative(inner, variable))
		if innerDeriv == "" {
			continue
		}

		restNums := append([]ast.Expr{}, nums[:i]...)
		restNums = append(restNums, nums[i+1:]...)
		multiplierExpr := buildRemainingExpr(restNums, dens)
		multiplierStr := "1"
		if multiplierExpr != nil {
			multiplierStr = strings.TrimSpace(formatExpr(multiplierExpr))
			if multiplierStr == "" {
				continue
			}
		}

		coeffStr := matchDerivativeWithCoeff(multiplierStr, innerDeriv, variable)
		if coeffStr == "" {
			continue
		}

		coeffRat := big.NewRat(1, 1)
		if coeffStr != "1" {
			coeffParsed, errs := parser.Parse(coeffStr)
			if len(errs) != 0 || coeffParsed == nil {
				continue
			}
			rat, ok := evalNumericRationalConstant(coeffParsed)
			if !ok || rat == nil {
				continue
			}
			coeffRat = new(big.Rat).Set(rat)
		}

		innerStr := strings.TrimSpace(formatExpr(inner))
		if innerStr == "" {
			continue
		}
		scale := new(big.Rat).Mul(coeffRat, big.NewRat(1, 2))
		base := "exp(arcsin(" + innerStr + "))*(" + innerStr + "+sqrt(1-(" + innerStr + ")^2))"
		return normalizeKeptPatternResult(applyOuterScale(scale, base)), true
	}

	return "", false
}

// tryIntegrateExpArcsinPolynomialOverSqrt handles the inverse-sine
// substitution family
//
//	∫ exp(a*arcsin(x))*P(x)/sqrt(1-x^2) dx.
//
// With theta=arcsin(x), x=sin(theta) and dx/sqrt(1-x^2)=dtheta, so this
// reduces exactly to ∫ exp(a*theta)*P(sin(theta)) dtheta.  For rational a!=0
// and rational polynomial P, solve
//
//	D[exp(aθ)*(P0(sinθ)+cosθ*Q0(sinθ))] = exp(aθ)*R(sinθ)
//
// by the coefficient recurrence
//
//	(a²+m²)p_m - (m+2)(m+1)p_{m+2} = a*r_m,   q_{m-1}= -m*p_m/a.
func tryIntegrateExpArcsinPolynomialOverSqrt(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if rewritten, changed := rewriteEulerPowerToExp(expr); changed {
		expr = rewritten
	}

	nums, dens, ok := collectMulDivFactorsForCancellation(expr, false)
	if !ok || len(nums) == 0 || len(dens) == 0 {
		return "", false
	}

	expIndex := -1
	var expScale *big.Rat
	for i, factor := range nums {
		if a, ok := matchExpArcsinVarFactor(factor, variable); ok && a != nil && a.Sign() != 0 {
			expIndex = i
			expScale = a
			break
		}
	}
	if expIndex < 0 || expScale == nil {
		return "", false
	}

	sqrtIndex := -1
	for i, factor := range dens {
		if matchOneMinusVarSquaredPower(factor, variable, big.NewRat(1, 2)) {
			sqrtIndex = i
			break
		}
	}
	if sqrtIndex < 0 {
		return "", false
	}

	restNums := append([]ast.Expr{}, nums[:expIndex]...)
	restNums = append(restNums, nums[expIndex+1:]...)
	restDens := append([]ast.Expr{}, dens[:sqrtIndex]...)
	restDens = append(restDens, dens[sqrtIndex+1:]...)
	restExpr := buildRemainingExpr(restNums, restDens)
	if restExpr == nil {
		restExpr = ast.NewNumberLiteral(big.NewRat(1, 1))
	}

	coeffs, ok := rationalPolynomialInVariable(restExpr, variable, 12)
	if !ok || len(coeffs) == 0 {
		return "", false
	}

	polyPart, radicalPart, ok := integrateExpSinPolynomialCoeffs(expScale, coeffs)
	if !ok {
		return "", false
	}

	pStr := formatExpSubstitutionPolynomial(polyPart, variable)
	qStr := formatExpSubstitutionPolynomial(radicalPart, variable)
	if pStr == "" && qStr == "" {
		return "", false
	}

	inside := pStr
	if qStr != "" {
		radicalTerm := "(" + qStr + ")*sqrt(1-" + variable + "^2)"
		if inside == "" {
			inside = radicalTerm
		} else {
			inside += " + " + radicalTerm
		}
	}
	expArg := "arcsin(" + variable + ")"
	if expScale.Cmp(big.NewRat(1, 1)) != 0 {
		expArg = formatScaledTrigReductionTerm(expScale, expArg)
	}
	return normalizeKeptPatternResult("exp(" + expArg + ")*(" + inside + ")"), true
}

func matchExpArcsinVarFactor(expr ast.Expr, variable string) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" || len(call.Args) != 1 {
		return nil, false
	}
	return matchArcsinVarScale(call.Args[0], variable)
}

func matchArcsinVarScale(expr ast.Expr, variable string) (*big.Rat, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil &&
		strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "arcsin" &&
		len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
		return big.NewRat(1, 1), true
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		if r, ok := matchArcsinVarScale(unary.Expr, variable); ok {
			return new(big.Rat).Neg(r), true
		}
	}
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		if r, ok := extractNumericConstant(mul.Left); ok && r != nil {
			if inner, ok := matchArcsinVarScale(mul.Right, variable); ok && inner.Cmp(big.NewRat(1, 1)) == 0 {
				return r, true
			}
		}
		if r, ok := extractNumericConstant(mul.Right); ok && r != nil {
			if inner, ok := matchArcsinVarScale(mul.Left, variable); ok && inner.Cmp(big.NewRat(1, 1)) == 0 {
				return r, true
			}
		}
	}
	return nil, false
}

func matchOneMinusVarSquaredPower(expr ast.Expr, variable string, want *big.Rat) bool {
	if expr == nil || want == nil {
		return false
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		exp, ok := extractSimpleRationalLiteral(pow.Right)
		return ok && exp != nil && exp.Cmp(want) == 0 && isOneMinusVarSquared(pow.Left, variable)
	}
	if want.Cmp(big.NewRat(1, 2)) == 0 {
		if inner, ok := matchSqrtArg(expr); ok {
			return isOneMinusVarSquared(inner, variable)
		}
	}
	return false
}

func isOneMinusVarSquared(expr ast.Expr, variable string) bool {
	bin, ok := expr.(*ast.BinaryExpr)
	return ok && bin != nil && bin.Op == ast.BinarySub && isOneLiteral(bin.Left) && isVarSquared(bin.Right, variable)
}

func rationalPolynomialInVariable(expr ast.Expr, variable string, maxDegree int) (map[int]*big.Rat, bool) {
	if maxDegree < 0 {
		return nil, false
	}
	poly, ok := rationalPolynomialInVariableRec(expr, variable, maxDegree)
	if !ok {
		return nil, false
	}
	for degree, coeff := range poly {
		if coeff == nil || coeff.Sign() == 0 {
			delete(poly, degree)
		}
	}
	if len(poly) == 0 {
		poly[0] = big.NewRat(0, 1)
	}
	return poly, true
}

func rationalPolynomialInVariableRec(expr ast.Expr, variable string, maxDegree int) (map[int]*big.Rat, bool) {
	if expr == nil {
		return nil, false
	}
	if rat, ok := evalNumericRationalConstant(expr); ok && rat != nil {
		return map[int]*big.Rat{0: new(big.Rat).Set(rat)}, true
	}
	if isSymbolNamed(expr, variable) {
		if maxDegree < 1 {
			return nil, false
		}
		return map[int]*big.Rat{1: big.NewRat(1, 1)}, true
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return nil, false
		}
		poly, ok := rationalPolynomialInVariableRec(n.Expr, variable, maxDegree)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			return scaleRatPolynomial(poly, big.NewRat(-1, 1)), true
		}
		return poly, true
	case *ast.BinaryExpr:
		if n == nil {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, lok := rationalPolynomialInVariableRec(n.Left, variable, maxDegree)
			right, rok := rationalPolynomialInVariableRec(n.Right, variable, maxDegree)
			if !lok || !rok {
				return nil, false
			}
			if n.Op == ast.BinarySub {
				right = scaleRatPolynomial(right, big.NewRat(-1, 1))
			}
			return addRatPolynomials(left, right, maxDegree)
		case ast.BinaryMul:
			left, lok := rationalPolynomialInVariableRec(n.Left, variable, maxDegree)
			right, rok := rationalPolynomialInVariableRec(n.Right, variable, maxDegree)
			if !lok || !rok {
				return nil, false
			}
			return mulRatPolynomials(left, right, maxDegree)
		case ast.BinaryDiv:
			den, ok := evalNumericRationalConstant(n.Right)
			if !ok || den == nil || den.Sign() == 0 {
				return nil, false
			}
			num, ok := rationalPolynomialInVariableRec(n.Left, variable, maxDegree)
			if !ok {
				return nil, false
			}
			return scaleRatPolynomial(num, new(big.Rat).Inv(den)), true
		case ast.BinaryPow:
			exp, ok := integerLiteralValue(n.Right)
			if !ok || exp < 0 || exp > maxDegree {
				return nil, false
			}
			base, ok := rationalPolynomialInVariableRec(n.Left, variable, maxDegree)
			if !ok {
				return nil, false
			}
			out := map[int]*big.Rat{0: big.NewRat(1, 1)}
			for i := 0; i < exp; i++ {
				next, ok := mulRatPolynomials(out, base, maxDegree)
				if !ok {
					return nil, false
				}
				out = next
			}
			return out, true
		}
	}
	return nil, false
}

func addRatPolynomials(a, b map[int]*big.Rat, maxDegree int) (map[int]*big.Rat, bool) {
	out := make(map[int]*big.Rat, len(a)+len(b))
	for degree, coeff := range a {
		if degree < 0 || degree > maxDegree {
			return nil, false
		}
		if coeff != nil && coeff.Sign() != 0 {
			out[degree] = new(big.Rat).Set(coeff)
		}
	}
	for degree, coeff := range b {
		if degree < 0 || degree > maxDegree {
			return nil, false
		}
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		if out[degree] == nil {
			out[degree] = new(big.Rat).Set(coeff)
		} else {
			out[degree].Add(out[degree], coeff)
			if out[degree].Sign() == 0 {
				delete(out, degree)
			}
		}
	}
	return out, true
}

func mulRatPolynomials(a, b map[int]*big.Rat, maxDegree int) (map[int]*big.Rat, bool) {
	out := make(map[int]*big.Rat)
	for da, ca := range a {
		if ca == nil || ca.Sign() == 0 {
			continue
		}
		for db, cb := range b {
			if cb == nil || cb.Sign() == 0 {
				continue
			}
			degree := da + db
			if degree < 0 || degree > maxDegree {
				return nil, false
			}
			term := new(big.Rat).Mul(ca, cb)
			if out[degree] == nil {
				out[degree] = term
			} else {
				out[degree].Add(out[degree], term)
				if out[degree].Sign() == 0 {
					delete(out, degree)
				}
			}
		}
	}
	if len(out) == 0 {
		out[0] = big.NewRat(0, 1)
	}
	return out, true
}

func scaleRatPolynomial(poly map[int]*big.Rat, scale *big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(poly))
	if scale == nil || scale.Sign() == 0 {
		out[0] = big.NewRat(0, 1)
		return out
	}
	for degree, coeff := range poly {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		out[degree] = new(big.Rat).Mul(coeff, scale)
	}
	if len(out) == 0 {
		out[0] = big.NewRat(0, 1)
	}
	return out
}

func integrateExpSinPolynomialCoeffs(a *big.Rat, coeffs map[int]*big.Rat) (map[int]*big.Rat, map[int]*big.Rat, bool) {
	if a == nil || a.Sign() == 0 {
		return nil, nil, false
	}
	maxDegree := 0
	for degree := range coeffs {
		if degree < 0 {
			return nil, nil, false
		}
		if degree > maxDegree {
			maxDegree = degree
		}
	}
	p := make([]*big.Rat, maxDegree+3)
	a2 := new(big.Rat).Mul(a, a)
	for m := maxDegree; m >= 0; m-- {
		rhs := big.NewRat(0, 1)
		if coeffs[m] != nil {
			rhs.Mul(a, coeffs[m])
		}
		if p[m+2] != nil {
			coupling := big.NewRat(int64((m+2)*(m+1)), 1)
			rhs.Add(rhs, new(big.Rat).Mul(coupling, p[m+2]))
		}
		den := new(big.Rat).Add(a2, big.NewRat(int64(m*m), 1))
		if den.Sign() == 0 {
			return nil, nil, false
		}
		p[m] = new(big.Rat).Quo(rhs, den)
	}

	polyPart := make(map[int]*big.Rat)
	radicalPart := make(map[int]*big.Rat)
	for degree := 0; degree <= maxDegree; degree++ {
		if p[degree] != nil && p[degree].Sign() != 0 {
			polyPart[degree] = new(big.Rat).Set(p[degree])
		}
		if degree > 0 && p[degree] != nil && p[degree].Sign() != 0 {
			q := new(big.Rat).Mul(big.NewRat(int64(-degree), 1), p[degree])
			q.Quo(q, a)
			if q.Sign() != 0 {
				radicalPart[degree-1] = q
			}
		}
	}
	return polyPart, radicalPart, true
}

// tryIntegrateExpArctanLinearOverQuadraticSqrt handles the exact arctangent
// substitution family
//
//	∫ k*exp(a*atan(x))*(b*x+c)/(1+x^2)^(3/2) dx.
//
// With θ=atan(x), the integrand becomes
// k*exp(aθ)*(b*sin(θ)+c*cos(θ)) dθ. Solving
// D(exp(aθ)*(A*sinθ+B*cosθ)) = exp(aθ)*(b*sinθ+c*cosθ)
// gives A=(a*b+c)/(a²+1), B=(a*c-b)/(a²+1).
func tryIntegrateExpArctanLinearOverQuadraticSqrt(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if rewritten, changed := rewriteEulerPowerToExp(expr); changed {
		expr = rewritten
	}

	nums, dens := collectProductQuotientFactors(expr)
	scale := big.NewRat(1, 1)
	var expScale *big.Rat
	var linearB *big.Rat
	var linearC *big.Rat
	denOK := false

	for _, factor := range nums {
		if r, ok := extractNumericConstant(factor); ok && r != nil {
			scale.Mul(scale, r)
			continue
		}
		if a, ok := matchExpArctanVarFactor(factor, variable); ok {
			if expScale != nil {
				return "", false
			}
			expScale = a
			continue
		}
		if b, c, ok := matchNumericLinearInVar(factor, variable); ok {
			if linearB != nil || linearC != nil {
				return "", false
			}
			linearB = b
			linearC = c
			continue
		}
		return "", false
	}

	for _, factor := range dens {
		if r, ok := extractNumericConstant(factor); ok && r != nil {
			if r.Sign() == 0 {
				return "", false
			}
			scale.Quo(scale, r)
			continue
		}
		if matchOnePlusVarSquaredPower(factor, variable, big.NewRat(3, 2)) {
			if denOK {
				return "", false
			}
			denOK = true
			continue
		}
		return "", false
	}

	if expScale == nil || !denOK {
		return "", false
	}
	if linearB == nil {
		linearB = big.NewRat(0, 1)
	}
	if linearC == nil {
		linearC = big.NewRat(1, 1)
	}

	den := new(big.Rat).Mul(new(big.Rat).Set(expScale), new(big.Rat).Set(expScale))
	den.Add(den, big.NewRat(1, 1))

	sinCoeff := new(big.Rat).Mul(new(big.Rat).Set(expScale), new(big.Rat).Set(linearB))
	sinCoeff.Add(sinCoeff, linearC)
	sinCoeff.Quo(sinCoeff, den)
	sinCoeff.Mul(sinCoeff, scale)

	cosCoeff := new(big.Rat).Mul(new(big.Rat).Set(expScale), new(big.Rat).Set(linearC))
	cosCoeff.Sub(cosCoeff, linearB)
	cosCoeff.Quo(cosCoeff, den)
	cosCoeff.Mul(cosCoeff, scale)

	linear := formatLinearRationalCombination(sinCoeff, cosCoeff, variable)
	if linear == "" {
		return "", false
	}
	expArg := "arctan(" + variable + ")"
	if expScale.Cmp(big.NewRat(1, 1)) != 0 {
		expArg = formatScaledTrigReductionTerm(expScale, expArg)
	}
	return "exp(" + expArg + ")*(" + linear + ")/sqrt(1+" + variable + "^2)", true
}

func matchExpArctanVarFactor(expr ast.Expr, variable string) (*big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" || len(call.Args) != 1 {
		return nil, false
	}
	return matchArctanVarScale(call.Args[0], variable)
}

func matchArctanVarScale(expr ast.Expr, variable string) (*big.Rat, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil &&
		strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "arctan" &&
		len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
		return big.NewRat(1, 1), true
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		if r, ok := matchArctanVarScale(unary.Expr, variable); ok {
			return new(big.Rat).Neg(r), true
		}
	}
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		if r, ok := extractNumericConstant(mul.Left); ok && r != nil {
			if inner, ok := matchArctanVarScale(mul.Right, variable); ok && inner.Cmp(big.NewRat(1, 1)) == 0 {
				return r, true
			}
		}
		if r, ok := extractNumericConstant(mul.Right); ok && r != nil {
			if inner, ok := matchArctanVarScale(mul.Left, variable); ok && inner.Cmp(big.NewRat(1, 1)) == 0 {
				return r, true
			}
		}
	}
	return nil, false
}

func matchOnePlusVarSquaredPower(expr ast.Expr, variable string, want *big.Rat) bool {
	if expr == nil || want == nil {
		return false
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
		exp, ok := extractSimpleRationalLiteral(pow.Right)
		return ok && exp != nil && exp.Cmp(want) == 0 && isOnePlusVarSquared(pow.Left, variable)
	}
	if want.Cmp(big.NewRat(1, 2)) == 0 {
		if inner, ok := matchSqrtArg(expr); ok {
			return isOnePlusVarSquared(inner, variable)
		}
	}
	return false
}

func matchNumericLinearInVar(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	if expr == nil {
		return nil, nil, false
	}
	if r, ok := extractNumericConstant(expr); ok && r != nil {
		return big.NewRat(0, 1), r, true
	}
	if isSymbolNamed(expr, variable) {
		return big.NewRat(1, 1), big.NewRat(0, 1), true
	}
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		if r, ok := extractNumericConstant(mul.Left); ok && r != nil && isSymbolNamed(mul.Right, variable) {
			return r, big.NewRat(0, 1), true
		}
		if r, ok := extractNumericConstant(mul.Right); ok && r != nil && isSymbolNamed(mul.Left, variable) {
			return r, big.NewRat(0, 1), true
		}
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil {
		switch bin.Op {
		case ast.BinaryAdd, ast.BinarySub:
			lb, lc, lok := matchNumericLinearInVar(bin.Left, variable)
			rb, rc, rok := matchNumericLinearInVar(bin.Right, variable)
			if !lok || !rok {
				return nil, nil, false
			}
			b := new(big.Rat).Set(lb)
			c := new(big.Rat).Set(lc)
			if bin.Op == ast.BinaryAdd {
				b.Add(b, rb)
				c.Add(c, rc)
			} else {
				b.Sub(b, rb)
				c.Sub(c, rc)
			}
			return b, c, true
		}
	}
	return nil, nil, false
}

func formatLinearRationalCombination(xCoeff, constCoeff *big.Rat, variable string) string {
	terms := make([]string, 0, 2)
	if xCoeff != nil && xCoeff.Sign() != 0 {
		terms = append(terms, formatRationalTermTimesVar(xCoeff, variable))
	}
	if constCoeff != nil && constCoeff.Sign() != 0 {
		terms = append(terms, formatRational(constCoeff))
	}
	return joinSignedTerms(terms)
}

// tryIntegrateExpOnePlusCancellation handles the exact cancellation family
//
//	∫ (1+u+s*x*u)/(1+u)^2 dx,  u = exp(s*x+c).
//
// Since d[x*u/(1+u)] = u/(1+u)+s*x*u/(1+u)^2, the remaining term is
// ∫(1-u)/(1+u)dx = x-(2/s)log(1+u). This catches the common cancellation
// case before the general hyperexponential Risch path builds a large system.
func tryIntegrateExpOnePlusCancellation(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	expArg, slope, constant, ok := matchOnePlusExpAffineSquared(bin.Right, variable)
	if !ok || slope == nil || slope.Sign() == 0 {
		return "", false
	}
	if !matchOnePlusExpAffineCancellationNumerator(bin.Left, variable, expArg, slope) {
		return "", false
	}

	argStr := formatAffineFromCoeff(slope, constant, variable)
	u := "exp(" + argStr + ")"
	logScale := new(big.Rat).Quo(big.NewRat(-2, 1), slope)
	terms := []string{
		variable + "*" + u + "/(1+" + u + ")",
		variable,
		formatScaledTrigReductionTerm(logScale, "log(1+"+u+")"),
	}
	return normalizeKeptPatternResult(joinSignedTerms(terms)), true
}

// tryIntegrateAcotExpOverExp handles the exact exponential substitution
//
//	∫ acot(u)/u dx,  u = exp(a*x+b) or e^(a*x+b), a != 0.
//
// With du = a*u dx this becomes (1/a)∫acot(u)/u^2 du. Integration by
// parts gives -acot(u)/u - log(u) + (1/2)log(1+u^2); the constant part of
// log(u)=a*x+b is dropped, leaving the displayed -x term.
func tryIntegrateAcotExpOverExp(expr ast.Expr, variable string) (string, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	call, ok := bin.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "acot" && name != "arccot" {
		return "", false
	}
	if !sameExprKey(call.Args[0], bin.Right) {
		return "", false
	}

	carrier, carrierSquared, slope, ok := matchExpCarrierForInverseCot(call.Args[0], variable)
	if !ok || slope == nil || slope.Sign() == 0 || carrier == "" || carrierSquared == "" {
		return "", false
	}

	invSlope := new(big.Rat).Inv(slope)
	term1Coeff := new(big.Rat).Neg(invSlope)
	term3Coeff := new(big.Rat).Quo(invSlope, big.NewRat(2, 1))

	terms := []string{
		formatScaledElementaryProduct(term1Coeff, name+"("+carrier+")/"+carrier),
		"-" + variable,
		formatScaledElementaryProduct(term3Coeff, "log(1+"+carrierSquared+")"),
	}
	return normalizeKeptPatternResult(joinSignedTerms(terms)), true
}

func matchExpCarrierForInverseCot(expr ast.Expr, variable string) (carrier, carrierSquared string, slope *big.Rat, ok bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		if strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "exp" {
			a, b, ok := affineCoeffRat(call.Args[0], variable)
			if !ok || a == nil || a.Sign() == 0 {
				return "", "", nil, false
			}
			return formatExpAffineCarrier("exp", a, b, variable), formatExpAffineCarrier("exp", ratMulBig(a, 2), ratMulBig(b, 2), variable), a, true
		}
	}

	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow || !isSymbolNamed(pow.Left, "e") {
		return "", "", nil, false
	}
	a, b, ok := affineCoeffRat(pow.Right, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", "", nil, false
	}
	return formatExpAffineCarrier("e", a, b, variable), formatExpAffineCarrier("e", ratMulBig(a, 2), ratMulBig(b, 2), variable), a, true
}

func formatExpAffineCarrier(kind string, a, b *big.Rat, variable string) string {
	arg := formatAffineFromCoeff(a, b, variable)
	if kind == "e" {
		if arg == variable {
			return "e^" + variable
		}
		return "e^(" + arg + ")"
	}
	return "exp(" + arg + ")"
}

func ratMulBig(r *big.Rat, n int64) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Mul(r, big.NewRat(n, 1))
}

func formatScaledElementaryProduct(coeff *big.Rat, inner string) string {
	if coeff == nil || coeff.Sign() == 0 || strings.TrimSpace(inner) == "" {
		return ""
	}
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return inner
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-" + inner
	}
	abs := new(big.Rat).Abs(coeff)
	term := formatRational(abs) + "*(" + inner + ")"
	if coeff.Sign() < 0 {
		return "-" + term
	}
	return term
}

func matchOnePlusExpAffineSquared(expr ast.Expr, variable string) (ast.Expr, *big.Rat, *big.Rat, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, nil, nil, false
	}
	expLit, ok := pow.Right.(*ast.NumberLiteral)
	if !ok || expLit == nil || expLit.Value == nil || expLit.Value.Cmp(big.NewRat(2, 1)) != 0 {
		return nil, nil, nil, false
	}
	arg, slope, constant, ok := matchOnePlusExpAffine(pow.Left, variable)
	return arg, slope, constant, ok
}

func matchOnePlusExpAffine(expr ast.Expr, variable string) (ast.Expr, *big.Rat, *big.Rat, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryAdd {
		return nil, nil, nil, false
	}
	if isOneLiteral(bin.Left) {
		return matchExpAffineCall(bin.Right, variable)
	}
	if isOneLiteral(bin.Right) {
		return matchExpAffineCall(bin.Left, variable)
	}
	return nil, nil, nil, false
}

func matchExpAffineCall(expr ast.Expr, variable string) (ast.Expr, *big.Rat, *big.Rat, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, nil, nil, false
	}
	if strings.ToLower(strings.TrimSpace(call.Callee.Name)) != "exp" {
		return nil, nil, nil, false
	}
	slope, constant, ok := affineCoeffRat(call.Args[0], variable)
	if !ok || slope == nil || slope.Sign() == 0 {
		return nil, nil, nil, false
	}
	return call.Args[0], slope, constant, true
}

func matchOnePlusExpAffineCancellationNumerator(expr ast.Expr, variable string, expArg ast.Expr, slope *big.Rat) bool {
	terms := collectAddTerms(expr)
	seenOne := false
	seenExp := false
	seenXExp := false
	for _, term := range terms {
		switch {
		case isOneLiteral(term) && !seenOne:
			seenOne = true
		case matchExpAffineArgOnly(term, expArg) && !seenExp:
			seenExp = true
		case matchScaledXExpAffineTerm(term, variable, expArg, slope) && !seenXExp:
			seenXExp = true
		default:
			return false
		}
	}
	return seenOne && seenExp && seenXExp
}

func matchExpAffineArgOnly(expr ast.Expr, expArg ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	return ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
		strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "exp" &&
		ast.FormatS(call.Args[0]) == ast.FormatS(expArg)
}

func matchScaledXExpAffineTerm(expr ast.Expr, variable string, expArg ast.Expr, want *big.Rat) bool {
	factors := make([]ast.Expr, 0, 3)
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return false
	}
	seenX := false
	seenExp := false
	coeff := big.NewRat(1, 1)
	for _, factor := range factors {
		switch {
		case isSymbolNamed(factor, variable) && !seenX:
			seenX = true
		case matchExpAffineArgOnly(factor, expArg) && !seenExp:
			seenExp = true
		default:
			r, ok := evalNumericRat(factor)
			if !ok || r == nil {
				return false
			}
			coeff.Mul(coeff, r)
		}
	}
	return seenX && seenExp && want != nil && coeff.Cmp(want) == 0
}

func affineCoeffRat(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e != nil && e.Name == variable {
			return big.NewRat(1, 1), big.NewRat(0, 1), true
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			leftSlope, leftConst, leftOK := affineCoeffRat(e.Left, variable)
			rightSlope, rightConst, rightOK := affineCoeffRat(e.Right, variable)
			if !leftOK || !rightOK {
				return nil, nil, false
			}
			slope := new(big.Rat).Set(leftSlope)
			constant := new(big.Rat).Set(leftConst)
			if e.Op == ast.BinaryAdd {
				slope.Add(slope, rightSlope)
				constant.Add(constant, rightConst)
			} else {
				slope.Sub(slope, rightSlope)
				constant.Sub(constant, rightConst)
			}
			return slope, constant, true
		case ast.BinaryMul:
			if isSymbolNamed(e.Left, variable) {
				if r, ok := evalNumericRat(e.Right); ok && r != nil {
					return new(big.Rat).Set(r), big.NewRat(0, 1), true
				}
			}
			if isSymbolNamed(e.Right, variable) {
				if r, ok := evalNumericRat(e.Left); ok && r != nil {
					return new(big.Rat).Set(r), big.NewRat(0, 1), true
				}
			}
		}
	case *ast.UnaryExpr:
		if e != nil && e.Op == ast.UnaryMinus {
			slope, constant, ok := affineCoeffRat(e.Expr, variable)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Neg(slope), new(big.Rat).Neg(constant), true
		}
	}
	if !exprContainsSymbol(expr, variable) {
		if r, ok := evalNumericRat(expr); ok && r != nil {
			return big.NewRat(0, 1), new(big.Rat).Set(r), true
		}
	}
	return nil, nil, false
}

// tryIntegrateExpRationalSubstitution handles exponential-rational families.
// If an integrand is rational in one exponential carrier u=exp(a*x+b), then
// dx=du/(a*u) reduces the problem to exact rational integration in u.
func tryIntegrateExpRationalSubstitution(expr ast.Expr, variable string) (string, bool) {
	if rewritten, changed := rewriteEulerPowerToExp(expr); changed {
		expr = rewritten
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}

	terms := make([]expAffineTerm, 0, 4)
	if !collectExpAffineTerms(bin.Left, variable, &terms) {
		return "", false
	}
	if !collectExpAffineTerms(bin.Right, variable, &terms) {
		return "", false
	}
	if len(terms) == 0 {
		return "", false
	}
	baseSlope, baseConst, ok := commonExpAffineBase(terms)
	if !ok || baseSlope == nil || baseSlope.Sign() == 0 {
		return "", false
	}

	numPoly, ok := expAffinePolynomialInBase(bin.Left, variable, baseSlope, baseConst)
	if !ok || len(numPoly) == 0 {
		return "", false
	}
	denPoly, ok := expAffinePolynomialInBase(bin.Right, variable, baseSlope, baseConst)
	if !ok || len(denPoly) == 0 {
		return "", false
	}
	if expAffinePolynomialIsConstant(denPoly) {
		// Keep c*exp(a*x+b) direct-integration cases on the older path so
		// established output formatting and certificates remain stable.
		return "", false
	}

	uVar := "u"
	ratNumPoly := scaleExpAffinePolynomial(numPoly, new(big.Rat).Inv(baseSlope))
	ratDenPoly := shiftExpAffinePolynomial(denPoly, 1)
	ratNumPoly, ratDenPoly = clearExpAffineLaurentDenominators(ratNumPoly, ratDenPoly)
	ratNum := formatExpSubstitutionPolynomial(ratNumPoly, uVar)
	ratDen := formatExpSubstitutionPolynomial(ratDenPoly, uVar)
	if ratNum == "" || ratDen == "" {
		return "", false
	}
	primitive, err := integrateStringSentinel("("+ratNum+")/("+ratDen+")", uVar)
	if err != nil || primitive == "" || strings.Contains(primitive, "Non-elementary") {
		return "", false
	}

	baseArg := formatAffineFromCoeff(baseSlope, baseConst, variable)
	primitiveAST, errs := parser.Parse(primitive)
	if len(errs) > 0 || primitiveAST == nil {
		return "", false
	}
	subAST, errs := parser.Parse("exp(" + baseArg + ")")
	if len(errs) > 0 || subAST == nil {
		return "", false
	}
	substitutedAST := substituteSymbolAST(primitiveAST, uVar, subAST)
	substituted := strings.TrimSpace(formatExpr(substitutedAST))
	if substituted == "" {
		return "", false
	}
	return normalizeKeptPatternResult(substituted), true
}

// tryIntegrateExpQuadraticRadicalSubstitution handles expressions that become
// R(u, sqrt(A*u^2+B*u+C)) after the exact exponential substitution
// u=exp(a*x+b). Hyperbolic functions with the same affine argument are first
// rewritten as rational functions of exp(arg), so families such as
// tanh(x)/sqrt(exp(x)+exp(2*x)) reduce to the existing complete Euler
// quadratic-radical integrator.
func tryIntegrateExpQuadraticRadicalSubstitution(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if rewritten, changed := rewriteEulerPowerToExp(expr); changed {
		expr = rewritten
	}

	rewritten := rewriteHyperbolicCallsToPositiveExponential(expr)
	terms := make([]expAffineTerm, 0, 4)
	if !collectExpAffineTerms(rewritten, variable, &terms) || len(terms) == 0 {
		return "", false
	}
	baseSlope, baseConst, ok := commonExpAffineBase(terms)
	if !ok || baseSlope == nil || baseSlope.Sign() == 0 {
		return "", false
	}

	uVar := chooseFreshAuxVar(rewritten, "u")
	inU, ok := rewriteExpAffineCarrierToSymbol(rewritten, variable, baseSlope, baseConst, uVar)
	if !ok || inU == nil || exprContainsSymbol(inU, variable) {
		return "", false
	}

	jacDen := ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(baseSlope)), ast.NewVariable(uVar))
	transformed := rewriteNeutralElements(ast.NewDiv(inU, jacDen))
	if !containsSquareRootLikeAST(transformed) {
		return "", false
	}
	transformedStr := strings.TrimSpace(formatExpr(transformed))
	primitiveU := ""
	if transformedStr != "" {
		if genericPrimitive, err := integrateStringSentinel("("+transformedStr+")", uVar); err == nil &&
			strings.TrimSpace(genericPrimitive) != "" &&
			!strings.Contains(genericPrimitive, "Non-elementary") {
			primitiveU = genericPrimitive
		}
	}
	if primitiveU == "" {
		var ok bool
		primitiveU, ok = tryIntegrateRationalOfSqrtQuadraticImpl(transformed, uVar, true, newIntegrationRouteWork(), false)
		if !ok || strings.TrimSpace(primitiveU) == "" || strings.Contains(primitiveU, "Non-elementary") {
			return "", false
		}
	}

	primitiveAST, errs := parser.Parse(primitiveU)
	if len(errs) > 0 || primitiveAST == nil {
		return "", false
	}
	primitiveAST = canonicalizeEulerInverseSinePrimitive(primitiveAST)
	baseArg := formatAffineFromCoeff(baseSlope, baseConst, variable)
	subAST, errs := parser.Parse("exp(" + baseArg + ")")
	if len(errs) > 0 || subAST == nil {
		return "", false
	}
	substituted := substituteSymbolAST(primitiveAST, uVar, subAST)
	out := strings.TrimSpace(formatExpr(rewriteNeutralElements(substituted)))
	if out == "" {
		return "", false
	}
	return normalizeKeptPatternResult(out), true
}

func containsSquareRootLikeAST(expr ast.Expr) bool {
	switch e := expr.(type) {
	case nil:
		return false
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return false
	case *ast.UnaryExpr:
		return containsSquareRootLikeAST(e.Expr)
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow && isRatLiteral(e.Right, big.NewRat(1, 2)) {
			return true
		}
		return containsSquareRootLikeAST(e.Left) || containsSquareRootLikeAST(e.Right)
	case *ast.CallExpr:
		if e != nil && e.Callee != nil && strings.ToLower(strings.TrimSpace(e.Callee.Name)) == "sqrt" {
			return true
		}
		for _, arg := range e.Args {
			if containsSquareRootLikeAST(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func canonicalizeEulerInverseSinePrimitive(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	if arg, ok := matchNegativeArctanComplement(expr); ok {
		return ast.NewCall("arcsin", arg)
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: canonicalizeEulerInverseSinePrimitive(e.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  canonicalizeEulerInverseSinePrimitive(e.Left),
			Right: canonicalizeEulerInverseSinePrimitive(e.Right),
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = canonicalizeEulerInverseSinePrimitive(arg)
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}
	default:
		return expr
	}
}

func matchNegativeArctanComplement(expr ast.Expr) (ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			return matchArctanComplement(e.Expr)
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryMul {
			if isRatLiteral(e.Left, big.NewRat(-1, 1)) {
				return matchArctanComplement(e.Right)
			}
			if isRatLiteral(e.Right, big.NewRat(-1, 1)) {
				return matchArctanComplement(e.Left)
			}
		}
	}
	return nil, false
}

func matchArctanComplement(expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "arctan" && name != "atan" {
		return nil, false
	}
	frac, ok := call.Args[0].(*ast.BinaryExpr)
	if !ok || frac.Op != ast.BinaryDiv {
		return nil, false
	}
	numArg, ok := matchSqrtOneMinusSquare(frac.Left)
	if !ok {
		return nil, false
	}
	denArg := stripPowerOne(frac.Right)
	if !sameFormattedExpr(numArg, denArg) {
		return nil, false
	}
	return numArg, true
}

func matchSqrtOneMinusSquare(expr ast.Expr) (ast.Expr, bool) {
	if call, ok := expr.(*ast.CallExpr); ok &&
		call != nil &&
		call.Callee != nil &&
		len(call.Args) == 1 &&
		strings.ToLower(strings.TrimSpace(call.Callee.Name)) == "sqrt" {
		return matchOneMinusSquare(call.Args[0])
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok &&
		pow.Op == ast.BinaryPow &&
		isRatLiteral(pow.Right, big.NewRat(1, 2)) {
		return matchOneMinusSquare(pow.Left)
	}
	return nil, false
}

func matchOneMinusSquare(expr ast.Expr) (ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch bin.Op {
	case ast.BinarySub:
		if isRatLiteral(bin.Left, big.NewRat(1, 1)) {
			return matchSquare(bin.Right)
		}
	case ast.BinaryAdd:
		if isRatLiteral(bin.Left, big.NewRat(1, 1)) {
			return matchNegativeSquare(bin.Right)
		}
		if isRatLiteral(bin.Right, big.NewRat(1, 1)) {
			return matchNegativeSquare(bin.Left)
		}
	}
	return nil, false
}

func matchSquare(expr ast.Expr) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow || !isRatLiteral(pow.Right, big.NewRat(2, 1)) {
		return nil, false
	}
	return pow.Left, true
}

func matchNegativeSquare(expr ast.Expr) (ast.Expr, bool) {
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary.Op == ast.UnaryMinus {
		return matchSquare(unary.Expr)
	}
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul.Op == ast.BinaryMul {
		if isRatLiteral(mul.Left, big.NewRat(-1, 1)) {
			return matchSquare(mul.Right)
		}
		if isRatLiteral(mul.Right, big.NewRat(-1, 1)) {
			return matchSquare(mul.Left)
		}
	}
	return nil, false
}

func stripPowerOne(expr ast.Expr) ast.Expr {
	pow, ok := expr.(*ast.BinaryExpr)
	if ok && pow.Op == ast.BinaryPow && isRatLiteral(pow.Right, big.NewRat(1, 1)) {
		return pow.Left
	}
	return expr
}

func sameFormattedExpr(a, b ast.Expr) bool {
	return strings.TrimSpace(formatExpr(a)) == strings.TrimSpace(formatExpr(b))
}

func isRatLiteral(expr ast.Expr, want *big.Rat) bool {
	if want == nil {
		return false
	}
	got, ok := numericRatAST(expr)
	return ok && got != nil && got.Cmp(want) == 0
}

func numericRatAST(expr ast.Expr) (*big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e == nil || e.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(e.Value), true
	case *ast.UnaryExpr:
		if e == nil {
			return nil, false
		}
		v, ok := numericRatAST(e.Expr)
		if !ok {
			return nil, false
		}
		if e.Op == ast.UnaryMinus {
			return new(big.Rat).Neg(v), true
		}
		return v, e.Op == ast.UnaryPlus
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		left, ok := numericRatAST(e.Left)
		if !ok {
			return nil, false
		}
		right, ok := numericRatAST(e.Right)
		if !ok {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			return new(big.Rat).Add(left, right), true
		case ast.BinarySub:
			return new(big.Rat).Sub(left, right), true
		case ast.BinaryMul:
			return new(big.Rat).Mul(left, right), true
		case ast.BinaryDiv:
			if right.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(left, right), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func rewriteHyperbolicCallsToPositiveExponential(expr ast.Expr) ast.Expr {
	switch e := expr.(type) {
	case nil:
		return nil
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteHyperbolicCallsToPositiveExponential(e.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteHyperbolicCallsToPositiveExponential(e.Left),
			Right: rewriteHyperbolicCallsToPositiveExponential(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteHyperbolicCallsToPositiveExponential(arg)
		}
		if len(args) != 1 {
			return &ast.CallExpr{Callee: e.Callee, Args: args}
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		u := args[0]
		two := ast.NewNumberLiteral(big.NewRat(2, 1))
		expU := ast.NewCall("exp", u)
		exp2U := ast.NewCall("exp", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), u))
		switch name {
		case "sinh":
			return ast.NewDiv(ast.NewSub(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))), ast.NewMul(two, expU))
		case "cosh":
			return ast.NewDiv(ast.NewAdd(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))), ast.NewMul(two, expU))
		case "tanh":
			return ast.NewDiv(ast.NewSub(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))), ast.NewAdd(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))))
		case "coth":
			return ast.NewDiv(ast.NewAdd(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))), ast.NewSub(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))))
		case "sech":
			return ast.NewDiv(ast.NewMul(two, expU), ast.NewAdd(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))))
		case "csch":
			return ast.NewDiv(ast.NewMul(two, expU), ast.NewSub(exp2U, ast.NewNumberLiteral(big.NewRat(1, 1))))
		default:
			return &ast.CallExpr{Callee: e.Callee, Args: args}
		}
	default:
		return expr
	}
}

func rewriteExpAffineCarrierToSymbol(expr ast.Expr, variable string, baseSlope, baseConst *big.Rat, carrier string) (ast.Expr, bool) {
	switch e := expr.(type) {
	case nil:
		return nil, false
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr, true
	case *ast.UnaryExpr:
		if e == nil {
			return expr, false
		}
		inner, ok := rewriteExpAffineCarrierToSymbol(e.Expr, variable, baseSlope, baseConst, carrier)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		if e == nil {
			return expr, false
		}
		left, ok := rewriteExpAffineCarrierToSymbol(e.Left, variable, baseSlope, baseConst, carrier)
		if !ok {
			return nil, false
		}
		right, ok := rewriteExpAffineCarrierToSymbol(e.Right, variable, baseSlope, baseConst, carrier)
		if !ok {
			return nil, false
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, true
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr, false
		}
		if strings.ToLower(strings.TrimSpace(e.Callee.Name)) == "exp" && len(e.Args) == 1 {
			power, ok := expAffinePowerInBase(e, variable, baseSlope, baseConst)
			if !ok || power < 0 {
				return nil, false
			}
			if power == 0 {
				return ast.NewNumberLiteral(big.NewRat(1, 1)), true
			}
			if power == 1 {
				return ast.NewVariable(carrier), true
			}
			return ast.NewPower(ast.NewVariable(carrier), ast.NewNumberLiteral(big.NewRat(int64(power), 1))), true
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			rewritten, ok := rewriteExpAffineCarrierToSymbol(arg, variable, baseSlope, baseConst, carrier)
			if !ok {
				return nil, false
			}
			args[i] = rewritten
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}, true
	default:
		return expr, false
	}
}

type expAffineTerm struct {
	slope    *big.Rat
	constant *big.Rat
}

func collectExpAffineTerms(expr ast.Expr, variable string, out *[]expAffineTerm) bool {
	switch e := expr.(type) {
	case nil:
		return false
	case *ast.NumberLiteral, *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return collectExpAffineTerms(e.Expr, variable, out)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		return collectExpAffineTerms(e.Left, variable, out) && collectExpAffineTerms(e.Right, variable, out)
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return false
		}
		if strings.ToLower(strings.TrimSpace(e.Callee.Name)) == "exp" {
			a, b, ok := matchExpLinear(e, variable)
			if !ok || a == nil || b == nil || a.Sign() == 0 {
				return false
			}
			*out = append(*out, expAffineTerm{slope: a, constant: b})
			return true
		}
		for _, arg := range e.Args {
			if !collectExpAffineTerms(arg, variable, out) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func commonExpAffineBase(terms []expAffineTerm) (*big.Rat, *big.Rat, bool) {
	if len(terms) == 0 || terms[0].slope == nil || terms[0].slope.Sign() == 0 {
		return nil, nil, false
	}
	baseSlope := expAbsRat(terms[0].slope)
	ratioConstSlope := new(big.Rat).Quo(terms[0].constant, terms[0].slope)
	for _, term := range terms[1:] {
		if term.slope == nil || term.slope.Sign() == 0 || term.constant == nil {
			return nil, nil, false
		}
		baseSlope = gcdRat(baseSlope, expAbsRat(term.slope))
		if baseSlope == nil || baseSlope.Sign() == 0 {
			return nil, nil, false
		}
		if new(big.Rat).Quo(term.constant, term.slope).Cmp(ratioConstSlope) != 0 {
			return nil, nil, false
		}
	}
	if terms[0].slope.Sign() < 0 {
		baseSlope.Neg(baseSlope)
	}
	baseConst := new(big.Rat).Mul(baseSlope, ratioConstSlope)
	return baseSlope, baseConst, true
}

func expAbsRat(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	out := new(big.Rat).Set(r)
	if out.Sign() < 0 {
		out.Neg(out)
	}
	return out
}

func expAffinePolynomialInBase(expr ast.Expr, variable string, baseSlope, baseConst *big.Rat) (map[int]*big.Rat, bool) {
	out := make(map[int]*big.Rat)
	if !accumulateExpAffinePolynomial(out, expr, variable, baseSlope, baseConst, big.NewRat(1, 1)) {
		return nil, false
	}
	for exp, coeff := range out {
		if coeff == nil || coeff.Sign() == 0 {
			delete(out, exp)
		}
	}
	return out, len(out) > 0
}

func accumulateExpAffinePolynomial(out map[int]*big.Rat, expr ast.Expr, variable string, baseSlope, baseConst, scale *big.Rat) bool {
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.BinaryAdd:
			return accumulateExpAffinePolynomial(out, e.Left, variable, baseSlope, baseConst, scale) &&
				accumulateExpAffinePolynomial(out, e.Right, variable, baseSlope, baseConst, scale)
		case ast.BinarySub:
			return accumulateExpAffinePolynomial(out, e.Left, variable, baseSlope, baseConst, scale) &&
				accumulateExpAffinePolynomial(out, e.Right, variable, baseSlope, baseConst, new(big.Rat).Neg(scale))
		case ast.BinaryMul:
			if rat, ok := evalNumericRationalConstant(e.Left); ok && rat != nil {
				return accumulateExpAffinePolynomial(out, e.Right, variable, baseSlope, baseConst, new(big.Rat).Mul(scale, rat))
			}
			if rat, ok := evalNumericRationalConstant(e.Right); ok && rat != nil {
				return accumulateExpAffinePolynomial(out, e.Left, variable, baseSlope, baseConst, new(big.Rat).Mul(scale, rat))
			}
		}
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.UnaryPlus:
			return accumulateExpAffinePolynomial(out, e.Expr, variable, baseSlope, baseConst, scale)
		case ast.UnaryMinus:
			return accumulateExpAffinePolynomial(out, e.Expr, variable, baseSlope, baseConst, new(big.Rat).Neg(scale))
		}
	}

	if rat, ok := evalNumericRationalConstant(expr); ok && rat != nil {
		addExpAffinePolyTerm(out, 0, new(big.Rat).Mul(scale, rat))
		return true
	}
	if pow, ok := expAffinePowerInBase(expr, variable, baseSlope, baseConst); ok {
		addExpAffinePolyTerm(out, pow, scale)
		return true
	}
	return false
}

func expAffinePowerInBase(expr ast.Expr, variable string, baseSlope, baseConst *big.Rat) (int, bool) {
	a, b, ok := matchExpLinear(expr, variable)
	if !ok || a == nil || b == nil || baseSlope == nil || baseSlope.Sign() == 0 {
		return 0, false
	}
	return expAffinePowerFromCoeffs(a, b, baseSlope, baseConst)
}

func expAffinePowerFromCoeffs(a, b, baseSlope, baseConst *big.Rat) (int, bool) {
	if a == nil || b == nil || baseSlope == nil || baseSlope.Sign() == 0 {
		return 0, false
	}
	ratio := new(big.Rat).Quo(a, baseSlope)
	if !ratio.IsInt() || !ratio.Num().IsInt64() {
		return 0, false
	}
	if new(big.Rat).Mul(ratio, baseConst).Cmp(b) != 0 {
		return 0, false
	}
	n := ratio.Num().Int64()
	if n < -64 || n > 64 {
		return 0, false
	}
	return int(n), true
}

func addExpAffinePolyTerm(out map[int]*big.Rat, exp int, coeff *big.Rat) {
	if coeff == nil || coeff.Sign() == 0 {
		return
	}
	if out[exp] == nil {
		out[exp] = new(big.Rat).Set(coeff)
		return
	}
	out[exp].Add(out[exp], coeff)
}

func scaleExpAffinePolynomial(poly map[int]*big.Rat, scale *big.Rat) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(poly))
	if scale == nil || scale.Sign() == 0 {
		return out
	}
	for exp, coeff := range poly {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		out[exp] = new(big.Rat).Mul(coeff, scale)
	}
	return out
}

func shiftExpAffinePolynomial(poly map[int]*big.Rat, shift int) map[int]*big.Rat {
	out := make(map[int]*big.Rat, len(poly))
	for exp, coeff := range poly {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		out[exp+shift] = new(big.Rat).Set(coeff)
	}
	return out
}

func clearExpAffineLaurentDenominators(num, den map[int]*big.Rat) (map[int]*big.Rat, map[int]*big.Rat) {
	minExp := 0
	seen := false
	for exp, coeff := range num {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		if !seen || exp < minExp {
			minExp = exp
			seen = true
		}
	}
	for exp, coeff := range den {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		if !seen || exp < minExp {
			minExp = exp
			seen = true
		}
	}
	if !seen || minExp >= 0 {
		return num, den
	}
	shift := -minExp
	return shiftExpAffinePolynomial(num, shift), shiftExpAffinePolynomial(den, shift)
}

func expAffinePolynomialIsConstant(poly map[int]*big.Rat) bool {
	if len(poly) == 0 {
		return false
	}
	for exp, coeff := range poly {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		if exp != 0 {
			return false
		}
	}
	return true
}

func formatExpSubstitutionMonomial(coeff *big.Rat, exp int, variable string) string {
	if coeff == nil || coeff.Sign() == 0 || exp < 0 {
		return ""
	}
	base := "1"
	if exp == 1 {
		base = variable
	} else if exp > 1 {
		base = variable + "^" + fmt.Sprint(exp)
	}
	if coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return base
	}
	if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
		if base == "1" {
			return "-1"
		}
		return "-" + base
	}
	return formatRational(coeff) + "*" + base
}

func formatExpSubstitutionPolynomial(poly map[int]*big.Rat, variable string) string {
	if len(poly) == 0 {
		return ""
	}
	maxExp := 0
	for exp := range poly {
		if exp > maxExp {
			maxExp = exp
		}
	}
	var terms []string
	for exp := maxExp; exp >= 0; exp-- {
		term := formatExpSubstitutionMonomial(poly[exp], exp, variable)
		if term != "" {
			terms = append(terms, term)
		}
	}
	return strings.Join(terms, " + ")
}

func formatAffineFromCoeff(a, b *big.Rat, variable string) string {
	main := formatLinearScaleArg(a, variable)
	if b == nil || b.Sign() == 0 {
		return main
	}
	if b.Sign() > 0 {
		return main + "+" + formatRational(b)
	}
	return main + formatRational(b)
}

func integrateExpScale(scale *big.Rat, variable string) string {
	if scale.Sign() == 0 {
		return variable
	}
	arg := formatLinearScaleArg(scale, variable)
	return "exp(" + arg + ")/(" + formatRational(scale) + ")"
}

// tryIntegrateExpTimesHyperbolic handles
//
//	∫ c*exp(a*x)*sinh(b*x) dx and ∫ c*exp(a*x)*cosh(b*x) dx,
//
// for rational constants a,b,c.
func tryIntegrateExpTimesHyperbolic(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 2 {
		return "", false
	}

	coeff := big.NewRat(1, 1)
	var expArg ast.Expr
	var hypFn string
	var hypArg ast.Expr

	for _, f := range factors {
		if c, ok := extractNumericConstant(f); ok {
			coeff = new(big.Rat).Mul(coeff, c)
			continue
		}
		if call, ok := isUnaryCallNamed(f, "exp"); ok {
			if expArg != nil {
				return "", false
			}
			expArg = call.Args[0]
			continue
		}
		if fn, arg, ok := isHyperbolicCall(f); ok && (fn == "sinh" || fn == "cosh") {
			if hypFn != "" {
				return "", false
			}
			hypFn = fn
			hypArg = arg
			continue
		}
		return "", false
	}

	if expArg == nil || hypFn == "" {
		return "", false
	}

	a, okA := parseRationalLinearScale(expArg, variable)
	b, okB := parseRationalLinearScale(hypArg, variable)
	if !okA || !okB {
		return "", false
	}

	sum := new(big.Rat).Add(a, b)
	diff := new(big.Rat).Sub(a, b)
	termPlus := integrateExpScale(sum, variable)
	termMinus := integrateExpScale(diff, variable)

	var inner string
	if hypFn == "sinh" {
		inner = termPlus + " - " + termMinus
	} else {
		inner = termPlus + " + " + termMinus
	}

	scale := new(big.Rat).Quo(coeff, big.NewRat(2, 1))
	return applyOuterScale(scale, inner), true
}

func ratIsZeroISH(r *big.Rat) bool {
	return r == nil || r.Sign() == 0
}

func formatAbsRatISH(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.Sign() >= 0 {
		return formatRational(r)
	}
	return formatRational(new(big.Rat).Neg(r))
}

func formatLinearAxPlusB(a, b *big.Rat, variable string) string {
	if ratIsZeroISH(a) && ratIsZeroISH(b) {
		return "0"
	}
	if ratIsZeroISH(a) {
		return formatRational(b)
	}

	ax := formatLinearScaleArg(a, variable)
	if ratIsZeroISH(b) {
		return ax
	}
	if b.Sign() > 0 {
		return ax + " + " + formatRational(b)
	}
	return ax + " - " + formatAbsRatISH(b)
}

// tryIntegrateXExpTimesTrig handles
//
//	∫ c*x*exp(a*x)*sin(b*x) dx and ∫ c*x*exp(a*x)*cos(b*x) dx
//
// with rational constants a,b,c.
func tryIntegrateXExpTimesTrig(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) < 3 {
		return "", false
	}

	coeff := big.NewRat(1, 1)
	hasX := false
	var expArg ast.Expr
	var trigFn string
	var trigArg ast.Expr

	for _, f := range factors {
		if c, ok := extractNumericConstant(f); ok {
			coeff = new(big.Rat).Mul(coeff, c)
			continue
		}
		if isSymbolNamed(f, variable) {
			if hasX {
				return "", false
			}
			hasX = true
			continue
		}
		if call, ok := isUnaryCallNamed(f, "exp"); ok {
			if expArg != nil {
				return "", false
			}
			expArg = call.Args[0]
			continue
		}
		if fn, arg, ok := isTrigCall(f); ok && (fn == "sin" || fn == "cos") {
			if trigFn != "" {
				return "", false
			}
			trigFn = fn
			trigArg = arg
			continue
		}
		return "", false
	}

	if !hasX || expArg == nil || trigFn == "" {
		return "", false
	}

	a, okA := parseRationalLinearScale(expArg, variable)
	b, okB := parseRationalLinearScale(trigArg, variable)
	if !okA || !okB {
		return "", false
	}

	a2 := new(big.Rat).Mul(a, a)
	b2 := new(big.Rat).Mul(b, b)
	den := new(big.Rat).Add(a2, b2)
	if den.Sign() == 0 {
		return "", false
	}
	den2 := new(big.Rat).Mul(den, den)

	var sAx, sConst, cAx, cConst *big.Rat
	switch trigFn {
	case "sin":
		// ∫ x e^{ax} sin(bx) dx = e^{ax}((A x + B)sin(bx) + (C x + D)cos(bx))
		// A = a/(a²+b²), C = -b/(a²+b²)
		// B = -(a²-b²)/(a²+b²)², D = 2ab/(a²+b²)²
		sAx = new(big.Rat).Quo(a, den)
		cAx = new(big.Rat).Neg(new(big.Rat).Quo(b, den))
		sConst = new(big.Rat).Neg(new(big.Rat).Quo(new(big.Rat).Sub(a2, b2), den2))
		cConst = new(big.Rat).Quo(new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(a, b)), den2)
	case "cos":
		// ∫ x e^{ax} cos(bx) dx = e^{ax}((A x + B)sin(bx) + (C x + D)cos(bx))
		// A = b/(a²+b²), C = a/(a²+b²)
		// B = -2ab/(a²+b²)², D = (b²-a²)/(a²+b²)²
		sAx = new(big.Rat).Quo(b, den)
		cAx = new(big.Rat).Quo(a, den)
		sConst = new(big.Rat).Neg(new(big.Rat).Quo(new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(a, b)), den2))
		cConst = new(big.Rat).Quo(new(big.Rat).Sub(b2, a2), den2)
	default:
		return "", false
	}

	expStr := "exp(" + formatLinearScaleArg(a, variable) + ")"
	sinStr := "sin(" + formatLinearScaleArg(b, variable) + ")"
	cosStr := "cos(" + formatLinearScaleArg(b, variable) + ")"
	sLinear := formatLinearAxPlusB(sAx, sConst, variable)
	cLinear := formatLinearAxPlusB(cAx, cConst, variable)

	inner := "((" + sLinear + ")*" + sinStr + " + (" + cLinear + ")*" + cosStr + ")"
	return applyOuterScale(coeff, expStr+"*"+inner), true
}

func formatInvTimesSqrtPi(a *big.Rat, factor int64) string {
	if a == nil || a.Sign() == 0 {
		return ""
	}
	den := formatRational(a)
	if factor != 1 {
		den = fmt.Sprintf("%d*(%s)", factor, den)
	}
	return "1/((" + den + ")*sqrt(pi))"
}

func formatInv4ASquared(a *big.Rat) string {
	if a == nil || a.Sign() == 0 {
		return ""
	}
	aStr := formatRational(a)
	return "1/(4*(" + aStr + ")^2)"
}

// tryIntegrateErfErfcLinear handles:
//
//	∫ c*erf(a*x) dx
//	∫ c*erfc(a*x) dx
//	∫ c*x*erf(a*x) dx
//	∫ c*x*erfc(a*x) dx
//
// with rational constants a,c (a ≠ 0).
func tryIntegrateErfErfcLinear(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}

	coeff := big.NewRat(1, 1)
	xPow := 0
	var fn string
	var arg ast.Expr

	for _, f := range factors {
		if c, ok := extractNumericConstant(f); ok {
			coeff = new(big.Rat).Mul(coeff, c)
			continue
		}
		if isSymbolNamed(f, variable) {
			xPow++
			continue
		}
		call, ok := f.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
			return "", false
		}
		name := strings.ToLower(call.Callee.Name)
		if name != "erf" && name != "erfc" {
			return "", false
		}
		if fn != "" {
			return "", false
		}
		fn = name
		arg = call.Args[0]
	}

	if fn == "" || arg == nil || xPow > 1 {
		return "", false
	}

	a, ok := parseRationalLinearScale(arg, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}

	argStr := formatLinearScaleArg(a, variable)
	gauss := "exp(-(" + argStr + ")^2)"
	invASqrtPi := formatInvTimesSqrtPi(a, 1)
	inv2ASqrtPi := formatInvTimesSqrtPi(a, 2)
	inv4ASq := formatInv4ASquared(a)

	var base string
	switch {
	case xPow == 0 && fn == "erf":
		base = variable + "*erf(" + argStr + ") + (" + invASqrtPi + ")*" + gauss
	case xPow == 0 && fn == "erfc":
		base = variable + "*erfc(" + argStr + ") - (" + invASqrtPi + ")*" + gauss
	case xPow == 1 && fn == "erf":
		base = "((" + variable + "^2)/2 - (" + inv4ASq + "))*erf(" + argStr + ") + (" + inv2ASqrtPi + ")*" + variable + "*" + gauss
	case xPow == 1 && fn == "erfc":
		base = "((" + variable + "^2)/2)*erfc(" + argStr + ") + (" + inv4ASq + ")*erf(" + argStr + ") - (" + inv2ASqrtPi + ")*" + variable + "*" + gauss
	default:
		return "", false
	}

	return applyOuterScale(coeff, base), true
}

// tryClassifyExpOfExpNonElementary recognizes c*exp(exp(a*x+b)) with c a NONZERO rational and
// a != 0, and returns the decided verdict ("Non-elementary integral") without entering the
// expensive recursive integration paths.
//
// Proof (Ferratica-mz37d audit; this was documented as a "policy classification"). The
// integrand is in the class of exp_of_exp_rde.go with u = a*x+b, h = 1, d = 1 and a_1 = c ∈ Q*:
// θ = exp(u) is a hyperexponential monomial over Q(x) because n*u' = n*a is never a logarithmic
// derivative of Q(x) (Thm 5.1.2, p.130), t = exp(θ) is a monomial over Q(x)(θ) (Thm 5.1.2), and
// by Thm 5.9.1 (pp.160-161) ∫c*t is elementary only if Dv + θ*a*v = c has a solution
// v ∈ Q(x)(θ), which Lemma 6.1.1 (p.182) and the Laurent argument of exp_of_exp_rde.go step 4
// rule out. The constant factor must be provably nonzero: 0*exp(exp(x)) is the zero integrand,
// whose integral is elementary.
func tryClassifyExpOfExpNonElementary(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}

	var nestedExpArg ast.Expr
	for _, f := range factors {
		if c, ok := extractNumericConstant(f); ok {
			if c.Sign() == 0 {
				return "", false
			}
			continue
		}
		// Peel exactly two exponential layers, written as exp(g) or the
		// equivalent Euler-base power e^(g) (Bronstein Def. 5.1.3).
		outerArg, ok := expLayerArgument(f)
		if !ok {
			return "", false
		}
		innerArg, ok := expLayerArgument(outerArg)
		if !ok {
			return "", false
		}
		if nestedExpArg != nil {
			return "", false
		}
		nestedExpArg = innerArg
	}

	if nestedExpArg == nil {
		return "", false
	}

	a, _, ok := matchLinearInX(nestedExpArg, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}
	return "Non-elementary integral", true
}

// tryClassifyNestedExpTowerNonElementary recognizes the pure tower family
// c*exp(exp(...exp(a*x+b)...)) with tower depth >= 3, c a NONZERO rational and a != 0, and
// classifies it as non-elementary before the full hyperexponential tower machinery runs.
//
// Proof (Ferratica-mz37d audit; the earlier sketch claimed a Laurent recurrence without
// proving the tower is a tower of monomials). Let T_0 = a*x+b, T_j = exp(T_(j-1)),
// k_0 = Q(x), k_j = k_(j-1)(T_j), n the depth and the integrand c*T_n. Claim P(j), j >= 0:
// for every integer m != 0, m*D(T_j) is not Dw/w for any w ∈ k_j*, and for j >= 1, T_j is a
// hyperexponential monomial over k_(j-1) with Const(k_j) = Q and S^irr = {T_j}.
//   - P(0): m*a is a nonzero constant, while Dw/w = Σ m_l/(x - α_l) for w ∈ Q(x)* vanishes at
//     infinity (exp_of_exp_rde.go step 1).
//   - P(j-1) => P(j): D(T_j)/T_j = D(T_(j-1)) is not a logarithmic derivative of a
//     k_(j-1)-radical by P(j-1), so Bronstein Thm 5.1.2 (p.130) makes T_j a monomial with
//     Const(k_j) = Q and S^irr = {T_j}. Then m*D(T_j) = (m*D(T_(j-1)))*T_j has T_j-degree 1
//     with a nonzero coefficient in k_(j-1), while Dw/w for w ∈ k_j* is an element of k_(j-1)
//     plus partial fractions at normal irreducibles (exp_of_exp_rde.go step 2): they differ.
// The top level is then exp_of_exp_rde.go steps 3-4 with k0 = k_(n-2), θ = T_(n-1),
// u = T_(n-2), h = 1, d = 1, s = D(u) and a_1 = c ∈ k0*: by Thm 5.9.1 (pp.160-161) an
// elementary ∫c*T_n needs Dv + D(u)*θ*v = c solvable in k0(θ); by Lemma 6.1.1 (p.182) v is a
// Laurent polynomial in θ, the top term forces deg_θ v = -1, and the bottom term
// v_r' + r*D(u)*v_r = 0 (r <= -1) contradicts P(n-2). Every step holds over an arbitrary
// constant field of characteristic 0, so the verdict is also transported through c*G + r by
// decided_verdict_linear_transport.go. A zero factor is the zero integrand and is rejected.
func tryClassifyNestedExpTowerNonElementary(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}

	var innermost ast.Expr
	for _, f := range factors {
		if c, ok := extractNumericConstant(f); ok {
			if c.Sign() == 0 {
				return "", false
			}
			continue
		}
		depth, inner, ok := matchNestedExpTower(f)
		if !ok || depth < 3 {
			return "", false
		}
		if innermost != nil {
			return "", false
		}
		innermost = inner
	}

	if innermost == nil {
		return "", false
	}

	a, _, ok := matchLinearInX(innermost, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}
	return "Non-elementary integral", true
}

func matchNestedExpTower(expr ast.Expr) (int, ast.Expr, bool) {
	depth := 0
	cur := expr
	for {
		arg, ok := expLayerArgument(cur)
		if !ok {
			break
		}
		depth++
		cur = arg
	}
	if depth == 0 {
		return 0, nil, false
	}
	return depth, cur, true
}

// expLayerArgument peels a single exponential layer written either as the call
// exp(g) or as the Euler-base power e^(g), returning g. Both denote the same
// hyperexponential monomial (Bronstein Def. 5.1.3), so the nested-tower classifier
// must treat them identically; otherwise e^(e^(e^(e^x))) falls through to the
// exact-core hyperexponential solver, which has no fast rejection for such towers.
func expLayerArgument(expr ast.Expr) (ast.Expr, bool) {
	if call, ok := isUnaryCallNamed(expr, "exp"); ok && call != nil && len(call.Args) == 1 {
		return call.Args[0], true
	}
	if b, ok := expr.(*ast.BinaryExpr); ok && b != nil && b.Op == ast.BinaryPow && isEulerSymbolExpr(b.Left) {
		return b.Right, true
	}
	return nil, false
}

// tryClassifyAffineTimesExpOfAffineExpNonElementary recognizes the narrower
// family c*exp((a*x+b)*exp(m*x+n)) with a,m != 0 and c a PROVABLY NONZERO constant, and
// classifies it as non-elementary before the full hyperexponential tower machinery runs.
//
// Proof (Ferratica-mz37d audit; the earlier sketch asserted the Laurent form of q
// without the normality argument). The integrand is in the class of exp_of_exp_rde.go with
// u = m*x+n, h = a*x+b, d = 1 and a_1 = c: θ = exp(u) is a hyperexponential monomial over
// K(x) (n*m is never a logarithmic derivative of K(x), Thm 5.1.2 p.130), Dt/t = s*θ with
// s = h' + u'*h = a + m*(a*x+b) != 0, t is a monomial over K(x)(θ) (Thm 5.1.2), and by
// Thm 5.9.1 (pp.160-161) ∫c*t is elementary only if Dv + s*θ*v = c is solvable in K(x)(θ),
// which Lemma 6.1.1 (p.182) and the Laurent argument of exp_of_exp_rde.go step 4 rule out.
// The x-free factors are read with their symbols as generic constants; one that is not
// provably nonzero (0, a-a, sin(0)) declines, since the zero integrand is elementary.
func tryClassifyAffineTimesExpOfAffineExpNonElementary(expr ast.Expr, variable string) (string, bool) {
	if expr == nil {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}

	var outerExp *ast.CallExpr
	for _, f := range factors {
		if isConstantWrtVar(f, variable) {
			if !provablyNonzeroConstantFactor(f, variable) {
				return "", false
			}
			continue
		}
		call, ok := isUnaryCallNamed(f, "exp")
		if !ok || call == nil || len(call.Args) != 1 {
			return "", false
		}
		if outerExp != nil {
			return "", false
		}
		outerExp = call
	}
	if outerExp == nil {
		return "", false
	}

	affineOuter, innerExpArg, ok := matchAffineTimesExpOfAffine(outerExp.Args[0], variable)
	if !ok || affineOuter == nil || innerExpArg == nil {
		return "", false
	}
	a, _, ok := matchLinearInX(affineOuter, variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}
	m, _, ok := matchLinearInX(innerExpArg, variable)
	if !ok || m == nil || m.Sign() == 0 {
		return "", false
	}

	return "Non-elementary integral", true
}

// provablyNonzeroConstantFactor reports true only for an x-free factor that is provably nonzero.
// Symbols are read as independent transcendental constants (generic values), as the classifiers
// always did. Proved nonzero: a nonzero rational; a rational expression in symbols that is nonzero
// over Q(symbols) (the imaginary unit excluded there, since i^2+1 = 0); a product or quotient of
// nonzero factors; a power of a nonzero base (b^w = exp(w*log(b)) with b != 0); exp of anything
// (exp never vanishes); sqrt of a nonzero argument; and log of a rational other than 0 and 1
// (the principal log(q) = ln|q| + i*arg(q) vanishes only at q = 1). Anything else -- 0, a-a,
// sin(0), 1+sqrt(2) -- is not proved nonzero.
func provablyNonzeroConstantFactor(f ast.Expr, variable string) bool {
	if f == nil || exprContainsSymbol(f, variable) {
		return false
	}
	if c, ok := extractNumericConstant(f); ok {
		return c.Sign() != 0
	}
	switch n := f.(type) {
	case *ast.Symbol:
		// a generic constant; the imaginary unit is nonzero as well
		return n != nil
	case *ast.ComplexLiteral:
		// the parser's i: nonzero when either part is (big.Float, exact for the literals it makes)
		return n != nil && ((n.Real != nil && n.Real.Sign() != 0) || (n.Imag != nil && n.Imag.Sign() != 0))
	case *ast.UnaryExpr:
		if n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) {
			return provablyNonzeroConstantFactor(n.Expr, variable)
		}
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			if provablyNonzeroConstantFactor(n.Left, variable) && provablyNonzeroConstantFactor(n.Right, variable) {
				return true
			}
		case ast.BinaryPow:
			if provablyNonzeroConstantFactor(n.Left, variable) {
				return true
			}
		}
	case *ast.CallExpr:
		if call, ok := isUnaryCallNamed(n, "exp"); ok && call != nil {
			return true
		}
		if call, ok := isUnaryCallNamed(n, "sqrt"); ok && call != nil {
			return provablyNonzeroConstantFactor(call.Args[0], variable)
		}
		call, ok := isUnaryCallNamed(n, "log")
		if !ok {
			call, ok = isUnaryCallNamed(n, "ln")
		}
		if ok && call != nil {
			q, isRational := extractNumericConstant(call.Args[0])
			return isRational && q.Sign() != 0 && q.Cmp(big.NewRat(1, 1)) != 0
		}
	}
	syms := map[string]bool{}
	collectFreeSymbols(f, syms)
	names := make([]string, 0, len(syms))
	for name := range syms {
		names = append(names, name)
	}
	value, ok := buildKXRational(f, "", decidedVerdictConstantSymbols(names, variable), nil)
	return ok && value != nil && !value.IsZero()
}

func matchAffineTimesExpOfAffine(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return nil, nil, false
	}

	if call, ok := isUnaryCallNamed(bin.Left, "exp"); ok && call != nil && len(call.Args) == 1 {
		if _, _, ok := matchLinearInX(bin.Right, variable); ok {
			if _, _, ok := matchLinearInX(call.Args[0], variable); ok {
				return bin.Right, call.Args[0], true
			}
		}
	}
	if call, ok := isUnaryCallNamed(bin.Right, "exp"); ok && call != nil && len(call.Args) == 1 {
		if _, _, ok := matchLinearInX(bin.Left, variable); ok {
			if _, _, ok := matchLinearInX(call.Args[0], variable); ok {
				return bin.Left, call.Args[0], true
			}
		}
	}
	return nil, nil, false
}
