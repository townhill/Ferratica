package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// IVTCertifyString applies a conservative IVT certificate to supported real expressions.
func IVTCertifyString(expr, lowerExpr, upperExpr, targetExpr string, optVar ...string) (string, error) {
	variable := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: ivt_certify(f, a, b, k[, x])")
	}
	if len(optVar) == 1 {
		variable = normalizeStandaloneVariable(optVar[0], "x")
	}
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, variable, "ivt_certify")
	if err != nil {
		return "", err
	}
	fExpr, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	targetAST, err := parseStandaloneConstantAST(targetExpr, variable, "ivt_certify target")
	if err != nil {
		return "", err
	}
	// Continuity is a property of the expression as written: normalizing cancels the divisor of
	// (x^2-1)/(x-1), which has no value at 1.
	written := ast.NewSub(cloneExprAST(fExpr), cloneExprAST(targetAST))
	fExpr = normalizeStandaloneExpr(fExpr, variable)
	targetAST = normalizeStandaloneExpr(targetAST, variable)
	gExpr := normalizeStandaloneExpr(ast.NewSub(cloneExprAST(fExpr), cloneExprAST(targetAST)), variable)
	continuityReason, ok := certifyRealContinuousOnInterval(written, variable, interval)
	if !ok {
		return "", fmt.Errorf("ivt_certify currently supports theorem-backed certificates only for supported continuous real families on closed rational intervals")
	}
	leftValue, ok := evalExactRationalExprAtRational(gExpr, variable, interval.lowerRat)
	if !ok {
		return "", fmt.Errorf("ivt_certify requires exact endpoint evaluation for f(x)-k at a")
	}
	rightValue, ok := evalExactRationalExprAtRational(gExpr, variable, interval.upperRat)
	if !ok {
		return "", fmt.Errorf("ivt_certify requires exact endpoint evaluation for f(x)-k at b")
	}
	fields := []string{
		"interval = " + interval.text(),
		"target = " + simplifyStandaloneFormattedExpr(targetAST, variable),
		"continuous = true",
		"continuity_reason = " + continuityReason,
		"g(a) = " + leftValue.RatString(),
		"g(b) = " + rightValue.RatString(),
	}
	switch {
	case leftValue.Sign() == 0:
		fields = append(fields,
			"certified = true",
			"theorem = Intermediate Value Theorem",
			"conclusion = endpoint witness at a: f(a) = k",
		)
	case rightValue.Sign() == 0:
		fields = append(fields,
			"certified = true",
			"theorem = Intermediate Value Theorem",
			"conclusion = endpoint witness at b: f(b) = k",
		)
	case leftValue.Sign()*rightValue.Sign() < 0:
		fields = append(fields,
			"certified = true",
			"theorem = Intermediate Value Theorem",
			"conclusion = there exists c in "+interval.text()+" with f(c) = "+simplifyStandaloneFormattedExpr(targetAST, variable),
		)
	default:
		fields = append(fields,
			"certified = false",
			"reason = endpoint values of f-k do not have opposite signs, so the current IVT certificate does not apply",
		)
	}
	return formatStandaloneObject(fields), nil
}

// FixedPointTheoremString certifies a fixed point by applying IVT to g(x)=f(x)-x.
func FixedPointTheoremString(expr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	variable := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: fixed_point_theorem(f, a, b[, x])")
	}
	if len(optVar) == 1 {
		variable = normalizeStandaloneVariable(optVar[0], "x")
	}
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, variable, "fixed_point_theorem")
	if err != nil {
		return "", err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	written := ast.NewSub(cloneExprAST(parsed), &ast.Symbol{Name: variable})
	parsed = normalizeStandaloneExpr(parsed, variable)
	gExpr := normalizeStandaloneExpr(ast.NewSub(cloneExprAST(parsed), &ast.Symbol{Name: variable}), variable)
	continuityReason, ok := certifyRealContinuousOnInterval(written, variable, interval)
	if !ok {
		return "", fmt.Errorf("fixed_point_theorem currently supports theorem-backed certificates only for supported continuous real families on closed rational intervals")
	}
	leftValue, ok := evalExactRationalExprAtRational(gExpr, variable, interval.lowerRat)
	if !ok {
		return "", fmt.Errorf("fixed_point_theorem requires exact endpoint evaluation for f(x)-x at a")
	}
	rightValue, ok := evalExactRationalExprAtRational(gExpr, variable, interval.upperRat)
	if !ok {
		return "", fmt.Errorf("fixed_point_theorem requires exact endpoint evaluation for f(x)-x at b")
	}
	fields := []string{
		"interval = " + interval.text(),
		"continuous = true",
		"continuity_reason = " + continuityReason,
		"g(a) = f(a)-a = " + leftValue.RatString(),
		"g(b) = f(b)-b = " + rightValue.RatString(),
	}
	switch {
	case leftValue.Sign() == 0:
		fields = append(fields,
			"certified = true",
			"theorem = fixed-point via IVT",
			"conclusion = a is a fixed point",
		)
	case rightValue.Sign() == 0:
		fields = append(fields,
			"certified = true",
			"theorem = fixed-point via IVT",
			"conclusion = b is a fixed point",
		)
	case leftValue.Sign()*rightValue.Sign() < 0:
		fields = append(fields,
			"certified = true",
			"theorem = fixed-point via IVT",
			"conclusion = there exists c in "+interval.text()+" with f(c) = c",
		)
	default:
		fields = append(fields,
			"certified = false",
			"reason = endpoint values of f(x)-x do not have opposite signs, so the current fixed-point certificate does not apply",
		)
	}
	return formatStandaloneObject(fields), nil
}

// BoundednessTheoremString returns a theorem-backed boundedness certificate on a closed interval.
func BoundednessTheoremString(expr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	return closedIntervalExistenceTheoremString("boundedness_theorem", expr, lowerExpr, upperExpr, optVar...)
}

// ExtremeValueTheoremString returns a theorem-backed extreme-value certificate on a closed interval.
func ExtremeValueTheoremString(expr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	return closedIntervalExistenceTheoremString("extreme_value_theorem", expr, lowerExpr, upperExpr, optVar...)
}

func closedIntervalExistenceTheoremString(command, expr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	variable := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: %s(f, a, b[, x])", command)
	}
	if len(optVar) == 1 {
		variable = normalizeStandaloneVariable(optVar[0], "x")
	}
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, variable, command)
	if err != nil {
		return "", err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	continuityReason, ok := certifyRealContinuousOnInterval(parsed, variable, interval)
	parsed = normalizeStandaloneExpr(parsed, variable)
	if !ok {
		return "", fmt.Errorf("%s currently supports theorem-backed certificates only for supported continuous real families on closed rational intervals", command)
	}
	fields := []string{
		"interval = " + interval.text(),
		"continuous = true",
		"continuity_reason = " + continuityReason,
	}
	if command == "boundedness_theorem" {
		fields = append(fields,
			"certified = true",
			"theorem = Boundedness Theorem",
			"conclusion = f is bounded on "+interval.text(),
		)
	} else {
		fields = append(fields,
			"certified = true",
			"theorem = Extreme Value Theorem",
			"conclusion = f attains both a maximum and a minimum on "+interval.text(),
		)
	}
	return formatStandaloneObject(fields), nil
}

func certifyRealContinuousOnInterval(expr ast.Expr, variable string, interval *realClosedInterval) (string, bool) {
	if expr == nil || interval == nil {
		return "", false
	}
	// Before normalization, which may cancel a divisor.
	if reason, ok := certifyRationalExprContinuousOnInterval(expr, variable, interval); ok {
		return reason, true
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return "constant functions are continuous", true
	case *ast.Symbol:
		if n == nil {
			return "", false
		}
		if strings.EqualFold(strings.TrimSpace(n.Name), variable) {
			return "the identity function is continuous", true
		}
		return "parameters are treated as constants", true
	case *ast.UnaryExpr:
		switch n.Op {
		case ast.UnaryPlus, ast.UnaryMinus:
			reason, ok := certifyRealContinuousOnInterval(n.Expr, variable, interval)
			if !ok {
				return "", false
			}
			return "unary sign preserves continuity; " + reason, true
		default:
			return "", false
		}
	case *ast.BinaryExpr:
		leftReason, leftOK := certifyRealContinuousOnInterval(n.Left, variable, interval)
		rightReason, rightOK := certifyRealContinuousOnInterval(n.Right, variable, interval)
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			if !leftOK || !rightOK {
				return "", false
			}
			return "finite sums/products of continuous functions are continuous", true
		case ast.BinaryDiv:
			if !leftOK || !rightOK {
				return "", false
			}
			denReason, ok := certifyExprNonzeroOnInterval(n.Right, variable, interval)
			if !ok {
				return "", false
			}
			return "quotients of continuous functions are continuous when the denominator stays nonzero (" + denReason + ")", true
		case ast.BinaryPow:
			expRat, ok := evalNumericRat(n.Right)
			if !leftOK || !rightOK {
				return "", false
			}
			if !ok || expRat == nil {
				// b^g = exp(g*log(b)), as e^x and x^x.
				reason, ok := certifyExprPositiveOnInterval(n.Left, variable, interval)
				if !ok {
					return "", false
				}
				return "a power with a positive base is continuous (" + reason + ")", true
			}
			if !expRat.IsInt() {
				certify := certifyExprNonnegativeOnInterval
				if expRat.Sign() < 0 {
					certify = certifyExprPositiveOnInterval
				}
				reason, ok := certify(n.Left, variable, interval)
				if !ok {
					return "", false
				}
				return "a real power is continuous on this range of its base (" + reason + ")", true
			}
			if expRat.Sign() >= 0 {
				return "integer powers of continuous functions are continuous", true
			}
			baseReason, ok := certifyExprNonzeroOnInterval(n.Left, variable, interval)
			if !ok {
				return "", false
			}
			return "negative integer powers are continuous when the base stays nonzero (" + baseReason + ")", true
		default:
			_ = leftReason
			_ = rightReason
			return "", false
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return "", false
		}
		argReason, ok := certifyRealContinuousOnInterval(n.Args[0], variable, interval)
		if !ok {
			return "", false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "exp", "sin", "cos", "sinh", "cosh", "tanh", "sech", "asinh", "arcsinh", "atan", "arctan", "abs", "erf", "erfc":
			return name + " preserves continuity of its argument; " + argReason, true
		case "tan", "sec", "cot", "csc", "coth", "csch":
			denominator := map[string]string{"tan": "cos", "sec": "cos", "cot": "sin", "csc": "sin", "coth": "sinh", "csch": "sinh"}[name]
			denReason, ok := certifyExprNonzeroOnInterval(ast.NewCall(denominator, cloneExprAST(n.Args[0])), variable, interval)
			if !ok {
				return "", false
			}
			return name + " is continuous where " + denominator + " stays nonzero (" + denReason + ")", true
		case "log", "ln":
			posReason, ok := certifyExprPositiveOnInterval(n.Args[0], variable, interval)
			if !ok {
				return "", false
			}
			return "log is continuous on positive inputs (" + posReason + ")", true
		case "sqrt":
			nonnegReason, ok := certifyExprNonnegativeOnInterval(n.Args[0], variable, interval)
			if !ok {
				return "", false
			}
			return "sqrt is continuous on nonnegative inputs (" + nonnegReason + ")", true
		case "asin", "arcsin", "acos", "arccos":
			leftReason, leftOK := certifyExprNonnegativeOnInterval(ast.NewAdd(&ast.NumberLiteral{Value: big.NewRat(1, 1)}, cloneExprAST(n.Args[0])), variable, interval)
			rightReason, rightOK := certifyExprNonnegativeOnInterval(ast.NewSub(&ast.NumberLiteral{Value: big.NewRat(1, 1)}, cloneExprAST(n.Args[0])), variable, interval)
			if !leftOK || !rightOK {
				return "", false
			}
			return name + " is continuous on [-1,1] (" + leftReason + "; " + rightReason + ")", true
		case "atanh", "arctanh":
			leftReason, leftOK := certifyExprPositiveOnInterval(ast.NewAdd(&ast.NumberLiteral{Value: big.NewRat(1, 1)}, cloneExprAST(n.Args[0])), variable, interval)
			rightReason, rightOK := certifyExprPositiveOnInterval(ast.NewSub(&ast.NumberLiteral{Value: big.NewRat(1, 1)}, cloneExprAST(n.Args[0])), variable, interval)
			if !leftOK || !rightOK {
				return "", false
			}
			return name + " is continuous on (-1,1) (" + leftReason + "; " + rightReason + ")", true
		default:
			return "", false
		}
	default:
		return "", false
	}
}

// certifyRationalExprContinuousOnInterval certifies a rational function of the variable whose
// divisors, as written, stay nonzero on the interval: (x^2-1)/(x-1) has no value at 1.
func certifyRationalExprContinuousOnInterval(expr ast.Expr, variable string, interval *realClosedInterval) (string, bool) {
	divisors, ok := rationalDivisorsInVariable(expr, variable)
	if !ok {
		return "", false
	}
	for _, divisor := range divisors {
		if _, ok := certifyExprNonzeroOnInterval(divisor, variable, interval); !ok {
			return "", false
		}
	}
	if len(divisors) == 0 {
		return "polynomials are continuous on all real intervals", true
	}
	return "rational functions are continuous where the denominator has no real zeros on the interval", true
}

func certifyExprNonzeroOnInterval(expr ast.Expr, variable string, interval *realClosedInterval) (string, bool) {
	const reason = "the expression has no real zeros or poles on "
	if !containsVariable(expr, variable) {
		if constantCertifiedNonzero(expr) {
			return "the expression is a nonzero constant", true
		}
		return "", false
	}
	if _, numPoly, denPoly, ok := rationalOverQOnInterval(expr, variable); ok {
		if polynomialHasRootOnInterval(numPoly, interval) || polynomialHasRootOnInterval(denPoly, interval) {
			return "", false
		}
		return reason + interval.text(), true
	}
	if enclosedSignOnInterval(expr, variable, interval) != 0 {
		return reason + interval.text(), true
	}
	return "", false
}

func certifyExprPositiveOnInterval(expr ast.Expr, variable string, interval *realClosedInterval) (string, bool) {
	return certifyRationalSignConditionOnInterval(expr, variable, interval, "positive")
}

func certifyExprNonnegativeOnInterval(expr ast.Expr, variable string, interval *realClosedInterval) (string, bool) {
	return certifyRationalSignConditionOnInterval(expr, variable, interval, "nonnegative")
}

func certifyRationalSignConditionOnInterval(expr ast.Expr, variable string, interval *realClosedInterval, mode string) (string, bool) {
	parsed := normalizeStandaloneExpr(cloneExprAST(expr), variable)
	rf, numPoly, denPoly, ok := rationalOverQOnInterval(parsed, variable)
	if !ok {
		if enclosedSignOnInterval(parsed, variable, interval) > 0 {
			return "interval enclosures are strictly positive on " + interval.text(), true
		}
		return "", false
	}
	denRoots, err := isolateRealRootIntervals(denPoly)
	if err != nil {
		return "", false
	}
	if rationalIntervalsIntersectClosedInterval(denRoots, interval) {
		return "", false
	}
	switch mode {
	case "positive":
		numRoots, err := isolateRealRootIntervals(numPoly)
		if err != nil {
			return "", false
		}
		if rationalIntervalsIntersectClosedInterval(numRoots, interval) {
			return "", false
		}
	case "nonnegative":
		inner, err := withoutEndpointRoots(numPoly, variable, interval)
		if err != nil || hasOddMultiplicityRootOnInterval(inner, variable, interval) {
			return "", false
		}
	default:
		return "", false
	}
	sample, ok := chooseRationalSampleOutside(interval, append(mustIsolateRealRootIntervals(numPoly), denRoots...))
	if !ok {
		value, ok := evalExprAtRational(parsed, variable, interval.lowerRat)
		if !ok {
			return "", false
		}
		if mode == "positive" && value.Sign() > 0 {
			return "endpoint evaluation is strictly positive", true
		}
		if mode == "nonnegative" && value.Sign() >= 0 {
			return "endpoint evaluation is nonnegative", true
		}
		return "", false
	}
	value, err := evalRationalAtRat(rf, variable, sample)
	if err != nil {
		return "", false
	}
	switch mode {
	case "positive":
		if value.Sign() > 0 {
			return "sign is positive at a sample point and cannot change because there are no real zeros or poles on " + interval.text(), true
		}
	case "nonnegative":
		if value.Sign() >= 0 {
			return "sign is nonnegative at a sample point and cannot cross below zero because there are no odd-multiplicity real zeros or poles on " + interval.text(), true
		}
	}
	return "", false
}

func hasOddMultiplicityRootOnInterval(poly *PolyOverField, variable string, interval *realClosedInterval) bool {
	specs, _, err := realOddMultiplicitySignRoots(poly, variable)
	if err != nil {
		return true
	}
	for _, spec := range specs {
		intervals, err := isolateRealRootIntervals(spec.factor)
		if err != nil {
			return true
		}
		if rationalIntervalsIntersectClosedInterval(intervals, interval) {
			return true
		}
	}
	return false
}

func evalRationalAtRat(rf *RationalFunc, variable string, x *big.Rat) (*big.Rat, error) {
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	if err != nil {
		return nil, err
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if err != nil {
		return nil, err
	}
	numPoly = normalizePolyOverFieldInput(numPoly)
	denPoly = normalizePolyOverFieldInput(denPoly)
	if numPoly == nil || denPoly == nil {
		return nil, fmt.Errorf("invalid rational function")
	}
	num, err := evalPolyOverFieldAtRat(numPoly, x)
	if err != nil {
		return nil, err
	}
	den, err := evalPolyOverFieldAtRat(denPoly, x)
	if err != nil {
		return nil, err
	}
	if den.Sign() == 0 {
		return nil, fmt.Errorf("rational evaluation hits a pole")
	}
	return new(big.Rat).Quo(num, den), nil
}

func rationalIntervalsIntersectClosedInterval(intervals []rationalInterval, target *realClosedInterval) bool {
	if target == nil {
		return false
	}
	for _, interval := range intervals {
		if interval.Lo == nil || interval.Hi == nil {
			continue
		}
		if interval.Hi.Cmp(target.lowerRat) >= 0 && interval.Lo.Cmp(target.upperRat) <= 0 {
			return true
		}
	}
	return false
}

func chooseRationalSampleOutside(interval *realClosedInterval, forbidden []rationalInterval) (*big.Rat, bool) {
	if interval == nil {
		return nil, false
	}
	candidates := []*big.Rat{
		new(big.Rat).Set(interval.lowerRat),
		new(big.Rat).Set(interval.upperRat),
		new(big.Rat).Add(new(big.Rat).Set(interval.lowerRat), new(big.Rat).Set(interval.upperRat)),
	}
	candidates[2].Quo(candidates[2], big.NewRat(2, 1))
	for _, candidate := range candidates {
		if !ratInsideAnyInterval(candidate, forbidden) {
			return candidate, true
		}
	}
	width := new(big.Rat).Sub(interval.upperRat, interval.lowerRat)
	for depth := int64(2); depth <= 32; depth *= 2 {
		for k := int64(1); k < depth; k += 2 {
			offset := new(big.Rat).Mul(width, big.NewRat(k, depth))
			candidate := new(big.Rat).Add(interval.lowerRat, offset)
			if !ratInsideAnyInterval(candidate, forbidden) {
				return candidate, true
			}
		}
	}
	return nil, false
}

func ratInsideAnyInterval(value *big.Rat, intervals []rationalInterval) bool {
	for _, interval := range intervals {
		if interval.Lo == nil || interval.Hi == nil {
			continue
		}
		if interval.Lo.Cmp(value) <= 0 && value.Cmp(interval.Hi) <= 0 {
			return true
		}
	}
	return false
}

func mustIsolateRealRootIntervals(poly *PolyOverField) []rationalInterval {
	poly = normalizePolyOverFieldInput(poly)
	if poly == nil || poly.IsZero() || poly.Degree() <= 0 {
		return nil
	}
	intervals, err := isolateRealRootIntervals(poly)
	if err != nil {
		return nil
	}
	return intervals
}

func evalExactRationalExprAtRational(expr ast.Expr, variable string, value *big.Rat) (*big.Rat, bool) {
	if out, ok := evalExprAtRational(expr, variable, value); ok {
		return out, true
	}
	parsed := normalizeStandaloneExpr(cloneExprAST(expr), variable)
	rf, _, err := parseStandaloneRational(ast.Format(parsed), variable)
	if err != nil || rf == nil {
		return nil, false
	}
	out, err := evalRationalAtRat(rf, variable, value)
	if err != nil {
		return nil, false
	}
	return out, true
}
