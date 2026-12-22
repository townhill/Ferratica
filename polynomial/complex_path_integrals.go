package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

type complexPathInterval struct {
	lower ast.Expr
	upper ast.Expr
}

type complexPathSpec struct {
	expr  ast.Expr
	lower ast.Expr
	upper ast.Expr
}

func twoExprAST() ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(2, 1))
}

func twoPiExprAST() ast.Expr {
	return ast.NewMul(twoExprAST(), ast.NewVariable("pi"))
}

func extractStandaloneIdentifier(expr ast.Expr, context string) (string, error) {
	sym, ok := expr.(*ast.Symbol)
	if !ok || sym == nil || !isStandaloneIdentifier(sym.Name) {
		return "", fmt.Errorf("%s must be an identifier", context)
	}
	return sym.Name, nil
}

func containsAnyVariable(expr ast.Expr, names ...string) bool {
	for _, name := range names {
		if name != "" && containsVariable(expr, name) {
			return true
		}
	}
	return false
}

func normalizePathExprAST(expr ast.Expr, parameter string) ast.Expr {
	if expr == nil {
		return nil
	}
	return normalizeStandaloneExpr(rewriteNeutralElements(expr), parameter)
}

func normalizePathIntervalAST(interval *complexPathInterval, parameter string) *complexPathInterval {
	if interval == nil {
		return nil
	}
	return &complexPathInterval{
		lower: normalizePathExprAST(cloneExprAST(interval.lower), parameter),
		upper: normalizePathExprAST(cloneExprAST(interval.upper), parameter),
	}
}

func parseStandaloneRealSymbolicExpr(expr, variable string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	return parseStandaloneRealSymbolicAST(parsed, variable)
}

func parseStandaloneRealSymbolicAST(expr ast.Expr, variable string) (ast.Expr, error) {
	if expr == nil {
		return zeroExprAST(), nil
	}
	normalized := normalizeStandaloneExpr(cloneExprAST(expr), variable)
	cc, err := evalStandaloneComplexSymbolicExpr(normalized)
	if err != nil {
		return nil, err
	}
	cc = collapseStandaloneComplexConstExpr(cc)
	if realExprCanonicalString(cc.Im) != "0" {
		return nil, fmt.Errorf("expected a real parameter value")
	}
	if variable != "" && containsVariable(cc.Re, variable) {
		return nil, fmt.Errorf("expected a parameter value independent of %s", variable)
	}
	return normalizeStandaloneExpr(cloneExprAST(cc.Re), variable), nil
}

func buildLinePathExpr(alpha, beta ast.Expr, parameter string) ast.Expr {
	t := ast.NewVariable(parameter)
	return ast.NewAdd(
		ast.NewMul(ast.NewSub(oneExprAST(), cloneExprAST(t)), cloneExprAST(alpha)),
		ast.NewMul(t, cloneExprAST(beta)),
	)
}

func buildCirclePathExpr(center, radius ast.Expr, parameter string) ast.Expr {
	t := ast.NewVariable(parameter)
	unitCircle := ast.NewAdd(
		ast.NewCall("cos", cloneExprAST(t)),
		ast.NewMul(ast.NewVariable("i"), ast.NewCall("sin", t)),
	)
	return ast.NewAdd(cloneExprAST(center), ast.NewMul(cloneExprAST(radius), unitCircle))
}

func buildEllipsePathExpr(a, b ast.Expr, parameter string) ast.Expr {
	t := ast.NewVariable(parameter)
	return ast.NewAdd(
		ast.NewMul(cloneExprAST(a), ast.NewCall("cos", cloneExprAST(t))),
		ast.NewMul(ast.NewVariable("i"), ast.NewMul(cloneExprAST(b), ast.NewCall("sin", t))),
	)
}

func buildParabolaPathExpr(a ast.Expr, parameter string) ast.Expr {
	t := ast.NewVariable(parameter)
	return ast.NewAdd(
		ast.NewMul(cloneExprAST(a), ast.NewPower(cloneExprAST(t), twoExprAST())),
		ast.NewMul(twoExprAST(), ast.NewMul(ast.NewVariable("i"), ast.NewMul(cloneExprAST(a), t))),
	)
}

func buildHyperbolaPathExpr(a, b ast.Expr, parameter string) ast.Expr {
	t := ast.NewVariable(parameter)
	return ast.NewAdd(
		ast.NewMul(cloneExprAST(a), ast.NewCall("cosh", cloneExprAST(t))),
		ast.NewMul(ast.NewVariable("i"), ast.NewMul(cloneExprAST(b), ast.NewCall("sinh", t))),
	)
}

func expandComplexPathChildren(args []ast.Expr, parameter string) ([]ast.Expr, error) {
	out := make([]ast.Expr, len(args))
	for i, arg := range args {
		expanded, _, err := expandComplexPathAST(arg, parameter)
		if err != nil {
			return nil, err
		}
		out[i] = expanded
	}
	return out, nil
}

func expandComplexPathAST(expr ast.Expr, parameter string) (ast.Expr, *complexPathInterval, error) {
	if expr == nil {
		return nil, nil, fmt.Errorf("nil path expression")
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral, *ast.Symbol:
		return normalizePathExprAST(cloneExprAST(expr), parameter), nil, nil
	case *ast.UnaryExpr:
		inner, _, err := expandComplexPathAST(n.Expr, parameter)
		if err != nil {
			return nil, nil, err
		}
		return normalizePathExprAST(&ast.UnaryExpr{Op: n.Op, Expr: inner}, parameter), nil, nil
	case *ast.BinaryExpr:
		left, _, err := expandComplexPathAST(n.Left, parameter)
		if err != nil {
			return nil, nil, err
		}
		right, _, err := expandComplexPathAST(n.Right, parameter)
		if err != nil {
			return nil, nil, err
		}
		return normalizePathExprAST(&ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, parameter), nil, nil
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return nil, nil, fmt.Errorf("invalid path call")
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "line_path":
			if len(n.Args) != 2 {
				return nil, nil, fmt.Errorf("line_path expects 2 arguments")
			}
			args, err := expandComplexPathChildren(n.Args, parameter)
			if err != nil {
				return nil, nil, err
			}
			return normalizePathExprAST(buildLinePathExpr(args[0], args[1], parameter), parameter), nil, nil
		case "segment_path":
			if len(n.Args) != 2 {
				return nil, nil, fmt.Errorf("segment_path expects 2 arguments")
			}
			args, err := expandComplexPathChildren(n.Args, parameter)
			if err != nil {
				return nil, nil, err
			}
			return normalizePathExprAST(buildLinePathExpr(args[0], args[1], parameter), parameter), &complexPathInterval{
				lower: zeroExprAST(),
				upper: oneExprAST(),
			}, nil
		case "circle_path":
			if len(n.Args) != 2 {
				return nil, nil, fmt.Errorf("circle_path expects 2 arguments")
			}
			args, err := expandComplexPathChildren(n.Args, parameter)
			if err != nil {
				return nil, nil, err
			}
			return normalizePathExprAST(buildCirclePathExpr(args[0], args[1], parameter), parameter), &complexPathInterval{
				lower: zeroExprAST(),
				upper: twoPiExprAST(),
			}, nil
		case "arc_path":
			if len(n.Args) != 4 {
				return nil, nil, fmt.Errorf("arc_path expects 4 arguments")
			}
			args, err := expandComplexPathChildren(n.Args[:2], parameter)
			if err != nil {
				return nil, nil, err
			}
			start, err := parseStandaloneRealSymbolicAST(n.Args[2], parameter)
			if err != nil {
				return nil, nil, fmt.Errorf("arc_path start: %w", err)
			}
			end, err := parseStandaloneRealSymbolicAST(n.Args[3], parameter)
			if err != nil {
				return nil, nil, fmt.Errorf("arc_path end: %w", err)
			}
			return normalizePathExprAST(buildCirclePathExpr(args[0], args[1], parameter), parameter), &complexPathInterval{
				lower: start,
				upper: end,
			}, nil
		case "ellipse_path":
			if len(n.Args) != 2 {
				return nil, nil, fmt.Errorf("ellipse_path expects 2 arguments")
			}
			args, err := expandComplexPathChildren(n.Args, parameter)
			if err != nil {
				return nil, nil, err
			}
			return normalizePathExprAST(buildEllipsePathExpr(args[0], args[1], parameter), parameter), &complexPathInterval{
				lower: zeroExprAST(),
				upper: twoPiExprAST(),
			}, nil
		case "parabola_path":
			if len(n.Args) != 1 {
				return nil, nil, fmt.Errorf("parabola_path expects 1 argument")
			}
			args, err := expandComplexPathChildren(n.Args, parameter)
			if err != nil {
				return nil, nil, err
			}
			return normalizePathExprAST(buildParabolaPathExpr(args[0], parameter), parameter), nil, nil
		case "hyperbola_path":
			if len(n.Args) != 2 {
				return nil, nil, fmt.Errorf("hyperbola_path expects 2 arguments")
			}
			args, err := expandComplexPathChildren(n.Args, parameter)
			if err != nil {
				return nil, nil, err
			}
			return normalizePathExprAST(buildHyperbolaPathExpr(args[0], args[1], parameter), parameter), nil, nil
		case "image_path":
			if len(n.Args) != 4 {
				return nil, nil, fmt.Errorf("image_path expects 4 arguments")
			}
			mapVar, err := extractStandaloneIdentifier(n.Args[2], "image_path map variable")
			if err != nil {
				return nil, nil, err
			}
			innerParam, err := extractStandaloneIdentifier(n.Args[3], "image_path parameter")
			if err != nil {
				return nil, nil, err
			}
			mapExpr, _, err := expandComplexPathAST(n.Args[0], innerParam)
			if err != nil {
				return nil, nil, err
			}
			pathExpr, interval, err := expandComplexPathAST(n.Args[1], innerParam)
			if err != nil {
				return nil, nil, err
			}
			composed := substituteSymbolAST(cloneExprAST(mapExpr), mapVar, cloneExprAST(pathExpr))
			if innerParam != parameter {
				composed = substituteSymbolAST(composed, innerParam, ast.NewVariable(parameter))
				if interval != nil {
					interval = &complexPathInterval{
						lower: substituteSymbolAST(cloneExprAST(interval.lower), innerParam, ast.NewVariable(parameter)),
						upper: substituteSymbolAST(cloneExprAST(interval.upper), innerParam, ast.NewVariable(parameter)),
					}
				}
			}
			return normalizePathExprAST(composed, parameter), normalizePathIntervalAST(interval, parameter), nil
		default:
			args, err := expandComplexPathChildren(n.Args, parameter)
			if err != nil {
				return nil, nil, err
			}
			return normalizePathExprAST(ast.NewCall(n.Callee.Name, args...), parameter), nil, nil
		}
	default:
		return nil, nil, fmt.Errorf("unsupported path expression type %T", expr)
	}
}

func parseComplexPathExpr(expr, parameter string) (ast.Expr, *complexPathInterval, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	expanded, interval, err := expandComplexPathAST(parsed, parameter)
	if err != nil {
		return nil, nil, err
	}
	return normalizePathExprAST(expanded, parameter), normalizePathIntervalAST(interval, parameter), nil
}

func parseComplexPathSpec(pathExpr, parameter string, bounds ...string) (*complexPathSpec, error) {
	parameter = normalizeStandaloneVariable(parameter, "t")
	expr, interval, err := parseComplexPathExpr(pathExpr, parameter)
	if err != nil {
		return nil, err
	}
	spec := &complexPathSpec{expr: expr}
	switch len(bounds) {
	case 0:
		if interval == nil {
			return nil, fmt.Errorf("path %q requires explicit parameter bounds", pathExpr)
		}
		spec.lower = cloneExprAST(interval.lower)
		spec.upper = cloneExprAST(interval.upper)
	case 2:
		lower, err := parseStandaloneRealSymbolicExpr(bounds[0], parameter)
		if err != nil {
			return nil, fmt.Errorf("lower bound: %w", err)
		}
		upper, err := parseStandaloneRealSymbolicExpr(bounds[1], parameter)
		if err != nil {
			return nil, fmt.Errorf("upper bound: %w", err)
		}
		spec.lower = lower
		spec.upper = upper
	default:
		return nil, fmt.Errorf("expected zero or two path bounds")
	}
	return spec, nil
}

func parseContourSegments(contourExpr, parameter string) ([]complexPathSpec, error) {
	items, err := parseBracketCSVList(contourExpr)
	if err != nil {
		return nil, err
	}
	if len(items) == 0 {
		return nil, fmt.Errorf("contour must contain at least one path segment")
	}
	segments := make([]complexPathSpec, 0, len(items))
	for _, item := range items {
		item = strings.TrimSpace(item)
		if item == "" {
			return nil, fmt.Errorf("contour contains an empty segment")
		}
		if strings.HasPrefix(item, "[") || strings.HasPrefix(item, "{") {
			parts, err := parseBracketCSVList(item)
			if err != nil {
				return nil, err
			}
			switch len(parts) {
			case 1:
				spec, err := parseComplexPathSpec(parts[0], parameter)
				if err != nil {
					return nil, err
				}
				segments = append(segments, *spec)
			case 3:
				spec, err := parseComplexPathSpec(parts[0], parameter, parts[1], parts[2])
				if err != nil {
					return nil, err
				}
				segments = append(segments, *spec)
			default:
				return nil, fmt.Errorf("contour segments must be [path] or [path, lower, upper]")
			}
			continue
		}
		spec, err := parseComplexPathSpec(item, parameter)
		if err != nil {
			return nil, err
		}
		segments = append(segments, *spec)
	}
	return segments, nil
}

func evaluateComplexExprAtASTPointSymbolic(expr, point ast.Expr, variable string) (*complexConstExpr, error) {
	substituted := substituteSymbolAST(cloneExprAST(expr), variable, point)
	substituted = normalizeStandaloneExpr(substituted, variable)
	cc, err := evalStandaloneComplexSymbolicExpr(substituted)
	if err != nil {
		return nil, err
	}
	cc.Re = normalizeStandaloneExpr(simplifyKnownConstantCallsAST(cc.Re), variable)
	cc.Im = normalizeStandaloneExpr(simplifyKnownConstantCallsAST(cc.Im), variable)
	return collapseStandaloneComplexConstExpr(cc), nil
}

func symbolicPathEndpoint(spec complexPathSpec, parameter string, atUpper bool) (*complexConstExpr, error) {
	point := spec.lower
	if atUpper {
		point = spec.upper
	}
	return evaluateComplexExprAtASTPointSymbolic(spec.expr, point, parameter)
}

func complexExprEqual(a, b *complexConstExpr) bool {
	if a == nil || b == nil {
		return a == b
	}
	return realExprCanonicalString(a.Re) == realExprCanonicalString(b.Re) &&
		realExprCanonicalString(a.Im) == realExprCanonicalString(b.Im)
}

func sameRealExpr(a, b ast.Expr) bool {
	return realExprCanonicalString(ast.NewSub(cloneExprAST(a), cloneExprAST(b))) == "0"
}

func sameReversedPathSpec(a, b complexPathSpec, parameter string) bool {
	if samePathExpr(a.expr, b.expr) && sameRealExpr(a.lower, b.upper) && sameRealExpr(a.upper, b.lower) {
		return true
	}
	if !sameRealExpr(a.lower, b.lower) || !sameRealExpr(a.upper, b.upper) {
		return false
	}
	reversedArg := ast.NewSub(
		ast.NewAdd(cloneExprAST(a.lower), cloneExprAST(a.upper)),
		ast.NewVariable(parameter),
	)
	reversedExpr := substituteSymbolAST(cloneExprAST(a.expr), parameter, reversedArg)
	reversedExpr = normalizePathExprAST(reversedExpr, parameter)
	return samePathExpr(reversedExpr, b.expr)
}

func reduceAdjacentInverseSegments(segments []complexPathSpec, parameter string) []complexPathSpec {
	reduced := make([]complexPathSpec, 0, len(segments))
	for _, seg := range segments {
		if len(reduced) > 0 && sameReversedPathSpec(reduced[len(reduced)-1], seg, parameter) {
			reduced = reduced[:len(reduced)-1]
			continue
		}
		reduced = append(reduced, seg)
	}
	return reduced
}

func validateContourSegments(segments []complexPathSpec, parameter string) (*complexConstExpr, *complexConstExpr, error) {
	if len(segments) == 0 {
		return nil, nil, nil
	}
	start, err := symbolicPathEndpoint(segments[0], parameter, false)
	if err != nil {
		return nil, nil, err
	}
	prevEnd, err := symbolicPathEndpoint(segments[0], parameter, true)
	if err != nil {
		return nil, nil, err
	}
	for i := 1; i < len(segments); i++ {
		nextStart, err := symbolicPathEndpoint(segments[i], parameter, false)
		if err != nil {
			return nil, nil, err
		}
		if !complexExprEqual(prevEnd, nextStart) {
			return nil, nil, fmt.Errorf("contour segment %d does not start where segment %d ends", i+1, i)
		}
		prevEnd, err = symbolicPathEndpoint(segments[i], parameter, true)
		if err != nil {
			return nil, nil, err
		}
	}
	return start, prevEnd, nil
}

func integrateStandaloneRealDefiniteAST(expr ast.Expr, variable string, lower, upper ast.Expr) (ast.Expr, error) {
	normalized := normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(expr)), variable)
	if isZeroStandaloneRealExpr(normalized) {
		return zeroExprAST(), nil
	}
	normalized = simplifyStandaloneRealASTForIntegration(normalized, variable)
	combined := ast.NewAdd(cloneExprAST(normalized), ast.NewAdd(cloneExprAST(lower), cloneExprAST(upper)))
	auxVar := chooseFreshAuxVar(combined, "u")
	renamed := substituteSymbolAST(cloneExprAST(normalized), variable, ast.NewVariable(auxVar))
	renamed = normalizeStandaloneExpr(rewriteNeutralElements(renamed), auxVar)
	anti, err := integrateStringSentinel(ast.Format(renamed), auxVar)
	if err != nil {
		return nil, err
	}
	if strings.TrimSpace(anti) == "" || strings.TrimSpace(anti) == "Non-elementary integral" {
		return nil, fmt.Errorf("definite integral reduced to a non-elementary antiderivative in %s", variable)
	}
	upperText, err := substituteSingleVarIntoString(anti, auxVar, cloneExprAST(upper))
	if err != nil {
		return nil, err
	}
	lowerText, err := substituteSingleVarIntoString(anti, auxVar, cloneExprAST(lower))
	if err != nil {
		return nil, err
	}
	upperAST, err := parseStandaloneExpr(upperText)
	if err != nil {
		return nil, err
	}
	lowerAST, err := parseStandaloneExpr(lowerText)
	if err != nil {
		return nil, err
	}
	var value ast.Expr = ast.NewSub(upperAST, lowerAST)
	value = normalizeStandaloneExpr(rewriteNeutralElements(value), auxVar)
	return collapseStandaloneRealConstantAST(value), nil
}

func simplifyStandaloneRealASTForIntegration(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return zeroExprAST()
	}
	expr = normalizeStandaloneExpr(simplifyKnownConstantCallsAST(rewriteNeutralElements(cloneExprAST(expr))), variable)
	auxVar := chooseFreshAuxVar(expr, "u")
	renamed := substituteSymbolAST(cloneExprAST(expr), variable, ast.NewVariable(auxVar))
	renamed = normalizeStandaloneExpr(rewriteNeutralElements(renamed), auxVar)
	text := simplifyStandaloneFormattedExpr(renamed, auxVar)
	if simplifiedAST, err := parseStandaloneExpr(text); err == nil {
		simplifiedAST = normalizeStandaloneExpr(simplifyKnownConstantCallsAST(simplifiedAST), auxVar)
		simplifiedAST = substituteSymbolAST(simplifiedAST, auxVar, ast.NewVariable(variable))
		return normalizeStandaloneExpr(simplifyKnownConstantCallsAST(simplifiedAST), variable)
	}
	return expr
}

func tryEntirePrimitiveIntegral(integrand ast.Expr, variable string, start, end *complexConstExpr) (*complexConstExpr, bool, error) {
	primitive, err := integrateStringSentinel(ast.Format(integrand), variable)
	if err != nil {
		return nil, false, nil
	}
	if strings.TrimSpace(primitive) == "" || strings.TrimSpace(primitive) == "Non-elementary integral" {
		return nil, false, nil
	}
	primitiveAST, err := parseStandaloneExpr(primitive)
	if err != nil {
		return nil, false, nil
	}
	primitiveAST = normalizeComplexFunctionExpr(primitiveAST, variable)
	analysis, err := analyzeComplexHolomorphic(primitiveAST, variable)
	if err != nil || analysis.reason != "" || len(analysis.region.restrictions) != 0 {
		return nil, false, nil
	}
	endValue, err := evaluateComplexExprAtASTPointSymbolic(primitiveAST, complexExprToAST(end), variable)
	if err != nil {
		return nil, false, err
	}
	startValue, err := evaluateComplexExprAtASTPointSymbolic(primitiveAST, complexExprToAST(start), variable)
	if err != nil {
		return nil, false, err
	}
	return collapseStandaloneComplexConstExpr(complexSub(endValue, startValue)), true, nil
}

func directPathIntegral(spec complexPathSpec, integrand ast.Expr, variable, parameter string) (*complexConstExpr, error) {
	composed := substituteSymbolAST(cloneExprAST(integrand), variable, cloneExprAST(spec.expr))
	composed = normalizeStandaloneExpr(rewriteNeutralElements(composed), parameter)
	cc, err := evalStandaloneComplexSymbolicExpr(composed)
	if err != nil {
		return nil, fmt.Errorf("path integrand is not supported for contour integration: %w", err)
	}
	deriv, err := differentiateParametricComplexAST(spec.expr, parameter)
	if err != nil {
		return nil, err
	}
	product := complexMul(cc, &complexConstExpr{
		Re: cloneExprAST(deriv.reAST),
		Im: cloneExprAST(deriv.imAST),
	})
	reIntegrand := simplifyStandaloneRealASTForIntegration(product.Re, parameter)
	imIntegrand := simplifyStandaloneRealASTForIntegration(product.Im, parameter)
	reValue, err := integrateStandaloneRealDefiniteAST(reIntegrand, parameter, spec.lower, spec.upper)
	if err != nil {
		return nil, err
	}
	imValue, err := integrateStandaloneRealDefiniteAST(imIntegrand, parameter, spec.lower, spec.upper)
	if err != nil {
		return nil, err
	}
	return collapseStandaloneComplexConstExpr(&complexConstExpr{Re: reValue, Im: imValue}), nil
}

func normalizeLengthInterval(lower, upper ast.Expr) (ast.Expr, ast.Expr) {
	diff := normalizeStandaloneExpr(ast.NewSub(cloneExprAST(upper), cloneExprAST(lower)), "t")
	sign, err := realExprSign(diff)
	if err == nil && sign < 0 {
		return cloneExprAST(upper), cloneExprAST(lower)
	}
	return cloneExprAST(lower), cloneExprAST(upper)
}

func pathLengthValue(spec complexPathSpec, parameter string) (ast.Expr, error) {
	lower, upper := normalizeLengthInterval(spec.lower, spec.upper)
	deriv, err := differentiateParametricComplexAST(spec.expr, parameter)
	if err != nil {
		return nil, err
	}
	modulus := complexModulusExpr(&complexConstExpr{
		Re: cloneExprAST(deriv.reAST),
		Im: cloneExprAST(deriv.imAST),
	})
	value, err := integrateStandaloneRealDefiniteAST(modulus, parameter, lower, upper)
	if err != nil {
		return nil, err
	}
	return collapseStandaloneRealConstantAST(value), nil
}

func sumRealStandaloneExpr(values []ast.Expr, variable string) ast.Expr {
	total := zeroExprAST()
	for _, value := range values {
		total = ast.NewAdd(total, cloneExprAST(value))
	}
	return collapseStandaloneRealConstantAST(normalizeStandaloneExpr(rewriteNeutralElements(total), variable))
}

func parseMLBoundExpr(boundExpr, mapVar, parameter string) (ast.Expr, error) {
	bound, err := parseStandaloneRealSymbolicExpr(boundExpr, "")
	if err != nil {
		return nil, err
	}
	if containsAnyVariable(bound, mapVar, parameter) {
		return nil, fmt.Errorf("bound M must be independent of %s and %s", mapVar, parameter)
	}
	if sign, err := realExprSign(bound); err == nil && sign < 0 {
		return nil, fmt.Errorf("bound M must be nonnegative")
	}
	return bound, nil
}

func PathIntegralString(integrandExpr, pathExpr, variable, parameter string, bounds ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parameter = normalizeStandaloneVariable(parameter, "t")
	spec, err := parseComplexPathSpec(pathExpr, parameter, bounds...)
	if err != nil {
		return "", err
	}
	integrand, err := parseStandaloneExpr(integrandExpr)
	if err != nil {
		return "", err
	}
	integrand = normalizeStandaloneExpr(integrand, variable)
	start, err := symbolicPathEndpoint(*spec, parameter, false)
	if err != nil {
		return "", err
	}
	end, err := symbolicPathEndpoint(*spec, parameter, true)
	if err != nil {
		return "", err
	}
	if primitiveValue, ok, err := tryEntirePrimitiveIntegral(integrand, variable, start, end); err != nil {
		return "", err
	} else if ok {
		return formatStandaloneComplexExpr(primitiveValue), nil
	}
	value, err := directPathIntegral(*spec, integrand, variable, parameter)
	if err != nil {
		return "", err
	}
	return formatStandaloneComplexExpr(value), nil
}

func ContourIntegralString(integrandExpr, contourExpr, variable, parameter string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parameter = normalizeStandaloneVariable(parameter, "t")
	segments, err := parseContourSegments(contourExpr, parameter)
	if err != nil {
		return "", err
	}
	segments = reduceAdjacentInverseSegments(segments, parameter)
	if len(segments) == 0 {
		return "0", nil
	}
	start, end, err := validateContourSegments(segments, parameter)
	if err != nil {
		return "", err
	}
	integrand, err := parseStandaloneExpr(integrandExpr)
	if err != nil {
		return "", err
	}
	integrand = normalizeStandaloneExpr(integrand, variable)
	if primitiveValue, ok, err := tryEntirePrimitiveIntegral(integrand, variable, start, end); err != nil {
		return "", err
	} else if ok {
		return formatStandaloneComplexExpr(primitiveValue), nil
	}
	total := &complexConstExpr{Re: zeroExprAST(), Im: zeroExprAST()}
	for _, seg := range segments {
		value, err := directPathIntegral(seg, integrand, variable, parameter)
		if err != nil {
			return "", err
		}
		total = complexAdd(total, value)
	}
	return formatStandaloneComplexExpr(collapseStandaloneComplexConstExpr(total)), nil
}

func PathLengthString(pathExpr, parameter string, bounds ...string) (string, error) {
	parameter = normalizeStandaloneVariable(parameter, "t")
	spec, err := parseComplexPathSpec(pathExpr, parameter, bounds...)
	if err != nil {
		return "", err
	}
	value, err := pathLengthValue(*spec, parameter)
	if err != nil {
		return "", err
	}
	return simplifyStandaloneFormattedExpr(value, parameter), nil
}

func ContourLengthString(contourExpr, parameter string) (string, error) {
	parameter = normalizeStandaloneVariable(parameter, "t")
	segments, err := parseContourSegments(contourExpr, parameter)
	if err != nil {
		return "", err
	}
	if _, _, err := validateContourSegments(segments, parameter); err != nil {
		return "", err
	}
	lengths := make([]ast.Expr, 0, len(segments))
	for _, seg := range segments {
		value, err := pathLengthValue(seg, parameter)
		if err != nil {
			return "", err
		}
		lengths = append(lengths, value)
	}
	total := sumRealStandaloneExpr(lengths, parameter)
	return simplifyStandaloneFormattedExpr(total, parameter), nil
}

func MLBoundString(integrandExpr, boundExpr, pathExpr, variable, parameter string, bounds ...string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parameter = normalizeStandaloneVariable(parameter, "t")
	if _, err := parseStandaloneExpr(integrandExpr); err != nil {
		return "", err
	}
	spec, err := parseComplexPathSpec(pathExpr, parameter, bounds...)
	if err != nil {
		return "", err
	}
	mValue, err := parseMLBoundExpr(boundExpr, variable, parameter)
	if err != nil {
		return "", err
	}
	lengthValue, err := pathLengthValue(*spec, parameter)
	if err != nil {
		return "", err
	}
	bound := collapseStandaloneRealConstantAST(normalizeStandaloneExpr(
		ast.NewMul(cloneExprAST(mValue), cloneExprAST(lengthValue)),
		parameter,
	))
	return formatStandaloneObject([]string{
		"M = " + simplifyStandaloneFormattedExpr(mValue, parameter),
		"L = " + simplifyStandaloneFormattedExpr(lengthValue, parameter),
		"bound = " + simplifyStandaloneFormattedExpr(bound, parameter),
	}), nil
}

func ContourBoundString(integrandExpr, boundExpr, contourExpr, variable, parameter string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parameter = normalizeStandaloneVariable(parameter, "t")
	if _, err := parseStandaloneExpr(integrandExpr); err != nil {
		return "", err
	}
	if _, _, err := validateContourSegmentsMustParse(contourExpr, parameter); err != nil {
		return "", err
	}
	mValue, err := parseMLBoundExpr(boundExpr, variable, parameter)
	if err != nil {
		return "", err
	}
	lengthText, err := ContourLengthString(contourExpr, parameter)
	if err != nil {
		return "", err
	}
	lengthAST, err := parseStandaloneExpr(lengthText)
	if err != nil {
		return "", err
	}
	lengthAST = normalizeStandaloneExpr(lengthAST, parameter)
	bound := collapseStandaloneRealConstantAST(normalizeStandaloneExpr(
		ast.NewMul(cloneExprAST(mValue), cloneExprAST(lengthAST)),
		parameter,
	))
	return formatStandaloneObject([]string{
		"M = " + simplifyStandaloneFormattedExpr(mValue, parameter),
		"L = " + simplifyStandaloneFormattedExpr(lengthAST, parameter),
		"bound = " + simplifyStandaloneFormattedExpr(bound, parameter),
	}), nil
}

func validateContourSegmentsMustParse(contourExpr, parameter string) (*complexConstExpr, *complexConstExpr, error) {
	segments, err := parseContourSegments(contourExpr, parameter)
	if err != nil {
		return nil, nil, err
	}
	return validateContourSegments(segments, parameter)
}
