package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/cmplx"
	"strings"
)

type exactDiskSpec struct {
	centerAST  ast.Expr
	radiusAST  ast.Expr
	centerText string
	radiusText string
	center     complex128
	radius     float64
}

type meromorphicDiskCount struct {
	zeros int
	poles int
}

// CountZerosDiskString returns the number of zeros of expr in the open disk
// |z-center| < radius for the currently supported constant-coefficient rational
// and polynomial families. The function must be analytic on the closed disk.
func CountZerosDiskString(expr, variable, centerExpr, radiusExpr string) (string, error) {
	count, _, err := meromorphicDiskCountForExpr(expr, variable, centerExpr, radiusExpr)
	if err != nil {
		return "", err
	}
	if count.poles > 0 {
		return "", fmt.Errorf("count_zeros_disk requires a function analytic on the closed disk; found %d pole(s) inside |%s-(%s)|<%s", count.poles, normalizeStandaloneVariable(variable, "z"), centerExpr, radiusExpr)
	}
	return fmt.Sprintf("%d", count.zeros), nil
}

// CountZerosString is the user-facing alias for CountZerosDiskString.
func CountZerosString(expr, variable, centerExpr, radiusExpr string) (string, error) {
	return CountZerosDiskString(expr, variable, centerExpr, radiusExpr)
}

// ArgumentPrincipleString reports the supported zero/pole count data for a disk.
// The winding entry is N-P, matching the argument principle for meromorphic data.
func ArgumentPrincipleString(expr, variable, centerExpr, radiusExpr string) (string, error) {
	count, _, err := meromorphicDiskCountForExpr(expr, variable, centerExpr, radiusExpr)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{zeros = %d, poles = %d, winding = %d}", count.zeros, count.poles, count.zeros-count.poles), nil
}

// WindingNumberString computes winding numbers for the supported first-scope
// Unit C contour families:
//   - circle_path(center, radius)
//   - image_path(f(z), circle_path(center, radius), z, t)
func WindingNumberString(pathExpr, parameter, pointExpr string) (string, error) {
	parameter = normalizeStandaloneVariable(parameter, "t")
	parsed, err := parseStandaloneExpr(pathExpr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, parameter)

	pointAST, pointValue, _, err := parseExactComplexPoint(pointExpr, "winding point")
	if err != nil {
		return "", err
	}

	call, ok := parsed.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil {
		return "", fmt.Errorf("winding_number currently supports circle_path(...) and image_path(..., circle_path(...), ..., ...)")
	}

	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "circle_path":
		if len(call.Args) != 2 {
			return "", fmt.Errorf("winding_number circle_path expects 2 arguments")
		}
		spec, err := parseExactDiskSpecFromAST(call.Args[0], call.Args[1], parameter)
		if err != nil {
			return "", err
		}
		if onBoundary(spec.center, pointValue, spec.radius) {
			return "", fmt.Errorf("winding_number is undefined because the point lies on the circle boundary")
		}
		if cmplx.Abs(pointValue-spec.center) < spec.radius {
			return "1", nil
		}
		return "0", nil
	case "image_path":
		if len(call.Args) != 4 {
			return "", fmt.Errorf("winding_number image_path expects 4 arguments")
		}
		mapVar, err := extractStandaloneIdentifier(call.Args[2], "image_path map variable")
		if err != nil {
			return "", err
		}
		innerParam, err := extractStandaloneIdentifier(call.Args[3], "image_path parameter")
		if err != nil {
			return "", err
		}
		innerCall, ok := call.Args[1].(*ast.CallExpr)
		if !ok || innerCall == nil || innerCall.Callee == nil || strings.ToLower(strings.TrimSpace(innerCall.Callee.Name)) != "circle_path" {
			return "", fmt.Errorf("winding_number image_path support currently requires an inner circle_path(center, radius)")
		}
		if len(innerCall.Args) != 2 {
			return "", fmt.Errorf("winding_number image_path support currently requires circle_path(center, radius)")
		}
		spec, err := parseExactDiskSpecFromAST(innerCall.Args[0], innerCall.Args[1], innerParam)
		if err != nil {
			return "", err
		}
		shifted := ast.NewSub(cloneExprAST(call.Args[0]), cloneExprAST(pointAST))
		result, _, err := meromorphicDiskCountForExpr(ast.Format(shifted), mapVar, spec.centerText, spec.radiusText)
		if err != nil {
			return "", err
		}
		if result.poles > 0 {
			return "", fmt.Errorf("winding_number(image_path(...)) currently requires an analytic map on the closed disk; found %d pole(s) inside", result.poles)
		}
		return fmt.Sprintf("%d", result.zeros), nil
	default:
		return "", fmt.Errorf("winding_number currently supports circle_path(...) and image_path(..., circle_path(...), ..., ...)")
	}
}

func meromorphicDiskCountForExpr(expr, variable, centerExpr, radiusExpr string) (*meromorphicDiskCount, *exactDiskSpec, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	spec, err := parseExactDiskSpec(centerExpr, radiusExpr, variable)
	if err != nil {
		return nil, nil, err
	}

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	if realExprCanonicalString(parsed) == "0" {
		return nil, nil, fmt.Errorf("zero-counting commands do not support the identically-zero function")
	}

	rf, builder, err := parseStandaloneRational(ast.Format(parsed), variable)
	if err != nil {
		return nil, nil, fmt.Errorf("current Unit C disk counting supports rational/polynomial expressions in %s only", variable)
	}
	if rf == nil {
		return nil, nil, fmt.Errorf("zero-counting commands do not support the identically-zero function")
	}
	if !seriesBuilderHasConstantDerivation(builder) {
		return nil, nil, fmt.Errorf("current Unit C disk counting requires constant-coefficient rational expressions in %s", variable)
	}

	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	if err != nil {
		return nil, nil, fmt.Errorf("numerator conversion failed: %w", err)
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if err != nil {
		return nil, nil, fmt.Errorf("denominator conversion failed: %w", err)
	}

	zeros, err := countPolynomialRootsInDisk(numPoly, spec)
	if err != nil {
		return nil, nil, fmt.Errorf("zero counting failed: %w", err)
	}
	poles, err := countPolynomialRootsInDisk(denPoly, spec)
	if err != nil {
		return nil, nil, fmt.Errorf("pole counting failed: %w", err)
	}

	return &meromorphicDiskCount{
		zeros: zeros,
		poles: poles,
	}, spec, nil
}

func parseExactDiskSpec(centerExpr, radiusExpr, variable string) (*exactDiskSpec, error) {
	centerAST, centerValue, centerText, err := parseExactComplexPoint(centerExpr, "disk centre")
	if err != nil {
		return nil, err
	}
	radiusAST, radiusValue, radiusText, err := parseExactPositiveRadius(radiusExpr, variable)
	if err != nil {
		return nil, err
	}
	return &exactDiskSpec{
		centerAST:  centerAST,
		radiusAST:  radiusAST,
		centerText: centerText,
		radiusText: radiusText,
		center:     centerValue,
		radius:     radiusValue,
	}, nil
}

func parseExactDiskSpecFromAST(centerAST, radiusAST ast.Expr, variable string) (*exactDiskSpec, error) {
	centerText := ast.Format(centerAST)
	radiusText := ast.Format(radiusAST)
	centerParsed, centerValue, _, err := parseExactComplexPoint(centerText, "disk centre")
	if err != nil {
		return nil, err
	}
	radiusParsed, radiusValue, _, err := parseExactPositiveRadius(radiusText, variable)
	if err != nil {
		return nil, err
	}
	return &exactDiskSpec{
		centerAST:  centerParsed,
		radiusAST:  radiusParsed,
		centerText: centerText,
		radiusText: radiusText,
		center:     centerValue,
		radius:     radiusValue,
	}, nil
}

func parseExactComplexPoint(raw, context string) (ast.Expr, complex128, string, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, 0, "", err
	}
	parsed = normalizeStandaloneExpr(parsed, "z")
	value, err := evalSignRootComplex128(parsed)
	if err != nil {
		return nil, 0, "", fmt.Errorf("%s must be an exact constant expression: %w", context, err)
	}
	return parsed, value, ast.Format(parsed), nil
}

func parseExactPositiveRadius(raw, variable string) (ast.Expr, float64, string, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, 0, "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	value, err := evalSignRootComplex128(parsed)
	if err != nil {
		return nil, 0, "", fmt.Errorf("disk radius must be an exact positive real constant: %w", err)
	}
	if math.Abs(imag(value)) > 1e-12 {
		return nil, 0, "", fmt.Errorf("disk radius must be real")
	}
	radius := real(value)
	if !(radius > 0) {
		return nil, 0, "", fmt.Errorf("disk radius must be positive")
	}
	return parsed, radius, ast.Format(parsed), nil
}

func countPolynomialRootsInDisk(poly *PolyOverField, spec *exactDiskSpec) (int, error) {
	poly = normalizePolyOverFieldInput(poly)
	if poly == nil || poly.IsZero() || polyOverFieldIsConstant(poly) {
		return 0, nil
	}
	factors, err := FactorUnivariateQ(poly)
	if err != nil {
		return 0, err
	}
	total := 0
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || polyOverFieldIsConstant(factor) {
			continue
		}
		rootResult := BuildExactRootExpressions(factor)
		if !rootResult.Supported {
			return 0, fmt.Errorf("factor %s is outside the current exact-root support (%s)", factor.String(), rootResult.Reason)
		}
		for _, root := range rootResult.Roots {
			rootAST, err := parseStandaloneExpr(root.Expr)
			if err != nil {
				return 0, err
			}
			rootValue, err := evalSignRootComplex128(rootAST)
			if err != nil {
				return 0, err
			}
			if onBoundary(rootValue, spec.center, spec.radius) {
				return 0, fmt.Errorf("boundary root detected at %s; move the contour away from zeros/poles on |z-(%s)|=%s", root.Expr, spec.centerText, spec.radiusText)
			}
			if cmplx.Abs(rootValue-spec.center) < spec.radius {
				total++
			}
		}
	}
	return total, nil
}

func onBoundary(root, center complex128, radius float64) bool {
	distance := cmplx.Abs(root - center)
	scale := math.Max(1, math.Max(radius, cmplx.Abs(center))+cmplx.Abs(root))
	tol := 1e-8 * scale
	return math.Abs(distance-radius) <= tol
}
