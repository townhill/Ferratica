package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// Distance2DString returns Euclidean distance in R^2 for exact rational points.
func Distance2DString(leftRaw, rightRaw string) (string, error) {
	left, err := parseStandaloneRealVector(leftRaw, "distance2d left point")
	if err != nil {
		return "", err
	}
	right, err := parseStandaloneRealVector(rightRaw, "distance2d right point")
	if err != nil {
		return "", err
	}
	if len(left) != 2 || len(right) != 2 {
		return "", fmt.Errorf("distance2d expects two points in [x,y] form")
	}
	dx := new(big.Rat).Sub(right[0], left[0])
	dy := new(big.Rat).Sub(right[1], left[1])
	return simplifySymbolicOutput("sqrt(("+dx.RatString()+")^2 + ("+dy.RatString()+")^2)", "x"), nil
}

// Norm2DString returns the Euclidean norm in R^2.
func Norm2DString(pointRaw string) (string, error) {
	point, err := parseStandaloneRealVector(pointRaw, "norm2d point")
	if err != nil {
		return "", err
	}
	if len(point) != 2 {
		return "", fmt.Errorf("norm2d expects a point in [x,y] form")
	}
	return simplifySymbolicOutput("sqrt(("+point[0].RatString()+")^2 + ("+point[1].RatString()+")^2)", "x"), nil
}

// DistanceNDString returns Euclidean distance in R^n.
func DistanceNDString(leftRaw, rightRaw string) (string, error) {
	left, err := parseStandaloneRealVector(leftRaw, "distance_nd left point")
	if err != nil {
		return "", err
	}
	right, err := parseStandaloneRealVector(rightRaw, "distance_nd right point")
	if err != nil {
		return "", err
	}
	if len(left) != len(right) {
		return "", fmt.Errorf("distance_nd requires vectors of the same dimension")
	}
	sum := "0"
	for i := range left {
		diff := new(big.Rat).Sub(right[i], left[i]).RatString()
		sum, err = addStandaloneStrings(sum, "("+diff+")^2", "x")
		if err != nil {
			return "", err
		}
	}
	return simplifySymbolicOutput("sqrt("+sum+")", "x"), nil
}

// TaxicabDistanceString returns the l1 metric for equal-length exact vectors.
func TaxicabDistanceString(leftRaw, rightRaw string) (string, error) {
	left, err := parseStandaloneRealVector(leftRaw, "taxicab_distance left point")
	if err != nil {
		return "", err
	}
	right, err := parseStandaloneRealVector(rightRaw, "taxicab_distance right point")
	if err != nil {
		return "", err
	}
	if len(left) != len(right) {
		return "", fmt.Errorf("taxicab_distance requires vectors of the same dimension")
	}
	sum := big.NewRat(0, 1)
	for i := range left {
		sum.Add(sum, absMetricRat(new(big.Rat).Sub(right[i], left[i])))
	}
	return sum.RatString(), nil
}

// DiscreteMetricString returns the discrete metric on exact scalar constants.
func DiscreteMetricString(leftExpr, rightExpr string) (string, error) {
	left, err := parseStandaloneConstantAST(leftExpr, "x", "discrete_metric left argument")
	if err != nil {
		return "", err
	}
	right, err := parseStandaloneConstantAST(rightExpr, "x", "discrete_metric right argument")
	if err != nil {
		return "", err
	}
	if realExprCanonicalString(left) == realExprCanonicalString(right) {
		return "0", nil
	}
	return "1", nil
}

// MixedMetric2DString returns |x1-x2| + d0(y1,y2).
func MixedMetric2DString(leftRaw, rightRaw string) (string, error) {
	left, err := parseStandaloneRealVector(leftRaw, "mixed_metric2d left point")
	if err != nil {
		return "", err
	}
	right, err := parseStandaloneRealVector(rightRaw, "mixed_metric2d right point")
	if err != nil {
		return "", err
	}
	if len(left) != 2 || len(right) != 2 {
		return "", fmt.Errorf("mixed_metric2d expects two points in [x,y] form")
	}
	out := absMetricRat(new(big.Rat).Sub(right[0], left[0]))
	if left[1].Cmp(right[1]) != 0 {
		out.Add(out, big.NewRat(1, 1))
	}
	return out.RatString(), nil
}

// OpenBallString returns a theorem-style description of an open ball in a supported metric.
func OpenBallString(metricName, centerRaw, radiusExpr string) (string, error) {
	return metricBallString(metricName, centerRaw, radiusExpr, false)
}

// ClosedBallString returns a theorem-style description of a closed ball in a supported metric.
func ClosedBallString(metricName, centerRaw, radiusExpr string) (string, error) {
	return metricBallString(metricName, centerRaw, radiusExpr, true)
}

// PullbackMetricDataString summarizes a supported pull-back metric construction.
func PullbackMetricDataString(fExpr, metricName string, optArgs ...string) (string, error) {
	variable := "x"
	domainText := "R"
	switch len(optArgs) {
	case 0:
	case 1:
		domainText = strings.TrimSpace(optArgs[0])
	case 2:
		domainText = strings.TrimSpace(optArgs[0])
		variable = normalizeStandaloneVariable(optArgs[1], "x")
	default:
		return "", fmt.Errorf("usage: pullback_metric_data(f, metric[, domain[, x]])")
	}
	parsed, err := parseStandaloneExpr(fExpr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	metric, err := normalizeNamedMetric(metricName)
	if err != nil {
		return "", err
	}
	injective := "requires a one-one map"
	switch {
	case symbolicAffineInjective(parsed, variable):
		injective = "certified one-one on " + domainText + " because the map is affine with nonzero slope"
	case strings.EqualFold(fExpr, "exp("+variable+")") && (domainText == "R" || domainText == ""):
		injective = "certified one-one on R because exp is strictly increasing"
	case strings.EqualFold(strings.ReplaceAll(fExpr, " ", ""), "atan("+variable+")") && (domainText == "R" || domainText == ""):
		injective = "certified one-one on R because atan is strictly increasing"
	}
	return formatStandaloneObject([]string{
		"metric = " + metric,
		"pullback = d_f(a,b) = d(" + simplifyStandaloneFormattedExpr(parsed, variable) + "|_(" + variable + "=a), " + simplifyStandaloneFormattedExpr(parsed, variable) + "|_(" + variable + "=b))",
		"domain = " + domainText,
		"status = " + injective,
	}), nil
}

// ProductMetricDataString summarizes one of the standard product metrics on X1 x X2.
func ProductMetricDataString(metricName string) (string, error) {
	metric := strings.ToLower(strings.TrimSpace(metricName))
	switch metric {
	case "e1":
		return formatStandaloneObject([]string{
			"metric = e1",
			"formula = e1((x1,x2),(y1,y2)) = d1(x1,y1) + d2(x2,y2)",
			"theorem = product metric",
		}), nil
	case "e2", "euclidean2", "l2":
		return formatStandaloneObject([]string{
			"metric = e2",
			"formula = e2((x1,x2),(y1,y2)) = sqrt(d1(x1,y1)^2 + d2(x2,y2)^2)",
			"theorem = product metric",
		}), nil
	case "einf", "e_infinity", "max", "linf":
		return formatStandaloneObject([]string{
			"metric = e_infinity",
			"formula = e_infinity((x1,x2),(y1,y2)) = max(d1(x1,y1), d2(x2,y2))",
			"theorem = product metric",
		}), nil
	default:
		return "", fmt.Errorf("unsupported metric %q", metricName)
	}
}

func metricBallString(metricName, centerRaw, radiusExpr string, closed bool) (string, error) {
	metric, err := normalizeNamedMetric(metricName)
	if err != nil {
		return "", err
	}
	center, err := parseStandaloneRealVector(centerRaw, "metric ball center")
	if err != nil {
		return "", err
	}
	radiusAST, err := parseStandaloneConstantAST(radiusExpr, "x", "metric ball radius")
	if err != nil {
		return "", err
	}
	radius, ok := evalNumericRat(radiusAST)
	if !ok {
		return "", fmt.Errorf("metric ball radius must be an exact rational constant")
	}
	if radius.Sign() < 0 {
		return "", fmt.Errorf("metric ball radius must be non-negative")
	}
	if metric == "discrete" {
		if len(center) != 1 {
			return "", fmt.Errorf("discrete metric balls expect a one-point center [a]")
		}
		if closed {
			if radius.Cmp(big.NewRat(1, 1)) < 0 {
				return "{[" + center[0].RatString() + "]}", nil
			}
			return "whole_space (closed discrete ball with radius >= 1)", nil
		}
		if radius.Sign() == 0 {
			return "empty_set", nil
		}
		if radius.Cmp(big.NewRat(1, 1)) <= 0 {
			return "{[" + center[0].RatString() + "]}", nil
		}
		return "whole_space (open discrete ball with radius > 1)", nil
	}
	if len(center) != 2 {
		return "", fmt.Errorf("%s balls expect a center in [x,y] form", metric)
	}
	shape := formatMetricBallRelation(metric, center, radius, closed)
	if shape == "" {
		return "", fmt.Errorf("unsupported metric %q", metric)
	}
	return shape, nil
}

func normalizeNamedMetric(metricName string) (string, error) {
	metric := strings.ToLower(strings.TrimSpace(metricName))
	switch metric {
	case "euclidean", "euclidean2", "l2", "e2":
		return "euclidean2", nil
	case "taxicab", "l1", "e1":
		return "taxicab", nil
	case "mixed", "mixed2d":
		return "mixed2d", nil
	case "discrete", "d0":
		return "discrete", nil
	case "max", "linf", "einf", "e_infinity":
		return "e_infinity", nil
	default:
		return "", fmt.Errorf("unsupported metric %q", metricName)
	}
}

func symbolicAffineInVarBool(expr ast.Expr, variable string) bool {
	coeff, _, ok := symbolicAffineInVar(expr, variable)
	if !ok || coeff == nil {
		return false
	}
	return realExprCanonicalString(coeff) != "0"
}

func symbolicAffineInjective(expr ast.Expr, variable string) bool {
	if symbolicAffineInVarBool(expr, variable) {
		return true
	}
	derivText, err := DifferentiateString(ast.Format(expr), variable)
	if err != nil || strings.TrimSpace(derivText) == "" {
		return false
	}
	derivAST, err := parseStandaloneExpr(derivText)
	if err != nil {
		return false
	}
	derivAST = normalizeStandaloneExpr(derivAST, variable)
	if containsVariable(derivAST, variable) {
		return false
	}
	return realExprCanonicalString(derivAST) != "0"
}
