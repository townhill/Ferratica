package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// CantorDistanceString returns the standard Cantor-space distance between two binary sequences.
func CantorDistanceString(leftRaw, rightRaw string) (string, error) {
	left, err := parseCantorSequence(leftRaw)
	if err != nil {
		return "", err
	}
	right, err := parseCantorSequence(rightRaw)
	if err != nil {
		return "", err
	}
	if left == right {
		return "0", nil
	}
	limit := len(left)
	if len(right) < limit {
		limit = len(right)
	}
	for i := 0; i < limit; i++ {
		if left[i] != right[i] {
			return powerOfTwoReciprocal(i + 1), nil
		}
	}
	return powerOfTwoReciprocal(limit + 1), nil
}

// CantorBallString returns the prefix-cylinder description of an open Cantor ball.
func CantorBallString(centerRaw, radiusRaw string) (string, error) {
	center, err := parseCantorSequence(centerRaw)
	if err != nil {
		return "", err
	}
	radius, err := parseStandaloneExactRat(radiusRaw)
	if err != nil {
		return "", fmt.Errorf("invalid Cantor radius: %w", err)
	}
	if radius.Sign() <= 0 {
		return "empty_set", nil
	}
	if radius.Cmp(big.NewRat(1, 2)) > 0 {
		return "whole_space", nil
	}
	prefixLen := cantorOpenBallPrefixLength(radius)
	if prefixLen > len(center) {
		prefixLen = len(center)
	}
	return fmt.Sprintf("{y in Cantor space: y starts with %q}", center[:prefixLen]), nil
}

// ShiftMapString applies the left shift to a supported binary sequence.
func ShiftMapString(raw string) (string, error) {
	seq, err := parseCantorSequence(raw)
	if err != nil {
		return "", err
	}
	if len(seq) == 0 {
		return "epsilon", nil
	}
	shifted := seq[1:]
	if shifted == "" {
		return "epsilon", nil
	}
	return shifted, nil
}

// LipschitzCheckString certifies affine Lipschitz families on a closed interval.
func LipschitzCheckString(expr, lowerExpr, upperExpr string, optVar ...string) (string, error) {
	variable := "x"
	if len(optVar) > 1 {
		return "", fmt.Errorf("usage: lipschitz_check(f, a, b[, x])")
	}
	if len(optVar) == 1 {
		variable = normalizeStandaloneVariable(optVar[0], "x")
	}
	interval, err := parseRealClosedInterval(lowerExpr, upperExpr, variable, "lipschitz_check")
	if err != nil {
		return "", err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	continuityReason, ok := certifyRealContinuousOnInterval(parsed, variable, interval)
	if !ok {
		return "", fmt.Errorf("lipschitz_check currently certifies only supported affine families on closed rational intervals")
	}
	slope, _, ok := symbolicAffineInVar(parsed, variable)
	if !ok {
		if !containsVariable(parsed, variable) {
			return formatStandaloneObject([]string{
				"domain = " + interval.text(),
				"continuous = true",
				"lipschitz = true",
				"constant = 0",
				"reason = constant functions are 0-Lipschitz",
			}), nil
		}
		derivText, err := DifferentiateString(ast.Format(parsed), variable)
		if err != nil {
			return "", fmt.Errorf("lipschitz_check currently certifies only affine functions in %s", variable)
		}
		derivAST, err := parseStandaloneExpr(derivText)
		if err != nil {
			return "", fmt.Errorf("lipschitz_check currently certifies only affine functions in %s", variable)
		}
		derivAST = normalizeStandaloneExpr(derivAST, variable)
		if containsVariable(derivAST, variable) {
			return "", fmt.Errorf("lipschitz_check currently certifies only affine functions in %s", variable)
		}
		slope = derivAST
	}
	lipschitzConstant := simplifySymbolicOutput("abs("+ast.Format(slope)+")", variable)
	fields := []string{
		"domain = " + interval.text(),
		"continuous = true",
		"lipschitz = true",
		"constant = " + lipschitzConstant,
		"reason = affine maps satisfy |f(x)-f(y)| = |a|*|x-y|; " + continuityReason,
	}
	if slopeRat, ok := evalNumericRat(slope); ok && slopeRat != nil && absMetricRat(slopeRat).Cmp(big.NewRat(1, 1)) < 0 {
		fields = append(fields, "contraction = true")
	} else {
		fields = append(fields, "contraction = false")
	}
	return formatStandaloneObject(fields), nil
}

// EquivalentMetricsDataString reports standard equivalence inequalities for supported named metrics.
func EquivalentMetricsDataString(metric1, metric2 string, optDomain ...string) (string, error) {
	if len(optDomain) > 1 {
		return "", fmt.Errorf("usage: equivalent_metrics_data(metric1, metric2[, domain])")
	}
	left, err := normalizeEquivalentMetricName(metric1)
	if err != nil {
		return "", err
	}
	right, err := normalizeEquivalentMetricName(metric2)
	if err != nil {
		return "", err
	}
	domain := "R^2"
	if len(optDomain) == 1 && strings.TrimSpace(optDomain[0]) != "" {
		domain = strings.TrimSpace(optDomain[0])
	}
	ineq, ok := equivalentMetricInequality(left, right)
	if !ok {
		return "", fmt.Errorf("equivalent_metrics_data currently supports only e1, e2, and e_infinity on product-plane models")
	}
	return formatStandaloneObject([]string{
		"domain = " + domain,
		"equivalent = true",
		"inequalities = " + ineq,
		"reason = all norms on R^2 are equivalent; this command reports the chapter-standard comparison constants for the supported named metrics",
	}), nil
}

func parseCantorSequence(raw string) (string, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return "", fmt.Errorf("Cantor sequence must not be empty")
	}
	if strings.HasPrefix(trimmed, "[") {
		parts, err := parseBracketCSVList(trimmed)
		if err != nil {
			return "", err
		}
		builder := strings.Builder{}
		for i, part := range parts {
			bit := strings.TrimSpace(part)
			if bit != "0" && bit != "1" {
				return "", fmt.Errorf("Cantor sequence entry %d must be 0 or 1", i)
			}
			builder.WriteString(bit)
		}
		return builder.String(), nil
	}
	for _, ch := range trimmed {
		if ch != '0' && ch != '1' {
			return "", fmt.Errorf("Cantor sequence must be a binary string or [0,1,...] list")
		}
	}
	return trimmed, nil
}

func powerOfTwoReciprocal(exp int) string {
	if exp <= 0 {
		return "1"
	}
	den := new(big.Int).Lsh(big.NewInt(1), uint(exp))
	return "1/" + den.String()
}

func cantorOpenBallPrefixLength(radius *big.Rat) int {
	length := 0
	for {
		next := big.NewRat(1, 1)
		next.Quo(next, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(length+1))))
		if next.Cmp(radius) < 0 {
			break
		}
		length++
	}
	return length
}

func normalizeEquivalentMetricName(name string) (string, error) {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "e1", "l1", "taxicab":
		return "e1", nil
	case "e2", "l2", "euclidean", "euclidean2":
		return "e2", nil
	case "einf", "e_infinity", "linf", "max":
		return "e_infinity", nil
	default:
		return "", fmt.Errorf("unsupported metric %q", name)
	}
}

func equivalentMetricInequality(metric1, metric2 string) (string, bool) {
	switch metric1 + "->" + metric2 {
	case "e1->e1", "e2->e2", "e_infinity->e_infinity":
		return metric2 + " = " + metric1, true
	case "e1->e2":
		return "(1/sqrt(2))*e1 <= e2 <= e1", true
	case "e2->e1":
		return "e2 <= e1 <= sqrt(2)*e2", true
	case "e2->e_infinity":
		return "(1/sqrt(2))*e2 <= e_infinity <= e2", true
	case "e_infinity->e2":
		return "e_infinity <= e2 <= sqrt(2)*e_infinity", true
	case "e1->e_infinity":
		return "(1/2)*e1 <= e_infinity <= e1", true
	case "e_infinity->e1":
		return "e_infinity <= e1 <= 2*e_infinity", true
	default:
		return "", false
	}
}
