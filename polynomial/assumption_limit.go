package polynomial

import (
	"errors"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Limits under assumptions about the parameters: exp(-a*x) tends to 0 at oo for a > 0, and x^n to oo for
// n > 0. The rules of limit_string.go decide what they can without a sign. What they decline is expanded
// as defint expands an antiderivative at a singular end (definite_local.go), with the assumptions as
// facts, and a limit is returned only when it needs no further condition on a symbol.

// limitUnderAssumptions is the limit of expr by the rules, or else by an expansion under the
// assumptions. The assumptions about the variable are set aside.
func limitUnderAssumptions(expr, variable, pointExpr string, rules func(expr, pointExpr string) (string, error), dirOpt ...string) (result string, err error) {
	withoutAssumptions([]string{variable}, func() {
		pointText := pointExpr
		if !isInfiniteBound(pointExpr) {
			pointText = RewriteUnderAssumptions(pointExpr)
		}
		f := RewriteUnderAssumptions(expr)
		withoutAnyAssumption(func() { result, err = rules(f, pointText) })
		if err == nil {
			result = limitRewritten(result)
			return
		}
		if out, expandErr := limitExpandedUnderAssumptions(f, variable, pointText, dirOpt...); expandErr == nil {
			result, err = out, nil
		} else if out, gruntzErr := limitGruntzUnderAssumptions(f, variable, pointText); gruntzErr == nil {
			result, err = out, nil
		} else if errors.Is(expandErr, errLimitCondition) {
			err = expandErr
		}
	})
	return result, err
}

// limitGruntzUnderAssumptions is a limit at oo or -oo by the algorithm of limit_gruntz.go.
func limitGruntzUnderAssumptions(expr, variable, pointExpr string) (string, error) {
	kind, _, err := parseLimitPoint(pointExpr, variable)
	if err != nil || kind == limitPointFinite {
		return "", errLimitUndetermined
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	out, err := limitByGruntz(parsed, variable, kind == limitPointNegInf)
	return limitRewritten(out), err
}

func limitRewritten(text string) string {
	switch text {
	case limitPositiveInfinity, limitNegativeInfinity, limitDoesNotExist, "":
		return text
	}
	return RewriteUnderAssumptions(text)
}

func limitExpandedUnderAssumptions(expr, variable, pointExpr string, dirOpt ...string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	kind, point, err := parseLimitPoint(pointExpr, variable)
	if err != nil {
		return "", err
	}
	dir, err := parseLimitDirection(dirOpt...)
	if err != nil {
		return "", err
	}
	parsed = substituteSymbolAST(cloneExprAST(parsed), variable, &ast.Symbol{Name: dfVariableName})
	side := func(direction int64) (*dfEnv, dsLimit, error) {
		v := newDfEnv()
		var out dsLimit
		known := 0
		_, ok := dfTry(func() {
			v.knowAssumptions()
			known = len(v.facts.assumed)
			var at *dfForm
			if point != nil {
				at = v.fromAST(point)
			}
			x := dfSymbolForm(dfVariableName)
			switch {
			case at != nil: // near the point, on the side of the limit
				v.know(v.scale(v.sub(x, at), big.NewRat(direction, 1)), dfPos)
			default: // from some point on the variable is beyond any bound
				v.know(v.scale(x, big.NewRat(direction, 1)), dfPos)
			}
			out = v.limit(v.fromAST(parsed), dfVariableName, at, direction)
		})
		switch {
		case !ok:
			return nil, dsLimit{}, errLimitUndetermined
		case len(v.facts.assumed) > known:
			return nil, dsLimit{}, limitConditionError(v, func(s string) string { return strings.ReplaceAll(s, dfVariableName, variable) })
		case out.value == nil && out.sign == 0:
			return nil, dsLimit{}, errLimitNotReal
		}
		return v, out, nil
	}
	show := func(v *dfEnv, out dsLimit) string {
		switch {
		case out.sign > 0:
			return limitPositiveInfinity
		case out.sign < 0:
			return limitNegativeInfinity
		}
		return limitRewritten(v.format(out.value))
	}
	first := int64(1)
	if kind == limitPointNegInf || dir == "-" {
		first = -1
	}
	v, out, err := side(first)
	if err != nil {
		return "", err
	}
	if point == nil || dir != "" {
		return show(v, out), nil
	}
	_, below, err := side(-1)
	switch {
	case err != nil:
		return "", err
	case out.value != nil && below.value != nil && out.value.equal(below.value),
		out.value == nil && below.value == nil && out.sign == below.sign:
		return show(v, out), nil
	case (out.value == nil) != (below.value == nil) || out.value == nil:
		return limitDoesNotExist, nil
	}
	return "", errLimitUndetermined // two forms that differ may still be equal
}
