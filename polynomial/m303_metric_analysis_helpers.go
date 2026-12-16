package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
)

type realClosedInterval struct {
	variable string
	lowerAST ast.Expr
	upperAST ast.Expr
	lowerRat *big.Rat
	upperRat *big.Rat
}

func parseRealClosedInterval(lowerExpr, upperExpr, variable, context string) (*realClosedInterval, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	lowerAST, err := parseStandaloneConstantAST(lowerExpr, variable, context+" lower endpoint")
	if err != nil {
		return nil, err
	}
	upperAST, err := parseStandaloneConstantAST(upperExpr, variable, context+" upper endpoint")
	if err != nil {
		return nil, err
	}
	lowerRat, ok := evalNumericRat(lowerAST)
	if !ok {
		return nil, fmt.Errorf("%s lower endpoint must be an exact rational constant", context)
	}
	upperRat, ok := evalNumericRat(upperAST)
	if !ok {
		return nil, fmt.Errorf("%s upper endpoint must be an exact rational constant", context)
	}
	if lowerRat.Cmp(upperRat) > 0 {
		return nil, fmt.Errorf("%s interval requires lower <= upper", context)
	}
	return &realClosedInterval{
		variable: variable,
		lowerAST: lowerAST,
		upperAST: upperAST,
		lowerRat: lowerRat,
		upperRat: upperRat,
	}, nil
}

func (iv *realClosedInterval) text() string {
	if iv == nil {
		return "[]"
	}
	return "[" + formatStandaloneSetExpr(iv.lowerAST, iv.variable) + ", " + formatStandaloneSetExpr(iv.upperAST, iv.variable) + "]"
}

func (iv *realClosedInterval) contains(v *big.Rat) bool {
	if iv == nil || v == nil {
		return false
	}
	return iv.lowerRat.Cmp(v) <= 0 && v.Cmp(iv.upperRat) <= 0
}

func (iv *realClosedInterval) nonNegative() bool {
	return iv != nil && iv.lowerRat.Sign() >= 0
}

func (iv *realClosedInterval) strictlyInsideUnitDisc() bool {
	if iv == nil {
		return false
	}
	return maxRat(absMetricRat(iv.lowerRat), absMetricRat(iv.upperRat)).Cmp(big.NewRat(1, 1)) < 0
}

func (iv *realClosedInterval) maxAbs() *big.Rat {
	if iv == nil {
		return big.NewRat(0, 1)
	}
	return maxRat(absMetricRat(iv.lowerRat), absMetricRat(iv.upperRat))
}

func ratToAST(r *big.Rat) ast.Expr {
	if r == nil {
		return zeroExprAST()
	}
	return &ast.NumberLiteral{Value: new(big.Rat).Set(r)}
}

func absMetricRat(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Abs(new(big.Rat).Set(r))
}

func maxRat(a, b *big.Rat) *big.Rat {
	if a == nil {
		return new(big.Rat).Set(b)
	}
	if b == nil {
		return new(big.Rat).Set(a)
	}
	if a.Cmp(b) >= 0 {
		return new(big.Rat).Set(a)
	}
	return new(big.Rat).Set(b)
}

func evalExprAtRational(expr ast.Expr, variable string, value *big.Rat) (*big.Rat, bool) {
	substituted := substituteSymbolAST(cloneExprAST(expr), variable, ratToAST(value))
	substituted = normalizeStandaloneExpr(substituted, variable)
	return evalNumericRat(substituted)
}

func formatExprAtRational(expr ast.Expr, variable string, value *big.Rat) string {
	substituted := substituteSymbolAST(cloneExprAST(expr), variable, ratToAST(value))
	substituted = normalizeStandaloneExpr(substituted, variable)
	return simplifyStandaloneFormattedExpr(substituted, variable)
}

func parseStandaloneRealVector(raw, context string) ([]*big.Rat, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", context, err)
	}
	if len(parts) == 0 {
		return nil, fmt.Errorf("%s must not be empty", context)
	}
	out := make([]*big.Rat, 0, len(parts))
	for i, part := range parts {
		parsed, err := parseStandaloneExpr(part)
		if err != nil {
			return nil, fmt.Errorf("%s[%d]: %w", context, i, err)
		}
		parsed = normalizeStandaloneExpr(parsed, "x")
		value, ok := evalNumericRat(parsed)
		if !ok {
			return nil, fmt.Errorf("%s[%d] must be an exact rational constant", context, i)
		}
		out = append(out, value)
	}
	return out, nil
}

func formatMetricBallRelation(metric string, center []*big.Rat, radius *big.Rat, closed bool) string {
	relation := "<"
	if closed {
		relation = "<="
	}
	switch metric {
	case "euclidean2":
		return fmt.Sprintf("{(x,y): (x-(%s))^2 + (y-(%s))^2 %s (%s)^2}", center[0].RatString(), center[1].RatString(), relation, radius.RatString())
	case "taxicab":
		return fmt.Sprintf("{(x,y): abs(x-(%s)) + abs(y-(%s)) %s %s}", center[0].RatString(), center[1].RatString(), relation, radius.RatString())
	case "mixed2d":
		return fmt.Sprintf("{(x,y): abs(x-(%s)) + d0(y,%s) %s %s}", center[0].RatString(), center[1].RatString(), relation, radius.RatString())
	default:
		return ""
	}
}
