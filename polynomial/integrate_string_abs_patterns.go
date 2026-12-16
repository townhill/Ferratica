package polynomial

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

// tryIntegratePolynomialTimesAbsX handles real polynomial multiples of |x|:
//
//	∫ P(x)*abs(x) dx = (Σ c_m*x^(m+1)/(m+2))*abs(x),  P(x)=Σ c_m*x^m.
//
// The identity follows on each side of the only breakpoint x=0 and the
// primitive is continuous there, so no delta contribution appears.
func tryIntegratePolynomialTimesAbsX(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	factors := make([]ast.Expr, 0, 4)
	collectMulFactorsSimple(expr, &factors)
	var absSeen bool
	polyFactors := make([]ast.Expr, 0, len(factors))
	for _, factor := range factors {
		if call, ok := factor.(*ast.CallExpr); ok && isAbsLikeCall(call) && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
			if absSeen {
				return "", false
			}
			absSeen = true
			continue
		}
		polyFactors = append(polyFactors, factor)
	}
	if !absSeen {
		return "", false
	}

	polyExpr := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	for _, factor := range polyFactors {
		polyExpr = ast.NewMul(polyExpr, cloneExprAST(factor))
	}
	poly, err := BuildPolyOverField(polyExpr, variable)
	if err != nil {
		return "", false
	}
	poly = normalizePolyOverFieldInput(poly)
	if poly == nil || poly.IsZero() {
		return "0", true
	}

	q := NewPolyOverFieldZero()
	for exp := 0; exp <= poly.Degree(); exp++ {
		coeff := getCoeffAtDegree(poly, exp)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		intCoeff := coeff.Div(NewRationalConst(big.NewRat(int64(exp+2), 1))).Simplify()
		q = q.Add(NewPolyOverFieldMonomial(variable, intCoeff, exp+1))
	}
	q = normalizePolyOverFieldInput(q)
	if q == nil || q.IsZero() {
		return "0", true
	}
	qStr := strings.TrimSpace(q.String())
	if qStr == "" {
		return "", false
	}
	if needsParens(qStr) {
		qStr = "(" + qStr + ")"
	}
	return normalizeKeptPatternResult(qStr + "*abs(" + variable + ")"), true
}

// tryIntegrateAffineAbs handles numeric affine absolute values:
// ∫ c*abs(a*x+b) dx = c*(a*x+b)*abs(a*x+b)/(2*a), for a != 0.
func tryIntegrateAffineAbs(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	factors := make([]ast.Expr, 0, 4)
	collectMulFactorsSimple(expr, &factors)
	scale := big.NewRat(1, 1)
	var target *ast.CallExpr
	for _, factor := range factors {
		if rat, ok := extractNumericConstant(factor); ok && rat != nil {
			scale.Mul(scale, rat)
			continue
		}
		if target == nil && isAbsLikeCall(factor) {
			target = factor.(*ast.CallExpr)
			continue
		}
		return "", false
	}
	if target == nil {
		return "", false
	}
	a, _, ok := matchLinearInX(target.Args[0], variable)
	if !ok || a == nil || a.Sign() == 0 {
		return "", false
	}
	coeff := new(big.Rat).Quo(scale, new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Set(a)))
	u := formatExpr(target.Args[0])
	return applyOuterScale(coeff, "("+u+")*abs("+u+")"), true
}
