package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// The expansion of a function with branch cuts is computed in part through the differential field,
// where sqrt(z-1)*sqrt(z-2) and sqrt((z-1)*(z-2)) are one element. At z = i their principal values
// differ in sign (Corless-Jeffrey 1996, Theorem 2). complexLaurentSeriesData therefore compares the
// result with the function itself.

// complexLaurentSeriesData is laurentSeriesDataForExpr for the complex commands. It returns an error
// when a coefficient is refuted by the values of the function near the point.
func complexLaurentSeriesData(exprRaw string, parsed ast.Expr, variable string, pointAST ast.Expr, leftOrder, rightOrder int) (*laurentSeriesData, error) {
	data, err := laurentSeriesDataForExpr(exprRaw, parsed, variable, pointAST, leftOrder, rightOrder)
	if err != nil || !hasBranchCutCall(parsed, variable) {
		return data, err
	}
	whole := data
	if data.poleOrder > leftOrder {
		whole, err = laurentSeriesDataForExpr(exprRaw, parsed, variable, pointAST, data.poleOrder, rightOrder)
		if err != nil {
			return nil, err
		}
	}
	if laurentSeriesRefuted(parsed, whole.coeffs, variable, pointAST, rightOrder) {
		return nil, fmt.Errorf("the Laurent coefficients at %s = %s could not be certified on the principal branch of the function", variable, ast.Format(pointAST))
	}
	return data, nil
}

func hasBranchCutCall(expr ast.Expr, variable string) bool {
	found := false
	mapExprAST(expr, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) > 0 {
			found = found || containsVariable(n, variable) && principalCutOf(strings.ToLower(call.Callee.Name), call.Args) != nil
		}
		if power, ok := n.(*ast.BinaryExpr); ok && power.Op == ast.BinaryPow {
			found = found || containsVariable(power.Left, variable) && hasPrincipalBranchCut(n)
		}
		return n
	})
	return found
}

// laurentSeriesRefuted compares the function with the series through order n at two points at the
// distances h and h/8. The difference is O(h^(n+1)), so it shrinks by 8^(n+1); a wrong coefficient of
// order k <= n leaves a difference that shrinks by 8^k only. An expression the 256-bit evaluator does
// not cover, such as one with a parameter, is not refuted.
func laurentSeriesRefuted(expr ast.Expr, coeffs map[int]string, variable string, point ast.Expr, n int) bool {
	series, err := parseStandaloneExpr(formatLaurentSeriesText(coeffs, formatSeriesBase(variable, point)))
	if err != nil {
		return false
	}
	return seriesRefutedAlong(expr, series, variable, point, n, [2]int64{3, 4})
}

// seriesRefutedAlong is laurentSeriesRefuted on the ray from the point in the direction (a+b*i)/5. A
// correct series can fail at one scale, when a singularity is nearer than that (log(1+100000*x) at 0), so it
// must fail at a much smaller one too.
func seriesRefutedAlong(expr, series ast.Expr, variable string, point ast.Expr, n int, direction [2]int64) bool {
	for _, firstStep := range []uint{14, 44} {
		if !seriesFailsAtScale(expr, series, variable, point, n, direction, firstStep) {
			return false
		}
	}
	return true
}

func seriesFailsAtScale(expr, series ast.Expr, variable string, point ast.Expr, n int, direction [2]int64, firstStep uint) bool {
	const noiseBits = 180
	secondStep := firstStep + 3
	first, size, ok := seriesErrorNear(expr, series, variable, point, direction, firstStep)
	if ok && size.Cmp(big.NewFloat(1)) < 0 {
		size = rsBFloat().SetInt64(1) // log(1/z)+log(z) is 0 up to the rounding of its terms
	}
	if !ok || first.Cmp(new(big.Float).SetMantExp(size, -noiseBits)) <= 0 {
		return false
	}
	second, _, ok := seriesErrorNear(expr, series, variable, point, direction, secondStep)
	if !ok {
		return false
	}
	// second <= first * 8^-(n+1/2), squared to keep the exponent an integer.
	limit := new(big.Float).SetMantExp(new(big.Float).Mul(first, first), -3*(2*n+1))
	return new(big.Float).Mul(second, second).Cmp(limit) > 0
}

// seriesErrorNear returns |function - series| and |function| at point + 2^-bits*(a+b*i)/5 for the direction (a, b).
func seriesErrorNear(function, series ast.Expr, variable string, point ast.Expr, direction [2]int64, bits uint) (difference, size *big.Float, ok bool) {
	step := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(5), bits))
	var ray ast.Expr = ast.NewNumberLiteral(big.NewRat(direction[0], 1))
	if direction[1] != 0 {
		ray = ast.NewAdd(ray, ast.NewMul(ast.NewNumberLiteral(big.NewRat(direction[1], 1)), &ast.Symbol{Name: "i"}))
	}
	near := ast.NewAdd(cloneExprAST(point), ast.NewMul(ast.NewNumberLiteral(step), ray))
	f, okF := principalValue256(substituteSymbolAST(cloneExprAST(function), variable, near))
	s, okS := principalValue256(substituteSymbolAST(cloneExprAST(series), variable, near))
	if !okF || !okS {
		return nil, nil, false
	}
	re, im := rsBFloat().Sub(f.re, s.re), rsBFloat().Sub(f.im, s.im)
	return magnitude256(re, im), magnitude256(f.re, f.im), true
}

func principalValue256(expr ast.Expr) (rsBigComplex, bool) {
	env, ok := newRsBigEnv(map[string]complex128{"i": 1i})
	if !ok {
		return rsBigComplex{}, false
	}
	env.extended, env.cutValues, env.valueKernels = true, true, true
	out, ok := env.evalTop(expr)
	if !ok || out.v.re == nil || out.v.im == nil || out.v.re.IsInf() || out.v.im.IsInf() {
		return rsBigComplex{}, false
	}
	return out.v, true
}

func magnitude256(re, im *big.Float) *big.Float {
	return rsBFloat().Sqrt(rsBFloat().Add(rsBFloat().Mul(re, re), rsBFloat().Mul(im, im)))
}
