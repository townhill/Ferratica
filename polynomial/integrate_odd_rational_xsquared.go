package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// tryIntegrateOddRationalViaXSquared integrates an ODD rational function of `variable`
// by the substitution u = variable^2. Every odd rational f equals variable·g(variable^2)
// for a rational g, so ∫f dx = (1/2)·[∫g(u) du]_{u=x^2}. This keeps the whole problem in
// Q(params)[u] and sidesteps denominators like x^4 + a^4 that a parametric
// Rothstein–Trager cannot split over Q(params) — those need a √2 field extension
// ((x^2 − √2·a·x + a^2)(x^2 + √2·a·x + a^2)) — even though the substituted 1/(a^4 + u^2)
// integrates directly to an arctan.
//
// Placed as a last resort AFTER the standard rational integrator has declined, so it
// never preempts the cleaner closed forms that direct integration already produces for
// numeric constants (e.g. x/(16+x^4)). The result is verified by the numeric derivative
// certificate before it is returned.
//
// Ferratica-m0bs case 3: x/(a^4+x^4) -> arctan(x^2/a^2)/(2·a^2);
// also x/(a^2+x^4), x^3/(a^4+x^4), etc.
func tryIntegrateOddRationalViaXSquared(expr ast.Expr, variable string, params []string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv {
		return "", false
	}
	numCoeffs, okN := astPolyCoeffsInVar(bin.Left, variable)
	denCoeffs, okD := astPolyCoeffsInVar(bin.Right, variable)
	if !okN || !okD {
		return "", false
	}

	// half collects the halved-exponent coefficient slice in u, requiring the input to
	// have nonzero terms only at odd indices (numerator, oddParity=true) or only at even
	// indices (denominator, oddParity=false). Returns false if the parity is violated or
	// there is no nonzero term.
	half := func(coeffs []ast.Expr, oddParity bool) ([]ast.Expr, bool) {
		out := []ast.Expr{}
		any := false
		for i, c := range coeffs {
			if c == nil || isZeroExprAST(c) {
				continue
			}
			if oddParity && i%2 == 0 {
				return nil, false
			}
			if !oddParity && i%2 == 1 {
				return nil, false
			}
			var j int
			if oddParity {
				j = (i - 1) / 2
			} else {
				j = i / 2
			}
			for len(out) <= j {
				out = append(out, ast.NewNumberLiteral(big.NewRat(0, 1)))
			}
			out[j] = c
			any = true
		}
		return out, any
	}

	numHalf, okNH := half(numCoeffs, true)
	denHalf, okDH := half(denCoeffs, false)
	if !okNH || !okDH {
		return "", false
	}

	uVar := chooseFreshAuxVar(expr, "u")
	buildPoly := func(coeffs []ast.Expr) ast.Expr {
		var out ast.Expr
		for j, c := range coeffs {
			if c == nil || isZeroExprAST(c) {
				continue
			}
			mono := cloneExprAST(c)
			if j >= 1 {
				vp := ast.Expr(&ast.Symbol{Name: uVar})
				if j > 1 {
					vp = &ast.BinaryExpr{Op: ast.BinaryPow, Left: vp, Right: ast.NewNumberLiteral(big.NewRat(int64(j), 1))}
				}
				mono = &ast.BinaryExpr{Op: ast.BinaryMul, Left: mono, Right: vp}
			}
			if out == nil {
				out = mono
			} else {
				out = ast.NewAdd(out, mono)
			}
		}
		if out == nil {
			out = ast.NewNumberLiteral(big.NewRat(0, 1))
		}
		return out
	}

	gExpr := &ast.BinaryExpr{Op: ast.BinaryDiv, Left: buildPoly(numHalf), Right: buildPoly(denHalf)}
	gInt, err := integrateStringWithParamsSentinel(formatExpr(gExpr), uVar, params)
	if err != nil || gInt == "" || isNonElementaryOutputString(gInt) || containsExposedInternalVar(gInt, uVar) {
		return "", false
	}

	gIntAST, perr := parseStandaloneExpr(gInt)
	if perr != nil || gIntAST == nil {
		return "", false
	}
	xSq := ast.Expr(&ast.BinaryExpr{Op: ast.BinaryPow, Left: &ast.Symbol{Name: variable}, Right: ast.NewNumberLiteral(big.NewRat(2, 1))})
	backSub := substituteSymbolAST(gIntAST, uVar, xSq)
	result := &ast.BinaryExpr{Op: ast.BinaryMul, Left: ast.NewNumberLiteral(big.NewRat(1, 2)), Right: backSub}
	resStr := formatExpr(result)

	if verifyAntiderivativeNumericVerdict(formatExpr(expr), resStr, variable, params) == numericDerivativeFail {
		return "", false
	}
	return resStr, true
}
