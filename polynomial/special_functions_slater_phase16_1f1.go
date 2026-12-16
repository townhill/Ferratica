package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateQuadraticExpHypergeometric1F1 detects
//
//	c*exp(a*x^2 + b*x + c0)
//
// with rational coefficients and a > 0, and returns the standard Kummer
// antiderivative obtained by completing the square:
//
//	∫ exp(a*u^2) du = u * 1F1(1/2; 3/2; a*u^2).
//
// We restrict to a > 0 so the existing erf path remains the canonical route
// for negative quadratic exponentials.
func tryIntegrateQuadraticExpHypergeometric1F1(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	var factors []ast.Expr
	collectMulFactorsSimple(expr, &factors)
	if len(factors) == 0 {
		return "", false
	}

	scale := big.NewRat(1, 1)
	var expArg ast.Expr
	for _, factor := range factors {
		if rat, ok := extractNumericConstant(factor); ok && rat != nil {
			scale.Mul(scale, rat)
			continue
		}
		call, ok := isUnaryCallNamed(factor, "exp")
		if !ok || call == nil || len(call.Args) != 1 || expArg != nil {
			return "", false
		}
		expArg = call.Args[0]
	}
	if expArg == nil {
		return "", false
	}

	a, b, c0, ok := matchQuadraticGeneral(expArg, variable)
	if !ok || a == nil || b == nil || c0 == nil || a.Sign() <= 0 {
		return "", false
	}

	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	if twoA.Sign() == 0 {
		return "", false
	}
	shift := new(big.Rat).Quo(new(big.Rat).Set(b), twoA)
	b2 := new(big.Rat).Mul(new(big.Rat).Set(b), new(big.Rat).Set(b))
	fourA := new(big.Rat).Mul(big.NewRat(4, 1), a)
	constShift := new(big.Rat).Sub(new(big.Rat).Set(c0), new(big.Rat).Quo(b2, fourA))

	u := formatShiftedVariable(variable, shift)
	z := formatQuadraticHyperArg(a, u)
	base := "(" + u + ")*Hypergeometric1F1(1/2,3/2," + z + ")"
	if constShift.Sign() != 0 {
		base = "exp(" + formatRational(constShift) + ")*" + base
	}
	return applyOuterScale(scale, base), true
}

// tryIntegrateMonomialExpPowerHypergeometric1F1 detects
//
//	c*x^m*exp(a*x^n)
//
// with rational m != -1, integer n >= 1, and rational constant a != 0, and uses
// the classical Kummer antiderivative
//
//	∫ x^m exp(a*x^n) dx = x^(m+1)/(m+1) * 1F1((m+1)/n; (m+1)/n + 1; a*x^n).
func tryIntegrateMonomialExpPowerHypergeometric1F1(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	scale := big.NewRat(1, 1)
	monomialPow := big.NewRat(0, 1)
	var expArg ast.Expr

	if !collectMonomialExpPowerFactors(expr, variable, scale, monomialPow, &expArg, 1) {
		return "", false
	}
	if expArg == nil {
		return "", false
	}

	coeff, expPow, ok := matchConstTimesVarPower(expArg, variable)
	if !ok || coeff == nil || coeff.Sign() == 0 || expPow <= 0 {
		return "", false
	}

	// The plain Gaussian exp(-k*x^2), k > 0, is left to the erf routes (DLMF 7.2.1; erf(z) =
	// 2z/sqrt(pi)*M(1/2, 3/2, -z^2) by 7.11.4 is the same function under its usual name), as in
	// tryIntegrateMonomialExpPowerWhittakerM (Ferratica-rz05c).
	if expPow == 2 && coeff.Sign() < 0 && monomialPow.Sign() == 0 {
		return "", false
	}

	mPlusOne := new(big.Rat).Add(new(big.Rat).Set(monomialPow), big.NewRat(1, 1))
	if mPlusOne.Sign() == 0 {
		return "", false
	}
	alpha := new(big.Rat).Quo(new(big.Rat).Set(mPlusOne), big.NewRat(expPow, 1))
	if alpha.Denom().Cmp(big.NewInt(1)) == 0 {
		// These reduce to polynomial times exp(a*x^n) after u = a*x^n.
		return "", false
	}
	alphaPlusOne := new(big.Rat).Add(new(big.Rat).Set(alpha), big.NewRat(1, 1))

	powerStr := formatVariablePower(variable, mPlusOne)
	// x^(m+1)/(m+1): the divisor MUST be parenthesised when it is a fraction or negative. Printed bare,
	// x^(1/2)/1/2 reads (x^(1/2)/1)/2 = x^(1/2)/2 instead of x^(1/2)/(1/2) = 2*x^(1/2), a factor 4 off,
	// and the route shipped that for exp(x)/sqrt(x) while its own text-comparison verifier called it
	// "verified" (Ferratica-m3xp8).
	divisor := formatRational(mPlusOne)
	if !mPlusOne.IsInt() || mPlusOne.Sign() < 0 {
		divisor = "(" + divisor + ")"
	}
	base := "(" + powerStr + "/" + divisor + ")*Hypergeometric1F1(" + formatRational(alpha) + "," + formatRational(alphaPlusOne) + "," + formatMonomialHyperArg(coeff, variable, expPow) + ")"
	return applyOuterScale(scale, base), true
}

func collectMonomialExpPowerFactors(expr ast.Expr, variable string, scale, monomialPow *big.Rat, expArg *ast.Expr, sign int) bool {
	if expr == nil || scale == nil || monomialPow == nil || expArg == nil {
		return false
	}
	if rat, ok := extractNumericConstant(expr); ok && rat != nil {
		if sign >= 0 {
			scale.Mul(scale, rat)
		} else {
			if rat.Sign() == 0 {
				return false
			}
			scale.Quo(scale, rat)
		}
		return true
	}
	if pow, ok := extractVarRationalPower(expr, variable); ok && pow != nil {
		if sign >= 0 {
			monomialPow.Add(monomialPow, pow)
		} else {
			monomialPow.Sub(monomialPow, pow)
		}
		return true
	}
	if call, ok := isUnaryCallNamed(expr, "exp"); ok && call != nil && len(call.Args) == 1 {
		if sign < 0 || *expArg != nil {
			return false
		}
		*expArg = call.Args[0]
		return true
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil {
		switch bin.Op {
		case ast.BinaryMul:
			return collectMonomialExpPowerFactors(bin.Left, variable, scale, monomialPow, expArg, sign) &&
				collectMonomialExpPowerFactors(bin.Right, variable, scale, monomialPow, expArg, sign)
		case ast.BinaryDiv:
			return collectMonomialExpPowerFactors(bin.Left, variable, scale, monomialPow, expArg, sign) &&
				collectMonomialExpPowerFactors(bin.Right, variable, scale, monomialPow, expArg, -sign)
		}
	}
	return false
}

func extractVarRationalPower(expr ast.Expr, variable string) (*big.Rat, bool) {
	if expr == nil {
		return nil, false
	}
	if sym, ok := expr.(*ast.Symbol); ok && sym.Name == variable {
		return big.NewRat(1, 1), true
	}
	if call, ok := isUnaryCallNamed(expr, "sqrt"); ok && call != nil && len(call.Args) == 1 && isSymbolNamed(call.Args[0], variable) {
		return big.NewRat(1, 2), true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow || !isSymbolNamed(bin.Left, variable) {
		return nil, false
	}
	num, ok := bin.Right.(*ast.NumberLiteral)
	if !ok || num == nil || num.Value == nil {
		return nil, false
	}
	return new(big.Rat).Set(num.Value), true
}

func formatVariablePower(variable string, power *big.Rat) string {
	if power == nil || power.Cmp(big.NewRat(1, 1)) == 0 {
		return variable
	}
	powStr := formatRational(power)
	if strings.Contains(powStr, "/") || strings.HasPrefix(powStr, "-") {
		return variable + "^(" + powStr + ")"
	}
	return variable + "^" + powStr
}

func extractNonnegativeVarPower(expr ast.Expr, variable string) (int64, bool) {
	if expr == nil {
		return 0, false
	}
	if sym, ok := expr.(*ast.Symbol); ok && sym.Name == variable {
		return 1, true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow || !isSymbolNamed(bin.Left, variable) {
		return 0, false
	}
	pow, ok := integerExpr(bin.Right)
	if !ok || pow < 0 {
		return 0, false
	}
	return pow, true
}

func matchConstTimesVarPower(expr ast.Expr, variable string) (*big.Rat, int64, bool) {
	if expr == nil {
		return nil, 0, false
	}
	if pow, ok := extractNonnegativeVarPower(expr, variable); ok && pow > 0 {
		return big.NewRat(1, 1), pow, true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryMul {
		return nil, 0, false
	}
	if coeff, ok := extractNumericConstant(bin.Left); ok && coeff != nil {
		if pow, ok := extractNonnegativeVarPower(bin.Right, variable); ok && pow > 0 {
			return coeff, pow, true
		}
	}
	if coeff, ok := extractNumericConstant(bin.Right); ok && coeff != nil {
		if pow, ok := extractNonnegativeVarPower(bin.Left, variable); ok && pow > 0 {
			return coeff, pow, true
		}
	}
	return nil, 0, false
}

func formatShiftedVariable(variable string, shift *big.Rat) string {
	if shift == nil || shift.Sign() == 0 {
		return variable
	}
	if shift.Sign() > 0 {
		return variable + " + " + formatRational(shift)
	}
	return variable + " - " + formatRational(new(big.Rat).Neg(shift))
}

func formatQuadraticHyperArg(a *big.Rat, u string) string {
	if a == nil {
		return "(" + u + ")^2"
	}
	if a.Cmp(big.NewRat(1, 1)) == 0 {
		return "(" + u + ")^2"
	}
	return "(" + formatRational(a) + ")*((" + u + ")^2)"
}

func formatMonomialHyperArg(coeff *big.Rat, variable string, power int64) string {
	base := variable
	if power != 1 {
		base = variable + "^" + formatRational(big.NewRat(power, 1))
	}
	if coeff == nil || coeff.Cmp(big.NewRat(1, 1)) == 0 {
		return base
	}
	return "(" + formatRational(coeff) + ")*" + base
}

func verifySlaterHypergeometric1F1ByTheorem(integrandExpr, integralExpr ast.Expr, variable string) *VerificationResult {
	if integrandExpr == nil || integralExpr == nil || variable == "" {
		return nil
	}

	candidates := []struct {
		method string
		detect func(ast.Expr, string) (string, bool)
	}{
		{
			method: "slater-1f1-quadratic-exp",
			detect: tryIntegrateQuadraticExpHypergeometric1F1,
		},
		{
			method: "slater-1f1-monomial-exp-power",
			detect: tryIntegrateMonomialExpPowerHypergeometric1F1,
		},
	}

	integralKey := formatExprKey(normalizeForVerification(integralExpr, variable))
	for _, candidate := range candidates {
		expected, ok := candidate.detect(integrandExpr, variable)
		if !ok || strings.TrimSpace(expected) == "" {
			continue
		}
		parsedExpected, errs := parser.Parse(expected)
		if len(errs) > 0 || parsedExpected == nil {
			continue
		}
		expectedKey := formatExprKey(normalizeForVerification(parsedExpected, variable))
		if expectedKey != integralKey {
			continue
		}
		// The key match compares the candidate with the text of this package's own Slater 1F1 route, so
		// it is a route recomputation, not a derivative check (Ferratica-m3xp8).
		return routeRecomputationRecord(fmt.Sprintf("the Slater 1F1 route (%s)", candidate.method),
			"Slater Chapter 3.1 and DLMF 13.3.15, d/dz M(a,b,z) = (a/b) M(a+1,b+1,z)")
	}

	return nil
}
