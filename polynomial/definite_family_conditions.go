package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// definiteFamilyHypotheses returns what a value of a curated family takes for granted about the symbols
// of the integrand, as relations: that the scale a of cos(a*x) is positive, for example. The families
// check these for numbers only, and print a value in symbols without a word about them. With
// assumptions in force definiteFamilyConditions uses them, so that a value is never returned for symbols
// it does not hold for. An integrand of another family has none: those check the symbols themselves.
func definiteFamilyHypotheses(parsed ast.Expr, variable string, upper ast.Expr) []string {
	var needs []string
	relation := func(left ast.Expr, op, right string) {
		if _, number := asRatDefinite(left); !number || !isRationalText(right) {
			needs = append(needs, ast.Format(left)+" "+op+" "+right)
		}
	}
	positive := func(exprs ...ast.Expr) {
		for _, e := range exprs {
			if e != nil {
				relation(e, ">", "0")
			}
		}
	}

	if call, ok := parsed.(*ast.CallExpr); ok && len(call.Args) == 1 {
		// tryDefiniteFresnelConstantHalfline: sin(a*x^2) and cos(a*x^2) on [0, oo).
		if _, ok := tryDefiniteFresnelConstantHalfline(parsed, variable); ok {
			_, a, _ := extractMonomialDegreeCoeffDefinite(call.Args[0], variable)
			positive(a)
		}
		return needs
	}

	if quot, ok := parsed.(*ast.BinaryExpr); ok && quot.Op == ast.BinaryDiv {
		// tryDefiniteBoyadzhievScopedHalfline: log(1+x)/((1+x)^p*x).
		if _, ok := tryDefiniteBoyadzhievScopedHalfline(parsed, variable); ok {
			p, _ := extractVariableTimesOnePlusVariablePowerExponentDefinite(quot.Right, variable)
			positive(p)
			return needs
		}
		// tryDefinitePoissonCosKernelHalfline: cos(a*x)/(x^2+c^2).
		if _, ok := tryDefinitePoissonCosKernelHalfline(parsed, variable); ok {
			a, _ := extractCosLinearScaleExpr(quot.Left, variable)
			c, _ := extractQuadraticKernelParameterExpr(quot.Right, variable)
			positive(a, c)
			return needs
		}
		// tryDefinitePoissonArctanKernelHalfline: arctan(a*x)/(x*(x^2+c^2)).
		if _, ok := tryDefinitePoissonArctanKernelHalfline(parsed, variable); ok {
			a, _ := extractLinearScaleExpr(quot.Left.(*ast.CallExpr).Args[0], variable)
			positive(a)
			for _, f := range flattenMulFactorsDefinite(quot.Right) {
				if c, ok := extractQuadraticKernelParameterExpr(f, variable); ok {
					positive(c)
				}
			}
			return needs
		}
	}

	factors := flattenMulFactorsWithDivisionDefinite(parsed)
	// tryDefinitePoissonCosCosKernelHalfline: cos(b*x)*cos(a*x)/(x^2+c^2), with a <= b.
	if _, ok := tryDefinitePoissonCosCosKernelHalfline(parsed, variable); ok {
		var scales []ast.Expr
		for _, f := range factors {
			if s, ok := extractCosLinearScaleExpr(f, variable); ok {
				scales = append(scales, s)
			} else if c, ok := extractReciprocalQuadraticKernelParameterExpr(f, variable); ok {
				positive(c)
			}
		}
		positive(scales...)
		if len(scales) == 2 {
			relation(scales[1], "<=", ast.Format(scales[0]))
		}
		return needs
	}
	// tryDefiniteFiniteBoseEinstein: x/(1-exp(-c*x)) on [0, u].
	if _, ok := tryDefiniteFiniteBoseEinstein(parsed, variable, upper); ok {
		for _, f := range factors {
			if c, ok := extractReciprocalOneMinusExpNegativeScaleExpr(f, variable); ok {
				positive(c)
			}
		}
		positive(upper)
		return needs
	}
	// tryDefiniteQuadraticLogRational: log(x)/(x^2-2*a*x+1) on [0, 1], for a^2 < 1.
	if _, ok := tryDefiniteQuadraticLogRational(parsed, variable); ok {
		for _, f := range factors {
			if c, ok := extractReciprocalUnitQuadraticLinearCoeffExpr(f, variable); ok {
				if a := extractQuadraticCenterExpr(c); a != nil {
					relation(a, ">", "-1")
					relation(a, "<", "1")
				}
			}
		}
	}
	return needs
}

func isRationalText(text string) bool {
	_, ok := new(big.Rat).SetString(text)
	return ok
}

// definiteFamilyConditions says what is left of the hypotheses of a curated family under the
// assumptions; holds is false when the assumptions exclude one of them. Without an assumption nothing
// is reported, as before.
func definiteFamilyConditions(parsed ast.Expr, variable string, upper ast.Expr) (conditions []string, holds bool) {
	if !anyAssumptionInForce() {
		return nil, true
	}
	needs := definiteFamilyHypotheses(parsed, variable, upper)
	if len(needs) == 0 {
		return nil, true
	}
	conditions, err := OpenConditions(needs)
	return conditions, err == nil
}
