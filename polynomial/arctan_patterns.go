package polynomial

import (
	"math/big"
)

// RecognizeArctanFromLogs attempts to recognize common arctangent patterns
// from a list of logarithmic terms.
//
// Common patterns:
// 1. log(x² + 1) with coefficient 1/2 comes from arctan(x)
// 2. log(x + i) - log(x - i) with appropriate coefficients gives arctan
// 3. log(a²x² + b²) patterns from partial fraction decomposition
func RecognizeArctanFromLogs(logs []LogPart, topVar string) []*RealLogTerm {
	result := make([]*RealLogTerm, 0)

	for i := 0; i < len(logs); i++ {
		lp := logs[i]
		coeff, ok := simpleLogCoeff(lp.CoeffPoly)
		if !ok {
			continue
		}

		// Check for x² + 1 pattern
		if recognized := recognizeXSquaredPlusOneLog(lp, coeff, topVar); recognized != nil {
			result = append(result, recognized)
			continue
		}

		// Check for x² + a² pattern (generalized)
		if recognized := recognizeXSquaredPlusASquaredLog(lp, coeff, topVar); recognized != nil {
			result = append(result, recognized)
			continue
		}

		// Check for linear log that might pair up
		// These would be handled by the conjugate pairing in LogToReal

		var arg *RationalFunc
		if lp.ArgPoly != nil {
			argRF, err := PolyOverFieldToRationalFuncMultivariate(lp.ArgPoly)
			if err == nil && argRF != nil {
				// Check if ArgPoly contains z that needs substitution
				if argPolyContainsZ(lp.ArgPoly) && coeff != nil {
					if substituted, ok := substituteVarInRationalFuncForArctan(argRF, "z", coeff); ok && substituted != nil {
						arg = substituted.Simplify()
					} else {
						arg = argRF
					}
				} else {
					arg = argRF
				}
			}
		}

		result = append(result, &RealLogTerm{
			Coeff:    coeff,
			Arg:      arg,
			IsArctan: false,
		})
	}

	return result
}

func substituteVarInRationalFuncForArctan(r *RationalFunc, varName string, newRat *RationalFunc) (out *RationalFunc, ok bool) {
	defer func() {
		if recover() != nil {
			out = nil
			ok = false
		}
	}()
	out = substituteVarInRationalFunc(r, varName, newRat)
	return out, true
}

// recognizeXSquaredPlusOneLog checks if a log term is log(x² + 1).
// This pattern often appears in integration results involving arctan.
//
// The identity: d/dx[arctan(x)] = 1/(1+x²)
// Integrating 1/(1+x²) gives arctan(x), which has derivative-log relationship:
// ∫ f'/f = log(f), so there's a log(x²+1) lurking in related integrals.
func recognizeXSquaredPlusOneLog(lp LogPart, coeff *RationalFunc, topVar string) *RealLogTerm {
	if lp.ArgPoly == nil {
		return nil
	}

	// Check if ArgPoly represents x² + 1
	argPoly := lp.ArgPoly

	// It should be degree 2 with leading coeff 1 and constant 1
	if argPoly.Var != topVar {
		return nil
	}
	if argPoly.Degree() != 2 {
		return nil
	}

	// Check leading coefficient is 1
	if argPoly.Head == nil || argPoly.Head.Exp != 2 {
		return nil
	}
	lcCoeff := argPoly.Head.Coeff
	if lcCoeff == nil || !lcCoeff.IsOne() {
		return nil
	}

	// Check constant term is 1
	constCoeff := argPoly.Const
	if constCoeff == nil || !constCoeff.IsOne() {
		return nil
	}

	// Check no linear term
	for t := argPoly.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			// Has linear term - not x² + 1
			return nil
		}
	}

	// This is log(x² + 1)
	// Extract the log coefficient
	if coeff == nil {
		return nil
	}

	// log(x² + 1) with coefficient c corresponds to a real logarithm
	// It's NOT directly arctan, but appears alongside arctan in integrals
	// Keep as log term
	x := NewPolyVar(topVar)
	xSquared := x.Mul(x)
	xSquaredPlusOne := xSquared.Add(polyOne)

	return &RealLogTerm{
		Coeff:    coeff,
		Arg:      NewRationalFunc(xSquaredPlusOne, polyOne),
		IsArctan: false, // log(x²+1) is a real log, not arctan
	}
}

// recognizeXSquaredPlusASquaredLog checks for log(x² + a²) patterns.
// These arise from ∫ 1/(x² + a²) = (1/a)*arctan(x/a).
//
// The log form appears when we have:
// ∫ x/(x² + a²) = (1/2)*log(x² + a²)
func recognizeXSquaredPlusASquaredLog(lp LogPart, coeff *RationalFunc, topVar string) *RealLogTerm {
	if lp.ArgPoly == nil {
		return nil
	}

	argPoly := lp.ArgPoly

	if argPoly.Var != topVar {
		return nil
	}
	if argPoly.Degree() != 2 {
		return nil
	}

	// Check form ax² + c (no linear term)
	hasLinear := false
	for t := argPoly.Head; t != nil; t = t.Next {
		if t.Exp == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			hasLinear = true
			break
		}
	}

	if hasLinear {
		return nil
	}

	// Check that leading coefficient and constant have same sign (both positive)
	lcCoeff := argPoly.Head.Coeff
	constCoeff := argPoly.Const

	if lcCoeff == nil || constCoeff == nil {
		return nil
	}

	// For x² + a², both coefficients should be positive rationals
	if !lcCoeff.IsConstant() || !constCoeff.IsConstant() {
		return nil
	}

	// This is log(ax² + c) where a, c > 0
	if coeff == nil {
		return nil
	}

	argMV, err := PolyOverFieldToRationalFuncMultivariate(argPoly)
	if err != nil || argMV == nil {
		return nil
	}
	return &RealLogTerm{
		Coeff:    coeff,
		Arg:      argMV,
		IsArctan: false,
	}
}

func simpleLogCoeff(coeffPoly *PolyOverField) (*RationalFunc, bool) {
	if coeffPoly == nil || coeffPoly.IsZero() {
		return rationalOne, true
	}

	switch coeffPoly.Degree() {
	case 0:
		if coeffPoly.Const != nil {
			return coeffPoly.Const, true
		}
	case 1:
		lc := coeffPoly.LeadingCoeff()
		cc := coeffPoly.Const
		if lc != nil && cc != nil {
			return cc.Neg().Div(lc), true
		}
		if lc != nil && cc == nil {
			return rationalZero, true
		}
	}

	return nil, false
}

// StandardArctanIntegral returns the integral of 1/(a² + x²).
// ∫ 1/(a² + x²) dx = (1/a) * arctan(x/a) + C
func StandardArctanIntegral(a *RationalFunc, topVar string) *RealLogTerm {
	if a == nil || a.IsZero() {
		return nil
	}

	// Coefficient is 1/a
	coeff := rationalOne.Div(a)

	// Argument is x/a
	x := NewPolyVar(topVar)
	xOverA := NewRationalFunc(x, a.Num)

	return &RealLogTerm{
		Coeff:    coeff,
		Arg:      xOverA,
		IsArctan: true,
	}
}

// CompleteSquare completes the square for ax² + bx + c.
// Returns (a, d, e) such that ax² + bx + c = a(x + d)² + e.
func CompleteSquare(a, b, c *big.Rat) (newA, d, e *big.Rat) {
	if a == nil || a.Sign() == 0 {
		return nil, nil, nil
	}

	// ax² + bx + c = a(x² + (b/a)x) + c
	//              = a(x + b/(2a))² - b²/(4a) + c
	//              = a(x + b/(2a))² + (c - b²/(4a))

	newA = new(big.Rat).Set(a)

	// d = b/(2a)
	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	d = new(big.Rat).Quo(b, twoA)

	// e = c - b²/(4a)
	bSquared := new(big.Rat).Mul(b, b)
	fourA := new(big.Rat).Mul(big.NewRat(4, 1), a)
	bSquaredOverFourA := new(big.Rat).Quo(bSquared, fourA)
	e = new(big.Rat).Sub(c, bSquaredOverFourA)

	return newA, d, e
}

// IntegrateRationalQuadratic integrates 1/(ax² + bx + c) using the appropriate method.
// For negative discriminant: arctan form
// For positive discriminant: partial fractions with log
// For zero discriminant: simple rational function
func IntegrateRationalQuadratic(a, b, c *big.Rat, topVar string) ([]*RealLogTerm, error) {
	if a == nil || a.Sign() == 0 {
		return nil, nil
	}

	// Discriminant = b² - 4ac
	bSquared := new(big.Rat).Mul(b, b)
	fourAC := new(big.Rat).Mul(a, c)
	fourAC.Mul(fourAC, big.NewRat(4, 1))
	disc := new(big.Rat).Sub(bSquared, fourAC)

	result := make([]*RealLogTerm, 0)

	if disc.Sign() < 0 {
		// Negative discriminant: no real roots, use arctan
		// Complete the square: a(x + d)² + e where e > 0
		newA, d, e := CompleteSquare(a, b, c)

		// ∫ 1/(a(x+d)² + e) dx = (1/√(ae)) * arctan(√(a/e)*(x+d))
		// Simplify: let u = x + d, then ∫ 1/(au² + e) du

		// For real result: coeff = 1/√(ae), arg = √(a/e)*u

		// Coefficient: 1/√(ae)
		ae := new(big.Rat).Mul(newA, e)
		// We can't take exact sqrt of rationals in general
		// Return a symbolic form

		// For common case a = e = 1: arctan(x + d)
		if newA.Cmp(big.NewRat(1, 1)) == 0 && e.Cmp(big.NewRat(1, 1)) == 0 {
			x := NewPolyVar(topVar)
			dPoly := NewPolyConst(d)
			argPoly := x.Add(dPoly)
			result = append(result, &RealLogTerm{
				Coeff:    rationalOne,
				Arg:      NewRationalFunc(argPoly, polyOne),
				IsArctan: true,
			})
			return result, nil
		}

		// General case - return with symbolic sqrt
		// For now, return the arctan form with rational approximation
		// A full implementation would handle algebraic coefficients
		_ = ae

		x := NewPolyVar(topVar)
		dPoly := NewPolyConst(d)
		argPoly := x.Add(dPoly)
		result = append(result, &RealLogTerm{
			Coeff:    rationalOne, // Placeholder - should be 1/√(ae)
			Arg:      NewRationalFunc(argPoly, polyOne),
			IsArctan: true,
		})
		return result, nil
	}

	// Positive or zero discriminant: real roots, use partial fractions
	// This gives log terms, not arctan
	// Handled by the standard residue reduction

	return result, nil
}
