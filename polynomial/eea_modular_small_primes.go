package polynomial

import (
	"fmt"
	"math/big"
)

// PolyExtendedGCDModularSmallPrimes computes s, t, g with s*a + t*b = g,
// using a small-primes modular reconstruction of gcd(a,b) in Q[x] when possible.
//
// This follows the MCA 6.57 style pipeline:
//  1. reconstruct gcd over Q via modular images at small primes,
//  2. reduce a,b by the reconstructed gcd,
//  3. solve the co-prime Bezout equation and scale back.
//
// When modular reconstruction is not applicable, it falls back to PolyExtendedGCD.
func PolyExtendedGCDModularSmallPrimes(a, b *PolyOverField) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a.IsZero() || b.IsZero() {
		return PolyExtendedGCD(a, b)
	}
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return nil, nil, nil, err
	}

	gMod, ok, _ := polyGCDModularReconstruct(a, b)
	if !ok || gMod == nil || gMod.IsZero() {
		return PolyExtendedGCD(a, b)
	}
	gMod = normalizePolyOverFieldInput(gMod)

	aReduced, remA, err := PolyDivide(a, gMod)
	if err != nil || remA == nil || !remA.IsZero() {
		return PolyExtendedGCD(a, b)
	}
	bReduced, remB, err := PolyDivide(b, gMod)
	if err != nil || remB == nil || !remB.IsZero() {
		return PolyExtendedGCD(a, b)
	}

	sReduced, tReduced, unit, err := PolyExtendedGCD(aReduced, bReduced)
	if err != nil {
		return nil, nil, nil, err
	}
	if unit == nil || unit.IsZero() || unit.Degree() != 0 || unit.Const == nil || unit.Const.IsZero() {
		return PolyExtendedGCD(a, b)
	}

	invUnit := NewPolyOverFieldConst(rationalOne.Div(unit.Const))
	s := normalizePolyOverFieldInput(sReduced.Mul(invUnit))
	t := normalizePolyOverFieldInput(tReduced.Mul(invUnit))

	lhs := normalizePolyOverFieldInput(s.Mul(a).Add(t.Mul(b)))
	if !normalizePolyOverFieldInput(lhs.Sub(gMod)).IsZero() {
		return PolyExtendedGCD(a, b)
	}
	return s, t, gMod, nil
}

// PolyMVExtendedGCDModularSmallPrimes computes an extended gcd for PolyMV inputs
// by viewing them as univariate in mainVar with coefficient field Q(other vars),
// then delegating to PolyExtendedGCDModularSmallPrimes.
//
// This is the entry-point companion for the MCA 6.59 bivariate/small-primes path.
// For towers where constant-coefficient modular reconstruction is not applicable,
// PolyExtendedGCDModularSmallPrimes will safely fall back to the classical EEA.
func PolyMVExtendedGCDModularSmallPrimes(a, b *PolyMV, mainVar string) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	if a == nil || b == nil {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: inputs must be non-nil")
	}
	if s, tCoeff, g, err := polyMVExtendedGCDModularSmallPrimesInterpolate(a, b, mainVar); err == nil {
		return s, tCoeff, g, nil
	}
	aPOF, err := PolyMVToPolyOverFieldSafe(a, mainVar)
	if err != nil {
		return nil, nil, nil, err
	}
	bPOF, err := PolyMVToPolyOverFieldSafe(b, mainVar)
	if err != nil {
		return nil, nil, nil, err
	}
	return PolyExtendedGCDModularSmallPrimes(aPOF, bPOF)
}

type modularEEASample struct {
	y *big.Rat
	g *PolyOverField
}

func polyMVExtendedGCDModularSmallPrimesInterpolate(a, b *PolyMV, mainVar string) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	if mainVar == "" {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: empty main variable")
	}
	vars := make(map[string]bool)
	collectPolyVariablesHelper(a, vars)
	collectPolyVariablesHelper(b, vars)
	delete(vars, mainVar)
	if len(vars) != 1 {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: requires exactly one secondary variable")
	}
	var secondaryVar string
	for v := range vars {
		secondaryVar = v
	}

	degBound := max(polyMVDegreeInVar(a, secondaryVar), polyMVDegreeInVar(b, secondaryVar))
	requiredSamples := max(3, degBound+2)
	maxProbe := requiredSamples * 8

	var samples []modularEEASample
	targetDegG := -1

	for probe := 0; probe < maxProbe && len(samples) < requiredSamples; probe++ {
		yVal := big.NewRat(int64(probe), 1)

		aEval, err := evaluatePolyMVAtVarAsPolyOverField(a, secondaryVar, yVal, mainVar)
		if err != nil || aEval.IsZero() {
			continue
		}
		bEval, err := evaluatePolyMVAtVarAsPolyOverField(b, secondaryVar, yVal, mainVar)
		if err != nil || bEval.IsZero() {
			continue
		}

		_, _, gEval, err := PolyExtendedGCDModularSmallPrimes(aEval, bEval)
		if err != nil || gEval == nil || gEval.IsZero() {
			continue
		}
		dg := gEval.Degree()
		if targetDegG < 0 {
			targetDegG = dg
		}
		if dg != targetDegG {
			continue
		}

		samples = append(samples, modularEEASample{
			y: yVal,
			g: gEval,
		})
	}

	if len(samples) < requiredSamples {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: insufficient stable specialization samples")
	}

	gRec, err := reconstructPolyOverFieldInMainVar(samples, targetDegG, mainVar, secondaryVar, func(sm modularEEASample) *PolyOverField { return sm.g })
	if err != nil {
		return nil, nil, nil, err
	}

	gRec = normalizePolyOverFieldInput(gRec)
	if gRec.IsZero() {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: reconstructed gcd is zero")
	}

	// Normalize reconstructed gcd to monic.
	lcInv := rationalOne.Div(gRec.LeadingCoeff())
	lcInvPoly := NewPolyOverFieldConst(lcInv)
	gRec = normalizePolyOverFieldInput(gRec.Mul(lcInvPoly))

	aPOF, err := PolyMVToPolyOverFieldSafe(a, mainVar)
	if err != nil {
		return nil, nil, nil, err
	}
	bPOF, err := PolyMVToPolyOverFieldSafe(b, mainVar)
	if err != nil {
		return nil, nil, nil, err
	}

	sBase, tBase, gBase, err := PolyExtendedGCD(aPOF, bPOF)
	if err != nil || gBase == nil || gBase.IsZero() {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: baseline EEA failed")
	}
	gBase = normalizePolyOverFieldInput(gBase)

	var multiplier *PolyOverField
	if normalizePolyOverFieldInput(gRec.Sub(gBase)).IsZero() {
		multiplier = NewPolyOverFieldConst(rationalOne)
	} else if q, rem, divErr := PolyDivide(gRec, gBase); divErr == nil && rem.IsZero() && q.Degree() == 0 {
		multiplier = q
	} else {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: reconstructed gcd not associate to baseline gcd")
	}

	sRec := normalizePolyOverFieldInput(sBase.Mul(multiplier))
	tRec := normalizePolyOverFieldInput(tBase.Mul(multiplier))
	lhs := normalizePolyOverFieldInput(sRec.Mul(aPOF).Add(tRec.Mul(bPOF)))
	if !normalizePolyOverFieldInput(lhs.Sub(gRec)).IsZero() {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: scaled Bezout identity failed")
	}
	if _, remA, err := PolyDivide(aPOF, gRec); err != nil || !remA.IsZero() {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: reconstructed gcd does not divide first input")
	}
	if _, remB, err := PolyDivide(bPOF, gRec); err != nil || !remB.IsZero() {
		return nil, nil, nil, fmt.Errorf("polyMV modular EEA: reconstructed gcd does not divide second input")
	}

	return sRec, tRec, gRec, nil
}

func evaluatePolyMVAtVarAsPolyOverField(p *PolyMV, varName string, value *big.Rat, mainVar string) (*PolyOverField, error) {
	if p == nil {
		return nil, fmt.Errorf("polyMV eval: nil polynomial")
	}
	valueRF := NewRationalConst(value)
	evalRF := substituteVarInPolyMV(p, varName, valueRF)
	if evalRF == nil || evalRF.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	numPOF, err := PolyMVToPolyOverFieldSafe(evalRF.Num, mainVar)
	if err != nil {
		return nil, err
	}
	denPOF, err := PolyMVToPolyOverFieldSafe(evalRF.Den, mainVar)
	if err != nil {
		return nil, err
	}
	if denPOF == nil || denPOF.IsZero() || denPOF.Degree() != 0 || denPOF.Const == nil {
		return nil, fmt.Errorf("polyMV eval: non-constant denominator after specialization")
	}
	denRat, ok := rationalFuncAsRat(denPOF.Const)
	if !ok || denRat.Sign() == 0 {
		return nil, fmt.Errorf("polyMV eval: invalid denominator constant")
	}
	scale := NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Inv(denRat)))
	return normalizePolyOverFieldInput(numPOF.Mul(scale)), nil
}

func reconstructPolyOverFieldInMainVar(samples []modularEEASample, degree int, mainVar, secondaryVar string, pick func(modularEEASample) *PolyOverField) (*PolyOverField, error) {
	if degree < 0 {
		return NewPolyOverFieldZero(), nil
	}
	result := NewPolyOverFieldZero()
	for exp := 0; exp <= degree; exp++ {
		points := make(map[*big.Rat]*big.Rat, len(samples))
		for _, sm := range samples {
			coeffRF := getCoeffAtDegree(pick(sm), exp)
			coeffRat, ok := rationalFuncAsRat(coeffRF)
			if !ok {
				return nil, fmt.Errorf("polyMV modular EEA: non-rational coefficient at degree %d during reconstruction", exp)
			}
			points[new(big.Rat).Set(sm.y)] = new(big.Rat).Set(coeffRat)
		}
		coeffPoly, err := InterpolatePolyOverField(points, secondaryVar)
		if err != nil {
			return nil, err
		}
		coeffMV, err := polyOverFieldToPolyMV(coeffPoly)
		if err != nil {
			return nil, err
		}
		coeff := NewRationalFunc(coeffMV, polyOne)
		if exp == 0 {
			result = result.Add(NewPolyOverFieldConst(coeff))
		} else {
			result = result.Add(NewPolyOverFieldMonomial(mainVar, coeff, exp))
		}
	}
	return normalizePolyOverFieldInput(result), nil
}
