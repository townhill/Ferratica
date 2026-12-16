package polynomial

import (
	"fmt"
	"math/big"
)

const (
	PolyGCDBivariateMethodSmallPrimes = "small_primes"
	PolyGCDBivariateMethodBigPrime    = "big_prime"
)

// PolyGCDBivariateModular factors the bivariate modular GCD entry point by method.
// Currently supported methods:
//   - small_primes: specialization/interpolation with small-primes univariate kernels.
func PolyGCDBivariateModular(a, b *PolyOverField, method string) (*PolyOverField, error) {
	switch method {
	case "", PolyGCDBivariateMethodSmallPrimes:
		return PolyGCDBivariateModularSmallPrimes(a, b)
	case PolyGCDBivariateMethodBigPrime:
		return PolyGCDBivariateModularBigPrime(a, b)
	default:
		return nil, fmt.Errorf("bivariate modular gcd: unknown method %q", method)
	}
}

// PolyGCDBivariateModularSmallPrimes computes gcd(a,b) for bivariate-style
// PolyOverField inputs by converting to PolyMV and using the modular small-primes
// specialization/interpolation path.
func PolyGCDBivariateModularSmallPrimes(a, b *PolyOverField) (*PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return nil, fmt.Errorf("bivariate modular gcd: invalid non-zero inputs required")
	}
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return nil, err
	}

	aMV, err := polyOverFieldToPolyMV(a)
	if err != nil {
		return nil, err
	}
	bMV, err := polyOverFieldToPolyMV(b)
	if err != nil {
		return nil, err
	}

	_, _, g, err := PolyMVExtendedGCDModularSmallPrimes(aMV, bMV, a.Var)
	if err != nil {
		return nil, err
	}
	g = normalizePolyOverFieldInput(g)
	if g == nil || g.IsZero() {
		return nil, fmt.Errorf("bivariate modular gcd: reconstructed gcd is zero")
	}

	// Normalize to monic in the main variable.
	invLC := rationalOne.Div(g.LeadingCoeff())
	g = normalizePolyOverFieldInput(g.Mul(NewPolyOverFieldConst(invLC)))

	if _, remA, err := PolyDivide(a, g); err != nil || !remA.IsZero() {
		return nil, fmt.Errorf("bivariate modular gcd: gcd does not divide first input exactly")
	}
	if _, remB, err := PolyDivide(b, g); err != nil || !remB.IsZero() {
		return nil, fmt.Errorf("bivariate modular gcd: gcd does not divide second input exactly")
	}
	return g, nil
}

func canUseBivariateModularGCD(a, b *PolyOverField) bool {
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return false
	}
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return false
	}
	aMV, err := polyOverFieldToPolyMV(a)
	if err != nil {
		return false
	}
	bMV, err := polyOverFieldToPolyMV(b)
	if err != nil {
		return false
	}
	vars := make(map[string]bool)
	collectPolyVariablesHelper(aMV, vars)
	collectPolyVariablesHelper(bMV, vars)
	if len(vars) <= 1 {
		return false
	}
	// Keep scope tight: exactly bivariate with the main variable present.
	if len(vars) > 2 {
		return false
	}
	return vars[a.Var]
}

// PolyGCDBivariateModularBigPrime computes a bivariate modular gcd using a
// single large prime kernel with interpolation and exact divisibility checks.
//
// If reconstruction fails verification, it falls back to the small-primes path.
func PolyGCDBivariateModularBigPrime(a, b *PolyOverField) (*PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return nil, fmt.Errorf("bivariate modular gcd (big-prime): invalid non-zero inputs required")
	}
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return nil, err
	}

	aMV, err := polyOverFieldToPolyMV(a)
	if err != nil {
		return PolyGCDBivariateModularSmallPrimes(a, b)
	}
	bMV, err := polyOverFieldToPolyMV(b)
	if err != nil {
		return PolyGCDBivariateModularSmallPrimes(a, b)
	}

	vars := make(map[string]bool)
	collectPolyVariablesHelper(aMV, vars)
	collectPolyVariablesHelper(bMV, vars)
	delete(vars, a.Var)
	if len(vars) != 1 {
		return PolyGCDBivariateModularSmallPrimes(a, b)
	}
	var secondaryVar string
	for v := range vars {
		secondaryVar = v
	}

	degBound := max(polyMVDegreeInVar(aMV, secondaryVar), polyMVDegreeInVar(bMV, secondaryVar))
	requiredSamples := max(3, degBound+2)
	maxProbe := requiredSamples * 8

	// Deterministic large-prime choice for reproducibility.
	p := nextProbablePrime(big.NewInt(1_000_003))

	samples := make([]modularEEASample, 0, requiredSamples)
	targetDeg := -1
	for probe := 0; probe < maxProbe && len(samples) < requiredSamples; probe++ {
		yVal := big.NewRat(int64(probe), 1)
		aEval, aErr := evaluatePolyMVAtVarAsPolyOverField(aMV, secondaryVar, yVal, a.Var)
		bEval, bErr := evaluatePolyMVAtVarAsPolyOverField(bMV, secondaryVar, yVal, a.Var)
		if aErr != nil || bErr != nil || aEval.IsZero() || bEval.IsZero() {
			continue
		}
		aInt, _, aConvErr := toIntPoly(aEval)
		bInt, _, bConvErr := toIntPoly(bEval)
		if aConvErr != nil || bConvErr != nil {
			continue
		}
		if new(big.Int).Mod(aInt.LeadingCoeff(), p).Sign() == 0 || new(big.Int).Mod(bInt.LeadingCoeff(), p).Sign() == 0 {
			continue
		}
		gMod, gErr := toModP(aInt, p).GCD(toModP(bInt, p))
		if gErr != nil || gMod == nil || gMod.IsZero() {
			continue
		}
		gEval := polyModPToPolyOverFieldBalanced(gMod.Monic(), a.Var, p)
		if targetDeg < 0 {
			targetDeg = gEval.Degree()
		}
		if gEval.Degree() != targetDeg {
			continue
		}
		samples = append(samples, modularEEASample{y: yVal, g: gEval})
	}

	if len(samples) < requiredSamples {
		return PolyGCDBivariateModularSmallPrimes(a, b)
	}

	gRec, recErr := reconstructPolyOverFieldInMainVar(samples, targetDeg, a.Var, secondaryVar, func(sm modularEEASample) *PolyOverField { return sm.g })
	if recErr != nil || gRec == nil || gRec.IsZero() {
		return PolyGCDBivariateModularSmallPrimes(a, b)
	}
	gRec = normalizePolyOverFieldInput(gRec)
	gRec = normalizePolyOverFieldInput(gRec.Mul(NewPolyOverFieldConst(rationalOne.Div(gRec.LeadingCoeff()))))

	if _, remA, divErr := PolyDivide(a, gRec); divErr != nil || !remA.IsZero() {
		return PolyGCDBivariateModularSmallPrimes(a, b)
	}
	if _, remB, divErr := PolyDivide(b, gRec); divErr != nil || !remB.IsZero() {
		return PolyGCDBivariateModularSmallPrimes(a, b)
	}
	return gRec, nil
}

func polyModPToPolyOverFieldBalanced(f *PolyModP, variable string, p *big.Int) *PolyOverField {
	if f == nil || f.IsZero() {
		return NewPolyOverFieldZero()
	}
	out := NewPolyOverFieldZero()
	for i, c := range f.Coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		bal := balancedResidue(c, p)
		r := NewRationalConst(new(big.Rat).SetInt(bal))
		if i == 0 {
			out = out.Add(NewPolyOverFieldConst(r))
		} else {
			out = out.Add(NewPolyOverFieldMonomial(variable, r, i))
		}
	}
	return normalizePolyOverFieldInput(out)
}

func nextProbablePrime(start *big.Int) *big.Int {
	if start == nil || start.Sign() <= 0 {
		start = big.NewInt(3)
	}
	n := new(big.Int).Set(start)
	if n.Bit(0) == 0 {
		n.Add(n, big.NewInt(1))
	}
	for {
		if n.ProbablyPrime(16) {
			return n
		}
		n.Add(n, big.NewInt(2))
	}
}
