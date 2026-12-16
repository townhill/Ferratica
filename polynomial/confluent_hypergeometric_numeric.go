package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/cmplx"
	"strings"
)

const (
	slaterNumericTol        = 1e-14
	slaterNumericMaxTerms   = 4096
	slaterAsymptoticCutover = 30.0
	slaterIntegerTol        = 1e-10
)

func evalSlaterSpecialFloat64(call *ast.CallExpr, evalArg func(ast.Expr) (float64, error)) (float64, bool, error) {
	if call == nil || call.Callee == nil {
		return 0, false, nil
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch {
	case isHypergeometric1F1LikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		a, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		b, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		x, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := hypergeometric1F1RealFloat64(a, b, x)
		return v, true, err
	case isHypergeometricULikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		a, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		b, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		x, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := hypergeometricURealFloat64(a, b, x)
		return v, true, err
	case isWhittakerMLikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		k, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		m, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		x, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := whittakerMRealFloat64(k, m, x)
		return v, true, err
	case isWhittakerWLikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		k, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		m, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		x, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := whittakerWRealFloat64(k, m, x)
		return v, true, err
	case isLaguerreLikeName(name):
		if len(call.Args) != 2 && len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires 2 or 3 arguments", call.Callee.Name)
		}
		n, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		alpha := 0.0
		xArg := 1
		if len(call.Args) == 3 {
			alpha, err = evalArg(call.Args[1])
			if err != nil {
				return 0, true, err
			}
			xArg = 2
		}
		x, err := evalArg(call.Args[xArg])
		if err != nil {
			return 0, true, err
		}
		v, err := laguerreLRealFloat64(n, alpha, x)
		return v, true, err
	default:
		return 0, false, nil
	}
}

func evalSlaterSpecialComplex128(call *ast.CallExpr, evalArg func(ast.Expr) (complex128, error)) (complex128, bool, error) {
	if call == nil || call.Callee == nil {
		return 0, false, nil
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch {
	case isHypergeometric1F1LikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		a, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		b, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		z, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := hypergeometric1F1Complex128(a, b, z)
		return v, true, err
	case isHypergeometricULikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		a, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		b, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		z, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := hypergeometricUComplex128(a, b, z)
		return v, true, err
	case isWhittakerMLikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		k, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		m, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		z, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := whittakerMComplex128(k, m, z)
		return v, true, err
	case isWhittakerWLikeName(name):
		if len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires exactly 3 arguments", call.Callee.Name)
		}
		k, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		m, err := evalArg(call.Args[1])
		if err != nil {
			return 0, true, err
		}
		z, err := evalArg(call.Args[2])
		if err != nil {
			return 0, true, err
		}
		v, err := whittakerWComplex128(k, m, z)
		return v, true, err
	case isLaguerreLikeName(name):
		if len(call.Args) != 2 && len(call.Args) != 3 {
			return 0, true, fmt.Errorf("function %s requires 2 or 3 arguments", call.Callee.Name)
		}
		n, err := evalArg(call.Args[0])
		if err != nil {
			return 0, true, err
		}
		alpha := complex(0, 0)
		xArg := 1
		if len(call.Args) == 3 {
			alpha, err = evalArg(call.Args[1])
			if err != nil {
				return 0, true, err
			}
			xArg = 2
		}
		z, err := evalArg(call.Args[xArg])
		if err != nil {
			return 0, true, err
		}
		v, err := laguerreLComplex128(n, alpha, z)
		return v, true, err
	default:
		return 0, false, nil
	}
}

func hypergeometric1F1RealFloat64(a, b, x float64) (float64, error) {
	if nearlyEqualFloat64(a, 0) || nearlyEqualFloat64(x, 0) {
		return 1, nil
	}
	if nearlyEqualFloat64(a, b) {
		return math.Exp(x), nil
	}
	if isNonPositiveIntegerFloat64(a) {
		return hypergeometric1F1SeriesRealFloat64(a, b, x, slaterNumericTol, int(-math.Round(a))+4)
	}
	if isNonPositiveIntegerFloat64(b) {
		return 0, fmt.Errorf("Hypergeometric1F1 is singular for non-positive integer b outside terminating cases")
	}
	if x < -slaterAsymptoticCutover {
		v, err := hypergeometric1F1RealFloat64(b-a, b, -x)
		if err != nil {
			return 0, err
		}
		return math.Exp(x) * v, nil
	}
	if x > slaterAsymptoticCutover {
		return hypergeometric1F1AsymptoticRealFloat64(a, b, x)
	}
	return hypergeometric1F1SeriesRealFloat64(a, b, x, slaterNumericTol, slaterNumericMaxTerms)
}

func hypergeometric1F1Complex128(a, b, z complex128) (complex128, error) {
	if cmplx.Abs(a) <= slaterNumericTol || cmplx.Abs(z) <= slaterNumericTol {
		return 1, nil
	}
	if complexNearlyEqual(a, b) {
		return cmplx.Exp(z), nil
	}
	if isNonPositiveIntegerComplex128(a) {
		return hypergeometric1F1SeriesComplex128(a, b, z, slaterNumericTol, int(-math.Round(real(a)))+4)
	}
	if isNonPositiveIntegerComplex128(b) {
		return 0, fmt.Errorf("Hypergeometric1F1 is singular for non-positive integer b outside terminating cases")
	}
	if real(z) < -8 {
		v, err := hypergeometric1F1Complex128(b-a, b, -z)
		if err != nil {
			return 0, err
		}
		return cmplx.Exp(z) * v, nil
	}
	if shouldUseHypergeometric1F1ComplexAsymptotic(z) {
		return hypergeometric1F1AsymptoticComplex128(a, b, z)
	}
	return hypergeometric1F1SeriesComplex128(a, b, z, slaterNumericTol, slaterNumericMaxTerms)
}

func hypergeometric1F1SeriesRealFloat64(a, b, x, tol float64, maxTerms int) (float64, error) {
	sum := 1.0
	term := 1.0
	for n := 0; n < maxTerms; n++ {
		den := b + float64(n)
		if nearlyEqualFloat64(den, 0) {
			return 0, fmt.Errorf("Hypergeometric1F1 series hit singular denominator")
		}
		term *= (a + float64(n)) / den * x / float64(n+1)
		sum += term
		if math.IsNaN(sum) || math.IsInf(sum, 0) {
			return 0, fmt.Errorf("Hypergeometric1F1 series overflow")
		}
		if math.Abs(term) <= tol*math.Max(1, math.Abs(sum)) {
			return sum, nil
		}
	}
	return sum, fmt.Errorf("Hypergeometric1F1 series did not converge within %d terms", maxTerms)
}

func hypergeometric1F1SeriesComplex128(a, b, z complex128, tol float64, maxTerms int) (complex128, error) {
	sum := complex(1, 0)
	term := complex(1, 0)
	for n := 0; n < maxTerms; n++ {
		den := b + complex(float64(n), 0)
		if cmplx.Abs(den) <= tol*math.Max(1, cmplx.Abs(b)) {
			return 0, fmt.Errorf("Hypergeometric1F1 series hit singular denominator")
		}
		term *= (a + complex(float64(n), 0)) / den * z / complex(float64(n+1), 0)
		sum += term
		if math.IsNaN(real(sum)) || math.IsNaN(imag(sum)) || math.IsInf(real(sum), 0) || math.IsInf(imag(sum), 0) {
			return 0, fmt.Errorf("Hypergeometric1F1 series overflow")
		}
		if cmplx.Abs(term) <= tol*math.Max(1, cmplx.Abs(sum)) {
			return sum, nil
		}
	}
	return sum, fmt.Errorf("Hypergeometric1F1 series did not converge within %d terms", maxTerms)
}

func hypergeometric1F1AsymptoticRealFloat64(a, b, x float64) (float64, error) {
	lgB, signB := math.Lgamma(b)
	lgA, signA := math.Lgamma(a)
	if signA == 0 || signB == 0 {
		return 0, fmt.Errorf("Hypergeometric1F1 asymptotic gamma pole")
	}
	series, err := pochhammerAsymptoticSeriesFloat64(b-a, 1-a, x, false)
	if err != nil {
		return 0, err
	}
	logPref := lgB - lgA + x + (a-b)*math.Log(x)
	pref := math.Exp(logPref)
	if math.IsInf(pref, 0) || math.IsNaN(pref) {
		return 0, fmt.Errorf("Hypergeometric1F1 asymptotic overflow")
	}
	sign := 1.0
	if signA*signB < 0 {
		sign = -1
	}
	return sign * pref * series, nil
}

func hypergeometric1F1AsymptoticComplex128(a, b, z complex128) (complex128, error) {
	gammaB, err := gammaComplex128(b)
	if err != nil {
		return 0, err
	}
	gammaA, err := gammaComplex128(a)
	if err != nil {
		return 0, err
	}
	series, err := pochhammerAsymptoticSeriesComplex128(b-a, 1-a, z, false)
	if err != nil {
		return 0, err
	}
	pref := gammaB / gammaA * cmplx.Exp(z) * cmplx.Pow(z, a-b)
	value := pref * series
	if math.IsNaN(real(value)) || math.IsNaN(imag(value)) || math.IsInf(real(value), 0) || math.IsInf(imag(value), 0) {
		return 0, fmt.Errorf("Hypergeometric1F1 asymptotic overflow")
	}
	return value, nil
}

func hypergeometricURealFloat64(a, b, x float64) (float64, error) {
	if nearlyEqualFloat64(a, 0) {
		return 1, nil
	}
	if nearlyEqualFloat64(b, a+1) {
		if nearlyEqualFloat64(x, 0) {
			return 0, fmt.Errorf("HypergeometricU singular at z = 0")
		}
		if x < 0 {
			return 0, fmt.Errorf("HypergeometricU principal branch is cut on the non-positive real axis")
		}
		return positiveRealPowerFloat64(x, -a)
	}
	if nearlyEqualFloat64(x, 0) {
		return 0, fmt.Errorf("HypergeometricU singular at z = 0")
	}
	if x < 0 {
		return 0, fmt.Errorf("HypergeometricU principal branch is cut on the non-positive real axis")
	}
	if x > slaterAsymptoticCutover {
		return hypergeometricUAsymptoticRealFloat64(a, b, x)
	}
	sinpb := math.Sin(math.Pi * b)
	if math.Abs(sinpb) < 1e-8 {
		return 0, fmt.Errorf("HypergeometricU connection formula is ill-conditioned near integer b")
	}
	m1, err := hypergeometric1F1RealFloat64(a, b, x)
	if err != nil {
		return 0, err
	}
	m2, err := hypergeometric1F1RealFloat64(1+a-b, 2-b, x)
	if err != nil {
		return 0, err
	}
	g1, err := gammaRealFloat64(1 + a - b)
	if err != nil {
		return 0, err
	}
	gb, err := gammaRealFloat64(b)
	if err != nil {
		return 0, err
	}
	ga, err := gammaRealFloat64(a)
	if err != nil {
		return 0, err
	}
	g2, err := gammaRealFloat64(2 - b)
	if err != nil {
		return 0, err
	}
	xPow, err := positiveRealPowerFloat64(x, 1-b)
	if err != nil {
		return 0, err
	}
	pref := math.Pi / sinpb
	return pref * (m1/(g1*gb) - xPow*m2/(ga*g2)), nil
}

func hypergeometricUComplex128(a, b, z complex128) (complex128, error) {
	if cmplx.Abs(a) <= slaterNumericTol {
		return 1, nil
	}
	if complexNearlyEqual(b, a+1) {
		if cmplx.Abs(z) <= slaterNumericTol {
			return 0, fmt.Errorf("HypergeometricU singular at z = 0")
		}
		if complexOnNonPositiveRealAxis(z) {
			return 0, fmt.Errorf("HypergeometricU principal branch is cut on the non-positive real axis")
		}
		return cmplx.Pow(z, -a), nil
	}
	if complexOnNonPositiveRealAxis(z) {
		return 0, fmt.Errorf("HypergeometricU principal branch is cut on the non-positive real axis")
	}
	if shouldUseHypergeometric1F1ComplexAsymptotic(z) {
		return hypergeometricUAsymptoticComplex128(a, b, z)
	}
	sinpb := cmplx.Sin(complex(math.Pi, 0) * b)
	if cmplx.Abs(sinpb) < 1e-8 {
		return 0, fmt.Errorf("HypergeometricU connection formula is ill-conditioned near integer b")
	}
	m1, err := hypergeometric1F1Complex128(a, b, z)
	if err != nil {
		return 0, err
	}
	m2, err := hypergeometric1F1Complex128(1+a-b, 2-b, z)
	if err != nil {
		return 0, err
	}
	g1, err := gammaComplex128(1 + a - b)
	if err != nil {
		return 0, err
	}
	gb, err := gammaComplex128(b)
	if err != nil {
		return 0, err
	}
	ga, err := gammaComplex128(a)
	if err != nil {
		return 0, err
	}
	g2, err := gammaComplex128(2 - b)
	if err != nil {
		return 0, err
	}
	return complex(math.Pi, 0) / sinpb * (m1/(g1*gb) - cmplx.Pow(z, 1-b)*m2/(ga*g2)), nil
}

func hypergeometricUAsymptoticRealFloat64(a, b, x float64) (float64, error) {
	series, err := pochhammerAsymptoticSeriesFloat64(a, 1+a-b, x, true)
	if err != nil {
		return 0, err
	}
	pref, err := positiveRealPowerFloat64(x, -a)
	if err != nil {
		return 0, err
	}
	return pref * series, nil
}

func hypergeometricUAsymptoticComplex128(a, b, z complex128) (complex128, error) {
	if cmplx.Abs(z) <= slaterNumericTol {
		return 0, fmt.Errorf("HypergeometricU singular at z = 0")
	}
	if complexOnNonPositiveRealAxis(z) {
		return 0, fmt.Errorf("HypergeometricU principal branch is cut on the non-positive real axis")
	}
	series, err := pochhammerAsymptoticSeriesComplex128(a, 1+a-b, z, true)
	if err != nil {
		return 0, err
	}
	return cmplx.Pow(z, -a) * series, nil
}

func whittakerMRealFloat64(k, m, x float64) (float64, error) {
	if nearlyEqualFloat64(x, 0) {
		return 0, fmt.Errorf("WhittakerM singular at z = 0")
	}
	if x < 0 {
		return 0, fmt.Errorf("WhittakerM principal branch is cut on the non-positive real axis")
	}
	a := 0.5 + m - k
	b := 1 + 2*m
	mVal, err := hypergeometric1F1RealFloat64(a, b, x)
	if err != nil {
		return 0, err
	}
	xPow, err := positiveRealPowerFloat64(x, m+0.5)
	if err != nil {
		return 0, err
	}
	return math.Exp(-x/2) * xPow * mVal, nil
}

func whittakerMComplex128(k, m, z complex128) (complex128, error) {
	if cmplx.Abs(z) <= slaterNumericTol {
		return 0, fmt.Errorf("WhittakerM singular at z = 0")
	}
	if complexOnNonPositiveRealAxis(z) {
		return 0, fmt.Errorf("WhittakerM principal branch is cut on the non-positive real axis")
	}
	a := 0.5 + m - k
	b := 1 + 2*m
	mVal, err := hypergeometric1F1Complex128(a, b, z)
	if err != nil {
		return 0, err
	}
	return cmplx.Exp(-z/2) * cmplx.Pow(z, m+0.5) * mVal, nil
}

func whittakerWRealFloat64(k, m, x float64) (float64, error) {
	if nearlyEqualFloat64(x, 0) {
		return 0, fmt.Errorf("WhittakerW singular at z = 0")
	}
	if x < 0 {
		return 0, fmt.Errorf("WhittakerW principal branch is cut on the non-positive real axis")
	}
	a := 0.5 + m - k
	b := 1 + 2*m
	uVal, err := hypergeometricURealFloat64(a, b, x)
	if err != nil {
		return 0, err
	}
	xPow, err := positiveRealPowerFloat64(x, m+0.5)
	if err != nil {
		return 0, err
	}
	return math.Exp(-x/2) * xPow * uVal, nil
}

func whittakerWComplex128(k, m, z complex128) (complex128, error) {
	if cmplx.Abs(z) <= slaterNumericTol {
		return 0, fmt.Errorf("WhittakerW singular at z = 0")
	}
	if complexOnNonPositiveRealAxis(z) {
		return 0, fmt.Errorf("WhittakerW principal branch is cut on the non-positive real axis")
	}
	a := 0.5 + m - k
	b := 1 + 2*m
	uVal, err := hypergeometricUComplex128(a, b, z)
	if err != nil {
		return 0, err
	}
	return cmplx.Exp(-z/2) * cmplx.Pow(z, m+0.5) * uVal, nil
}

func laguerreLRealFloat64(n, alpha, x float64) (float64, error) {
	if !isNonNegativeIntegerFloat64(n) {
		return 0, fmt.Errorf("LaguerreL numeric evaluation requires a non-negative integer degree")
	}
	deg := int(math.Round(n))
	sum := 0.0
	for k := 0; k <= deg; k++ {
		binom, err := generalizedBinomialFloat64(float64(deg)+alpha, float64(deg-k))
		if err != nil {
			return 0, err
		}
		term := binom / math.Gamma(float64(k)+1)
		if k%2 == 1 {
			term = -term
		}
		term *= math.Pow(x, float64(k))
		sum += term
	}
	return sum, nil
}

func laguerreLComplex128(n, alpha, z complex128) (complex128, error) {
	if !isNonNegativeIntegerComplex128(n) {
		return 0, fmt.Errorf("LaguerreL numeric evaluation requires a non-negative integer degree")
	}
	deg := int(math.Round(real(n)))
	sum := complex(0, 0)
	for k := 0; k <= deg; k++ {
		binom, err := generalizedBinomialComplex128(complex(float64(deg), 0)+alpha, deg-k)
		if err != nil {
			return 0, err
		}
		term := binom / complex(math.Gamma(float64(k)+1), 0)
		if k%2 == 1 {
			term = -term
		}
		term *= cmplx.Pow(z, complex(float64(k), 0))
		sum += term
	}
	return sum, nil
}

func generalizedBinomialFloat64(a, k float64) (float64, error) {
	if !isNonNegativeIntegerFloat64(k) {
		return 0, fmt.Errorf("binomial index must be a non-negative integer")
	}
	kk := int(math.Round(k))
	if kk == 0 {
		return 1, nil
	}
	lg1, s1 := math.Lgamma(a + 1)
	lg2, s2 := math.Lgamma(k + 1)
	lg3, s3 := math.Lgamma(a - k + 1)
	if s1 == 0 || s2 == 0 || s3 == 0 {
		return 0, fmt.Errorf("generalized binomial gamma pole")
	}
	v := math.Exp(lg1 - lg2 - lg3)
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, fmt.Errorf("generalized binomial overflow")
	}
	sign := 1.0
	if s1*s2*s3 < 0 {
		sign = -1
	}
	return sign * v, nil
}

func generalizedBinomialComplex128(a complex128, k int) (complex128, error) {
	if k < 0 {
		return 0, fmt.Errorf("binomial index must be a non-negative integer")
	}
	if k == 0 {
		return 1, nil
	}
	g1, err := gammaComplex128(a + 1)
	if err != nil {
		return 0, err
	}
	g2, err := gammaComplex128(complex(float64(k)+1, 0))
	if err != nil {
		return 0, err
	}
	g3, err := gammaComplex128(a - complex(float64(k), 0) + 1)
	if err != nil {
		return 0, err
	}
	return g1 / (g2 * g3), nil
}

func pochhammerAsymptoticSeriesFloat64(a, c, x float64, alternating bool) (float64, error) {
	sum := 1.0
	term := 1.0
	for n := 0; n < 16; n++ {
		factor := (a + float64(n)) * (c + float64(n)) / (float64(n+1) * x)
		if alternating {
			factor = -factor
		}
		term *= factor
		sum += term
		if math.IsNaN(sum) || math.IsInf(sum, 0) {
			return 0, fmt.Errorf("asymptotic series overflow")
		}
		if math.Abs(term) <= slaterNumericTol*math.Max(1, math.Abs(sum)) {
			return sum, nil
		}
	}
	return sum, nil
}

func pochhammerAsymptoticSeriesComplex128(a, c, z complex128, alternating bool) (complex128, error) {
	sum := complex(1, 0)
	term := complex(1, 0)
	for n := 0; n < 16; n++ {
		factor := (a + complex(float64(n), 0)) * (c + complex(float64(n), 0)) / (complex(float64(n+1), 0) * z)
		if alternating {
			factor = -factor
		}
		term *= factor
		sum += term
		if math.IsNaN(real(sum)) || math.IsNaN(imag(sum)) || math.IsInf(real(sum), 0) || math.IsInf(imag(sum), 0) {
			return 0, fmt.Errorf("asymptotic series overflow")
		}
		if cmplx.Abs(term) <= slaterNumericTol*math.Max(1, cmplx.Abs(sum)) {
			return sum, nil
		}
	}
	return sum, nil
}

func gammaRealFloat64(x float64) (float64, error) {
	lg, sign := math.Lgamma(x)
	if sign == 0 {
		return 0, fmt.Errorf("gamma pole at %g", x)
	}
	v := math.Exp(lg)
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, fmt.Errorf("gamma overflow at %g", x)
	}
	if sign < 0 {
		v = -v
	}
	return v, nil
}

func gammaComplex128(z complex128) (complex128, error) {
	if isNonPositiveIntegerComplex128(z) {
		return 0, fmt.Errorf("gamma pole at %v", z)
	}
	if real(z) < 0.5 {
		reflected, err := gammaComplex128(1 - z)
		if err != nil {
			return 0, err
		}
		den := cmplx.Sin(complex(math.Pi, 0)*z) * reflected
		if cmplx.Abs(den) <= slaterNumericTol {
			return 0, fmt.Errorf("gamma reflection singularity")
		}
		return complex(math.Pi, 0) / den, nil
	}

	const lanczosG = 7
	coeffs := [...]complex128{
		0.99999999999980993,
		676.5203681218851,
		-1259.1392167224028,
		771.32342877765313,
		-176.61502916214059,
		12.507343278686905,
		-0.13857109526572012,
		9.9843695780195716e-6,
		1.5056327351493116e-7,
	}

	zm1 := z - 1
	x := coeffs[0]
	for i := 1; i < len(coeffs); i++ {
		x += coeffs[i] / (zm1 + complex(float64(i), 0))
	}
	t := zm1 + complex(lanczosG+0.5, 0)
	value := complex(math.Sqrt(2*math.Pi), 0) * cmplx.Pow(t, zm1+0.5) * cmplx.Exp(-t) * x
	if math.IsNaN(real(value)) || math.IsNaN(imag(value)) || math.IsInf(real(value), 0) || math.IsInf(imag(value), 0) {
		return 0, fmt.Errorf("gamma overflow at %v", z)
	}
	return value, nil
}

func positiveRealPowerFloat64(x, p float64) (float64, error) {
	if x < 0 {
		return 0, fmt.Errorf("real branch power undefined for negative base")
	}
	if x == 0 {
		switch {
		case p > 0:
			return 0, nil
		case nearlyEqualFloat64(p, 0):
			return 1, nil
		default:
			return 0, fmt.Errorf("power singular at zero")
		}
	}
	v := math.Exp(p * math.Log(x))
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, fmt.Errorf("power overflow")
	}
	return v, nil
}

func nearlyEqualFloat64(a, b float64) bool {
	scale := math.Max(1, math.Max(math.Abs(a), math.Abs(b)))
	return math.Abs(a-b) <= slaterIntegerTol*scale
}

func complexNearlyEqual(a, b complex128) bool {
	scale := math.Max(1, math.Max(cmplx.Abs(a), cmplx.Abs(b)))
	return cmplx.Abs(a-b) <= slaterIntegerTol*scale
}

func isIntegerComplex128(z complex128) bool {
	return math.Abs(imag(z)) <= slaterIntegerTol && nearlyEqualFloat64(real(z), math.Round(real(z)))
}

func isNonPositiveIntegerComplex128(z complex128) bool {
	return isIntegerComplex128(z) && math.Round(real(z)) <= 0
}

func shouldUseHypergeometric1F1ComplexAsymptotic(z complex128) bool {
	if cmplx.Abs(z) <= slaterAsymptoticCutover {
		return false
	}
	arg := cmplx.Phase(z)
	return math.Abs(arg) < (math.Pi/2 - 0.3)
}

func isIntegerFloat64(x float64) bool {
	return nearlyEqualFloat64(x, math.Round(x))
}

func isNonPositiveIntegerFloat64(x float64) bool {
	return isIntegerFloat64(x) && math.Round(x) <= 0
}

func isNonNegativeIntegerFloat64(x float64) bool {
	return isIntegerFloat64(x) && math.Round(x) >= 0
}

func isNonNegativeIntegerComplex128(z complex128) bool {
	return isIntegerComplex128(z) && math.Round(real(z)) >= 0
}

func complexOnNonPositiveRealAxis(z complex128) bool {
	return math.Abs(imag(z)) <= slaterIntegerTol && real(z) <= 0
}
