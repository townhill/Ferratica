package polynomial

// Complex128 values of Li_s(z) for the orders special_function_polylog_n.go does not cover: negative
// integers and real non-integers (RUBI 8.8, batch 26: polylog(n, a*x)/x -> polylog(n+1, a*x) with a
// symbolic order, which the certificate samples at non-integer reals).
//
// NIST Handbook 25.12(ii):
//
//	Li_s(z) = sum_{k>=1} z^k/k^s, |z| < 1                                             (25.12.10)
//	Li_s(e^mu) = Gamma(1-s)*(-mu)^(s-1) + sum_{k>=0} zeta(s-k)*mu^k/k!, |mu| < 2 pi,
//	             s not a positive integer                                             (25.12.12)
//	z*d/dz Li_s(z) = Li_(s-1)(z)                         (25.12.10 differentiated termwise)
//
// Negative integer orders are rational: Li_(-k)(z) = z*A_k(z)/(1-z)^(k+1) (builder_polylog.go).
//
// The branch. With mu = Log z and the principal power, 25.12.12 is the principal Li_s on C \ [1, +inf):
// the sum is entire in mu, and (-mu)^(s-1) is cut exactly where mu > 0, that is z > 1. z < 0 is reached
// at mu = ln|z| +- i*pi from both half planes with the same value, since the cut plane is simply
// connected. ON the cut the principal Log gives -mu = -ln z + i0 the argument +pi, the limit from BELOW,
// the convention of cmplxPolyLog and cmplxDilog.
//
// Range. |z| <= 1/2 uses the series, otherwise 25.12.12 for |mu| <= polylogRealOrderMuRadius, where its
// terms fall at least like (4.5/(2 pi))^k = 0.72^k. Beyond that (|z| above about 25 on the negative axis,
// 90 on the positive one) and within 1e-6 of an integer order, where 25.12.12 cancels a pole of Gamma
// against one of zeta, the value is reported as outside the evaluator's range: an excluded sample, never
// a guess.
//
// zeta at a real argument: Euler-Maclaurin (25.2.9) for sigma >= 0, the reflection formula (25.4.1)
// zeta(sigma) = 2^sigma pi^(sigma-1) sin(pi sigma/2) Gamma(1-sigma) zeta(1-sigma) below.

import (
	"math"
	"math/big"
	"math/cmplx"

	"ferratica/ast"
)

const (
	polylogRealOrderMuRadius   = 4.5
	polylogRealOrderIntegerGap = 1e-6
	polylogRealOrderMaxAbs     = 60.0
)

// polylogRealZetaTimes returns zeta(sigma)*scale for real sigma != 1, with the magnitude of scale given by
// its logarithm (so that Gamma(1-sigma)/k! does not overflow): the result is zeta(sigma)*exp(logScale).
func polylogRealZetaTimes(sigma, logScale float64) float64 {
	if sigma >= 0 {
		return polylogRealZetaEulerMaclaurin(sigma) * math.Exp(logScale)
	}
	lg, _ := math.Lgamma(1 - sigma)
	magnitude := math.Exp(sigma*math.Ln2 + (sigma-1)*math.Log(math.Pi) + lg + logScale)
	return magnitude * math.Sin(math.Pi*sigma/2) * polylogRealZetaEulerMaclaurin(1-sigma)
}

// polylogRealZetaEulerMaclaurin is 25.2.9 with N = 12 and eight Bernoulli terms, for sigma >= 0, sigma != 1.
func polylogRealZetaEulerMaclaurin(sigma float64) float64 {
	polylogTablesOnce.Do(polylogBuildTables)
	n := float64(polylogZetaCutoff)
	sum := 0.0
	for k := polylogZetaCutoff - 1; k >= 1; k-- {
		sum += math.Pow(float64(k), -sigma)
	}
	sum += math.Pow(n, 1-sigma)/(sigma-1) + math.Pow(n, -sigma)/2
	rising := sigma
	factorial := 2.0
	power := math.Pow(n, -sigma-1)
	for j := 1; j <= polylogZetaBernoulliRows; j++ {
		sum += polylogBernoulli[2*j] / factorial * rising * power
		rising *= (sigma + float64(2*j-1)) * (sigma + float64(2*j))
		factorial *= float64(2*j+1) * float64(2*j+2)
		power /= n * n
	}
	return sum
}

func polylogRealPowerSeries(s float64, z complex128) complex128 {
	sum := complex(0, 0)
	power := complex(1, 0)
	for k := 1; k <= polylogMaxTerms; k++ {
		power *= z
		term := power * complex(math.Pow(float64(k), -s), 0)
		sum += term
		if k > 8 && cmplx.Abs(term) <= polylogRelativeTolerance*cmplx.Abs(sum) {
			break
		}
	}
	return sum
}

// polylogRealNearOne sums 25.12.12; ok is false when it did not converge.
func polylogRealNearOne(s float64, z complex128) (complex128, bool) {
	mu := cmplx.Log(z)
	if imag(z) == 0 && real(z) > 0 {
		mu = complex(math.Log(real(z)), 0)
	}
	if mu == 0 || cmplx.Abs(mu) > polylogRealOrderMuRadius {
		return 0, false
	}
	sum := complex(math.Gamma(1-s), 0) * cmplx.Pow(cmplxPlusZeroImag(-mu), complex(s-1, 0))
	logAbsMu := math.Log(cmplx.Abs(mu))
	unit := mu / complex(cmplx.Abs(mu), 0)
	phase := complex(1, 0) // (mu/|mu|)^k
	small := 0
	for k := 0; k <= polylogMaxTerms; k++ {
		if k > 0 {
			phase *= unit
		}
		lgFactorial, _ := math.Lgamma(float64(k + 1))
		term := phase * complex(polylogRealZetaTimes(s-float64(k), float64(k)*logAbsMu-lgFactorial), 0)
		sum += term
		if cmplx.IsNaN(sum) || cmplx.IsInf(sum) {
			return 0, false
		}
		if k > 4 && cmplx.Abs(term) <= polylogRelativeTolerance*cmplx.Abs(sum) {
			small++
			if small >= 3 {
				return sum, true
			}
		} else {
			small = 0
		}
	}
	return 0, false
}

// polylogNegativeInteger evaluates Li_(-k)(z) = z*A_k(z)/(1-z)^(k+1), k >= 0.
func polylogNegativeInteger(k int, z complex128) (complex128, bool) {
	if z == 1 || k > polylogMaxOrder {
		return 0, false
	}
	coefs := plgEulerianNumerator(k)
	num := complex(0, 0)
	for i := len(coefs) - 1; i >= 0; i-- {
		c, _ := new(big.Float).SetInt(coefs[i]).Float64()
		num = num*z + complex(c, 0)
	}
	return z * num / cmplx.Pow(1-z, complex(float64(k+1), 0)), true
}

// cmplxPolyLogRealOrder returns the principal Li_s(z) for a real order s; on the cut [1, +inf) it is the
// limit from below. ok is false outside the evaluator's range (see the file comment).
func cmplxPolyLogRealOrder(s float64, z complex128) (complex128, bool) {
	if cmplx.IsNaN(z) || cmplx.IsInf(z) || math.IsNaN(s) || math.Abs(s) > polylogRealOrderMaxAbs {
		return 0, false
	}
	if nearest := math.Round(s); math.Abs(s-nearest) <= 1e-12 {
		n := int(nearest)
		switch {
		case n >= 2:
			return cmplxPolyLog(n, z)
		case n == 1:
			if z == 1 {
				return 0, false
			}
			return -dilogLogOneMinus(z), true
		}
		return polylogNegativeInteger(-n, z)
	} else if math.Abs(s-nearest) < polylogRealOrderIntegerGap {
		return 0, false
	}
	if z == 0 {
		return 0, true
	}
	if cmplx.Abs(z) <= polylogSeriesRadius {
		return polylogRealPowerSeries(s, z), true
	}
	return polylogRealNearOne(s, z)
}

// polylogSmallArgumentSlope sums Li_m(z)/z = sum_{k>=1} z^(k-1)/k^m for |z| < dilogSmallArgument until
// the terms are below the rounding error of the sum. For a negative order the terms k^|m| |z|^(k-1) first
// GROW, up to k near |m|/ln(1/|z|), so the sum stops only past that peak: a fixed truncation is wrong
// there (m = -40, z = 9e-5: four terms give 9.8e11 for 1.66e12).
func polylogSmallArgumentSlope(m float64, z complex128) complex128 {
	r := cmplx.Abs(z)
	if r == 0 {
		return 1
	}
	peak := 1.0
	if m < 0 {
		peak = -m/math.Log(1/r) + 1
	}
	sum := complex(1, 0)
	power := complex(1, 0)
	for k := 2; k <= polylogSmallArgumentMaxTerms; k++ {
		power *= z
		term := power * complex(math.Pow(float64(k), -m), 0)
		sum += term
		if float64(k) > peak && cmplx.Abs(term) <= 1e-17*cmplx.Abs(sum) {
			break
		}
	}
	return sum
}

// polylogSmallArgumentMaxTerms bounds the sum above: for |m| <= polylogRealOrderMaxAbs and
// |z| < dilogSmallArgument the terms fall below 1e-17 of the sum within a few dozen terms.
const polylogSmallArgumentMaxTerms = 400

// cdPolyLogRealOrderOf lifts Li_s to dual numbers: z*D Li_s(z) = Li_(s-1)(z).
func cdPolyLogRealOrderOf(s float64, u cdual) (cdual, error) {
	z := u.v
	val, ok := cmplxPolyLogRealOrder(s, z)
	if !ok || cmplx.IsNaN(val) || cmplx.IsInf(val) {
		return cdual{}, cdUndefined{"polylogarithm outside the evaluator's range"}
	}
	var slope complex128
	if cmplx.Abs(z) < dilogSmallArgument {
		slope = polylogSmallArgumentSlope(s-1, z)
	} else {
		lower, okLower := cmplxPolyLogRealOrder(s-1, z)
		if !okLower || cmplx.IsNaN(lower) || cmplx.IsInf(lower) {
			return cdual{}, cdUndefined{"polylogarithm derivative outside the evaluator's range"}
		}
		slope = lower / z
	}
	return cdual{val, slope * u.d}, nil
}

// cdEvalPolyLogGeneralOrder evaluates polylog(s, u) for the orders cdEvalPolyLog does not: handled is
// false for the integer orders 0 .. polylogMaxOrder, which stay with that function.
func cdEvalPolyLogGeneralOrder(n *ast.CallExpr, variable string, env map[string]complex128) (out cdual, handled bool, err error) {
	s, errOrder := cdConstantRealOrder(n.Args[0], variable, env)
	if errOrder != nil {
		return cdual{}, true, errOrder
	}
	if nearest := math.Round(s); math.Abs(s-nearest) <= 1e-12 && nearest >= 0 && nearest <= polylogMaxOrder {
		return cdual{}, false, nil
	}
	u, errArg := cdEval(n.Args[1], variable, env)
	if errArg != nil {
		return cdual{}, true, errArg
	}
	out, err = cdPolyLogRealOrderOf(s, u)
	return out, true, err
}
