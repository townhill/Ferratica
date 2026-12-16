package polynomial

// Complex128 values of the polylogarithm Li_n(z) for integer orders n >= 3, for cdEval
// (complex_ad_verifier.go). Orders 0, 1 and 2 are in special_function_dilog_elliptic.go; with this
// file an answer in polylog(3, z), polylog(4, z), ... can be certified by complex AD instead of only
// declined (RUBI batch 22: the ladder int log(x)^p/(x-b) dx reaches Li_(p+1)).
//
// NIST Handbook 25.12(ii): Li_s(z) = sum_{k>=1} z^k/k^s for |z| < 1 (25.12.10), continued to the
// principal branch on C \ [1, +inf), and z*D Li_s(z) = Li_(s-1)(z). Three regions:
//
//	|z| <= 1/2      the defining series (25.12.10);
//	|z| >= 2        inversion, valid for z outside (0, 1]:
//	                  Li_n(z) + (-1)^n Li_n(1/z) = -(2 pi i)^n/n! * B_n(1/2 + ln(-z)/(2 pi i)),
//	                the order-n form of 25.12.4 (n = 2 gives -pi^2/6 - ln(-z)^2/2, as cmplxDilog uses);
//	otherwise       the expansion about z = 1 in mu = ln z, |mu| < 2 pi:
//	                  Li_n(e^mu) = sum_{k>=0, k != n-1} zeta(n-k) mu^k/k!
//	                             + mu^(n-1)/(n-1)! * (H_(n-1) - ln(-mu)),
//	                the integer-order limit of 25.12.12. In the annulus |mu| <= |ln 2 + i pi| < 3.22,
//	                so the terms fall at least like 0.52^k.
//
// The cut. With principal logarithms the mu-expansion is analytic on the annulus minus [1, +inf): for
// |z| < 1 it is the series; for |z| > 1 the strip 0 < Im mu <= pi is the upper half plane and
// -pi < Im mu < 0 the lower one. ON the cut both formulas take the limit from BELOW (Im z -> 0-), the
// convention of cmplxDilog and of the repo's other [1, +inf) cuts (inverse_function_cuts.go): z = x - i0
// gives -z = -x + i0 and -mu = -ln x + i0, so both logarithms get the argument +pi.
//
// The zeta values: zeta(0) = -1/2, zeta(-2j) = 0, zeta(1-2j) = -B_(2j)/(2j) (25.6.2-25.6.4), and for
// s >= 2 the Euler-Maclaurin sum (25.2.9) with N = 12 and eight Bernoulli terms, whose remainder is
// below 1e-18 relative. Bernoulli numbers come from the exact recurrence over big.Rat.

import (
	"math"
	"math/big"
	"math/cmplx"
	"sync"
)

const (
	polylogMaxOrder          = 40
	polylogBernoulliCount    = 80 // B_0 .. B_79
	polylogSeriesRadius      = 0.5
	polylogInversionRadius   = 2.0
	polylogRelativeTolerance = 1e-17
	polylogMaxTerms          = 400
	polylogZetaCutoff        = 12
	polylogZetaBernoulliRows = 8
)

var (
	polylogTablesOnce sync.Once
	polylogBernoulli  []float64 // B_k, with B_1 = -1/2
	polylogZeta       []float64 // zeta(s) for s = 2 .. polylogMaxOrder, at index s
)

// polylogBuildTables fills the Bernoulli numbers and the zeta values at the integers >= 2.
func polylogBuildTables() {
	exact := make([]*big.Rat, polylogBernoulliCount)
	polylogBernoulli = make([]float64, polylogBernoulliCount)
	for m := 0; m < polylogBernoulliCount; m++ {
		// sum_{k=0..m} C(m+1, k) B_k = 0 for m >= 1, B_0 = 1.
		b := new(big.Rat)
		if m == 0 {
			b.SetInt64(1)
		} else {
			sum := new(big.Rat)
			for k := 0; k < m; k++ {
				c := new(big.Rat).SetInt(new(big.Int).Binomial(int64(m+1), int64(k)))
				sum.Add(sum, c.Mul(c, exact[k]))
			}
			b.Quo(sum.Neg(sum), big.NewRat(int64(m+1), 1))
		}
		exact[m] = b
		polylogBernoulli[m], _ = b.Float64()
	}
	polylogZeta = make([]float64, polylogMaxOrder+1)
	n := float64(polylogZetaCutoff)
	for s := 2; s <= polylogMaxOrder; s++ {
		sf := float64(s)
		sum := 0.0
		for k := polylogZetaCutoff - 1; k >= 1; k-- {
			sum += math.Pow(float64(k), -sf)
		}
		sum += math.Pow(n, 1-sf)/(sf-1) + math.Pow(n, -sf)/2
		// B_(2j)/(2j)! * s(s+1)...(s+2j-2) * N^(-s-2j+1)
		rising := sf                // s(s+1)...(s+2j-2), here at j = 1
		factorial := 2.0            // (2j)!
		power := math.Pow(n, -sf-1) // N^(-s-2j+1)
		for j := 1; j <= polylogZetaBernoulliRows; j++ {
			sum += polylogBernoulli[2*j] / factorial * rising * power
			rising *= (sf + float64(2*j-1)) * (sf + float64(2*j))
			factorial *= float64(2*j+1) * float64(2*j+2)
			power /= n * n
		}
		polylogZeta[s] = sum
	}
}

// polylogZetaAt returns zeta(s) for an integer s <= polylogMaxOrder, s != 1.
func polylogZetaAt(s int) (float64, bool) {
	switch {
	case s >= 2 && s <= polylogMaxOrder:
		return polylogZeta[s], true
	case s == 0:
		return -0.5, true
	case s < 0 && (-s)%2 == 0:
		return 0, true
	case s < 0 && 1-s < polylogBernoulliCount:
		return -polylogBernoulli[1-s] / float64(1-s), true
	}
	return 0, false
}

// polylogPowerSeries sums z^k/k^n; the caller keeps |z| <= polylogSeriesRadius.
func polylogPowerSeries(n int, z complex128) complex128 {
	sum := complex(0, 0)
	power := complex(1, 0)
	for k := 1; k <= polylogMaxTerms; k++ {
		power *= z
		term := power / complex(math.Pow(float64(k), float64(n)), 0)
		sum += term
		if cmplx.Abs(term) <= polylogRelativeTolerance*cmplx.Abs(sum) {
			break
		}
	}
	return sum
}

// polylogBernoulliPolynomial returns B_n(x) = sum_k C(n, k) B_k x^(n-k).
func polylogBernoulliPolynomial(n int, x complex128) complex128 {
	sum := complex(0, 0)
	binomial := 1.0
	for k := 0; k <= n; k++ {
		sum += complex(binomial*polylogBernoulli[k], 0) * cmplx.Pow(x, complex(float64(n-k), 0))
		binomial = binomial * float64(n-k) / float64(k+1)
	}
	return sum
}

// polylogNearOne sums the expansion in mu = ln z; ok is false when it did not converge.
func polylogNearOne(n int, z complex128) (complex128, bool) {
	mu := cmplx.Log(z)
	if imag(z) == 0 && real(z) > 0 {
		mu = complex(math.Log(real(z)), 0)
	}
	if mu == 0 {
		return complex(polylogZeta[n], 0), true
	}
	sum := complex(0, 0)
	power := complex(1, 0) // mu^k/k!
	harmonic := 0.0
	small := 0
	for k := 0; k <= polylogMaxTerms; k++ {
		if k > 0 {
			power *= mu / complex(float64(k), 0)
			if k <= n-1 {
				harmonic += 1 / float64(k)
			}
		}
		var term complex128
		if k == n-1 {
			// -mu = -ln x + i0 on the cut: the argument of ln(-mu) is +pi there.
			term = power * (complex(harmonic, 0) - cmplx.Log(cmplxPlusZeroImag(-mu)))
		} else {
			zeta, ok := polylogZetaAt(n - k)
			if !ok {
				return 0, false
			}
			term = complex(zeta, 0) * power
		}
		sum += term
		// zeta(n-k) vanishes at every other negative argument, so only nonzero terms are judged, and
		// three small ones in a row end the sum.
		if k >= n && term != 0 {
			if cmplx.Abs(term) <= polylogRelativeTolerance*cmplx.Abs(sum) {
				small++
				if small >= 3 {
					return sum, true
				}
			} else {
				small = 0
			}
		}
	}
	return 0, false
}

// cmplxPolyLog returns the principal Li_n(z) for an integer order 2 <= n <= polylogMaxOrder; on the
// cut [1, +inf) it is the limit from below. ok is false outside the evaluator's range.
func cmplxPolyLog(n int, z complex128) (complex128, bool) {
	if cmplx.IsNaN(z) || cmplx.IsInf(z) || n < 2 || n > polylogMaxOrder {
		return 0, false
	}
	if n == 2 {
		v := cmplxDilog(z)
		return v, !cmplx.IsNaN(v) && !cmplx.IsInf(v)
	}
	polylogTablesOnce.Do(polylogBuildTables)
	if z == 0 {
		return 0, true
	}
	r := cmplx.Abs(z)
	switch {
	case r <= polylogSeriesRadius:
		return polylogPowerSeries(n, z), true
	case r >= polylogInversionRadius:
		// ln(-z) with arg in (-pi, pi]; for real z > 1 it is ln z + i pi, the limit from below.
		l := cmplx.Log(cmplxPlusZeroImag(-z))
		if imag(z) == 0 && real(z) > 0 {
			l = complex(math.Log(real(z)), math.Pi)
		}
		twoPiI := complex(0, 2*math.Pi)
		factorial := 1.0
		for k := 2; k <= n; k++ {
			factorial *= float64(k)
		}
		bernoulli := polylogBernoulliPolynomial(n, 0.5+l/twoPiI)
		inverse := polylogPowerSeries(n, 1/z)
		if n%2 != 0 {
			inverse = -inverse
		}
		return -cmplx.Pow(twoPiI, complex(float64(n), 0))/complex(factorial, 0)*bernoulli - inverse, true
	}
	return polylogNearOne(n, z)
}

// cdPolyLogOf lifts Li_n, n >= 3, to dual numbers: z*D Li_n(z) = Li_(n-1)(z).
func cdPolyLogOf(n int, u cdual) (cdual, error) {
	z := u.v
	val, ok := cmplxPolyLog(n, z)
	if !ok || cmplx.IsNaN(val) || cmplx.IsInf(val) {
		return cdual{}, cdUndefined{"polylogarithm outside the evaluator's range"}
	}
	var slope complex128
	if cmplx.Abs(z) < dilogSmallArgument {
		// Li_(n-1)(z)/z = 1 + z/2^(n-1) + z^2/3^(n-1) + ...
		m := float64(n - 1)
		slope = 1 + z*(complex(math.Pow(2, -m), 0)+z*(complex(math.Pow(3, -m), 0)+z*complex(math.Pow(4, -m), 0)))
	} else {
		lower, okLower := cmplxPolyLog(n-1, z)
		if !okLower || cmplx.IsNaN(lower) || cmplx.IsInf(lower) {
			return cdual{}, cdUndefined{"polylogarithm derivative outside the evaluator's range"}
		}
		slope = lower / z
	}
	return cdual{val, slope * u.d}, nil
}
