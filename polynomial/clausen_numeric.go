package polynomial

import (
	"math"
	"sync"
)

// clausen2 evaluates the Clausen function
//
//	Cl_2(θ) = Σ_{n≥1} sin(nθ)/n² = −∫₀^θ log|2·sin(t/2)| dt
//
// which is the antiderivative special function the log-sine family integrates to
// (∫log(sin x)dx = −Cl_2(2x)/2 − x·log 2). The numeric evaluator needs it so the
// verification oracle can CONFIRM or REFUTE a Clausen primitive instead of abstaining on an
// unevaluable call (Ferratica-nt4u).
//
// Method: Cl_2 is odd and 2π-periodic, so the argument reduces to [0, π] via
// Cl_2(2π − φ) = −Cl_2(φ). On that range the Bernoulli/ζ expansion
//
//	Cl_2(θ) = θ − θ·log θ + Σ_{n≥1} |B_{2n}|·θ^(2n+1) / (2n·(2n+1)!)
//
// converges geometrically with ratio (θ/2π)² ≤ 1/4 (the coefficients are the ζ(2n) form,
// hence all positive). Cl_2(0) = Cl_2(π) = 0 exactly.
func clausen2(theta float64) float64 {
	if math.IsNaN(theta) || math.IsInf(theta, 0) {
		return math.NaN()
	}
	const twoPi = 2 * math.Pi
	t := math.Mod(theta, twoPi)
	if t < 0 {
		t += twoPi
	}
	sign := 1.0
	if t > math.Pi {
		t = twoPi - t
		sign = -1
	}
	if t == 0 || t == math.Pi {
		return 0
	}

	coeffs := clausen2Coeffs()
	sum := t - t*math.Log(t)
	tsq := t * t
	pow := t * tsq // θ^3
	for _, c := range coeffs {
		term := c * pow
		sum += term
		if math.Abs(term) <= 1e-18*math.Abs(sum) {
			break
		}
		pow *= tsq
	}
	return sign * sum
}

var (
	clausen2CoeffsOnce sync.Once
	clausen2CoeffsVal  []float64
)

// clausen2Coeffs returns c_n = |B_{2n}| / (2n·(2n+1)!) for n = 1, 2, ... — the coefficients
// of θ^(2n+1) in the expansion above. They are built from exact Bernoulli rationals once and
// cached; the series is truncated where the coefficients underflow the useful range.
func clausen2Coeffs() []float64 {
	clausen2CoeffsOnce.Do(func() {
		const maxTerms = 24
		coeffs := make([]float64, 0, maxTerms)
		factorial := 6.0 // (2n+1)! at n=1 is 3! = 6
		for n := 1; n <= maxTerms; n++ {
			if n > 1 {
				// advance (2n-1)! -> (2n+1)! by multiplying the two new factors
				factorial *= float64(2*n) * float64(2*n+1)
			}
			b, err := BernoulliNumber(2 * n)
			if err != nil || b == nil {
				break
			}
			bf, _ := b.Float64()
			bf = math.Abs(bf)
			c := bf / (float64(2*n) * factorial)
			if c == 0 || math.IsNaN(c) || math.IsInf(c, 0) {
				break
			}
			coeffs = append(coeffs, c)
		}
		clausen2CoeffsVal = coeffs
	})
	return clausen2CoeffsVal
}
