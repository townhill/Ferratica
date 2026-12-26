package polynomial

import (
	"fmt"
	"math/big"
)

const (
	nthPrimeMax = 100_000_000 // a few seconds
	// nthPrimeStep is the length of the intervals whose primes are counted.
	nthPrimeStep = 1 << 22

	hermiteMaxDegree = 2000
)

// NthPrimeString is the n-th prime: 2 for n = 1. The primes are counted by the segmented sieve of prime_pi, interval by interval.
func NthPrimeString(nExpr string) (string, error) {
	big1, err := parsePositiveIntBigExpr(nExpr, "nth_prime index")
	if err != nil {
		return "", err
	}
	if !big1.IsInt64() || big1.Int64() > nthPrimeMax {
		return "", declineCommand("nth_prime counts the primes one by one, up to n = %d", nthPrimeMax)
	}
	left := big1.Int64()
	for low := int64(0); ; low += nthPrimeStep {
		_, count := segmentedPrimesInRangeBounded(low, low+nthPrimeStep-1, 0)
		if count.Int64() < left {
			left -= count.Int64()
			continue
		}
		primes, _ := segmentedPrimesInRangeBounded(low, low+nthPrimeStep-1, int(left))
		return primes[left-1].String(), nil
	}
}

// HermiteHString is the Hermite polynomial H_n of the weight exp(-x^2), by the recurrence H_(n+1) = 2*x*H_n - 2*n*H_(n-1)
// (NIST Handbook 18.9.1 with Table 18.9.1) from H_0 = 1 and H_1 = 2*x.
func HermiteHString(degreeExpr string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: hermite_h(n[, x])")
	}
	variable := "x"
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	degree, err := parseNonNegativeIntBigExpr(degreeExpr, "Hermite degree")
	if err != nil {
		return "", err
	}
	if !degree.IsInt64() || degree.Int64() > hermiteMaxDegree {
		return "", declineCommand("hermite_h writes polynomials up to the degree %d", hermiteMaxDegree)
	}
	before, h := []*big.Int{}, []*big.Int{big.NewInt(1)}
	for n := int64(0); n < degree.Int64(); n++ {
		next := make([]*big.Int, len(h)+1)
		next[0] = new(big.Int)
		for i, c := range h {
			next[i+1] = new(big.Int).Lsh(c, 1)
		}
		for i, c := range before {
			next[i].Sub(next[i], new(big.Int).Mul(c, big.NewInt(2*n)))
		}
		before, h = h, next
	}
	coefficients := make([]*big.Rat, len(h))
	for i, c := range h {
		coefficients[i] = new(big.Rat).SetInt(c)
	}
	return formatRatPolynomial(coefficients, variable), nil
}
