package polynomial

import (
	"fmt"
	"math"
	"math/big"
)

// PrimesUptoString returns the exact primes up to and including n.
func PrimesUptoString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "primes_upto bound")
	if err != nil {
		return "", err
	}
	if !n.IsInt64() {
		return "", fmt.Errorf("primes_upto bound is too large")
	}
	primes, count := segmentedPrimesInRangeBounded(2, n.Int64(), maxEnumeratedResidues)
	if !shouldEnumerateResidueList(count) {
		return fmt.Sprintf("prime list omitted (count=%s exceeds %d; use a smaller bound)", count.String(), maxEnumeratedResidues), nil
	}
	return formatBigIntSlice(primes), nil
}

// PrimesInRangeString returns the exact primes in the closed interval [a,b].
func PrimesInRangeString(aExpr, bExpr string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "primes_in_range lower bound")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "primes_in_range upper bound")
	if err != nil {
		return "", err
	}
	if a.Cmp(b) > 0 {
		return "", fmt.Errorf("primes_in_range requires lower bound <= upper bound")
	}
	if !a.IsInt64() || !b.IsInt64() {
		return "", fmt.Errorf("primes_in_range bounds are too large")
	}
	primes, count := segmentedPrimesInRangeBounded(a.Int64(), b.Int64(), maxEnumeratedResidues)
	if !shouldEnumerateResidueList(count) {
		return fmt.Sprintf("prime list omitted (count=%s exceeds %d; use a smaller range)", count.String(), maxEnumeratedResidues), nil
	}
	return formatBigIntSlice(primes), nil
}

// SieveString is an alias for PrimesUptoString.
func SieveString(nExpr string) (string, error) {
	return PrimesUptoString(nExpr)
}

func segmentedPrimesInRangeBounded(start, end int64, enumerateLimit int) ([]*big.Int, *big.Int) {
	if end < 2 || start > end {
		return []*big.Int{}, big.NewInt(0)
	}
	if start < 2 {
		start = 2
	}
	limit := int64(math.Sqrt(float64(end)))
	base := smallPrimesUpTo(limit)
	const blockSize int64 = 1 << 15
	primes := make([]*big.Int, 0)
	count := big.NewInt(0)
	one := big.NewInt(1)
	for low := start; low <= end; low += blockSize {
		high := low + blockSize - 1
		if high > end {
			high = end
		}
		composite := make([]bool, high-low+1)
		for _, prime := range base {
			p := int64(prime)
			if p < 2 {
				continue
			}
			first := ((low + p - 1) / p) * p
			if first < p*p {
				first = p * p
			}
			for multiple := first; multiple <= high; multiple += p {
				composite[multiple-low] = true
			}
		}
		for i := int64(0); i < int64(len(composite)); i++ {
			if !composite[i] {
				count.Add(count, one)
				if enumerateLimit < 0 || len(primes) < enumerateLimit {
					primes = append(primes, big.NewInt(low+i))
				}
			}
		}
	}
	return primes, count
}
