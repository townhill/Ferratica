package polynomial

import (
	"fmt"
	"math/big"
	"sync"
)

var bernoulliCache = struct {
	mu     sync.RWMutex
	values map[int]*big.Rat
}{
	values: map[int]*big.Rat{
		0: big.NewRat(1, 1),
		1: big.NewRat(-1, 2),
	},
}

// bernoulliHarveyThreshold is the smallest index at which we attempt the
// multimodular Harvey backend. For small n, Akiyama–Tanigawa is lower overhead.
const bernoulliHarveyThreshold = 256

// BernoulliNumber computes the exact Bernoulli number B_n as a rational.
//
// Convention: B_1 = -1/2.
func BernoulliNumber(n int) (*big.Rat, error) {
	if n < 0 {
		return nil, fmt.Errorf("bernoulli index must be non-negative")
	}
	if n > 1 && n%2 == 1 {
		return big.NewRat(0, 1), nil
	}

	if cached := bernoulliFromCache(n); cached != nil {
		return cached, nil
	}

	// Prefer Harvey's multimodular method for large even indices. If it fails for
	// any reason, fall back to the recurrence backend (correct but slower).
	if n >= bernoulliHarveyThreshold && n%2 == 0 {
		if bn, err := bernoulliHarveyEven(n); err == nil {
			storeBernoulliInCache(n, bn)
			return bn, nil
		}
	}

	// Akiyama-Tanigawa recurrence (exact rational arithmetic).
	// Correct for all n, and fast enough for typical interactive usage.
	a := make([]*big.Rat, n+1)
	for m := 0; m <= n; m++ {
		a[m] = new(big.Rat).SetFrac64(1, int64(m+1))
		for j := m; j >= 1; j-- {
			diff := new(big.Rat).Sub(a[j-1], a[j])
			a[j-1] = new(big.Rat).Mul(diff, big.NewRat(int64(j), 1))
		}
	}
	out := new(big.Rat).Set(a[0])
	storeBernoulliInCache(n, out)
	return out, nil
}

func bernoulliFromCache(n int) *big.Rat {
	bernoulliCache.mu.RLock()
	defer bernoulliCache.mu.RUnlock()
	v, ok := bernoulliCache.values[n]
	if !ok || v == nil {
		return nil
	}
	return new(big.Rat).Set(v)
}

func storeBernoulliInCache(n int, v *big.Rat) {
	if v == nil {
		return
	}
	bernoulliCache.mu.Lock()
	bernoulliCache.values[n] = new(big.Rat).Set(v)
	bernoulliCache.mu.Unlock()
}
