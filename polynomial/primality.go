package polynomial

import "math/big"

var mcaMillerRabinBases = []*big.Int{
	big.NewInt(2),
	big.NewInt(3),
	big.NewInt(5),
	big.NewInt(7),
	big.NewInt(11),
	big.NewInt(13),
	big.NewInt(17),
	big.NewInt(19),
	big.NewInt(23),
	big.NewInt(29),
	big.NewInt(31),
	big.NewInt(37),
}

// IsPrimeMCAWithMethod checks primality using MCA-style tests.
//
// For uint64-sized inputs it is deterministic (fixed-base Miller-Rabin).
// For larger inputs it combines Fermat + strong probable-prime + Lehmann rounds
// and reports a probabilistic verdict.
func IsPrimeMCAWithMethod(n *big.Int) (prime bool, deterministic bool, method string) {
	if n == nil || n.Sign() < 0 {
		return false, true, "invalid"
	}
	if n.Cmp(big.NewInt(2)) < 0 {
		return false, true, "n<2"
	}
	if n.IsInt64() {
		u := n.Uint64()
		return isPrimeUint64(u), true, "deterministic_miller_rabin_u64"
	}
	if n.Bit(0) == 0 {
		return false, false, "even"
	}

	// Fermat test (MCA 18.2): 2^(n-1) == 1 (mod n)
	if !fermatTest(n, big.NewInt(2)) {
		return false, false, "fermat_witness"
	}

	// Strong pseudoprime / Miller-Rabin style tests (MCA 18.5).
	for _, base := range mcaMillerRabinBases {
		if !strongProbablePrimeBase(n, base) {
			return false, false, "miller_rabin_witness"
		}
	}

	// Lehmann test rounds (MCA 18.13), deterministic base schedule.
	if !lehmannRoundsDeterministic(n, 8) {
		return false, false, "lehmann_witness"
	}

	// Sanity cross-check against stdlib probable-prime to avoid regressions.
	if !n.ProbablyPrime(20) {
		return false, false, "stdlib_crosscheck"
	}

	return true, false, "probabilistic_mca"
}

func fermatTest(n, base *big.Int) bool {
	if n == nil || base == nil {
		return false
	}
	if n.Cmp(big.NewInt(2)) == 0 {
		return true
	}
	if n.Cmp(big.NewInt(2)) < 0 {
		return false
	}
	if n.Bit(0) == 0 {
		return false
	}
	b := new(big.Int).Mod(new(big.Int).Set(base), n)
	if b.Sign() == 0 {
		return true
	}
	exp := new(big.Int).Sub(n, big.NewInt(1))
	return new(big.Int).Exp(b, exp, n).Cmp(big.NewInt(1)) == 0
}

func strongProbablePrimeBase(n, base *big.Int) bool {
	if n == nil || base == nil {
		return false
	}
	if n.Cmp(big.NewInt(2)) < 0 {
		return false
	}
	if n.Cmp(big.NewInt(2)) == 0 {
		return true
	}
	if n.Bit(0) == 0 {
		return false
	}

	one := big.NewInt(1)
	nMinus1 := new(big.Int).Sub(n, one)
	d := new(big.Int).Set(nMinus1)
	s := 0
	for d.Bit(0) == 0 {
		d.Rsh(d, 1)
		s++
	}

	a := new(big.Int).Mod(new(big.Int).Set(base), n)
	if a.Cmp(big.NewInt(0)) == 0 {
		return true
	}
	g := new(big.Int).GCD(nil, nil, a, n)
	if g.Cmp(one) != 0 {
		return false
	}

	x := new(big.Int).Exp(a, d, n)
	if x.Cmp(one) == 0 || x.Cmp(nMinus1) == 0 {
		return true
	}

	for r := 1; r < s; r++ {
		x.Mul(x, x)
		x.Mod(x, n)
		if x.Cmp(nMinus1) == 0 {
			return true
		}
	}
	return false
}

func lehmannRoundsDeterministic(n *big.Int, rounds int) bool {
	if rounds <= 0 {
		return true
	}
	if n == nil || n.Cmp(big.NewInt(2)) < 0 {
		return false
	}
	if n.Cmp(big.NewInt(3)) <= 0 {
		return true
	}
	if n.Bit(0) == 0 {
		return false
	}

	one := big.NewInt(1)
	nMinus1 := new(big.Int).Sub(n, one)
	exp := new(big.Int).Rsh(new(big.Int).Set(nMinus1), 1)
	nMinus2 := new(big.Int).Sub(n, big.NewInt(2))

	for i := 0; i < rounds; i++ {
		// Deterministic base schedule in [2, n-2].
		a := new(big.Int).SetInt64(int64(2 + i))
		if a.Cmp(nMinus2) > 0 {
			a.Mod(a, nMinus2)
			a.Add(a, big.NewInt(2))
		}
		g := new(big.Int).GCD(nil, nil, a, n)
		if g.Cmp(one) != 0 {
			return false
		}

		v := new(big.Int).Exp(a, exp, n)
		if v.Cmp(one) != 0 && v.Cmp(nMinus1) != 0 {
			return false
		}
	}
	return true
}
