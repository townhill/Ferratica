package groebner

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

func TestIsPrime(t *testing.T) {
	for n := uint32(0); n < 5000; n++ {
		if got, want := isPrime(n), big.NewInt(int64(n)).ProbablyPrime(20); got != want {
			t.Fatalf("isPrime(%d) = %v", n, got)
		}
	}
	for _, n := range []uint32{2147483629, 2147483647, 1073741827, 32003, 65537, 4294967291} {
		if !isPrime(n) {
			t.Errorf("%d is prime", n)
		}
	}
	// Strong pseudoprimes to some of the bases, and Carmichael numbers.
	for _, n := range []uint32{2047, 3215031751, 25326001, 561, 1105, 1729, 2147483649, 4294967295} {
		if isPrime(n) {
			t.Errorf("%d is composite", n)
		}
	}
	rng := rand.New(rand.NewPCG(7, 7))
	for range 20000 {
		n := rng.Uint32()
		if got, want := isPrime(n), big.NewInt(int64(n)).ProbablyPrime(20); got != want {
			t.Fatalf("isPrime(%d) = %v", n, got)
		}
	}
}

func TestInvMod(t *testing.T) {
	rng := rand.New(rand.NewPCG(8, 8))
	for _, p := range []uint32{2, 3, 7, 32003, 1073741827, 2147483629, 2147483647} {
		check := func(a uint32) {
			inv := invMod(a, p)
			if inv >= p || uint64(a)*uint64(inv)%uint64(p) != 1 {
				t.Fatalf("invMod(%d, %d) = %d", a, p, inv)
			}
		}
		check(1)
		check(p - 1)
		for range 1000 {
			check(1 + rng.Uint32N(p-1))
		}
	}
}

func TestAccumulatorBias(t *testing.T) {
	for _, p := range []uint32{2, 3, 32003, 2147483629, 2147483647} {
		k := accumulatorBias(p)
		pp := uint64(p) * uint64(p)
		if k%pp != 0 || k < 1<<62 || k > 1<<63 {
			t.Errorf("p = %d: K = %d is not a multiple of p^2 in [2^62, 2^63]", p, k)
		}
	}
}

// TestAccumulatorOverflowGuard hits one entry with many products of the largest residues, for
// p near 2^31, and compares with exact arithmetic.
func TestAccumulatorOverflowGuard(t *testing.T) {
	for _, p := range []uint32{2147483629, 2147483647, 2} {
		bias := accumulatorBias(p)
		rng := rand.New(rand.NewPCG(uint64(p), 3))
		acc := uint64(p - 1)
		exact := new(big.Int).SetUint64(acc)
		for k := range 100000 {
			m, c := uint64(p-1), uint64(p-1)
			if k%3 == 0 {
				m, c = uint64(rng.Uint32N(p)), uint64(rng.Uint32N(p))
			}
			acc = addMul(acc, m, c, bias)
			if acc >= 1<<63 {
				t.Fatalf("p = %d: entry %d reached 2^63 after %d products", p, acc, k)
			}
			exact.Add(exact, new(big.Int).Mul(new(big.Int).SetUint64(m), new(big.Int).SetUint64(c)))
		}
		want := new(big.Int).Mod(exact, big.NewInt(int64(p))).Uint64()
		if acc%uint64(p) != want {
			t.Fatalf("p = %d: got %d, want %d", p, acc%uint64(p), want)
		}
	}
}

// TestReduceRowManyPivots reduces one dense row by many dense pivots for p near 2^31, so its
// accumulator entries pass 2^63 many times, and checks the result exactly.
func TestReduceRowManyPivots(t *testing.T) {
	const p = 2147483629
	const ncols = 400
	rng := rand.New(rand.NewPCG(11, 12))
	e := &engine{p: p, bias: accumulatorBias(p)}
	e.lin.pivCols = make([][]int32, ncols)
	e.lin.pivCoeffs = make([][]uint32, ncols)
	e.lin.dense = make([]uint64, ncols)
	exact := make([]*big.Int, ncols)
	// Pivots at the even columns below 300, dense, coefficients near p.
	for c := 0; c < 300; c += 2 {
		for j := c; j < ncols; j++ {
			e.lin.pivCols[c] = append(e.lin.pivCols[c], int32(j))
			v := uint32(p - 1 - rng.Uint32N(5))
			if j == c {
				v = 1
			}
			e.lin.pivCoeffs[c] = append(e.lin.pivCoeffs[c], v)
		}
	}
	var cols []int32
	var coeffs []uint32
	for c := range ncols {
		cols = append(cols, int32(c))
		coeffs = append(coeffs, p-1-rng.Uint32N(3))
		exact[c] = big.NewInt(int64(coeffs[c]))
	}
	// Exact elimination with big integers, in the same column order.
	P := big.NewInt(p)
	for c := range ncols {
		v := new(big.Int).Mod(exact[c], P)
		if e.lin.pivCols[c] == nil || v.Sign() == 0 {
			continue
		}
		for k, j := range e.lin.pivCols[c] {
			exact[j].Sub(exact[j], new(big.Int).Mul(v, big.NewInt(int64(e.lin.pivCoeffs[c][k]))))
		}
	}
	got, ok := e.reduceRow(cols, coeffs)
	if !ok {
		t.Fatal("the row reduced to zero")
	}
	var lead *big.Int
	k := 0
	for c := range ncols {
		v := new(big.Int).Mod(exact[c], P)
		if v.Sign() == 0 {
			continue
		}
		if lead == nil {
			lead = new(big.Int).ModInverse(v, P)
		}
		v.Mod(v.Mul(v, lead), P)
		if k >= len(got.cols) || got.cols[k] != int32(c) || uint64(got.coeffs[k]) != v.Uint64() {
			t.Fatalf("entry %d: got column/value %v, want column %d value %v", k, got, c, v)
		}
		k++
	}
	if k != len(got.cols) {
		t.Fatalf("got %d entries, want %d", len(got.cols), k)
	}
	for c, x := range e.lin.dense {
		if x != 0 {
			t.Fatalf("the accumulator was not cleared at column %d", c)
		}
	}
}
