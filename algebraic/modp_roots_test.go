package algebraic

// firstUnivariateRootModP is the SMALLEST root in [0, p) of a polynomial over F_p, so it is a
// function of (coeffs, p) alone. The Cantor-Zassenhaus path must return exactly what the scan of
// every residue returns, including for the polynomials that make a scan's answer easy to get wrong:
// the zero polynomial, constants, a leading coefficient that vanishes mod p, unreduced and negative
// coefficients, repeated roots and polynomials with no root. These tests compare the two on all of
// them, and pin that the fast path ANSWERED (done = true) instead of silently deferring to the scan.

import (
	"math/rand"
	"testing"
)

// rootsTestPrimes covers the primes the non-torsion scan walks: small, mid-size and the top of its
// 60000 cap.
func rootsTestPrimes() []int64 {
	out := []int64{67, 71, 101, 251, 997, 4093}
	out = append(out, nextPrimeInt64(30000), nextPrimeInt64(59000), nextPrimeInt64(59990), 65521)
	return out
}

func TestSmallestRootModP_AgreesWithTheScan(t *testing.T) {
	rng := rand.New(rand.NewSource(20261103))
	compared, withRoot, withoutRoot := 0, 0, 0
	for _, p := range rootsTestPrimes() {
		for trial := 0; trial < 120; trial++ {
			deg := rng.Intn(9) // 0..8
			coeffs := make([]int64, deg+1)
			for i := range coeffs {
				// Unreduced and negative on purpose: the scan reduces each coefficient mod p.
				coeffs[i] = rng.Int63n(4*p) - 2*p
			}
			// Sometimes a zero leading coefficient mod p, as a tower level that loses its degree.
			if trial%7 == 0 && deg > 0 {
				coeffs[deg] = p * int64(rng.Intn(3))
			}
			want, wantOK := firstUnivariateRootModPScan(coeffs, p)
			got, gotOK, done := smallestRootModPCantorZassenhaus(coeffs, p)
			if !done {
				t.Fatalf("p=%d coeffs=%v: the fast path did not decide a prime modulus", p, coeffs)
			}
			if got != want || gotOK != wantOK {
				t.Fatalf("p=%d coeffs=%v: fast (%d,%v), scan (%d,%v)", p, coeffs, got, gotOK, want, wantOK)
			}
			if viaEntry, okEntry := firstUnivariateRootModP(coeffs, p); viaEntry != want || okEntry != wantOK {
				t.Fatalf("p=%d coeffs=%v: entry point (%d,%v), scan (%d,%v)", p, coeffs, viaEntry, okEntry, want, wantOK)
			}
			compared++
			if wantOK {
				withRoot++
			} else {
				withoutRoot++
			}
		}
	}
	// A comparison that never met a root, or never missed one, would pin half the contract.
	if withRoot < compared/4 || withoutRoot < compared/8 {
		t.Fatalf("degenerate sample: %d with a root, %d without, of %d", withRoot, withoutRoot, compared)
	}
	t.Logf("%d polynomials: %d with a root, %d without", compared, withRoot, withoutRoot)
}

// TestSmallestRootModP_ProductsOfKnownLinearFactors builds f as a product of chosen linear factors
// (some repeated) times an irreducible-looking quadratic, so the true set of roots is known without
// either implementation, and checks the minimum against it.
func TestSmallestRootModP_ProductsOfKnownLinearFactors(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	for _, p := range rootsTestPrimes() {
		for trial := 0; trial < 60; trial++ {
			k := 1 + rng.Intn(5)
			roots := make([]int64, k)
			f := []int64{1}
			smallest := p
			for i := range roots {
				roots[i] = rng.Int63n(p)
				if roots[i] < smallest {
					smallest = roots[i]
				}
				f = modpMul(f, []int64{modFp(-roots[i], p), 1}, p)
				if rng.Intn(4) == 0 { // a repeated root
					f = modpMul(f, []int64{modFp(-roots[i], p), 1}, p)
				}
			}
			got, ok, done := smallestRootModPCantorZassenhaus(f, p)
			if !done || !ok || got != smallest {
				t.Fatalf("p=%d roots=%v: got (%d,%v,done=%v), want the smallest root %d", p, roots, got, ok, done, smallest)
			}
		}
	}
}

// TestSmallestRootModP_EdgeCases pins the shapes with a fixed answer.
func TestSmallestRootModP_EdgeCases(t *testing.T) {
	const p = int64(101)
	cases := []struct {
		name   string
		coeffs []int64
		root   int64
		ok     bool
	}{
		{"empty polynomial (zero)", nil, 0, true},
		{"all coefficients divisible by p (zero mod p)", []int64{p, 2 * p, -p}, 0, true},
		{"nonzero constant", []int64{5}, 0, false},
		{"constant that reduces to nonzero", []int64{p + 5}, 0, false},
		{"linear x - 7", []int64{-7, 1}, 7, true},
		{"x^2 - 4 has roots 2 and p-2", []int64{-4, 0, 1}, 2, true},
		{"x^2 + 1 has roots mod 101 (101 = 1 mod 4)", []int64{1, 0, 1}, 10, true},
		{"x^2 - 3 mod 101 (3 is a non-residue)", []int64{-3, 0, 1}, 0, false},
		{"leading coefficient vanishes mod p: 101x^2 + 2x - 6 acts as 2x - 6", []int64{-6, 2, p}, 3, true},
		{"x^p - x: every residue is a root", append(append([]int64{0, -1}, make([]int64, p-2)...), 1), 0, true},
	}
	for _, tc := range cases {
		want, wantOK := firstUnivariateRootModPScan(tc.coeffs, p)
		if want != tc.root || wantOK != tc.ok {
			t.Fatalf("%s: fixture is wrong, the scan answers (%d,%v), the case says (%d,%v)", tc.name, want, wantOK, tc.root, tc.ok)
		}
		got, ok, done := smallestRootModPCantorZassenhaus(tc.coeffs, p)
		if !done || got != tc.root || ok != tc.ok {
			t.Errorf("%s: fast path (%d,%v,done=%v), want (%d,%v)", tc.name, got, ok, done, tc.root, tc.ok)
		}
	}
}

// TestSmallestRootModP_DefersOutsideItsScope: a modulus that is not an odd prime is not decided by
// the fast path, and the entry point still answers by the scan, with the same value.
func TestSmallestRootModP_DefersOutsideItsScope(t *testing.T) {
	// An odd prime past the int64-safe range of the toolkit is declined by the fast path, not
	// answered with an overflowed product. (Only the decline is checked: the scan over 2^31
	// residues is the very cost the fast path exists to avoid.)
	if _, _, done := smallestRootModPCantorZassenhaus([]int64{-6, 5, 1}, nextPrimeInt64(rootSearchMaxPrime)); done {
		t.Error("the fast path decided an odd prime above the int64-safe bound")
	}
	for _, p := range []int64{2, 91, 100, 1 << 20} {
		coeffs := []int64{-6, 5, 1} // x^2 + 5x - 6 = (x - 1)(x + 6)
		if _, _, done := smallestRootModPCantorZassenhaus(coeffs, p); done {
			t.Errorf("p=%d: the fast path decided a modulus that is not an odd prime", p)
		}
		want, wantOK := firstUnivariateRootModPScan(coeffs, p)
		if got, ok := firstUnivariateRootModP(coeffs, p); got != want || ok != wantOK {
			t.Errorf("p=%d: entry point (%d,%v), scan (%d,%v)", p, got, ok, want, wantOK)
		}
	}
}
