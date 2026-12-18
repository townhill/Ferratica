package modular

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"math/rand/v2"
	"slices"
	"testing"
	"time"
)

// synthShape describes a synthetic basis with the size of a casbench result: elems elements,
// about terms terms in all, and coefficients whose numerators and denominators grow from a few
// bits in the first element to about maxBits in the last.
type synthShape struct {
	name    string
	elems   int
	terms   int
	maxBits int
}

// synthBasis is a known monic rational "basis" (it need not be a Gröbner basis: Basis only sees
// the images that the solver returns) in two variables under lex, element i holding the
// monomials (i, k) for k decreasing. The coefficients of an element share most of their
// denominator, as in real bases: each is a/(D·c) with D common and c from cofactors.
func synthBasis(rng *rand.Rand, s synthShape) []RatPoly {
	g := make([]RatPoly, s.elems)
	per := s.terms / s.elems
	for i := range g {
		bits := 8 + (s.maxBits-8)*i/max(1, s.elems-1)
		d := randInt(rng, bits, false)
		n := 1 + rng.IntN(2*per-1)
		f := RatPoly{}
		for k := n - 1; k >= 0; k-- {
			f.Exps = append(f.Exps, uint16(i), uint16(k))
			if k == n-1 {
				f.Coeffs = append(f.Coeffs, big.NewRat(1, 1))
				continue
			}
			den := new(big.Int).Mul(d, big.NewInt(cofactors[rng.IntN(len(cofactors))]))
			num := randInt(rng, max(1, bits-rng.IntN(bits/2+1)), true)
			f.Coeffs = append(f.Coeffs, new(big.Rat).SetFrac(num, den))
		}
		g[i] = f
	}
	return g
}

// cofactors vary the denominators within an element; their lcm, 360, keeps the element's common
// denominator within 9 bits of the largest one, as in real bases (henrion5: 11 bits at most).
var cofactors = []int64{1, 1, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12}

func lexCmp(a, b []uint16) int {
	for i := range a {
		if a[i] != b[i] {
			if a[i] > b[i] {
				return 1
			}
			return -1
		}
	}
	return 0
}

// imageSolver returns the image of g modulo p, dropping the terms whose coefficient vanishes there,
// as a solver would for a lucky prime.
func imageSolver(g []RatPoly) Solver {
	return badImageSolver(g, 0)
}

// badImageSolver is imageSolver, except that modulo bad it plays an unlucky prime with the right
// leading monomials: a coefficient whose denominator bad divides comes back as 3.
func badImageSolver(g []RatPoly, bad uint32) Solver {
	return func(ctx context.Context, _ []ModPoly, p uint32) ([]ModPoly, error) {
		out := make([]ModPoly, len(g))
		for i, f := range g {
			if ctx.Err() != nil {
				return nil, ctx.Err()
			}
			for j, c := range f.Coeffs {
				den, v := modInt(c.Denom(), uint64(p)), uint64(3)
				switch {
				case den != 0:
					v = modInt(c.Num(), uint64(p)) * invMod(den, uint64(p)) % uint64(p)
				case p != bad:
					return nil, fmt.Errorf("prime %d divides a denominator", p)
				}
				if v == 0 {
					continue
				}
				out[i].Exps = append(out[i].Exps, f.Exps[2*j:2*j+2]...)
				out[i].Coeffs = append(out[i].Coeffs, uint32(v))
			}
		}
		return out, nil
	}
}

// TestBasisLargeSynthetic reconstructs bases of the size of the katsura9 and cyclic7 results over
// Q from their images and reports the time Basis spends outside the solver.
func TestBasisLargeSynthetic(t *testing.T) {
	if testing.Short() || raceEnabled {
		t.Skip("large synthetic bases: skipped with -short and -race")
	}
	shapes := []synthShape{
		{"cyclic7-size", 209, 27187, 300},
		{"katsura9-size", 272, 98499, 300},
		{"katsura9-size-600", 272, 98499, 600},
	}
	in := []IntPoly{{Exps: []uint16{1, 0}, Coeffs: []*big.Int{big.NewInt(1)}}}
	for k, s := range shapes {
		want := synthBasis(rand.New(rand.NewPCG(uint64(k), 99)), s)
		for _, w := range []int{1, 8} {
			st := &stats{}
			start := time.Now()
			got, err := basis(context.Background(), in, 2, lexCmp, imageSolver(want), Options{Workers: w}, tuning{st: st})
			if err != nil {
				t.Fatalf("%s: %v", s.name, err)
			}
			if !sameBasis(got, want) {
				reportDiff(t, got, want)
				t.Fatalf("%s (workers %d): wrong basis", s.name, w)
			}
			t.Logf("%s workers=%d: %d primes, %d pTests, wall %v, outside the solver %v, solver total %v",
				s.name, w, st.winner, st.tested, time.Since(start).Round(time.Millisecond), st.outside.Round(time.Millisecond), st.inSolve.Round(time.Millisecond))
		}
	}
}

// reportDiff logs the first difference between two bases in two variables.
func reportDiff(t *testing.T, got, want []RatPoly) {
	if len(got) != len(want) {
		t.Logf("len %d vs %d", len(got), len(want))
		return
	}
	for i := range got {
		if len(got[i].Coeffs) != len(want[i].Coeffs) {
			t.Logf("elem %d: %d terms vs %d", i, len(got[i].Coeffs), len(want[i].Coeffs))
			return
		}
		for j := range got[i].Coeffs {
			if got[i].Coeffs[j].Cmp(want[i].Coeffs[j]) != 0 || got[i].Exps[2*j] != want[i].Exps[2*j] || got[i].Exps[2*j+1] != want[i].Exps[2*j+1] {
				t.Logf("elem %d term %d: %v %v vs %v %v", i, j, got[i].Exps[2*j:2*j+2], got[i].Coeffs[j], want[i].Exps[2*j:2*j+2], want[i].Coeffs[j])
				return
			}
		}
	}
}

// TestBasisBadPrimeHeldOut: a prime that divides a denominator of G is unlucky (Pauer Prop 6.1,
// p.481) even when its leading monomials are right. Arriving after the coefficient whose
// denominator it divides has been reconstructed, it must be held out of the class: as the test
// prime of a finished candidate, or in a later batch. Arriving first, it spoils the class, and
// Basis must then fail cleanly rather than answer.
func TestBasisBadPrimeHeldOut(t *testing.T) {
	const q = 1073741833 // prime, in (2^30, 2^31)
	const big1, big2 = 2147483647, 2147483629
	if !isPrime32(q) || !isPrime32(big1) || !isPrime32(big2) {
		t.Fatal("the test primes are not prime")
	}
	small := []RatPoly{{Exps: []uint16{0, 2, 0, 1, 0, 0}, Coeffs: []*big.Rat{rat("1"), big.NewRat(1, q), rat("5/7")}}}
	two := append(slices.Clone(small), RatPoly{Exps: []uint16{1, 2, 1, 1, 1, 0}, Coeffs: []*big.Rat{
		rat("1"),
		rat("-123456789012345678901234567890123456789/98765432109876543210987654321098765431"),
		rat("31415926535897932384626433832795028841/27182818284590452353602874713526624977"),
	}})
	in := []IntPoly{{Exps: []uint16{1, 0}, Coeffs: []*big.Int{big.NewInt(1)}}}
	next := primeList(3, q, big1, big2)
	next() // the generator now yields primes other than q, big1, big2
	next()
	next()
	var eight []uint32
	for range 8 {
		eight = append(eight, next())
	}
	cases := []struct {
		name    string
		want    []RatPoly
		primes  []uint32
		workers int
		fails   bool
	}{
		// Two primes near 2^31 give N >= q, so the candidate is complete (and right) after them,
		// and q is the next prime: the test prime, which fails and must not be folded in.
		{"test prime", small, []uint32{big1, big2, q}, 1, false},
		// After the first batch the first element is reconstructed (N is about 2^122) while the
		// second, with 127-bit numerators and denominators, is not; q opens the second batch.
		{"later batch", two, append(slices.Clone(eight), q), 8, false},
		{"first", small, []uint32{q}, 1, true},
	}
	for _, tc := range cases {
		rs := &recordingSolver{inner: badImageSolver(tc.want, q)}
		got, err := Basis(context.Background(), in, 2, lexCmp, rs.solve, Options{Workers: tc.workers, MaxPrimes: 60, Primes: primeList(5, tc.primes...)})
		if !slices.Contains(rs.primes, q) {
			t.Fatalf("%s: q was never solved", tc.name)
		}
		if tc.fails {
			if !errors.Is(err, ErrNotStabilised) {
				t.Errorf("%s: got %v, %v; want ErrNotStabilised", tc.name, formatBasis(got, 2), err)
			}
			continue
		}
		if err != nil || !sameBasis(got, tc.want) {
			t.Errorf("%s: got %v, %v", tc.name, formatBasis(got, 2), err)
		}
	}
}
