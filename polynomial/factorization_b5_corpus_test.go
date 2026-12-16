package polynomial

import (
	"math/big"
	"math/rand"
	"testing"
	"time"
)

// pofProductDividesInput reports whether the product of factors equals input up to a nonzero
// rational constant (rem == 0 and quotient is a nonzero constant).
func pofProductEqualsInput(t *testing.T, input *PolyOverField, factors []*PolyOverField) bool {
	t.Helper()
	prod := NewPolyOverFieldConst(rationalOne)
	for _, f := range factors {
		if f != nil {
			prod = prod.Mul(f)
		}
	}
	q, rem, err := PolyDivide(input, prod)
	return err == nil && rem != nil && rem.IsZero() && q != nil && q.Degree() == 0 && !q.IsZero()
}

// TestReducibleSwinnertonDyerProductFactorsFully is the Ferratica-iin8 regression for a
// HARD reducible input: the product of two distinct irreducible degree-16 Swinnerton-Dyer
// polynomials minpoly(sqrt2+sqrt3+sqrt5+sqrt7) and minpoly(sqrt2+sqrt3+sqrt5+sqrt11). It has 16
// modular factors (recombining 8 into each true degree-16 factor) so it is routed to exact
// brute-force recombination (n <= bruteForceRecombinationMaxFactors=18), which is COMPLETE.
//
// History: the van Hoeij single-factor LLL lattice path (used before the threshold was raised)
// UNDER-factored this to a single degree-32 factor -- not a 7nt5 bit-blowup (the guard never
// tripped and the coefficient bits stayed tiny, input_max_bits=86) but a lattice that, with the
// Mignotte-sized lifting, could not isolate the true factor as its shortest vector. Exact subset
// recombination has no such requirement and factors it fully in ~1s. The test asserts COMPLETE,
// correct factorization (exactly the two distinct degree-16 irreducibles) and termination.
func TestReducibleSwinnertonDyerProductFactorsFully(t *testing.T) {
	a := swinnertonDyerMinPoly([]int64{2, 3, 5, 7})
	b := swinnertonDyerMinPoly([]int64{2, 3, 5, 11})
	if a == nil || b == nil || a.Degree() != 16 || b.Degree() != 16 {
		t.Fatalf("failed to build the two degree-16 Swinnerton-Dyer factors")
	}
	input := a.Mul(b) // degree 32, reducible into a and b

	const budget = 60 * time.Second
	limit := parallelLoadTimeout(budget)
	type result struct {
		factors []*PolyOverField
		err     error
		elapsed time.Duration
	}
	done := make(chan result, 1)
	go func() {
		start := time.Now()
		fs, err := FactorUnivariateQ(input)
		done <- result{fs, err, time.Since(start)}
	}()

	select {
	case <-time.After(limit):
		t.Fatalf("factoring SD16a*SD16b did not terminate within %s", limit)
	case r := <-done:
		if r.err != nil {
			t.Fatalf("FactorUnivariateQ(SD16a*SD16b) error: %v", r.err)
		}
		nonconst, degrees := 0, []int{}
		for _, f := range r.factors {
			if f == nil || f.Degree() < 1 {
				continue
			}
			nonconst++
			degrees = append(degrees, f.Degree())
			// Every returned factor must exactly divide the input (no false split).
			if _, rem, err := PolyDivide(input, f); err != nil || rem == nil || !rem.IsZero() {
				t.Fatalf("returned factor of degree %d does not divide the input: rem=%v err=%v", f.Degree(), rem, err)
			}
		}
		if !pofProductEqualsInput(t, input, r.factors) {
			t.Fatalf("product of returned factors does not equal the input")
		}
		// Completeness (iin8): exactly the two distinct irreducible degree-16 factors.
		if nonconst != 2 || degrees[0] != 16 || degrees[1] != 16 {
			t.Fatalf("expected complete factorization into two degree-16 irreducibles, got %d factor(s) of degrees %v",
				nonconst, degrees)
		}
		t.Logf("SD16a*SD16b (deg 32, reducible): factored fully into two degree-16 irreducibles in %s", r.elapsed)
	}
}

// TestFactorParityFixedSeedLinearProducts is a Phase B5 deterministic parity stress: products of
// many distinct linear factors (x - r_i) with fixed-seed roots. Counts of 8/13/16 exercise the
// exact brute-force recombination path; count 20 is above bruteForceRecombinationMaxFactors=18 and
// exercises the bounded LLL fallback (which factors distinct linears completely, since each true
// factor is a single modular factor -- the easy recombination). Either way, because every modular
// factor of a product of distinct linears is itself a true linear factor, the engine must factor
// these COMPLETELY; the test asserts the exact factor count and product parity.
func TestFactorParityFixedSeedLinearProducts(t *testing.T) {
	rng := rand.New(rand.NewSource(20260610))
	for _, count := range []int{8, 13, 16, 20} {
		count := count
		t.Run("linears="+itoaB5(count), func(t *testing.T) {
			// Distinct roots in [-50, 50].
			seen := map[int64]bool{}
			roots := make([]int64, 0, count)
			for len(roots) < count {
				r := int64(rng.Intn(101) - 50)
				if !seen[r] {
					seen[r] = true
					roots = append(roots, r)
				}
			}
			input := NewPolyOverFieldConst(rationalOne)
			for _, r := range roots {
				input = input.Mul(polyFromIntCoeffs("x", -r, 1)) // (x - r)
			}

			fs, err := FactorUnivariateQ(input)
			if err != nil {
				t.Fatalf("FactorUnivariateQ error: %v", err)
			}
			nonconst := 0
			for _, f := range fs {
				if f == nil || f.Degree() < 1 {
					continue
				}
				nonconst++
				if f.Degree() != 1 {
					t.Fatalf("expected only linear factors, got degree %d", f.Degree())
				}
				if _, rem, derr := PolyDivide(input, f); derr != nil || rem == nil || !rem.IsZero() {
					t.Fatalf("returned factor does not divide input (false split)")
				}
			}
			if nonconst != count {
				t.Fatalf("expected %d linear factors, got %d", count, nonconst)
			}
			if !pofProductEqualsInput(t, input, fs) {
				t.Fatalf("product of factors does not equal input for %d linears", count)
			}
		})
	}
}

func itoaB5(n int) string {
	return new(big.Int).SetInt64(int64(n)).String()
}

// TestTracePrunedRecombinationThreeWaySplit is the Ferratica-iin8 regression for the
// 19..26 modular-factor range: the product of three distinct irreducible Swinnerton-Dyer
// polynomials (degrees 16+16+8 = 40, with 8+8+4 = 20 modular factors — above the plain
// brute-force threshold of 18) must factor COMPLETELY via the trace-pruned exact Zassenhaus
// recombination. The additive root power-sum invariant P1(prod u_i) = sum P1(u_i), bounded by
// deg*rho for a true factor, prunes almost every false subset with one integer comparison, so
// the complete enumeration stays bounded (~200ms measured). Before this tier, 20-factor inputs
// fell to the bounded LLL path and under-factored to a single degree-40 block.
func TestTracePrunedRecombinationThreeWaySplit(t *testing.T) {
	a := swinnertonDyerMinPoly([]int64{2, 3, 5, 7})
	b := swinnertonDyerMinPoly([]int64{2, 3, 5, 11})
	c := swinnertonDyerMinPoly([]int64{2, 3, 5})
	if a == nil || b == nil || c == nil {
		t.Fatal("failed to build Swinnerton-Dyer factors")
	}
	input := a.Mul(b).Mul(c) // degree 40, reducible into 16+16+8

	const budget = 120 * time.Second
	limit := parallelLoadTimeout(budget)
	type result struct {
		factors []*PolyOverField
		err     error
		elapsed time.Duration
	}
	done := make(chan result, 1)
	go func() {
		start := time.Now()
		fs, err := FactorUnivariateQ(input)
		done <- result{fs, err, time.Since(start)}
	}()

	select {
	case <-time.After(limit):
		t.Fatalf("20-modular-factor factorization did not terminate within %s", limit)
	case r := <-done:
		if r.err != nil {
			t.Fatalf("FactorUnivariateQ error: %v", r.err)
		}
		degs := map[int]int{}
		nonconst := 0
		for _, f := range r.factors {
			if f == nil || f.Degree() < 1 {
				continue
			}
			nonconst++
			degs[f.Degree()]++
			if _, rem, derr := PolyDivide(input, f); derr != nil || rem == nil || !rem.IsZero() {
				t.Fatalf("returned factor of degree %d does not divide the input", f.Degree())
			}
		}
		if !pofProductEqualsInput(t, input, r.factors) {
			t.Fatalf("product of returned factors does not equal the input")
		}
		if nonconst != 3 || degs[16] != 2 || degs[8] != 1 {
			t.Fatalf("expected complete split into two degree-16 and one degree-8 irreducibles, got %d factors with degrees %v",
				nonconst, degs)
		}
		t.Logf("20-modular-factor product factored completely (16+16+8) in %s", r.elapsed)
	}
}
