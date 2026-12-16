package polynomial

// ratSolveFractionFree and SplitField.quotient replace "invert, then multiply" in the extraction of
// a root from a linear factor over the tower. The solution of a nonsingular system is unique, so the
// replacement must return exactly the value the inverse gives: these tests compare them exactly on
// random systems (including ones that need a pivot swap, and singular ones) and on elements of a
// real split field.

import (
	"math/big"
	"math/rand"
	"testing"
)

func randomRatMatrix(rng *rand.Rand, n int, zeroProb float64) [][]*big.Rat {
	m := make([][]*big.Rat, n)
	for i := range m {
		m[i] = make([]*big.Rat, n)
		for j := range m[i] {
			if rng.Float64() < zeroProb {
				m[i][j] = new(big.Rat)
				continue
			}
			m[i][j] = big.NewRat(rng.Int63n(2001)-1000, rng.Int63n(40)+1)
		}
	}
	return m
}

func TestRatSolveFractionFree_AgreesWithTheInverse(t *testing.T) {
	rng := rand.New(rand.NewSource(20261103))
	solved, singular := 0, 0
	for trial := 0; trial < 400; trial++ {
		n := 1 + rng.Intn(9)
		// Many zeros force pivot swaps and, now and then, a singular matrix.
		A := randomRatMatrix(rng, n, []float64{0, 0.3, 0.6}[trial%3])
		rhs := make([]*big.Rat, n)
		for i := range rhs {
			rhs[i] = big.NewRat(rng.Int63n(2001)-1000, rng.Int63n(40)+1)
		}
		inv, invOK := ratMatInverse(A)
		w, ok := ratSolveFractionFree(A, rhs)
		if invOK != ok {
			t.Fatalf("n=%d: the inverse says nonsingular=%v, the fraction-free solve says %v\nA=%v", n, invOK, ok, A)
		}
		if !ok {
			singular++
			continue
		}
		want := ratMatVec(inv, rhs)
		for i := range want {
			if want[i].Cmp(w[i]) != 0 {
				t.Fatalf("n=%d: component %d is %v, the inverse gives %v", n, i, w[i], want[i])
			}
		}
		// And it really solves the system.
		for i := range A {
			sum := new(big.Rat)
			for j := range A[i] {
				sum.Add(sum, new(big.Rat).Mul(A[i][j], w[j]))
			}
			if sum.Cmp(rhs[i]) != 0 {
				t.Fatalf("n=%d: row %d of A·w is %v, want %v", n, i, sum, rhs[i])
			}
		}
		solved++
	}
	if solved < 100 || singular < 5 {
		t.Fatalf("degenerate sample: %d solved, %d singular", solved, singular)
	}
	t.Logf("%d systems solved, %d singular, all in exact agreement with the inverse", solved, singular)
}

func TestRatSolveFractionFree_RejectsMalformedInput(t *testing.T) {
	if _, ok := ratSolveFractionFree(nil, nil); ok {
		t.Fatal("an empty system must be rejected")
	}
	A := [][]*big.Rat{{big.NewRat(1, 1), big.NewRat(2, 1)}, {big.NewRat(3, 1), big.NewRat(4, 1)}}
	if _, ok := ratSolveFractionFree(A, []*big.Rat{big.NewRat(1, 1)}); ok {
		t.Fatal("a right-hand side of the wrong length must be rejected")
	}
	zeroRow := [][]*big.Rat{{big.NewRat(1, 1), big.NewRat(2, 1)}, {new(big.Rat), new(big.Rat)}}
	if _, ok := ratSolveFractionFree(zeroRow, []*big.Rat{big.NewRat(1, 1), big.NewRat(1, 1)}); ok {
		t.Fatal("a singular matrix must be rejected")
	}
}

// TestSplitFieldQuotient_AgreesWithMulInv compares quotient(num, den) with Mul(num, Inv(den)) on
// random elements of a real tower of dimension > 1, with coordinates large enough to make the
// common-content division do something.
func TestSplitFieldQuotient_AgreesWithMulInv(t *testing.T) {
	f := mustSplitPoly(t, "(z^2-2)*(z^2-3)*(z^2-5)", "z") // Q(sqrt 2, sqrt 3, sqrt 5), dimension 8
	sf, ok, err := BuildSplitField(f, "z", 4096)
	if err != nil || !ok || sf == nil || sf.Dim < 4 {
		t.Fatalf("build: ok=%v err=%v", ok, err)
	}
	rng := rand.New(rand.NewSource(11))
	random := func(scale int64) []*big.Rat {
		v := make([]*big.Rat, sf.Dim)
		for i := range v {
			v[i] = big.NewRat(rng.Int63n(2*scale+1)-scale, rng.Int63n(9)+1)
		}
		return v
	}
	checked := 0
	for trial := 0; trial < 45; trial++ {
		num, den := random(50), random(50)
		if trial%3 == 0 { // a large common factor, as the gcd over the tower leaves
			factor := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(3), 700))
			for i := range num {
				num[i] = new(big.Rat).Mul(num[i], factor)
				den[i] = new(big.Rat).Mul(den[i], factor)
			}
		}
		inv, invOK := sf.Inv(den)
		got, gotOK := sf.quotient(num, den)
		if invOK != gotOK {
			t.Fatalf("trial %d: Inv ok=%v, quotient ok=%v", trial, invOK, gotOK)
		}
		if !gotOK {
			continue
		}
		want, mulOK := sf.Mul(num, inv)
		if !mulOK {
			t.Fatalf("trial %d: Mul failed", trial)
		}
		for i := range want {
			if want[i].Cmp(got[i]) != 0 {
				t.Fatalf("trial %d: coordinate %d is %v, Mul(num, Inv(den)) gives %v", trial, i, got[i], want[i])
			}
		}
		checked++
	}
	if checked < 30 {
		t.Fatalf("only %d of 45 quotients were comparable", checked)
	}
	zero := make([]*big.Rat, sf.Dim)
	for i := range zero {
		zero[i] = new(big.Rat)
	}
	if _, ok := sf.quotient(random(5), zero); ok {
		t.Fatal("division by zero must be rejected")
	}
	if q, ok := sf.quotient(zero, random(5)); !ok || !sf.IsZeroVec(q) {
		t.Fatalf("0/den must be 0, got %v ok=%v", q, ok)
	}
}
