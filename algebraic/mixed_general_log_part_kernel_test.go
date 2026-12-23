package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// mgkRequireKernel asserts a nonzero vector that every row annihilates exactly.
func mgkRequireKernel(t *testing.T, rows [][]*polynomial.RationalFunc, ncols int) []*polynomial.RationalFunc {
	t.Helper()
	v, status := mixedGeneralLogKernelVector(rows, ncols)
	if status != mixedGeneralLogFound || len(v) != ncols {
		t.Fatalf("expected a kernel vector of length %d, got status %d and %v", ncols, status, v)
	}
	nonzero := false
	for _, c := range v {
		nonzero = nonzero || !mxRFZero(c)
	}
	if !nonzero || !mgkAnnihilates(rows, v) {
		t.Fatalf("%v is not a nonzero kernel vector", v)
	}
	return v
}

func TestMixedGeneralLogKernelVector(t *testing.T) {
	x, e := mrVar("x"), mrVar("E")
	one, zero := polynomial.NewRationalOne(), polynomial.NewRationalZero()
	pow := func(b *polynomial.RationalFunc, n int) *polynomial.RationalFunc {
		out := one
		for i := 0; i < n; i++ {
			out = out.Mul(b)
		}
		return out
	}
	t.Run("polynomial kernel over Q(x)", func(t *testing.T) {
		rows := [][]*polynomial.RationalFunc{{x, one, zero}, {zero, x.Mul(x).Add(one), x}}
		v := mgkRequireKernel(t, rows, 3)
		// The kernel is spanned by (1, −x, x^2 + 1).
		if !v[1].Add(v[0].Mul(x)).Simplify().IsZero() || !v[2].Sub(v[0].Mul(x.Mul(x).Add(one))).Simplify().IsZero() {
			t.Fatalf("unexpected kernel vector %v", v)
		}
	})
	t.Run("rational entries, rational coefficients and a redundant row", func(t *testing.T) {
		r1 := []*polynomial.RationalFunc{one.Div(x.Sub(one)), mrRat(2, 3), zero}
		r2 := []*polynomial.RationalFunc{x.Mul(mrRat(1, 2)), zero, x.Add(one).Div(x.Mul(x).Add(one))}
		r3 := make([]*polynomial.RationalFunc, 3)
		for j := range r3 {
			r3[j] = r1[j].Mul(x.Mul(x)).Add(r2[j].Mul(mrRat(5, 1)))
		}
		mgkRequireKernel(t, [][]*polynomial.RationalFunc{r1, r3, r2}, 3)
	})
	t.Run("planted vector behind large entries", func(t *testing.T) {
		// Rows d·e_i − n_i·e_6 have the kernel (n_0, …, n_5, d); a nonsingular mixing matrix of
		// degree 9 hides it behind entries of degree about 15.
		const k = 6
		d := pow(x, 5).Add(x.Mul(mrRat(-7, 3))).Add(mrRat(2, 5))
		n := make([]*polynomial.RationalFunc, k)
		for i := range n {
			n[i] = pow(x, i+1).Mul(mrRat(int64(2*i+3), int64(i+2))).Add(mrRat(int64(i-2), 7))
		}
		rows := make([][]*polynomial.RationalFunc, k)
		for i := range rows {
			rows[i] = make([]*polynomial.RationalFunc, k+1)
			for j := range rows[i] {
				rows[i][j] = zero
			}
			for l := 0; l < k; l++ {
				// mix[i][l] = x^(i+l mod 10) + (i·l + 1), with a dominant diagonal x^9·(i+2).
				mix := pow(x, (i+l)%10).Add(mrRat(int64(i*l+1), 1))
				if l == i {
					mix = mix.Add(pow(x, 9).Mul(mrRat(int64(i+2), 1)))
				}
				rows[i][l] = rows[i][l].Add(mix.Mul(d))
				rows[i][k] = rows[i][k].Sub(mix.Mul(n[l]))
			}
		}
		v := mgkRequireKernel(t, rows, k+1)
		for i := 0; i < k; i++ {
			if !v[i].Mul(d).Sub(v[k].Mul(n[i])).Simplify().IsZero() {
				t.Fatalf("coordinate %d is not n_%d/d times the last one", i, i)
			}
		}
	})
	t.Run("full column rank has no kernel", func(t *testing.T) {
		rows := [][]*polynomial.RationalFunc{{one, x}, {x, one}, {x, x}}
		if v, status := mixedGeneralLogKernelVector(rows, 2); status != mixedGeneralLogNone {
			t.Fatalf("expected no kernel, got status %d and %v", status, v)
		}
	})
	t.Run("no condition and several free columns", func(t *testing.T) {
		mgkRequireKernel(t, nil, 2)
		mgkRequireKernel(t, [][]*polynomial.RationalFunc{{zero, x, one, zero}}, 4)
		mgkRequireKernel(t, [][]*polynomial.RationalFunc{{x, one, zero, zero}}, 4)
	})
	t.Run("constant matrix", func(t *testing.T) {
		rows := [][]*polynomial.RationalFunc{{mrRat(1, 1), mrRat(2, 1), mrRat(3, 1)}, {mrRat(4, 1), mrRat(5, 1), mrRat(6, 1)}}
		mgkRequireKernel(t, rows, 3)
	})
	t.Run("two generators", func(t *testing.T) {
		r1 := []*polynomial.RationalFunc{x, e, zero}
		r2 := []*polynomial.RationalFunc{zero, one, x.Add(e)}
		r3 := []*polynomial.RationalFunc{x.Mul(e), e.Mul(e).Add(one), x.Add(e)}
		mgkRequireKernel(t, [][]*polynomial.RationalFunc{r1, r2, r3}, 3)
		full := [][]*polynomial.RationalFunc{{x, e}, {e, x}}
		if _, status := mixedGeneralLogKernelVector(full, 2); status != mixedGeneralLogNone {
			t.Fatalf("expected no kernel over Q(x, E), got status %d", status)
		}
	})
}

// TestMixedGeneralLogRationalReconstruction: the reconstruction returns the reduced fraction
// within the bound and refuses a residue that has none.
func TestMixedGeneralLogRationalReconstruction(t *testing.T) {
	primes := mgkPrimes(3)
	if len(primes) != 3 || primes[0] != mgkFirstPrime || primes[1] >= primes[0] {
		t.Fatalf("unexpected primes %v", primes)
	}
	lift := &mgkLift{}
	// The vector ((−2/3)·x + 5, 7/11) reduced modulo each prime.
	for _, p := range primes {
		inv3, _ := modpInv(3, p)
		inv11, _ := modpInv(11, p)
		image := [][]int64{{5, (p - 2) * inv3 % p}, {7 * inv11 % p}}
		if !lift.add(image, p) {
			t.Fatalf("image modulo %d was not used", p)
		}
	}
	got, ok := lift.rationals()
	if !ok || got[0][0].RatString() != "5" || got[0][1].RatString() != "-2/3" || got[1][0].RatString() != "7/11" {
		t.Fatalf("reconstruction: %v (ok = %v)", got, ok)
	}
	ints := mgkClearDenominators(got)
	if ints[0][0].String() != "165" || ints[0][1].String() != "-22" || ints[1][0].String() != "21" {
		t.Fatalf("cleared denominators: %v", ints)
	}
}
