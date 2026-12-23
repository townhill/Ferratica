package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// mgkPlantedRows returns k rows over Q(x, E) whose kernel is spanned by (n_0, …, n_{k−1}, d):
// the rows d·e_i − n_i·e_k, mixed by a matrix with a dominant diagonal so that it is nonsingular.
func mgkPlantedRows(n []*polynomial.RationalFunc, d, x, e *polynomial.RationalFunc) [][]*polynomial.RationalFunc {
	k := len(n)
	rows := make([][]*polynomial.RationalFunc, k)
	for i := range rows {
		rows[i] = make([]*polynomial.RationalFunc, k+1)
		for j := range rows[i] {
			rows[i][j] = polynomial.NewRationalZero()
		}
		for l := 0; l < k; l++ {
			mix := mrRat(int64(i*l+1), 1)
			if l == i {
				mix = mix.Add(x.Mul(e).Mul(mrRat(int64(i+2), 1)))
			}
			rows[i][l] = rows[i][l].Add(mix.Mul(d))
			rows[i][k] = rows[i][k].Sub(mix.Mul(n[l]))
		}
	}
	return rows
}

// mgkRequirePlanted asserts that v is a multiple of (n_0, …, n_{k−1}, d).
func mgkRequirePlanted(t *testing.T, v, n []*polynomial.RationalFunc, d *polynomial.RationalFunc) {
	t.Helper()
	k := len(n)
	if len(v) != k+1 || mxRFZero(v[k]) {
		t.Fatalf("unexpected kernel vector %v", v)
	}
	for i := 0; i < k; i++ {
		if !v[i].Mul(d).Sub(v[k].Mul(n[i])).Simplify().IsZero() {
			t.Fatalf("coordinate %d is not n_%d/d times the last one: %v", i, i, v)
		}
	}
}

// TestMixedGeneralLogKroneckerKernel: the substitution v_i ↦ v_0^(N^i) decides a matrix over
// several generators only through exact conclusions. A vector comes back checked against every
// row over k, full column rank of the image proves that there is no kernel, and a vector whose
// degree the substitution cannot represent is left to the elimination.
func TestMixedGeneralLogKroneckerKernel(t *testing.T) {
	x, e, l := mrVar("x"), mrVar("E"), mrVar("L")
	one := polynomial.NewRationalOne()
	pow := func(b *polynomial.RationalFunc, n int) *polynomial.RationalFunc {
		out := one
		for i := 0; i < n; i++ {
			out = out.Mul(b)
		}
		return out
	}
	t.Run("planted vector of low degree", func(t *testing.T) {
		d := x.Mul(e).Add(pow(e, 3)).Add(mrRat(2, 5))
		n := []*polynomial.RationalFunc{x.Sub(e), pow(x, 2).Mul(e).Add(mrRat(-7, 3)), e.Mul(e).Add(x).Add(one)}
		rows := mgkPlantedRows(n, d, x, e)
		v, status, decided := mgkKroneckerKernel(rows, 4, mgkVariables(rows))
		if !decided || status != mixedGeneralLogFound || !mgkAnnihilates(rows, v) {
			t.Fatalf("decided = %v, status %d, vector %v", decided, status, v)
		}
		mgkRequirePlanted(t, v, n, d)
		mgkRequirePlanted(t, mgkRequireKernel(t, rows, 4), n, d)
	})
	t.Run("degree 9 needs the second base", func(t *testing.T) {
		// E^9 and x·E collide under E ↦ v, x ↦ v^8; the exact check rejects that reading and the
		// base 32 separates them.
		d := pow(e, 9).Add(x.Mul(e)).Add(one)
		n := []*polynomial.RationalFunc{pow(x, 9).Sub(e), x.Add(mrRat(1, 2))}
		rows := mgkPlantedRows(n, d, x, e)
		v, status, decided := mgkKroneckerKernel(rows, 3, mgkVariables(rows))
		if !decided || status != mixedGeneralLogFound {
			t.Fatalf("decided = %v, status %d", decided, status)
		}
		mgkRequirePlanted(t, v, n, d)
	})
	t.Run("degree 33 is left to elimination", func(t *testing.T) {
		// E^33 reads as x·E in base 32 and as x^4·E in base 8.
		d := pow(e, 33).Add(x).Add(one)
		n := []*polynomial.RationalFunc{x.Add(e)}
		rows := mgkPlantedRows(n, d, x, e)
		if v, status, decided := mgkKroneckerKernel(rows, 2, mgkVariables(rows)); decided {
			t.Fatalf("the substitution decided a vector it cannot represent: status %d, %v", status, v)
		}
		mgkRequirePlanted(t, mgkRequireKernel(t, rows, 2), n, d)
	})
	t.Run("full column rank over three generators", func(t *testing.T) {
		rows := [][]*polynomial.RationalFunc{{x, e, l}, {e, l, x}, {l, x, e}, {x.Mul(e), one, l.Mul(l)}}
		if _, status, decided := mgkKroneckerKernel(rows, 3, mgkVariables(rows)); !decided || status != mixedGeneralLogNone {
			t.Fatalf("decided = %v, status %d", decided, status)
		}
		if _, status := mixedGeneralLogKernelVector(rows, 3); status != mixedGeneralLogNone {
			t.Fatalf("expected no kernel over Q(x, E, L), got status %d", status)
		}
	})
	t.Run("rational entries over three generators", func(t *testing.T) {
		// (x·L, −E, 1) annihilates both rows.
		r1 := []*polynomial.RationalFunc{one.Div(x), l.Div(e), polynomial.NewRationalZero()}
		r2 := []*polynomial.RationalFunc{e.Div(l.Add(one)), polynomial.NewRationalZero(), x.Mul(l).Mul(e).Neg().Div(l.Add(one))}
		v := mgkRequireKernel(t, [][]*polynomial.RationalFunc{r1, r2}, 3)
		if !v[0].Add(v[2].Mul(x).Mul(l).Neg()).Simplify().IsZero() || !v[1].Add(v[2].Mul(e)).Simplify().IsZero() {
			t.Fatalf("unexpected kernel vector %v", v)
		}
	})
}

// TestMixedGeneralLogKroneckerDigits: the substitution and its reading back are inverse on
// polynomials of degree below the base in each generator.
func TestMixedGeneralLogKroneckerDigits(t *testing.T) {
	x, e := mrVar("x"), mrVar("E")
	vars := []string{"E", "x"}
	weight := map[string]int{"E": 1, "x": 8}
	p := x.Mul(x).Mul(x).Mul(e).Mul(mrRat(3, 7)).Add(e.Mul(e).Mul(mrRat(-5, 1))).Add(x).Add(mrRat(2, 1))
	image, ok := mgkKroneckerPoly(p.Num, weight)
	if !ok || mxDeg(image) != 25 {
		t.Fatalf("image %v (ok = %v), want degree 3·8 + 1", image, ok)
	}
	for d, want := range map[int]*big.Rat{25: big.NewRat(3, 7), 2: big.NewRat(-5, 1), 8: big.NewRat(1, 1), 0: big.NewRat(2, 1)} {
		if c, isRat := mxRFRat(mxAt(image, d)); !isRat || c.Cmp(want) != 0 {
			t.Fatalf("coefficient of v^%d is %v, want %s", d, mxAt(image, d), want.RatString())
		}
	}
	back, ok := mgkKroneckerDecode([]*polynomial.RationalFunc{mxToRF(image, "E")}, vars, 8)
	if !ok || !back[0].Sub(p).Simplify().IsZero() {
		t.Fatalf("read back %v, want %v", back, p)
	}
	if _, ok := mgkKroneckerPoly(mrVar("L").Num, weight); ok {
		t.Fatal("a generator without a weight was substituted")
	}
}

// TestMixedGeneralLogRationalPivots: the rank profile of a rational matrix names the pivot rows
// by their original index, and the pivot columns.
func TestMixedGeneralLogRationalPivots(t *testing.T) {
	rat := func(vals ...int64) []*big.Rat {
		out := make([]*big.Rat, len(vals))
		for i, v := range vals {
			out[i] = big.NewRat(v, 1)
		}
		return out
	}
	prof := mgkRationalPivots([][]*big.Rat{rat(0, 0, 1), rat(1, 2, 3), rat(2, 4, 6), rat(1, 2, 5)})
	if len(prof.rows) != 2 || len(prof.cols) != 2 || prof.cols[0] != 0 || prof.cols[1] != 2 {
		t.Fatalf("profile %+v, want rank 2 with pivot columns 0 and 2", prof)
	}
	if prof.rows[0] != 0 && prof.rows[0] != 1 {
		t.Fatalf("pivot rows %v", prof.rows)
	}
}
