package algebraic

import (
	"fmt"
	"math/big"
	"math/rand"
	"testing"
)

// hzLatticeBasisPlain is the elimination without the reduction modulo d, as hessConstrain did it before.
func hzLatticeBasisPlain(gens [][]hzPoly, n int) [][]hzPoly {
	rows := make([][]hzPoly, len(gens))
	for i, g := range gens {
		rows[i] = make([]hzPoly, n)
		copy(rows[i], g)
	}
	var basis [][]hzPoly
	for col := 0; col < n; col++ {
		for {
			best, nz := -1, 0
			for i, r := range rows {
				if !hzIsZero(r[col]) {
					nz++
					if best < 0 || hzDeg(r[col]) < hzDeg(rows[best][col]) {
						best = i
					}
				}
			}
			if nz <= 1 {
				break
			}
			for i, r := range rows {
				if i != best && !hzIsZero(r[col]) {
					quo, _, _ := hzDivMod(r[col], rows[best][col])
					for c := 0; c < n; c++ {
						r[c] = hzSub(r[c], hzMul(quo, rows[best][c]))
					}
				}
			}
		}
		for i, r := range rows {
			if !hzIsZero(r[col]) {
				basis = append(basis, r)
				rows = append(rows[:i], rows[i+1:]...)
				break
			}
		}
	}
	return basis
}

// hzInTriangularSpan reports whether v is a Q[z]-combination of the triangular basis.
func hzInTriangularSpan(v []hzPoly, basis [][]hzPoly) bool {
	rest := append([]hzPoly(nil), v...)
	for col, b := range basis {
		if hzIsZero(rest[col]) {
			continue
		}
		quo, rem, ok := hzDivMod(rest[col], b[col])
		if !ok || !hzIsZero(rem) {
			return false
		}
		for c := range rest {
			rest[c] = hzSub(rest[c], hzMul(quo, b[c]))
		}
	}
	for _, e := range rest {
		if !hzIsZero(e) {
			return false
		}
	}
	return true
}

func hzRandom(r *rand.Rand, deg int) hzPoly {
	p := make(hzPoly, deg+1)
	for i := range p {
		p[i] = big.NewRat(int64(r.Intn(7)-3), int64(1+r.Intn(3)))
	}
	return hzTrim(p)
}

// The insertion into the reduced Hermite form keeps the lattice: the same lattice as the plain elimination,
// triangular with monic pivots dividing d, and every entry right of a pivot reduced by its column's pivot.
func TestLatticeBasisModuloKeepsTheLattice(t *testing.T) {
	r := rand.New(rand.NewSource(7))
	moduli := []hzPoly{
		hzPow(hzVar(), 6), // z^6
		hzPow(hzAdd(hzMul(hzVar(), hzVar()), hzInt(1)), 3), // (z^2+1)^3
		hzPow(hzSub(hzVar(), hzInt(2)), 4),                 // (z-2)^4
		hzMul(hzPow(hzVar(), 2), hzAdd(hzVar(), hzInt(1))), // z^2 (z+1)
	}
	for trial := 0; trial < 40; trial++ {
		d := moduli[trial%len(moduli)]
		n := 1 + trial%4
		gens := make([][]hzPoly, 0)
		for k := 0; k < 1+r.Intn(2*n+2); k++ {
			g := make([]hzPoly, n)
			for c := range g {
				if r.Intn(4) > 0 {
					g[c] = hzRandom(r, r.Intn(hzDeg(d)+3))
				}
			}
			gens = append(gens, g)
		}
		if trial%5 == 0 {
			// a generator that is a multiple of a pivot of the plain elimination
			g := make([]hzPoly, n)
			g[n-1] = hzMul(d, hzVar())
			gens = append(gens, g)
		}
		name := fmt.Sprintf("trial %d, n=%d, d=%s", trial, n, hzString(d))
		got := hzLatticeBasisModulo(gens, n, d)
		all := append([][]hzPoly(nil), gens...)
		for c := 0; c < n; c++ {
			e := make([]hzPoly, n)
			e[c] = d
			all = append(all, e)
		}
		want := hzLatticeBasisPlain(all, n)
		if len(got) != n || len(want) != n {
			t.Fatalf("%s: %d and %d basis vectors", name, len(got), len(want))
		}
		for col, b := range got {
			for c := 0; c < col; c++ {
				if !hzIsZero(b[c]) {
					t.Fatalf("%s: not triangular", name)
				}
			}
			if hzLead(b[col]).Cmp(big.NewRat(1, 1)) != 0 {
				t.Fatalf("%s: pivot %s is not monic", name, hzString(b[col]))
			}
			if _, rem, _ := hzDivMod(d, b[col]); !hzIsZero(rem) {
				t.Fatalf("%s: pivot %s does not divide d", name, hzString(b[col]))
			}
			for c := col + 1; c < n; c++ {
				if !hzIsZero(b[c]) && hzDeg(b[c]) >= hzDeg(got[c][c]) {
					t.Fatalf("%s: entry %s is not reduced by the pivot %s", name, hzString(b[c]), hzString(got[c][c]))
				}
			}
			if !hzInTriangularSpan(b, want) {
				t.Fatalf("%s: %v is not in the lattice", name, b)
			}
		}
		for _, w := range all {
			if !hzInTriangularSpan(w, got) {
				t.Fatalf("%s: generator %v is not in the span of the result", name, w)
			}
		}
	}
}
