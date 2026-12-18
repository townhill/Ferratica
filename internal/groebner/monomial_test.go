package groebner

import (
	"fmt"
	"math/rand/v2"
	"slices"
	"testing"
)

func TestOrders(t *testing.T) {
	// x > y > z; exponents (x, y, z).
	x2, xy, y2, xz, yz, z2 := []uint16{2, 0, 0}, []uint16{1, 1, 0}, []uint16{0, 2, 0}, []uint16{1, 0, 1}, []uint16{0, 1, 1}, []uint16{0, 0, 2}
	for _, tc := range []struct {
		ord  Order
		desc [][]uint16 // decreasing
	}{
		{DegRevLex, [][]uint16{x2, xy, y2, xz, yz, z2}},
		{DegLex, [][]uint16{x2, xy, xz, y2, yz, z2}},
		{Lex, [][]uint16{x2, xy, xz, y2, yz, z2}},
	} {
		for i, a := range tc.desc {
			for j, b := range tc.desc {
				if got, want := Compare(tc.ord, a, b), sign(j-i); got != want {
					t.Errorf("%v: Compare(%v, %v) = %d, want %d", tc.ord, a, b, got, want)
				}
			}
		}
	}
	// Degree first in the graded orders, not in Lex.
	for _, tc := range []struct {
		ord  Order
		a, b []uint16
		want int
	}{
		{DegRevLex, []uint16{0, 0, 3}, []uint16{2, 0, 0}, 1},
		{DegLex, []uint16{0, 0, 3}, []uint16{2, 0, 0}, 1},
		{Lex, []uint16{0, 0, 3}, []uint16{2, 0, 0}, -1},
		{Lex, []uint16{1, 0, 0}, []uint16{0, 9, 9}, 1},
		{DegRevLex, []uint16{1, 1, 1}, []uint16{0, 3, 0}, -1}, // smaller z wins
		{DegLex, []uint16{1, 1, 1}, []uint16{0, 3, 0}, 1},
		{DegRevLex, []uint16{}, []uint16{}, 0},
	} {
		if got := Compare(tc.ord, tc.a, tc.b); got != tc.want {
			t.Errorf("%v: Compare(%v, %v) = %d, want %d", tc.ord, tc.a, tc.b, got, tc.want)
		}
	}
}

// TestCompareMatchesReference checks Compare against the test's own refCmp on random vectors.
func TestCompareMatchesReference(t *testing.T) {
	rng := rand.New(rand.NewPCG(1, 2))
	for _, ord := range testOrders {
		r := refRing{ord: ord}
		for range 2000 {
			n := rng.IntN(5)
			a, b := make([]uint16, n), make([]uint16, n)
			for v := range n {
				a[v], b[v] = uint16(rng.IntN(4)), uint16(rng.IntN(4))
			}
			if got, want := Compare(ord, a, b), r.refCmp(a, b); got != want {
				t.Fatalf("%v: Compare(%v, %v) = %d, want %d", ord, a, b, got, want)
			}
		}
	}
}

func TestMonoTable(t *testing.T) {
	spec := newMonoSpec(3, DegRevLex)
	tb := newMonoTable(spec, 2) // 4 slots: forces growth
	rng := rand.New(rand.NewPCG(3, 4))
	ids := map[[3]uint16]int32{}
	for range 5000 {
		e := [3]uint16{uint16(rng.IntN(9)), uint16(rng.IntN(9)), uint16(rng.IntN(9))}
		id := tb.intern(e[:], spec.hash(e[:]), int32(totalDegree(e[:])))
		if old, ok := ids[e]; ok && old != id {
			t.Fatalf("%v interned twice: ids %d and %d", e, old, id)
		}
		ids[e] = id
	}
	if tb.len() != len(ids) {
		t.Fatalf("table has %d monomials, want %d", tb.len(), len(ids))
	}
	for e, id := range ids {
		if !slices.Equal(tb.exp(id), e[:]) || tb.degs[id] != int32(totalDegree(e[:])) {
			t.Fatalf("id %d holds %v deg %d, want %v", id, tb.exp(id), tb.degs[id], e)
		}
		if got := tb.find(e[:], spec.hash(e[:])); got != id {
			t.Fatalf("find(%v) = %d, want %d", e, got, id)
		}
	}
	// product looks up u*m by the hash sum, and inserts it when absent.
	other := newMonoTable(spec, 4)
	u := []uint16{1, 2, 0}
	for e, id := range ids {
		pid := other.product(u, spec.hash(u), 3, tb, id)
		want := []uint16{e[0] + 1, e[1] + 2, e[2]}
		if !slices.Equal(other.exp(pid), want) || other.hashes[pid] != spec.hash(want) ||
			other.degs[pid] != int32(totalDegree(want)) {
			t.Fatalf("product %v * %v = %v", u, e, other.exp(pid))
		}
		if again := other.product(u, spec.hash(u), 3, tb, id); again != pid {
			t.Fatalf("product %v * %v interned twice", u, e)
		}
	}
	// reset empties the table but keeps it usable.
	other.reset()
	if other.len() != 0 || other.find(u, spec.hash(u)) != -1 {
		t.Fatal("reset left monomials behind")
	}
}

// TestDivisibilityMasks: mask(a) &^ mask(b) != 0 must imply that a does not divide b, for every
// number of variables, including more than 64 (where variables share mask bits).
func TestDivisibilityMasks(t *testing.T) {
	for _, nvars := range []int{1, 2, 3, 7, 10, 32, 63, 64, 65, 100, 200} {
		t.Run(fmt.Sprint(nvars), func(t *testing.T) {
			spec := newMonoSpec(nvars, DegRevLex)
			tb := newMonoTable(spec, 4)
			rng := rand.New(rand.NewPCG(uint64(nvars), 1))
			var ms []int32
			for range 300 {
				e := make([]uint16, nvars)
				for range rng.IntN(2 * nvars) {
					e[rng.IntN(nvars)] += uint16(1 + rng.IntN(3))
				}
				ms = append(ms, tb.intern(e, spec.hash(e), int32(totalDegree(e))))
			}
			divisible := 0
			for _, a := range ms {
				for _, b := range ms {
					want := refDivides(tb.exp(a), tb.exp(b))
					if got := divides(tb, a, tb, b); got != want {
						t.Fatalf("divides(%v, %v) = %v", tb.exp(a), tb.exp(b), got)
					}
					if tb.masks[a]&^tb.masks[b] != 0 && want {
						t.Fatalf("mask rejects %v | %v", tb.exp(a), tb.exp(b))
					}
					if want {
						divisible++
					}
				}
			}
			if divisible < len(ms) {
				t.Fatalf("only %d divisible pairs: the test exercised nothing", divisible)
			}
		})
	}
}

func TestLinearHash(t *testing.T) {
	spec := newMonoSpec(5, Lex)
	a, b := []uint16{1, 0, 7, 2, 65000}, []uint16{3, 3, 0, 1, 500}
	sum := make([]uint16, 5)
	for v := range sum {
		sum[v] = a[v] + b[v]
	}
	if spec.hash(sum) != spec.hash(a)+spec.hash(b) {
		t.Fatal("the hash is not linear")
	}
}
