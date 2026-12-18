package groebner

import (
	"context"
	"math/big"
	"slices"
	"testing"

	"ferratica/internal/groebner/benchdata"
	"ferratica/internal/groebner/modular"
)

// systemQ returns a casbench system over Z: each polynomial times the lcm of its denominators,
// its terms in decreasing degrevlex order.
func systemQ(t testing.TB, s benchdata.System) []modular.IntPoly {
	t.Helper()
	in := make([]modular.IntPoly, 0, len(s.Polys))
	for _, str := range s.Polys {
		terms, err := benchdata.Parse(str, s.Vars)
		if err != nil {
			t.Fatal(err)
		}
		lcm := big.NewInt(1)
		for _, term := range terms {
			d := term.Coeff.Denom()
			g := new(big.Int).GCD(nil, nil, lcm, d)
			lcm.Mul(lcm, new(big.Int).Quo(d, g))
		}
		type entry struct {
			exps []uint16
			c    *big.Int
		}
		entries := make([]entry, len(terms))
		for i, term := range terms {
			exps := make([]uint16, len(term.Exps))
			for v, e := range term.Exps {
				exps[v] = uint16(e)
			}
			c := new(big.Int).Quo(lcm, term.Coeff.Denom())
			entries[i] = entry{exps, c.Mul(c, term.Coeff.Num())}
		}
		slices.SortFunc(entries, func(a, b entry) int { return Compare(DegRevLex, b.exps, a.exps) })
		var f modular.IntPoly
		for _, e := range entries {
			f.Exps = append(f.Exps, e.exps...)
			f.Coeffs = append(f.Coeffs, e.c)
		}
		in = append(in, f)
	}
	return in
}

// ratTerms converts a basis over Q to benchdata terms.
func ratTerms(basis []modular.RatPoly, nvars int) [][]benchdata.Term {
	out := make([][]benchdata.Term, len(basis))
	for k, f := range basis {
		for i, c := range f.Coeffs {
			exps := make([]int, nvars)
			for v := range nvars {
				exps[v] = int(f.Exps[i*nvars+v])
			}
			out[k] = append(out[k], benchdata.Term{Exps: exps, Coeff: c})
		}
	}
	return out
}

// TestBenchGQ computes the 16 casbench systems over Q in degrevlex and checks every basis
// against the msolve / Groebner.jl digest.
func TestBenchGQ(t *testing.T) {
	for _, s := range benchdata.Systems() {
		t.Run(s.Name, func(t *testing.T) {
			if (raceEnabled || testing.Short()) && largeUnderRace[s.Name] {
				t.Skip("slow system under the race detector or in -short mode")
			}
			basis, err := BasisQ(context.Background(), systemQ(t, s), len(s.Vars), DegRevLex, modular.Options{})
			if err != nil {
				t.Fatal(err)
			}
			sum, err := benchdata.Digest(ratTerms(basis, len(s.Vars)), 0)
			if err != nil {
				t.Fatal(err)
			}
			if !sum.Matches(s.Q) {
				t.Fatalf("got %v, want %+v", sum, s.Q)
			}
		})
	}
}

func TestBasisQUnknownOrder(t *testing.T) {
	if _, err := BasisQ(context.Background(), nil, 1, Order(7), modular.Options{}); err == nil {
		t.Error("an unknown order should be an error")
	}
}
