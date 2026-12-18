package modular

import (
	"context"
	"math/big"
	"slices"
	"testing"
	"time"

	"ferratica/internal/groebner/benchdata"
)

// benchInput parses a casbench system and clears the denominators of each polynomial, giving
// integer polynomials in degrevlex order (variables in the order listed, the first largest).
func benchInput(t testing.TB, sys benchdata.System) []IntPoly {
	t.Helper()
	nv := len(sys.Vars)
	var out []IntPoly
	for _, s := range sys.Polys {
		terms, err := benchdata.Parse(s, sys.Vars)
		if err != nil {
			t.Fatal(err)
		}
		den := big.NewInt(1)
		for _, tm := range terms {
			g := new(big.Int).GCD(nil, nil, den, tm.Coeff.Denom())
			den.Mul(den, new(big.Int).Quo(tm.Coeff.Denom(), g))
		}
		type it struct {
			e []uint16
			c *big.Int
		}
		var its []it
		for _, tm := range terms {
			e := make([]uint16, nv)
			for i, x := range tm.Exps {
				e[i] = uint16(x)
			}
			c := new(big.Int).Mul(tm.Coeff.Num(), new(big.Int).Quo(den, tm.Coeff.Denom()))
			its = append(its, it{e, c})
		}
		slices.SortFunc(its, func(a, b it) int { return degrevlexCmp(b.e, a.e) })
		var f IntPoly
		for _, x := range its {
			f.Exps = append(f.Exps, x.e...)
			f.Coeffs = append(f.Coeffs, x.c)
		}
		out = append(out, f)
	}
	return out
}

func digestQ(t testing.TB, g []RatPoly, nv int) benchdata.Summary {
	t.Helper()
	polys := make([][]benchdata.Term, len(g))
	for i, f := range g {
		for j, c := range f.Coeffs {
			e := make([]int, nv)
			for k := range e {
				e[k] = int(f.Exps[j*nv+k])
			}
			polys[i] = append(polys[i], benchdata.Term{Exps: e, Coeff: c})
		}
	}
	s, err := benchdata.Digest(polys, 0)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

// TestBasisCasbench runs Basis with the reference GF(p) solver on the casbench systems it handles
// quickly and checks each basis against the reference digest of msolve and Groebner.jl.
func TestBasisCasbench(t *testing.T) {
	names := []string{"cyclic4", "cyclic5", "katsura5", "eco7", "noon4", "chandran5", "henrion5"}
	if testing.Short() || raceEnabled {
		names = []string{"cyclic4", "katsura5", "chandran5"}
	}
	systems := map[string]benchdata.System{}
	for _, s := range benchdata.Systems() {
		systems[s.Name] = s
	}
	for _, name := range names {
		sys := systems[name]
		nv := len(sys.Vars)
		in := benchInput(t, sys)
		for _, w := range []int{1, 8} {
			st := &stats{}
			start := time.Now()
			g, err := basis(context.Background(), in, nv, degrevlexCmp, refSolver(nv, false), Options{Workers: w}, tuning{st: st})
			if err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			if got := digestQ(t, g, nv); !got.Matches(sys.Q) {
				t.Fatalf("%s (workers %d): %v, want %+v", name, w, got, sys.Q)
			}
			t.Logf("%s workers=%d: %d primes in the class, %d solved, %d pTests, wall %v, outside the solver %v, solver total %v",
				name, w, st.winner, st.solved, st.tested, time.Since(start).Round(time.Millisecond), st.outside, st.inSolve.Round(time.Millisecond))
		}
	}
}
