package groebner

import (
	"context"
	"math/big"
	"testing"

	"ferratica/internal/groebner/benchdata"
	"ferratica/internal/groebner/modular"
)

const benchPrime = benchdata.Prime

// largeUnderRace lists the systems TestBenchG skips under the race detector, where they take
// minutes.
var largeUnderRace = map[string]bool{"katsura8": true, "katsura9": true, "cyclic7": true, "eco10": true, "noon6": true}

// convertModP converts parsed terms to a polynomial over GF(p): the exponents as uint16 and the
// coefficient as numerator times the inverse of the denominator.
func convertModP(t testing.TB, terms []benchdata.Term, p int64) Poly {
	t.Helper()
	P := big.NewInt(p)
	var f Poly
	for _, term := range terms {
		for _, e := range term.Exps {
			if e < 0 || e > maxDegree {
				t.Fatalf("exponent %d out of range", e)
			}
			f.Exps = append(f.Exps, uint16(e))
		}
		den := new(big.Int).Mod(term.Coeff.Denom(), P)
		if den.ModInverse(den, P) == nil {
			t.Fatalf("a denominator of %v is divisible by %d", term.Coeff, p)
		}
		c := new(big.Int).Mul(new(big.Int).Mod(term.Coeff.Num(), P), den)
		f.Coeffs = append(f.Coeffs, uint32(c.Mod(c, P).Uint64()))
	}
	return f
}

// benchSystemModP returns the named casbench system over GF(benchPrime).
func benchSystemModP(t testing.TB, name string) ([]Poly, int) {
	t.Helper()
	for _, s := range benchdata.Systems() {
		if s.Name == name {
			return systemModP(t, s), len(s.Vars)
		}
	}
	t.Fatalf("no system %q", name)
	return nil, 0
}

func systemModP(t testing.TB, s benchdata.System) []Poly {
	t.Helper()
	in := make([]Poly, 0, len(s.Polys))
	for _, str := range s.Polys {
		terms, err := benchdata.Parse(str, s.Vars)
		if err != nil {
			t.Fatal(err)
		}
		in = append(in, convertModP(t, terms, benchPrime))
	}
	return in
}

// toTerms converts a basis back to benchdata terms, coefficients as integers.
func toTerms(basis []Poly, nvars int) [][]benchdata.Term {
	out := make([][]benchdata.Term, len(basis))
	for k, f := range basis {
		for i, c := range f.Coeffs {
			exps := make([]int, nvars)
			for v := range nvars {
				exps[v] = int(f.Exps[i*nvars+v])
			}
			out[k] = append(out[k], benchdata.Term{Exps: exps, Coeff: new(big.Rat).SetInt64(int64(c))})
		}
	}
	return out
}

// TestBenchG computes the 16 casbench systems over GF(1073741827) in degrevlex and checks every
// basis against the msolve / Groebner.jl digest.
func TestBenchG(t *testing.T) {
	for _, s := range benchdata.Systems() {
		t.Run(s.Name, func(t *testing.T) {
			if raceEnabled && largeUnderRace[s.Name] {
				t.Skip("slow under the race detector")
			}
			if testing.Short() && largeUnderRace[s.Name] {
				t.Skip("slow system in -short mode")
			}
			in := systemModP(t, s)
			basis, err := BasisModP(context.Background(), in, len(s.Vars), DegRevLex, benchPrime)
			if err != nil {
				t.Fatal(err)
			}
			for _, f := range basis {
				if f.Coeffs[0] != 1 {
					t.Fatal("an element is not monic")
				}
			}
			sum, err := benchdata.Digest(toTerms(basis, len(s.Vars)), benchdata.Prime)
			if err != nil {
				t.Fatal(err)
			}
			if !sum.Matches(s.GFp) {
				t.Fatalf("got %v, want %+v", sum, s.GFp)
			}
		})
	}
}

// BenchmarkBenchG times the 32 cases of casbench bench G: every system over Q (BasisQ, with the
// primes solved in parallel on GOMAXPROCS threads) and over GF(1073741827) (BasisModP, one thread).
func BenchmarkBenchG(b *testing.B) {
	for _, s := range benchdata.Systems() {
		inQ := systemQ(b, s)
		b.Run(s.Name+"_Q", func(b *testing.B) {
			for b.Loop() {
				if _, err := BasisQ(context.Background(), inQ, len(s.Vars), DegRevLex, modular.Options{}); err != nil {
					b.Fatal(err)
				}
			}
		})
		in := systemModP(b, s)
		b.Run(s.Name+"_GFp", func(b *testing.B) {
			for b.Loop() {
				if _, err := BasisModP(context.Background(), in, len(s.Vars), DegRevLex, benchPrime); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
