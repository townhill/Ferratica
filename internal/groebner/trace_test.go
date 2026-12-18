package groebner

import (
	"context"
	"errors"
	"math/big"
	"math/rand/v2"
	"slices"
	"testing"

	"ferratica/internal/groebner/benchdata"
	"ferratica/internal/groebner/modular"
)

// traceTestPrimes are primes below 2^31 other than benchPrime.
var traceTestPrimes = []uint32{2147483647, 2147483629, 1073741789, 1000000007, 998244353}

func equalBases(a, b []Poly) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !slices.Equal(a[i].Exps, b[i].Exps) || !slices.Equal(a[i].Coeffs, b[i].Coeffs) {
			return false
		}
	}
	return true
}

// reduceSystem returns the casbench system over GF(p).
func reduceSystem(t testing.TB, s benchdata.System, p uint32) []Poly {
	t.Helper()
	in := make([]Poly, 0, len(s.Polys))
	for _, str := range s.Polys {
		terms, err := benchdata.Parse(str, s.Vars)
		if err != nil {
			t.Fatal(err)
		}
		in = append(in, convertModP(t, terms, int64(p)))
	}
	return in
}

// TestTraceBenchG learns every casbench system modulo benchPrime and replays it modulo other
// primes: each replay must equal the basis BasisModP computes modulo that prime.
func TestTraceBenchG(t *testing.T) {
	for _, s := range benchdata.Systems() {
		t.Run(s.Name, func(t *testing.T) {
			if (raceEnabled || testing.Short()) && largeUnderRace[s.Name] {
				t.Skip("slow")
			}
			nv := len(s.Vars)
			learned, tr, err := LearnModP(context.Background(), reduceSystem(t, s, benchPrime), nv, DegRevLex, benchPrime)
			if err != nil {
				t.Fatal(err)
			}
			want, err := BasisModP(context.Background(), reduceSystem(t, s, benchPrime), nv, DegRevLex, benchPrime)
			if err != nil {
				t.Fatal(err)
			}
			if !equalBases(learned, want) {
				t.Fatal("LearnModP and BasisModP differ")
			}
			for _, p := range traceTestPrimes {
				in := reduceSystem(t, s, p)
				got, err := tr.ApplyModP(context.Background(), in, p)
				if errors.Is(err, ErrTraceMismatch) {
					t.Logf("mod %d: mismatch", p)
					continue
				}
				if err != nil {
					t.Fatal(err)
				}
				want, err := BasisModP(context.Background(), in, nv, DegRevLex, p)
				if err != nil {
					t.Fatal(err)
				}
				if !equalBases(got, want) {
					t.Fatalf("mod %d: the replay differs from BasisModP", p)
				}
			}
		})
	}
}

// BenchmarkTrace times, per casbench system, a full run modulo a prime (BasisModP), learning it
// (LearnModP) and replaying a trace learned modulo another prime (ApplyModP).
func BenchmarkTrace(b *testing.B) {
	for _, s := range benchdata.Systems() {
		nv := len(s.Vars)
		_, tr, err := LearnModP(context.Background(), reduceSystem(b, s, benchPrime), nv, DegRevLex, benchPrime)
		if err != nil {
			b.Fatal(err)
		}
		p := traceTestPrimes[0]
		in := reduceSystem(b, s, p)
		b.Run(s.Name+"/full", func(b *testing.B) {
			for b.Loop() {
				if _, err := BasisModP(context.Background(), in, nv, DegRevLex, p); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(s.Name+"/learn", func(b *testing.B) {
			for b.Loop() {
				if _, _, err := LearnModP(context.Background(), in, nv, DegRevLex, p); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(s.Name+"/replay", func(b *testing.B) {
			for b.Loop() {
				if _, err := tr.ApplyModP(context.Background(), in, p); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

// smallPrimes are the primes below 100. Modulo them leading coefficients vanish, supports shrink
// and unlucky primes are common, which is what a replay must survive.
var smallPrimes = []uint32{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}

// benchModP is reduceSystem without the test failure: ok is false when p divides a denominator.
func benchModP(s benchdata.System, p uint32) (in []Poly, ok bool) {
	P := big.NewInt(int64(p))
	for _, str := range s.Polys {
		terms, err := benchdata.Parse(str, s.Vars)
		if err != nil {
			return nil, false
		}
		var f Poly
		for _, term := range terms {
			for _, e := range term.Exps {
				f.Exps = append(f.Exps, uint16(e))
			}
			den := new(big.Int).Mod(term.Coeff.Denom(), P)
			if den.ModInverse(den, P) == nil {
				return nil, false
			}
			c := new(big.Int).Mul(new(big.Int).Mod(term.Coeff.Num(), P), den)
			f.Coeffs = append(f.Coeffs, uint32(c.Mod(c, P).Uint64()))
		}
		in = append(in, f)
	}
	return in, true
}

func leadsOf(g []Poly, nvars int) [][]uint16 {
	out := make([][]uint16, len(g))
	for k, f := range g {
		out[k] = f.Exps[:nvars]
	}
	return out
}

func sameLeads(a, b []Poly, nvars int) bool {
	return slices.EqualFunc(leadsOf(a, nvars), leadsOf(b, nvars), slices.Equal)
}

// replayOutcome classifies what ApplyModP returned modulo p.
type replayOutcome int

const (
	replayMismatch replayOutcome = iota // ErrTraceMismatch
	replayExact                         // the reduced basis modulo p
	replayUnlucky                       // see checkReplay
)

// checkReplay replays tr modulo p and checks what trace.go promises. The replay must return
// ErrTraceMismatch or the reduced basis modulo p, with one exception: when the reduced basis
// modulo p has other leading monomials than the trace (p is unlucky for the learned course), it may
// return polynomials of the ideal modulo p with the trace's leading monomials. Polynomials of the
// ideal with the right leading monomials, monic and inter-reduced, are the reduced basis, so with
// the trace's leading monomials the replay has no other way to be wrong.
func checkReplay(t *testing.T, tr *Trace, learned, in []Poly, nvars int, ord Order, p uint32) replayOutcome {
	t.Helper()
	got, err := tr.ApplyModP(context.Background(), in, p)
	if errors.Is(err, ErrTraceMismatch) {
		return replayMismatch
	}
	if err != nil {
		t.Fatalf("mod %d: %v", p, err)
	}
	want, err := BasisModP(context.Background(), in, nvars, ord, p)
	if err != nil {
		t.Fatalf("mod %d: %v", p, err)
	}
	if equalBases(got, want) {
		return replayExact
	}
	if !sameLeads(got, learned, nvars) {
		t.Fatalf("mod %d: the replay has other leading monomials than the trace", p)
	}
	if sameLeads(want, learned, nvars) {
		t.Fatalf("mod %d: the basis has the trace's leading monomials, but the replay differs from it", p)
	}
	r := refRing{ord: ord, p: p}
	var basis []refPoly
	for _, g := range want {
		basis = append(basis, r.fromPoly(g, nvars))
	}
	for k, g := range got {
		if nf := r.normalForm(r.fromPoly(g, nvars), basis); len(nf) != 0 {
			t.Fatalf("mod %d: element %d of the replay is not in the ideal", p, k)
		}
	}
	return replayUnlucky
}

// TestTraceSmallPrimes replays every casbench system, learned modulo benchPrime, modulo each prime
// below 100.
func TestTraceSmallPrimes(t *testing.T) {
	for _, s := range benchdata.Systems() {
		t.Run(s.Name, func(t *testing.T) {
			if (raceEnabled || testing.Short()) && largeUnderRace[s.Name] {
				t.Skip("slow")
			}
			nv := len(s.Vars)
			learned, tr, err := LearnModP(context.Background(), reduceSystem(t, s, benchPrime), nv, DegRevLex, benchPrime)
			if err != nil {
				t.Fatal(err)
			}
			var count [3]int
			for _, p := range smallPrimes {
				in, ok := benchModP(s, p)
				if !ok {
					continue
				}
				count[checkReplay(t, tr, learned, in, nv, DegRevLex, p)]++
			}
			t.Logf("mismatch %d, exact %d, unlucky %d", count[replayMismatch], count[replayExact], count[replayUnlucky])
		})
	}
}

// TestTraceRandomSystems learns random systems modulo a large prime and replays them modulo the
// primes below 100 and two large ones, in all three orders; then it learns them modulo the primes
// below 20, which are often unlucky, and replays them modulo two large primes. The coefficients
// are integers below 2^32, reduced modulo each prime. A trace learned modulo an unlucky prime gives
// the unlucky outcome of checkReplay now and then (about 0.2% of such replays in a run of 400
// systems per order).
func TestTraceRandomSystems(t *testing.T) {
	n := 150
	if testing.Short() {
		n = 30
	}
	const learnPrime = 2147483629
	primes := append(slices.Clone(smallPrimes), 32003, 1000000007)
	for _, ord := range testOrders {
		t.Run(ord.String(), func(t *testing.T) {
			rng := rand.New(rand.NewPCG(uint64(ord)+17, 23))
			var count [3]int
			learnedSome := 0
			for range n {
				// Under lex, a random system in four variables can have an expensive basis (one
				// takes 27 s modulo learnPrime): that tests the engine, not the trace.
				nvars := 2 + rng.IntN(3)
				if ord == Lex {
					nvars = 2 + rng.IntN(2)
				}
				in := randomSystem(rng, nvars)
				learned, tr, err := LearnModP(context.Background(), in, nvars, ord, learnPrime)
				if err != nil {
					t.Fatal(err)
				}
				if tr == nil {
					continue // the unit ideal or no input: nothing to replay
				}
				learnedSome++
				if got, err := tr.ApplyModP(context.Background(), in, learnPrime); err != nil || !equalBases(got, learned) {
					t.Fatalf("replaying modulo the learning prime: %v", err)
				}
				for _, p := range primes {
					count[checkReplay(t, tr, learned, in, nvars, ord, p)]++
				}
				for _, q := range smallPrimes[:8] {
					learned, tr, err := LearnModP(context.Background(), in, nvars, ord, q)
					if err != nil {
						t.Fatal(err)
					}
					if tr == nil {
						continue
					}
					for _, p := range []uint32{32003, learnPrime} {
						count[checkReplay(t, tr, learned, in, nvars, ord, p)]++
					}
				}
			}
			t.Logf("%d traces: mismatch %d, exact %d, unlucky %d", learnedSome, count[replayMismatch], count[replayExact], count[replayUnlucky])
			if count[replayMismatch] == 0 || count[replayExact] == 0 {
				t.Fatal("the random systems no longer exercise both a mismatch and an exact replay")
			}
		})
	}
}

// TestTraceMismatches covers each way a computation leaves the trace, with learnPrime dividing the
// coefficient that makes the difference.
func TestTraceMismatches(t *testing.T) {
	const q, p = 32003, 5
	// Degrevlex in x > y.
	for _, tc := range []struct {
		name string
		in   []Poly
	}{
		// q*x^2 + y + 1: the leading coefficient vanishes modulo the learning prime, so modulo p
		// the leading monomial is x^2, not y.
		{"leading coefficient", []Poly{poly(2, q, 2, 0, 1, 0, 1, 1, 0, 0), poly(2, 1, 1, 1, 2, 0, 0)}},
		// A lower coefficient divisible by q: y is missing from the recorded support.
		{"input support", []Poly{poly(2, 1, 2, 0, q, 0, 1, 1, 0, 0), poly(2, 1, 1, 1, 1, 0, 0)}},
		// The whole polynomial vanishes modulo q.
		{"input zero when learning", []Poly{poly(2, 1, 2, 0, 1, 0, 1), poly(2, q, 1, 0, 2*q, 0, 0)}},
		// y*f2 - x*f1 = (b-a)xy + y - x with b - a = q: modulo q the new element is y - x, modulo
		// p its reduction by f1 also has a constant term, outside the recorded support.
		{"row support", []Poly{poly(2, 1, 1, 1, 1, 0, 1, 1, 0, 0), poly(2, 1, 2, 0, 1+q, 1, 0, 1, 0, 0)}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, tr, err := LearnModP(context.Background(), tc.in, 2, DegRevLex, q)
			if err != nil || tr == nil {
				t.Fatalf("learning: %v, trace %v", err, tr)
			}
			if _, err := tr.ApplyModP(context.Background(), tc.in, p); !errors.Is(err, ErrTraceMismatch) {
				t.Fatalf("got %v, want ErrTraceMismatch", err)
			}
		})
	}
	t.Run("input zero modulo p", func(t *testing.T) {
		in := []Poly{poly(2, 1, 2, 0, 1, 0, 1), poly(2, p, 1, 0, 2*p, 0, 0)}
		_, tr, err := LearnModP(context.Background(), in, 2, DegRevLex, q)
		if err != nil || tr == nil {
			t.Fatalf("learning: %v, trace %v", err, tr)
		}
		if _, err := tr.ApplyModP(context.Background(), in, p); !errors.Is(err, ErrTraceMismatch) {
			t.Fatalf("got %v, want ErrTraceMismatch", err)
		}
	})
}

// TestTraceArguments covers what LearnModP and ApplyModP refuse or return without a trace.
func TestTraceArguments(t *testing.T) {
	in := []Poly{poly(2, 1, 2, 0, 1, 0, 1), poly(2, 1, 1, 1, 1, 0, 0)}
	_, tr, err := LearnModP(context.Background(), in, 2, DegRevLex, 32003)
	if err != nil || tr == nil {
		t.Fatalf("learning: %v, trace %v", err, tr)
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	for _, tc := range []struct {
		name string
		ctx  context.Context
		in   []Poly
		p    uint32
		want error
	}{
		{"fewer polynomials", context.Background(), in[:1], 7, nil},
		{"not a prime", context.Background(), in, 9, errModulus},
		{"prime too large", context.Background(), in, 2147483659, errModulus},
		{"cancelled", ctx, in, 7, context.Canceled},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := tr.ApplyModP(tc.ctx, tc.in, tc.p)
			if err == nil || errors.Is(err, ErrTraceMismatch) || tc.want != nil && !errors.Is(err, tc.want) {
				t.Fatalf("got %v, want %v", err, tc.want)
			}
		})
	}
	// No trace for the unit ideal, nor for no input.
	for _, in := range [][]Poly{{poly(2, 1, 1, 0, 1, 0, 0), poly(2, 1, 1, 0)}, nil} {
		g, tr, err := LearnModP(context.Background(), in, 2, DegRevLex, 32003)
		if err != nil || tr != nil {
			t.Fatalf("%v: basis %v, trace %v, error %v", in, g, tr, err)
		}
	}
}

// intModP reduces integer polynomials modulo p.
func intModP(in []modular.IntPoly, p uint32) []Poly {
	out := make([]Poly, len(in))
	P := big.NewInt(int64(p))
	for k, f := range in {
		out[k].Exps = slices.Clone(f.Exps)
		for _, c := range f.Coeffs {
			out[k].Coeffs = append(out[k].Coeffs, uint32(new(big.Int).Mod(c, P).Uint64()))
		}
	}
	return out
}

// TestTraceUnluckyLearningPrime learns {x^2 + a·y + 1, x^2 + (a−q)·y + 1 − q}, a = 10^30 + 7,
// modulo q. The difference of the inputs is q(y + 1), so over Q the basis is {y + 1, x^2 + 1 − a},
// but modulo q the inputs coincide: the row of their S-polynomial reduces to zero, and replays skip
// it. Modulo another prime the replay passes every check of ApplyModP and returns one input, which
// lies in the ideal and has the learned leading monomial, but is not the basis: the documented
// limit of a trace. BasisQ, whose first prime is q, must still return the basis over Q.
func TestTraceUnluckyLearningPrime(t *testing.T) {
	const q = 1073741827
	a := new(big.Int).Add(new(big.Int).Exp(big.NewInt(10), big.NewInt(30), nil), big.NewInt(7))
	in := []modular.IntPoly{
		{Exps: []uint16{2, 0, 0, 1, 0, 0}, Coeffs: []*big.Int{big.NewInt(1), a, big.NewInt(1)}},
		{Exps: []uint16{2, 0, 0, 1, 0, 0}, Coeffs: []*big.Int{big.NewInt(1), new(big.Int).Sub(a, big.NewInt(q)), big.NewInt(1 - q)}},
	}
	learned, tr, err := LearnModP(context.Background(), intModP(in, q), 2, DegRevLex, q)
	if err != nil || tr == nil {
		t.Fatalf("learning: %v, trace %v", err, tr)
	}
	for _, p := range []uint32{32003, 1000000007, 2147483647} {
		if got := checkReplay(t, tr, learned, intModP(in, p), 2, DegRevLex, p); got != replayUnlucky {
			t.Fatalf("mod %d: outcome %d, want the unlucky one", p, got)
		}
	}
	next := uint32(q)
	primes := func() uint32 {
		p := next
		for next += 2; !isPrime(next); next += 2 {
		}
		return p
	}
	got, err := BasisQ(context.Background(), in, 2, DegRevLex, modular.Options{Workers: 1, Primes: primes})
	if err != nil {
		t.Fatal(err)
	}
	c := new(big.Rat).SetInt(new(big.Int).Sub(big.NewInt(1), a))
	want := []modular.RatPoly{
		{Exps: []uint16{0, 1, 0, 0}, Coeffs: []*big.Rat{big.NewRat(1, 1), big.NewRat(1, 1)}},
		{Exps: []uint16{2, 0, 0, 0}, Coeffs: []*big.Rat{big.NewRat(1, 1), c}},
	}
	if len(got) != len(want) {
		t.Fatalf("got %d elements, want %d", len(got), len(want))
	}
	for k := range want {
		if !slices.Equal(got[k].Exps, want[k].Exps) || !slices.EqualFunc(got[k].Coeffs, want[k].Coeffs, func(x, y *big.Rat) bool { return x.Cmp(y) == 0 }) {
			t.Fatalf("element %d: got %v %v, want %v %v", k, got[k].Exps, got[k].Coeffs, want[k].Exps, want[k].Coeffs)
		}
	}
}
