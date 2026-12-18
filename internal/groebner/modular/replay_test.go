package modular

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"math/rand/v2"
	"sync"
	"testing"
)

// countingSolver wraps a solver and records the primes it was called with.
type countingSolver struct {
	mu     sync.Mutex
	primes []uint32
	inner  Solver
}

func (s *countingSolver) solve(ctx context.Context, in []ModPoly, p uint32) ([]ModPoly, error) {
	s.mu.Lock()
	s.primes = append(s.primes, p)
	s.mu.Unlock()
	return s.inner(ctx, in, p)
}

func (s *countingSolver) calls() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return len(s.primes)
}

// learnerWith returns a Learner that solves with solve and returns replay.
func learnerWith(solve, replay Solver) Learner {
	return func(ctx context.Context, in []ModPoly, p uint32) ([]ModPoly, Solver, error) {
		g, err := solve(ctx, in, p)
		return g, replay, err
	}
}

// TestReplayExact replays with the reference solver itself, a replay that never misses: the result
// must be the reference basis, the Solver must be called only for the pTest witnesses, and every
// other prime but the first must be replayed.
func TestReplayExact(t *testing.T) {
	count := 60
	if testing.Short() || raceEnabled {
		count = 15
	}
	rng := rand.New(rand.NewPCG(31, 41))
	replayedSome := false
	for i := range count {
		nvars := 2 + rng.IntN(2)
		lex := rng.IntN(3) == 0
		ord := order{nvars, lex}
		in := randomSystem(rng, nvars, ord.cmp, 1_000_000)
		want, err := refBasisQ(in, nvars, lex)
		if err != nil {
			t.Fatalf("system %d: reference: %v", i, err)
		}
		for _, w := range []int{1, 8} {
			solver := &countingSolver{inner: refSolver(nvars, lex)}
			replay := &countingSolver{inner: refSolver(nvars, lex)}
			st := &stats{}
			opt := Options{Workers: w, MaxPrimes: 2000, Learn: learnerWith(refSolver(nvars, lex), replay.solve)}
			got, err := basis(context.Background(), in, nvars, ord.cmp, solver.solve, opt, tuning{st: st})
			if err != nil {
				t.Fatalf("system %d (workers %d): %v", i, w, err)
			}
			if !sameBasis(got, want) {
				t.Fatalf("system %d (workers %d):\ngot\n%swant\n%s", i, w, formatBasis(got, nvars), formatBasis(want, nvars))
			}
			if solver.calls() != st.tested {
				t.Fatalf("system %d (workers %d): the Solver ran %d times for %d pTests", i, w, solver.calls(), st.tested)
			}
			if st.missed != 0 || st.abandoned != 0 || replay.calls() != st.replayed {
				t.Fatalf("system %d (workers %d): missed %d, abandoned %d, replay calls %d, replayed %d", i, w, st.missed, st.abandoned, replay.calls(), st.replayed)
			}
			if st.learned+st.replayed+st.tested != st.solved {
				t.Fatalf("system %d (workers %d): learned %d + replayed %d + tested %d != solved %d", i, w, st.learned, st.replayed, st.tested, st.solved)
			}
			replayedSome = replayedSome || st.replayed > 0
		}
	}
	if !replayedSome {
		t.Fatal("no system needed a replay")
	}
}

// TestReplayAlwaysMisses uses a replay that fits no prime: every prime is solved in full, the
// replay is replaced after replayMissesToSwitch misses in a row, and the result is unchanged.
func TestReplayAlwaysMisses(t *testing.T) {
	rng := rand.New(rand.NewPCG(5, 9))
	for i := range 10 {
		nvars := 2 + rng.IntN(2)
		ord := order{nvars, false}
		in := randomSystem(rng, nvars, ord.cmp, 1_000_000)
		want, err := refBasisQ(in, nvars, false)
		if err != nil {
			t.Fatalf("system %d: reference: %v", i, err)
		}
		miss := func(context.Context, []ModPoly, uint32) ([]ModPoly, error) {
			return nil, fmt.Errorf("wrapped: %w", ErrReplayMismatch)
		}
		for _, w := range []int{1, 8} {
			st := &stats{}
			opt := Options{Workers: w, MaxPrimes: 2000, Learn: learnerWith(refSolver(nvars, false), miss)}
			got, err := basis(context.Background(), in, nvars, ord.cmp, refSolver(nvars, false), opt, tuning{st: st})
			if err != nil {
				t.Fatalf("system %d (workers %d): %v", i, w, err)
			}
			if !sameBasis(got, want) {
				t.Fatalf("system %d (workers %d): wrong basis", i, w)
			}
			if st.replayed != 0 || st.missed+st.learned < st.solved-st.tested {
				t.Fatalf("system %d (workers %d): replayed %d, missed %d, learned %d, solved %d, tested %d", i, w, st.replayed, st.missed, st.learned, st.solved, st.tested)
			}
			if st.missed >= replayMissesToSwitch && st.relearned == 0 {
				t.Fatalf("system %d (workers %d): %d misses and no new replay", i, w, st.missed)
			}
		}
	}
}

// TestReplayError: an error other than ErrReplayMismatch from a replay ends Basis with it. The
// 31-digit coefficient takes more than two primes to reconstruct, so a replay must run.
func TestReplayError(t *testing.T) {
	cmp := degrevlexCmp
	in := []IntPoly{ipoly(t, 2, cmp, "3:2,0", "1000000000000000000000000000007:0,1", "1:0,0"), ipoly(t, 2, cmp, "7:1,1", "1:1,0")}
	boom := errors.New("boom")
	fail := func(context.Context, []ModPoly, uint32) ([]ModPoly, error) { return nil, boom }
	for seed := range uint64(10) {
		opt := Options{Workers: 1, Primes: primeList(seed), Learn: learnerWith(refSolver(2, false), fail)}
		if _, err := Basis(context.Background(), in, 2, cmp, refSolver(2, false), opt); !errors.Is(err, boom) {
			t.Fatalf("seed %d: got %v, want an error wrapping %v", seed, err, boom)
		}
	}
}

// TestReplayUnluckyLearningPrime learns modulo p1 the system {x^2 + a·y + 1, x^2 + (a−p1)·y + 1 − p1}
// with a = 10^30 + 7. Its basis over Q is {y + 1, x^2 + 1 − a}: the difference of the inputs is
// p1(y + 1). Modulo p1 the inputs coincide, so the learned computation drops that element; the
// replay below repeats the omission the way package groebner's does, returning the first input, a
// consistent wrong basis {x^2 + a·y + 1} that the replayed primes reconstruct. Only the witnesses,
// solved in full, see y + 1: Basis must abandon the replays and still return the basis over Q. The
// coefficient a makes both bases need several primes, so the replays have a class to fill.
func TestReplayUnluckyLearningPrime(t *testing.T) {
	cmp := degrevlexCmp
	a := new(big.Int).Add(new(big.Int).Exp(big.NewInt(10), big.NewInt(30), nil), big.NewInt(7))
	am := new(big.Int).Sub(a, big.NewInt(p1))
	in := []IntPoly{
		ipoly(t, 2, cmp, "1:2,0", a.String()+":0,1", "1:0,0"),
		ipoly(t, 2, cmp, "1:2,0", am.String()+":0,1", fmt.Sprint(1-p1)+":0,0"),
	}
	want := []RatPoly{
		{Exps: []uint16{0, 1, 0, 0}, Coeffs: []*big.Rat{rat("1"), rat("1")}},
		{Exps: []uint16{2, 0, 0, 0}, Coeffs: []*big.Rat{rat("1"), new(big.Rat).SetInt(new(big.Int).Sub(big.NewInt(1), a))}},
	}
	ref, err := refBasisQ(in, 2, false)
	if err != nil {
		t.Fatal(err)
	}
	if !sameBasis(ref, want) {
		t.Fatalf("the hand computation disagrees with the reference:\nhand\n%sreference\n%s", formatBasis(want, 2), formatBasis(ref, 2))
	}
	dropped := func(_ context.Context, in []ModPoly, p uint32) ([]ModPoly, error) {
		return []ModPoly{in[0]}, nil // monic, sorted: x^2 + a·y + 1 modulo p
	}
	for _, w := range []int{1, 2, 8} {
		for seed := range uint64(5) {
			st := &stats{}
			opt := Options{Workers: w, MaxPrimes: 200, Primes: primeList(seed, p1), Learn: learnerWith(refSolver(2, false), dropped)}
			got, err := basis(context.Background(), in, 2, cmp, refSolver(2, false), opt, tuning{st: st})
			if err != nil {
				t.Fatalf("workers %d, seed %d: %v", w, seed, err)
			}
			if !sameBasis(got, want) {
				t.Fatalf("workers %d, seed %d:\ngot\n%swant\n%s", w, seed, formatBasis(got, 2), formatBasis(want, 2))
			}
			if st.replayed == 0 || st.abandoned != 1 {
				t.Fatalf("workers %d, seed %d: replayed %d, abandoned %d", w, seed, st.replayed, st.abandoned)
			}
		}
	}
}
