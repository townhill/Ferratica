package modular

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"math/rand/v2"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
)

// ipoly builds an IntPoly from "c:e0,e1,…" terms in any order, sorting them under cmp.
func ipoly(t testing.TB, nvars int, cmp func(a, b []uint16) int, terms ...string) IntPoly {
	t.Helper()
	type tm struct {
		e []uint16
		c *big.Int
	}
	var ts []tm
	for _, s := range terms {
		cs, es, ok := strings.Cut(s, ":")
		if !ok {
			t.Fatalf("bad term %q", s)
		}
		c, ok := new(big.Int).SetString(cs, 10)
		if !ok {
			t.Fatalf("bad coefficient %q", cs)
		}
		e := make([]uint16, nvars)
		for i, x := range strings.Split(es, ",") {
			var v uint16
			fmt.Sscan(x, &v)
			e[i] = v
		}
		ts = append(ts, tm{e, c})
	}
	slices.SortFunc(ts, func(a, b tm) int { return cmp(b.e, a.e) })
	var f IntPoly
	for _, x := range ts {
		f.Exps = append(f.Exps, x.e...)
		f.Coeffs = append(f.Coeffs, x.c)
	}
	return f
}

// formatBasis prints a basis for failure messages and exact comparison.
func formatBasis(g []RatPoly, nvars int) string {
	var b strings.Builder
	for _, f := range g {
		for i, c := range f.Coeffs {
			if i > 0 {
				b.WriteString(" + ")
			}
			fmt.Fprintf(&b, "%s*%v", c.RatString(), f.Exps[i*nvars:(i+1)*nvars])
		}
		b.WriteString("\n")
	}
	return b.String()
}

func sameBasis(a, b []RatPoly) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !slices.Equal(a[i].Exps, b[i].Exps) || len(a[i].Coeffs) != len(b[i].Coeffs) {
			return false
		}
		for j := range a[i].Coeffs {
			if a[i].Coeffs[j].Cmp(b[i].Coeffs[j]) != 0 {
				return false
			}
		}
	}
	return true
}

// randomSystem returns 2-3 sparse integer polynomials in nvars variables, degree <= 3.
func randomSystem(rng *rand.Rand, nvars int, cmp func(a, b []uint16) int, maxCoeff int64) []IntPoly {
	np := 2 + rng.IntN(2)
	var out []IntPoly
	for range np {
		seen := map[string]bool{}
		type tm struct {
			e []uint16
			c *big.Int
		}
		var ts []tm
		for range 2 + rng.IntN(3) {
			e := make([]uint16, nvars)
			for d := rng.IntN(4); d > 0; d-- {
				e[rng.IntN(nvars)]++
			}
			if seen[fmt.Sprint(e)] {
				continue
			}
			seen[fmt.Sprint(e)] = true
			c := rng.Int64N(2*maxCoeff+1) - maxCoeff
			if c == 0 {
				c = 1
			}
			ts = append(ts, tm{e, big.NewInt(c)})
		}
		slices.SortFunc(ts, func(a, b tm) int { return cmp(b.e, a.e) })
		var f IntPoly
		for _, x := range ts {
			f.Exps = append(f.Exps, x.e...)
			f.Coeffs = append(f.Coeffs, x.c)
		}
		out = append(out, f)
	}
	return out
}

// TestBasisRandomSystems compares Basis with the exact big.Rat reference on random systems, for one
// worker and for eight: the results must be identical.
func TestBasisRandomSystems(t *testing.T) {
	count := 300
	if testing.Short() || raceEnabled {
		count = 60
	}
	rng := rand.New(rand.NewPCG(1, 2))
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
			// serialBelow −1 runs the per-element work on goroutines even for these small systems.
			got, err := basis(context.Background(), in, nvars, ord.cmp, refSolver(nvars, lex), Options{Workers: w, MaxPrimes: 2000}, tuning{serialBelow: -1})
			if err != nil {
				t.Fatalf("system %d (lex %v, workers %d): %v", i, lex, w, err)
			}
			if !sameBasis(got, want) {
				t.Fatalf("system %d (lex %v, workers %d):\ngot\n%swant\n%s", i, lex, w, formatBasis(got, nvars), formatBasis(want, nvars))
			}
		}
	}
}

// primeList returns an Options.Primes function that yields ps first, then random primes in
// (2^30, 2^31) that are not in ps.
func primeList(seed uint64, ps ...uint32) func() uint32 {
	rng := rand.New(rand.NewPCG(seed, 7))
	used := map[uint32]bool{}
	for _, p := range ps {
		used[p] = true
	}
	i := 0
	return func() uint32 {
		if i < len(ps) {
			i++
			return ps[i-1]
		}
		for {
			p := uint32(1<<30) | rng.Uint32N(1<<30) | 1
			if !used[p] && isPrime32(uint64(p)) {
				used[p] = true
				return p
			}
		}
	}
}

// recordingSolver wraps a solver and records the primes it was called with.
type recordingSolver struct {
	mu     sync.Mutex
	primes []uint32
	inner  Solver
}

func (s *recordingSolver) solve(ctx context.Context, in []ModPoly, p uint32) ([]ModPoly, error) {
	s.mu.Lock()
	s.primes = append(s.primes, p)
	s.mu.Unlock()
	return s.inner(ctx, in, p)
}

const (
	p1 = 1073741827 // primes in (2^30, 2^31)
	p2 = 1073741831
	p3 = 2147483647
)

func rat(s string) *big.Rat {
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		panic(s)
	}
	return r
}

// TestBasisUnluckyPrimes starts the prime sequence with unlucky primes. Variables x, y with x > y,
// degrevlex; elements in increasing order of leading monomial.
func TestBasisUnluckyPrimes(t *testing.T) {
	cmp := degrevlexCmp
	bigP := new(big.Int).Mul(big.NewInt(p1), big.NewInt(p2))
	pp1 := new(big.Int).Add(big.NewInt(p1), big.NewInt(1)).String()
	tests := []struct {
		name   string
		in     []IntPoly
		primes []uint32
		want   []RatPoly
		skip   uint32 // a prime the solver must never see
	}{
		{
			// Pauer Example 4 (p.476): {x + p1·p2, x·y}. Modulo p1 and p2 the basis is {x}; over Q it
			// is {y, x + p1·p2}, since y·(x + P) − x·y = P·y.
			name: "Pauer example 4",
			in: []IntPoly{
				ipoly(t, 2, cmp, "1:1,0", bigP.String()+":0,0"),
				ipoly(t, 2, cmp, "1:1,1"),
			},
			primes: []uint32{p1, p2},
			want: []RatPoly{
				{Exps: []uint16{0, 1}, Coeffs: []*big.Rat{rat("1")}},
				{Exps: []uint16{1, 0, 0, 0}, Coeffs: []*big.Rat{rat("1"), new(big.Rat).SetInt(bigP)}},
			},
		},
		{
			// The counterexample to IPS Thm 2.4: {y + x, y + (p+1)x − 1}. Modulo p the second minus
			// the first is −1, so the basis is {1}; over Q, (p+1)·(x + y) − f2 = p·y + 1 gives
			// {y + 1/p, x − 1/p}.
			name: "IPS counterexample",
			in: []IntPoly{
				ipoly(t, 2, cmp, "1:1,0", "1:0,1"),
				ipoly(t, 2, cmp, pp1+":1,0", "1:0,1", "-1:0,0"),
			},
			primes: []uint32{p1},
			want: []RatPoly{
				{Exps: []uint16{0, 1, 0, 0}, Coeffs: []*big.Rat{rat("1"), rat(fmt.Sprintf("1/%d", p1))}},
				{Exps: []uint16{1, 0, 0, 0}, Coeffs: []*big.Rat{rat("1"), rat(fmt.Sprintf("-1/%d", p1))}},
			},
		},
		{
			// p3 divides the leading coefficient of p3·x − 1, so it must be skipped: modulo p3 the
			// input would be the unit ideal. Over Q: {y − 1, x − 1/p3}.
			name: "leading coefficient",
			in: []IntPoly{
				ipoly(t, 2, cmp, fmt.Sprint(p3)+":1,0", "-1:0,0"),
				ipoly(t, 2, cmp, "1:0,1", "-1:0,0"),
			},
			primes: []uint32{p3},
			skip:   p3,
			want: []RatPoly{
				{Exps: []uint16{0, 1, 0, 0}, Coeffs: []*big.Rat{rat("1"), rat("-1")}},
				{Exps: []uint16{1, 0, 0, 0}, Coeffs: []*big.Rat{rat("1"), rat(fmt.Sprintf("-1/%d", p3))}},
			},
		},
	}
	for _, tc := range tests {
		ref, err := refBasisQ(tc.in, 2, false)
		if err != nil {
			t.Fatal(err)
		}
		if !sameBasis(ref, tc.want) {
			t.Fatalf("%s: the hand computation disagrees with the reference:\nhand\n%sreference\n%s", tc.name, formatBasis(tc.want, 2), formatBasis(ref, 2))
		}
		for _, w := range []int{1, 2, 8} {
			for seed := range uint64(5) {
				rs := &recordingSolver{inner: refSolver(2, false)}
				opt := Options{Workers: w, MaxPrimes: 200, Primes: primeList(seed, tc.primes...)}
				got, err := Basis(context.Background(), tc.in, 2, cmp, rs.solve, opt)
				if err != nil {
					t.Fatalf("%s (workers %d): %v", tc.name, w, err)
				}
				if !sameBasis(got, tc.want) {
					t.Fatalf("%s (workers %d, seed %d):\ngot\n%swant\n%s", tc.name, w, seed, formatBasis(got, 2), formatBasis(tc.want, 2))
				}
				if tc.skip != 0 && slices.Contains(rs.primes, tc.skip) {
					t.Fatalf("%s: the solver was called modulo %d", tc.name, tc.skip)
				}
			}
		}
	}
}

func TestBasisEmptyAndZeroInput(t *testing.T) {
	never := func(context.Context, []ModPoly, uint32) ([]ModPoly, error) {
		return nil, errors.New("the solver must not be called")
	}
	for _, in := range [][]IntPoly{nil, {{}}, {{}, {}}} {
		got, err := Basis(context.Background(), in, 2, degrevlexCmp, never, Options{})
		if err != nil || got == nil || len(got) != 0 {
			t.Fatalf("Basis(%v) = %v, %v; want an empty basis", in, got, err)
		}
	}
}

func TestBasisUnitIdeal(t *testing.T) {
	cmp := degrevlexCmp
	in := []IntPoly{ipoly(t, 2, cmp, "3:1,0", "1:0,0"), ipoly(t, 2, cmp, "5:1,0", "2:0,0")}
	got, err := Basis(context.Background(), in, 2, cmp, refSolver(2, false), Options{Workers: 3})
	if err != nil {
		t.Fatal(err)
	}
	want := []RatPoly{{Exps: []uint16{0, 0}, Coeffs: []*big.Rat{rat("1")}}}
	if !sameBasis(got, want) {
		t.Fatalf("got\n%swant {1}", formatBasis(got, 2))
	}
}

func TestBasisInvalidArguments(t *testing.T) {
	cmp := degrevlexCmp
	s := refSolver(2, false)
	good := ipoly(t, 2, cmp, "1:1,0", "1:0,0")
	for _, tc := range []struct {
		name string
		in   []IntPoly
		opt  Options
	}{
		{"exponent length", []IntPoly{{Exps: []uint16{1}, Coeffs: []*big.Int{big.NewInt(1)}}}, Options{}},
		{"zero coefficient", []IntPoly{{Exps: []uint16{1, 0}, Coeffs: []*big.Int{big.NewInt(0)}}}, Options{}},
		{"increasing order", []IntPoly{ipoly(t, 2, func(a, b []uint16) int { return -cmp(a, b) }, "1:1,0", "1:0,0")}, Options{}},
		{"composite prime", []IntPoly{good}, Options{Primes: func() uint32 { return 1 << 30 }}},
		{"repeated prime", []IntPoly{good}, Options{Primes: func() uint32 { return p1 }, Workers: 2}},
	} {
		if _, err := Basis(context.Background(), tc.in, 2, cmp, s, tc.opt); err == nil {
			t.Errorf("%s: no error", tc.name)
		}
	}
}

// A solver that never agrees with itself (a different answer modulo every prime) never
// stabilises.
func TestBasisMaxPrimes(t *testing.T) {
	cmp := degrevlexCmp
	in := []IntPoly{ipoly(t, 2, cmp, "1:1,0", "1:0,0")}
	var mu sync.Mutex
	n := uint32(0)
	wild := func(_ context.Context, _ []ModPoly, p uint32) ([]ModPoly, error) {
		mu.Lock()
		defer mu.Unlock()
		n++
		return []ModPoly{{Exps: []uint16{1, 0, 0, 0}, Coeffs: []uint32{1, n % p}}}, nil
	}
	_, err := Basis(context.Background(), in, 2, cmp, wild, Options{Workers: 4, MaxPrimes: 40})
	if !errors.Is(err, ErrNotStabilised) {
		t.Fatalf("err = %v, want ErrNotStabilised", err)
	}
}

func TestBasisSolverError(t *testing.T) {
	cmp := degrevlexCmp
	in := []IntPoly{ipoly(t, 2, cmp, "1:1,0", "1:0,0")}
	boom := errors.New("boom")
	// The first batch is the single prime p1, solved correctly ({x + 1}). The solver fails
	// modulo p2, in the second batch; the call for the other prime of that batch waits until Basis
	// cancels it.
	failing := func(ctx context.Context, _ []ModPoly, p uint32) ([]ModPoly, error) {
		switch p {
		case p1:
			return []ModPoly{{Exps: []uint16{1, 0, 0, 0}, Coeffs: []uint32{1, 1}}}, nil
		case p2:
			return nil, boom
		}
		<-ctx.Done()
		return nil, ctx.Err()
	}
	start := time.Now()
	_, err := Basis(context.Background(), in, 2, cmp, failing, Options{Workers: 4, Primes: primeList(1, p1, p2)})
	if !errors.Is(err, boom) {
		t.Fatalf("err = %v, want boom", err)
	}
	if d := time.Since(start); d > 5*time.Second {
		t.Fatalf("took %v", d)
	}
	bad := func(context.Context, []ModPoly, uint32) ([]ModPoly, error) {
		return []ModPoly{{Exps: []uint16{1, 0}, Coeffs: []uint32{2}}}, nil // not monic
	}
	if _, err := Basis(context.Background(), in, 2, cmp, bad, Options{Workers: 1}); err == nil {
		t.Fatal("a non-monic modular basis was accepted")
	}
}

// TestBasisSolverPanic: a panic in a solver goroutine reaches the caller of Basis with its value,
// after the sibling solves of its batch are cancelled, instead of ending the process.
func TestBasisSolverPanic(t *testing.T) {
	cmp := degrevlexCmp
	in := []IntPoly{ipoly(t, 2, cmp, "1:1,0", "1:0,0")}
	type sentinel struct{ p uint32 }
	panicking := func(ctx context.Context, _ []ModPoly, p uint32) ([]ModPoly, error) {
		switch p {
		case p1:
			return []ModPoly{{Exps: []uint16{1, 0, 0, 0}, Coeffs: []uint32{1, 1}}}, nil
		case p2:
			panic(sentinel{p})
		}
		<-ctx.Done()
		return nil, ctx.Err()
	}
	got := func() (v any) {
		defer func() { v = recover() }()
		_, err := Basis(context.Background(), in, 2, cmp, panicking, Options{Workers: 4, Primes: primeList(1, p1, p2)})
		t.Errorf("Basis returned (err = %v) instead of panicking", err)
		return nil
	}()
	if got != (sentinel{p2}) {
		t.Fatalf("recovered %v, want the solver's panic value %v", got, sentinel{p2})
	}
}

// TestPanicRelay: of several panicking workers the first value is raised again, once, and
// onPanic runs once.
func TestPanicRelay(t *testing.T) {
	var relay panicRelay
	calls := 0
	var mu sync.Mutex
	var wg sync.WaitGroup
	for w := range 8 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			defer relay.catch(func() { mu.Lock(); calls++; mu.Unlock() })
			if w%2 == 0 {
				panic(w)
			}
		}()
	}
	wg.Wait()
	if calls != 1 {
		t.Errorf("onPanic ran %d times, want 1", calls)
	}
	v := func() (v any) {
		defer func() { v = recover() }()
		relay.rethrow()
		return nil
	}()
	if w, ok := v.(int); !ok || w%2 != 0 {
		t.Errorf("rethrow raised %v, want one of the workers' values", v)
	}
	var quiet panicRelay
	quiet.rethrow() // no panic recorded: no panic raised
}

// TestBasisCancellation: cancelling ctx makes Basis return ctx.Err() promptly, whether the solver
// is running or the cancellation came first.
func TestBasisCancellation(t *testing.T) {
	cmp := degrevlexCmp
	in := []IntPoly{ipoly(t, 2, cmp, "1:1,0", "1:0,0")}
	blocking := func(ctx context.Context, _ []ModPoly, _ uint32) ([]ModPoly, error) {
		<-ctx.Done()
		return nil, ctx.Err()
	}
	ctx, cancel := context.WithCancel(context.Background())
	time.AfterFunc(50*time.Millisecond, cancel)
	start := time.Now()
	_, err := Basis(ctx, in, 2, cmp, blocking, Options{Workers: 4})
	if !errors.Is(err, context.Canceled) {
		t.Fatalf("err = %v, want context.Canceled", err)
	}
	if d := time.Since(start); d > 2*time.Second {
		t.Fatalf("cancellation took %v", d)
	}
	ctx, cancel2 := context.WithTimeout(context.Background(), 30*time.Millisecond)
	defer cancel2()
	_, err = Basis(ctx, in, 2, cmp, blocking, Options{Workers: 2})
	if !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("err = %v, want context.DeadlineExceeded", err)
	}
	done, cancel3 := context.WithCancel(context.Background())
	cancel3()
	if _, err := Basis(done, in, 2, cmp, refSolver(2, false), Options{}); !errors.Is(err, context.Canceled) {
		t.Fatalf("err = %v, want context.Canceled", err)
	}
}
