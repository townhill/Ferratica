package groebner

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"slices"
	"sync"
	"testing"
	"time"
)

var testPrimes = []uint32{2, 3, 7, 32003, 2147483629}

var testOrders = []Order{DegRevLex, DegLex, Lex}

// referenceBudget bounds the work of the reference engine per random system (merged terms).
const referenceBudget = 2_000_000

func (o Order) String() string {
	switch o {
	case DegRevLex:
		return "degrevlex"
	case DegLex:
		return "deglex"
	case Lex:
		return "lex"
	}
	return fmt.Sprintf("Order(%d)", int(o))
}

// randomSystem draws 2-4 polynomials of 1-4 terms of total degree <= 4 in nvars variables, with
// arbitrary uint32 coefficients and, now and then, a repeated monomial. Mostly there are at most
// nvars polynomials (more give the unit ideal too often to test much).
func randomSystem(rng *rand.Rand, nvars int) []Poly {
	npolys := min(4, 2+rng.IntN(max(1, nvars-1)))
	if rng.IntN(4) == 0 {
		npolys = min(4, nvars+1)
	}
	in := make([]Poly, npolys)
	for k := range in {
		nt := 1 + rng.IntN(4)
		for range nt {
			e := make([]uint16, nvars)
			for range rng.IntN(5) {
				e[rng.IntN(nvars)]++
			}
			c := rng.Uint32()
			if rng.IntN(4) == 0 {
				c = uint32(1 + rng.IntN(3))
			}
			in[k].Exps = append(in[k].Exps, e...)
			in[k].Coeffs = append(in[k].Coeffs, c)
			if rng.IntN(8) == 0 { // the same monomial again
				in[k].Exps = append(in[k].Exps, e...)
				in[k].Coeffs = append(in[k].Coeffs, rng.Uint32())
			}
		}
	}
	return in
}

func polysEqual(a, b []Poly) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if !slices.Equal(a[k].Exps, b[k].Exps) || !slices.Equal(a[k].Coeffs, b[k].Coeffs) {
			return false
		}
	}
	return true
}

// TestRandomSystemsAgainstReference compares BasisModP with the reference Buchberger engine on
// random small systems in all three orders. Reduced bases are unique, so they must be identical.
func TestRandomSystemsAgainstReference(t *testing.T) {
	n := 200
	if testing.Short() {
		n = 40
	}
	for _, ord := range testOrders {
		for _, p := range testPrimes {
			t.Run(fmt.Sprintf("%v/p=%d", ord, p), func(t *testing.T) {
				rng := rand.New(rand.NewPCG(uint64(p), uint64(ord)+1))
				skipped := 0
				for trial := range n {
					nvars := 2 + rng.IntN(3)
					in := randomSystem(rng, nvars)
					ref, ok := referenceBasis(in, nvars, ord, p, referenceBudget)
					if !ok {
						skipped++
						continue
					}
					want := toPolys(ref)
					got, err := BasisModP(context.Background(), in, nvars, ord, p)
					if err != nil {
						t.Fatalf("trial %d: %v", trial, err)
					}
					if !polysEqual(got, want) {
						t.Fatalf("trial %d, %d vars, input %v:\n got %v\nwant %v", trial, nvars, in, got, want)
					}
				}
				if 10*skipped > n {
					t.Fatalf("the reference gave up on %d of %d systems", skipped, n)
				}
				t.Logf("%d systems compared, %d beyond the reference's budget", n-skipped, skipped)
			})
		}
	}
}

// poly builds a polynomial from (coefficient, exponents...) groups.
func poly(nvars int, terms ...int) Poly {
	var f Poly
	for k := 0; k < len(terms); k += nvars + 1 {
		f.Coeffs = append(f.Coeffs, uint32(terms[k]))
		for v := range nvars {
			f.Exps = append(f.Exps, uint16(terms[k+1+v]))
		}
	}
	return f
}

func TestEdgeCases(t *testing.T) {
	const p = 32003
	one2 := []Poly{poly(2, 1, 0, 0)}
	for _, tc := range []struct {
		name  string
		in    []Poly
		nvars int
		p     uint32
		want  []Poly
	}{
		{"unit ideal", []Poly{poly(2, 1, 1, 0, 1, 0, 0), poly(2, 1, 1, 0)}, 2, p, one2},
		{"constant input", []Poly{poly(2, 5, 1, 1), poly(2, 7, 0, 0)}, 2, p, one2},
		{"empty", nil, 2, p, nil},
		{"all zero", []Poly{{}, poly(2, 0, 1, 0, p, 0, 1)}, 2, p, nil},
		{"one polynomial made monic", []Poly{poly(2, 3, 0, 1, 6, 2, 0)}, 2, p,
			[]Poly{poly(2, 1, 2, 0, (p+1)/2, 0, 1)}},
		{"repeated monomials cancel", []Poly{poly(2, 1, 1, 0, 1, 1, 0, p-2, 1, 0, 4, 0, 1)}, 2, p,
			[]Poly{poly(2, 1, 0, 1)}},
		{"coefficients >= p", []Poly{poly(1, p+2, 1, 2*p+4, 0)}, 1, p, []Poly{poly(1, 1, 1, 2, 0)}},
		// gcd((x^2-1)(x-2), (x-1)(x+3)) = x - 1
		{"one variable: the gcd", []Poly{poly(1, 1, 3, p-2, 2, p-1, 1, 2, 0), poly(1, 1, 2, 2, 1, p-3, 0)}, 1, p,
			[]Poly{poly(1, 1, 1, p-1, 0)}},
		{"principal ideal", []Poly{poly(3, 2, 1, 1, 1, 4, 0, 0, 2)}, 3, p, []Poly{poly(3, 1, 1, 1, 1, 2, 0, 0, 2)}},
		// {y^2 - 1, x - y}, listed by increasing leading monomial: x < y^2.
		{"already reduced", []Poly{poly(2, 1, 0, 2, p-1, 0, 0), poly(2, 1, 1, 0, p-1, 0, 1)}, 2, p,
			[]Poly{poly(2, 1, 1, 0, p-1, 0, 1), poly(2, 1, 0, 2, p-1, 0, 0)}},
		{"no variables, nonzero", []Poly{{Coeffs: []uint32{0}}, {Coeffs: []uint32{3}}}, 0, p,
			[]Poly{{Exps: []uint16{}, Coeffs: []uint32{1}}}},
		{"no variables, zero", []Poly{{Coeffs: []uint32{p}}}, 0, p, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := BasisModP(context.Background(), tc.in, tc.nvars, DegRevLex, tc.p)
			if err != nil {
				t.Fatal(err)
			}
			if tc.want == nil && got != nil {
				t.Fatalf("got %v, want nil", got)
			}
			if !polysEqual(got, tc.want) {
				t.Fatalf("got %v, want %v", got, tc.want)
			}
		})
	}
}

// TestPEqualsTwo: x^2 + 1 and x*y + y over GF(2). x^2 + 1 = (x+1)^2 and x*y + y = (x+1)*y; the
// reduced basis is {x*y + y, x^2 + 1} (y^2 is not in the ideal).
func TestPEqualsTwo(t *testing.T) {
	in := []Poly{poly(2, 1, 2, 0, 1, 0, 0), poly(2, 1, 1, 1, 1, 0, 1)}
	got, err := BasisModP(context.Background(), in, 2, DegRevLex, 2)
	if err != nil {
		t.Fatal(err)
	}
	want := []Poly{poly(2, 1, 1, 1, 1, 0, 1), poly(2, 1, 2, 0, 1, 0, 0)}
	if !polysEqual(got, want) {
		t.Fatalf("got %v, want %v", got, want)
	}
}

func TestErrors(t *testing.T) {
	ctx := context.Background()
	x := []Poly{poly(1, 1, 1)}
	for _, p := range []uint32{0, 1, 4, 32001, 1 << 31, 2147483659, 4294967291} {
		if _, err := BasisModP(ctx, x, 1, DegRevLex, p); !errors.Is(err, errModulus) {
			t.Errorf("p = %d: got %v, want the modulus error", p, err)
		}
	}
	if _, err := BasisModP(ctx, x, 1, Order(7), 7); err == nil {
		t.Error("an unknown order was accepted")
	}
	if _, err := BasisModP(ctx, []Poly{{Exps: []uint16{1, 2, 3}, Coeffs: []uint32{1}}}, 2, Lex, 7); err == nil {
		t.Error("a polynomial with the wrong number of exponents was accepted")
	}
	if _, err := BasisModP(ctx, x, -1, Lex, 7); err == nil {
		t.Error("a negative number of variables was accepted")
	}
}

func TestErrDegree(t *testing.T) {
	ctx := context.Background()
	for _, tc := range []struct {
		name string
		in   []Poly
	}{
		{"input term", []Poly{poly(2, 1, 40000, 40000)}},
		{"pair lcm", []Poly{poly(2, 1, 65535, 0, 1, 0, 1), poly(2, 1, 1, 1)}},
		{"row multiple in lex", []Poly{poly(2, 1, 1, 0, 1, 0, 65535), poly(2, 1, 2, 0, 1, 0, 0)}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := BasisModP(ctx, tc.in, 2, Lex, 32003)
			if !errors.Is(err, ErrDegree) {
				t.Fatalf("got %v, want ErrDegree", err)
			}
		})
	}
	// Degree 65535 itself is representable.
	got, err := BasisModP(ctx, []Poly{poly(2, 3, 65535, 0, 1, 0, 1)}, 2, Lex, 32003)
	if err != nil || len(got) != 1 || got[0].Exps[0] != 65535 {
		t.Fatalf("got %v, %v", got, err)
	}
}

// manyVariableSystem returns binomials x_i*x_{i+1} - x_{i+64 mod n} and x_i^2 - x_i for every
// seventh i, and three random binomials, in nvars variables.
func manyVariableSystem(nvars int) []Poly {
	rng := rand.New(rand.NewPCG(uint64(nvars), 9))
	var in []Poly
	for i := 0; i < nvars; i += 7 {
		e := make([]uint16, 2*nvars)
		e[i]++
		e[(i+1)%nvars]++
		e[nvars+(i+64)%nvars]++
		in = append(in, Poly{Exps: e, Coeffs: []uint32{1, 32002}})
		f := make([]uint16, 2*nvars)
		f[i] = 2
		f[nvars+i] = 1
		in = append(in, Poly{Exps: f, Coeffs: []uint32{1, 32002}})
	}
	for range 3 {
		e := make([]uint16, 2*nvars)
		e[rng.IntN(nvars)]++
		e[rng.IntN(nvars)]++
		e[nvars+rng.IntN(nvars)]++
		in = append(in, Poly{Exps: e, Coeffs: []uint32{rng.Uint32(), rng.Uint32()}})
	}
	return in
}

// TestManyVariables runs systems in 63 to 130 variables, where the divisibility masks have one
// bit per variable or fold variables together, against the reference engine.
func TestManyVariables(t *testing.T) {
	for _, nvars := range []int{63, 64, 65, 70, 130} {
		t.Run(fmt.Sprint(nvars), func(t *testing.T) {
			in := manyVariableSystem(nvars)
			for _, ord := range testOrders {
				if nvars >= 70 && ord != Lex && (raceEnabled || testing.Short()) {
					continue // the reference takes over a second here
				}
				ref, ok := referenceBasis(in, nvars, ord, 32003, 0)
				if !ok {
					t.Fatal("the reference gave up")
				}
				want := toPolys(ref)
				got, err := BasisModP(context.Background(), in, nvars, ord, 32003)
				if err != nil {
					t.Fatal(err)
				}
				if !polysEqual(got, want) {
					t.Fatalf("%v: got %d elements, want %d", ord, len(got), len(want))
				}
			}
		})
	}
}

// TestCancellation: a cancelled context is reported before any work, and a deadline during a
// long computation ends it promptly.
func TestCancellation(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := BasisModP(ctx, []Poly{poly(1, 1, 1)}, 1, DegRevLex, 7); !errors.Is(err, context.Canceled) {
		t.Fatalf("got %v, want context.Canceled", err)
	}
	in, nvars := benchSystemModP(t, "katsura8")
	ctx, cancel = context.WithTimeout(context.Background(), 20*time.Millisecond)
	defer cancel()
	start := time.Now()
	_, err := BasisModP(ctx, in, nvars, DegRevLex, benchPrime)
	if !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("got %v, want context.DeadlineExceeded", err)
	}
	if late := time.Since(start); late > 500*time.Millisecond {
		t.Fatalf("returned %v after the start, deadline 20ms", late)
	}
}

// TestConcurrentCalls runs the same systems from many goroutines and checks that every call
// returns the sequential result (run it with -race).
func TestConcurrentCalls(t *testing.T) {
	rng := rand.New(rand.NewPCG(5, 5))
	var systems [][]Poly
	var want [][]Poly
	for range 16 {
		in := randomSystem(rng, 3)
		got, err := BasisModP(context.Background(), in, 3, DegRevLex, 32003)
		if err != nil {
			t.Fatal(err)
		}
		systems, want = append(systems, in), append(want, got)
	}
	var wg sync.WaitGroup
	errs := make(chan error, 8*len(systems))
	for g := range 8 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for k := range systems {
				k := (k + g) % len(systems)
				got, err := BasisModP(context.Background(), systems[k], 3, DegRevLex, 32003)
				if err != nil {
					errs <- err
					return
				}
				if !polysEqual(got, want[k]) {
					errs <- fmt.Errorf("system %d: a concurrent call differs", k)
					return
				}
			}
		}()
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Error(err)
	}
}

// TestInputNotModified checks that BasisModP leaves its input alone.
func TestInputNotModified(t *testing.T) {
	in := []Poly{poly(2, 5, 0, 1, 7, 2, 0, 9, 0, 1), poly(2, 3, 1, 1, 100000, 0, 0)}
	saved := make([]Poly, len(in))
	for k, f := range in {
		saved[k] = Poly{slices.Clone(f.Exps), slices.Clone(f.Coeffs)}
	}
	if _, err := BasisModP(context.Background(), in, 2, Lex, 7); err != nil {
		t.Fatal(err)
	}
	if !polysEqual(in, saved) {
		t.Fatalf("input changed: %v, was %v", in, saved)
	}
}
