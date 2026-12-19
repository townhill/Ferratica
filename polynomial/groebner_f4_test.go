package polynomial

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"runtime"
	"strings"
	"testing"
	"time"

	"ferratica/internal/groebner/benchdata"
)

// gbBothMethods runs the F4 route and the exact Buchberger route on one problem and requires the
// same reduced basis, or an error from both. Over Q the default route races the two engines, so the
// multi-modular route is also run on its own and compared.
func gbBothMethods(t *testing.T, polys, vars []string, order string, modulus *big.Int) []string {
	t.Helper()
	f4, errF4 := GroebnerBasisStringsMethod(polys, vars, order, modulus, GroebnerMethodF4)
	bb, errBB := GroebnerBasisStringsMethod(polys, vars, order, modulus, GroebnerMethodBuchberger)
	if (errF4 == nil) != (errBB == nil) {
		t.Errorf("%v %s mod %v: f4 error %v, buchberger error %v", polys, order, modulus, errF4, errBB)
		return nil
	}
	if strings.Join(f4, "; ") != strings.Join(bb, "; ") {
		t.Errorf("%v %s mod %v:\n f4         %v\n buchberger %v", polys, order, modulus, f4, bb)
	}
	if mod, ok := gbModularOnly(t, polys, vars, order, modulus); ok && strings.Join(mod, "; ") != strings.Join(bb, "; ") {
		t.Errorf("%v %s over Q:\n modular    %v\n buchberger %v", polys, order, mod, bb)
	}
	return f4
}

// gbModularOnly runs the multi-modular route alone, for a problem over Q in a degree order.
func gbModularOnly(t *testing.T, polys, vars []string, order string, modulus *big.Int) ([]string, bool) {
	t.Helper()
	kind, err := gbOrderKind(order)
	if modulus != nil || err != nil {
		return nil, false
	}
	if _, ok := gbF4Order(kind); !ok {
		return nil, false
	}
	inputs, err := gbParseInputs(polys, vars)
	if err != nil {
		return nil, false
	}
	basis, err := groebnerF4Rationals(context.Background(), inputs, vars, kind, nil)
	if err != nil {
		t.Errorf("%v %s: modular route: %v", polys, order, err)
		return nil, false
	}
	return basis, true
}

// TestGroebnerExactMeter: the metered exact engine returns the context's error when cancelled, and
// otherwise the same basis as unmetered, calling its head-start function once when its work passes
// the head start.
func TestGroebnerExactMeter(t *testing.T) {
	cyclic5 := []string{"a+b+c+d+f", "a*b+b*c+c*d+d*f+f*a", "a*b*c+b*c*d+c*d*f+d*f*a+f*a*b",
		"a*b*c*d+b*c*d*f+c*d*f*a+d*f*a*b+f*a*b*c", "a*b*c*d*f-1"}
	vars := strings.Split("a,b,c,d,f", ",")
	inputs, err := gbParseInputs(cyclic5, vars)
	if err != nil {
		t.Fatal(err)
	}
	for _, modulus := range []*big.Int{nil, big.NewInt(32003)} {
		ctx, cancel := context.WithCancel(context.Background())
		cancel()
		meter := &gbMeter{ctx: ctx}
		if _, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, modulus, meter); !errors.Is(err, context.Canceled) {
			t.Errorf("mod %v: cancelled run gave %v, want context.Canceled", modulus, err)
		}
		calls := 0
		meter = &gbMeter{ctx: context.Background(), onHeadStart: func() { calls++ }, headStartWork: 100}
		want, _ := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, modulus, nil)
		got, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, modulus, meter)
		if err != nil || strings.Join(got, "; ") != strings.Join(want, "; ") {
			t.Errorf("mod %v: metered run: %v, %v", modulus, got, err)
		}
		if calls != 1 {
			t.Errorf("mod %v: the head start was signalled %d times after %d units of work, want once", modulus, calls, meter.work)
		}
	}
}

var gbTestModuli = []*big.Int{nil, big.NewInt(2), big.NewInt(3), big.NewInt(7), big.NewInt(32003),
	big.NewInt(benchdata.Prime), big.NewInt(2147483647), big.NewInt(2147483659)}

// TestGroebnerF4MatchesBuchberger: on fixed systems, in every order, over Q and modulo primes on
// both sides of the F4 limit 2^31, the default engine prints exactly the Buchberger basis.
func TestGroebnerF4MatchesBuchberger(t *testing.T) {
	cyclic5 := []string{"a+b+c+d+f", "a*b+b*c+c*d+d*f+f*a", "a*b*c+b*c*d+c*d*f+d*f*a+f*a*b",
		"a*b*c*d+b*c*d*f+c*d*f*a+d*f*a*b+f*a*b*c", "a*b*c*d*f-1"}
	katsura4 := []string{"u0+2*u1+2*u2+2*u3+2*u4-1", "u0^2+2*u1^2+2*u2^2+2*u3^2+2*u4^2-u0",
		"2*u0*u1+2*u1*u2+2*u2*u3+2*u3*u4-u1", "u1^2+2*u0*u2+2*u1*u3+2*u2*u4-u2", "2*u1*u2+2*u0*u3+2*u1*u4-u3"}
	// big: the Buchberger engine, which serves lex, takes minutes on these in lex.
	systems := []struct {
		polys []string
		vars  string
		big   bool
	}{
		{[]string{"x^2+y^2-2", "x-y"}, "x,y", false},
		{[]string{"x^2+y^2+z^2-1", "x*y-z", "x-y+z^2"}, "x,y,z", false},
		{[]string{"x*y-1", "x^2-y", "y^3-2*x"}, "x,y", false},
		{[]string{"x+y+z", "x*y+y*z+z*x", "x*y*z-1"}, "x,y,z", false},
		{[]string{"x^3-2*x*y", "x^2*y-2*y^2+x"}, "x,y", false},
		{[]string{"2*x^2-3*y/5+1/7", "x*y-z/2", "z^2-x"}, "x,y,z", false},
		{[]string{"x^2-1", "(x-1)*(y+2)", "0"}, "y,x", false},
		{[]string{"x*y-1", "x", "y^2+3"}, "x,y", false},                   // the unit ideal
		{[]string{"(x^2-y)*(x+3*y)"}, "x,y", false},                       // principal
		{[]string{"x^6-1", "x^4-1", "x^9-x"}, "x", false},                 // a gcd
		{[]string{"0", "0"}, "x,y", false},                                // the zero ideal
		{[]string{"x^2*y^3-x*y", "x^3-y^5"}, "x,y", false},                // positive dimension
		{[]string{"x^2+y^2+z^2", "x*y+y*z+z*x", "x*y*z"}, "x,y,z", false}, // homogeneous
		{[]string{"123456789012345678901*x - 98765432109876543211", "y^2 - x/3", "z*y - 7/11"}, "x,y,z", false},
		{cyclic5, "a,b,c,d,f", true},
		{katsura4, "u0,u1,u2,u3,u4", true},
	}
	for _, sys := range systems {
		vars := strings.Split(sys.vars, ",")
		for _, order := range []string{"degrevlex", "deglex", "lex"} {
			if sys.big && order == "lex" {
				continue
			}
			for _, modulus := range gbTestModuli {
				gbBothMethods(t, sys.polys, vars, order, modulus)
			}
		}
	}
	if _, err := GroebnerBasisStringsMethod([]string{"x"}, []string{"x"}, "", nil, "f5"); err == nil {
		t.Error("an unknown method should be an error")
	}
}

// gbRandomPoly prints a random polynomial with up to maxTerms terms of degree <= maxDeg and
// nonzero integer coefficients in [-bound, bound].
func gbRandomPoly(rng *rand.Rand, vars []string, maxTerms, maxDeg int, bound int64) string {
	var terms []string
	for n := 1 + rng.Intn(maxTerms); n > 0; n-- {
		c := rng.Int63n(2*bound+1) - bound
		if c == 0 {
			c = 1
		}
		parts := []string{fmt.Sprint(c)}
		for d := rng.Intn(maxDeg + 1); d > 0; d-- {
			parts = append(parts, vars[rng.Intn(len(vars))])
		}
		terms = append(terms, "("+strings.Join(parts, "*")+")")
	}
	return strings.Join(terms, "+")
}

// TestGroebnerF4MatchesBuchbergerRandom: the same comparison on random small systems, including
// ones whose leading coefficients vanish modulo the small primes.
func TestGroebnerF4MatchesBuchbergerRandom(t *testing.T) {
	rng := rand.New(rand.NewSource(20261217))
	allVars := []string{"x", "y", "z"}
	moduli := []*big.Int{nil, big.NewInt(2), big.NewInt(32003), big.NewInt(2147483647)}
	for i := 0; i < 120; i++ {
		vars := allVars[:2+rng.Intn(2)]
		var polys []string
		for n := 2 + rng.Intn(2); n > 0; n-- {
			polys = append(polys, gbRandomPoly(rng, vars, 4, 3, 30))
		}
		order := []string{"degrevlex", "deglex"}[i%2]
		for _, modulus := range moduli {
			gbBothMethods(t, polys, vars, order, modulus)
		}
	}
}

// gbBenchSlow lists the bench G systems on which the Buchberger engine takes over a second; they
// run only with BL_SLOW_TESTS=1. cyclic7 over Q is never compared: the Buchberger engine does not
// finish it in 300 s.
var gbBenchSlow = map[string]bool{"katsura8": true, "katsura9": true, "eco10": true, "cyclic7": true}

// TestGroebnerF4BenchG: on the casbench bench G systems the default engine returns the reference
// basis (msolve and Groebner.jl agree on its digest) and, where the Buchberger engine finishes,
// exactly the Buchberger basis, over Q and over GF(1073741827).
func TestGroebnerF4BenchG(t *testing.T) {
	slow := os.Getenv("BL_SLOW_TESTS") == "1" && !testing.Short()
	for _, sys := range benchdata.Systems() {
		if gbBenchSlow[sys.Name] && !slow {
			continue
		}
		polys := make([]string, len(sys.Polys))
		for i, p := range sys.Polys {
			polys[i] = strings.ReplaceAll(p, "//", "/")
		}
		for _, field := range []struct {
			p   int64
			ref benchdata.Ref
		}{{0, sys.Q}, {benchdata.Prime, sys.GFp}} {
			var modulus *big.Int
			if field.p != 0 {
				modulus = big.NewInt(field.p)
			}
			var basis []string
			if sys.Name == "cyclic7" && modulus == nil {
				var err error
				if basis, err = GroebnerBasisStrings(polys, sys.Vars, "degrevlex", nil); err != nil {
					t.Fatalf("cyclic7 over Q: %v", err)
				}
			} else {
				basis = gbBothMethods(t, polys, sys.Vars, "degrevlex", modulus)
			}
			sum, err := benchdata.DigestStrings(basis, sys.Vars, field.p)
			if err != nil || !sum.Matches(field.ref) {
				t.Errorf("%s mod %d: %v %v, want %+v", sys.Name, field.p, sum, err, field.ref)
			}
		}
	}
}

// BenchmarkGroebnerBenchGOneThread times the default route over Q on one thread (GOMAXPROCS 1), as
// casbench's bench G runs it: katsura9, katsura8 and eco10, where the modular route answers, and
// cyclic4, chandran5 and noon4, where the exact engine does. Each basis is checked against the
// casbench digest. For katsura9 alone:
//
//	go test ./polynomial -run '^$' -bench 'GroebnerBenchGOneThread/katsura9$' -benchtime 3x
func BenchmarkGroebnerBenchGOneThread(b *testing.B) {
	systems := map[string]benchdata.System{}
	for _, sys := range benchdata.Systems() {
		systems[sys.Name] = sys
	}
	for _, name := range []string{"katsura9", "katsura8", "eco10", "cyclic4", "chandran5", "noon4"} {
		sys, ok := systems[name]
		if !ok {
			b.Fatalf("no bench G system %s", name)
		}
		polys := make([]string, len(sys.Polys))
		for i, p := range sys.Polys {
			polys[i] = strings.ReplaceAll(p, "//", "/")
		}
		b.Run(name, func(b *testing.B) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(1))
			var basis []string
			for b.Loop() {
				var err error
				if basis, err = GroebnerBasisStrings(polys, sys.Vars, "degrevlex", nil); err != nil {
					b.Fatal(err)
				}
			}
			if sum, err := benchdata.DigestStrings(basis, sys.Vars, 0); err != nil || !sum.Matches(sys.Q) {
				b.Fatalf("%s over Q: %v %v, want %+v", name, sum, err, sys.Q)
			}
		})
	}
}

// TestGroebnerExactThrottle: a throttled exact run (gbThrottle) returns the same basis as an
// unthrottled one and sleeps to keep its share of the time; once released it no longer sleeps, and
// a cancelled context ends a throttled run with the context's error.
func TestGroebnerExactThrottle(t *testing.T) {
	katsura5 := []string{"a+2*b+2*c+2*d+2*f-1", "a^2+2*b^2+2*c^2+2*d^2+2*f^2-a",
		"2*a*b+2*b*c+2*c*d+2*d*f-b", "b^2+2*a*c+2*b*d+2*c*f-c", "2*b*c+2*a*d+2*b*f-d"}
	vars := strings.Split("a,b,c,d,f", ",")
	inputs, err := gbParseInputs(katsura5, vars)
	if err != nil {
		t.Fatal(err)
	}
	want, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	held := &gbThrottle{release: make(chan struct{})}
	got, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, &gbMeter{ctx: context.Background(), throttle: held})
	if err != nil || strings.Join(got, "; ") != strings.Join(want, "; ") {
		t.Fatalf("throttled run: %v, %v", got, err)
	}
	if held.slept == 0 {
		t.Errorf("a throttled run never slept")
	}
	released := make(chan struct{})
	close(released)
	free := &gbThrottle{release: released}
	if _, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, &gbMeter{ctx: context.Background(), throttle: free}); err != nil {
		t.Fatal(err)
	}
	if free.slept != 0 {
		t.Errorf("a released run slept %v", free.slept)
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	cancelled := &gbThrottle{release: make(chan struct{})}
	if _, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, &gbMeter{ctx: ctx, throttle: cancelled}); !errors.Is(err, context.Canceled) {
		t.Errorf("cancelled throttled run gave %v, want context.Canceled", err)
	}
}

// TestGroebnerExactPark: a parked run (gbThrottle.park, the single-CPU race) stops at its first
// pause and resumes when park is closed, then is throttled; closing release instead lets it run
// free; cancelling it while parked ends it with the context's error, and the time parked counts.
// katsura6 does enough work for several pauses (one per gbMeterCheckEvery units) after the park.
func TestGroebnerExactPark(t *testing.T) {
	katsura6 := []string{"a+2*b+2*c+2*d+2*f+2*g-1", "a^2+2*b^2+2*c^2+2*d^2+2*f^2+2*g^2-a",
		"2*a*b+2*b*c+2*c*d+2*d*f+2*f*g-b", "b^2+2*a*c+2*b*d+2*c*f+2*d*g-c", "2*b*c+2*a*d+2*b*f+2*c*g-d",
		"c^2+2*b*d+2*a*f+2*b*g-f"}
	vars := strings.Split("a,b,c,d,f,g", ",")
	inputs, err := gbParseInputs(katsura6, vars)
	if err != nil {
		t.Fatal(err)
	}
	want, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	const hold = 30 * time.Millisecond
	// The park begins at the run's first pause, a little after the timer below is armed, so the
	// time parked is not hold itself: it is at least the time from the start of the park to the
	// moment the channel was closed (or the context cancelled), which the callback records.
	closeLater := func(at *time.Time, c chan struct{}) {
		time.AfterFunc(hold, func() { *at = time.Now(); close(c) })
	}
	parkedUntil := func(name string, th *gbThrottle, closed time.Time) {
		t.Helper()
		if th.parkedAt.IsZero() || !th.parkedAt.Before(closed) {
			t.Errorf("%s: not parked when its wait ended (park began %v, wait ended %v)", name, th.parkedAt, closed)
			return
		}
		if least := closed.Sub(th.parkedAt); th.parked < least {
			t.Errorf("%s: parked %v, want at least %v", name, th.parked, least)
		}
	}

	park := make(chan struct{})
	unparked := &gbThrottle{release: make(chan struct{}), park: park}
	var closed time.Time
	closeLater(&closed, park)
	got, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, &gbMeter{ctx: context.Background(), throttle: unparked})
	if err != nil || strings.Join(got, "; ") != strings.Join(want, "; ") {
		t.Fatalf("unparked run: %v, %v", got, err)
	}
	parkedUntil("unparked run", unparked, closed)
	if unparked.slept == 0 {
		t.Errorf("unparked run: slept %v after the park, want some", unparked.slept)
	}

	release := make(chan struct{})
	released := &gbThrottle{release: release, park: make(chan struct{})}
	closeLater(&closed, release)
	got, err = groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, &gbMeter{ctx: context.Background(), throttle: released})
	if err != nil || strings.Join(got, "; ") != strings.Join(want, "; ") {
		t.Fatalf("released run: %v, %v", got, err)
	}
	parkedUntil("released run", released, closed)
	if released.slept != 0 {
		t.Errorf("released run: slept %v after the park, want none", released.slept)
	}

	ctx, cancel := context.WithCancel(context.Background())
	time.AfterFunc(hold, func() { closed = time.Now(); cancel() })
	cancelled := &gbThrottle{release: make(chan struct{}), park: make(chan struct{})}
	if _, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, &gbMeter{ctx: ctx, throttle: cancelled}); !errors.Is(err, context.Canceled) {
		t.Errorf("cancelled parked run gave %v, want context.Canceled", err)
	}
	parkedUntil("cancelled parked run", cancelled, closed)
}

// TestGroebnerRaceOneCPU runs the race as on one CPU on small bench G systems, where the exact
// engine answers within its head start or full-speed window and never parks, and on katsura6 and
// cyclic6, where the modular route answers: every basis must be the exact engine's.
func TestGroebnerRaceOneCPU(t *testing.T) {
	for _, sys := range []struct {
		name  string
		vars  string
		polys []string
	}{
		{"cyclic4", "a,b,c,d", []string{"a+b+c+d", "a*b+b*c+c*d+d*a", "a*b*c+b*c*d+c*d*a+d*a*b", "a*b*c*d-1"}},
		{"katsura5", "a,b,c,d,f", []string{"a+2*b+2*c+2*d+2*f-1", "a^2+2*b^2+2*c^2+2*d^2+2*f^2-a",
			"2*a*b+2*b*c+2*c*d+2*d*f-b", "b^2+2*a*c+2*b*d+2*c*f-c", "2*b*c+2*a*d+2*b*f-d"}},
		{"katsura6", "a,b,c,d,f,g", []string{"a+2*b+2*c+2*d+2*f+2*g-1", "a^2+2*b^2+2*c^2+2*d^2+2*f^2+2*g^2-a",
			"2*a*b+2*b*c+2*c*d+2*d*f+2*f*g-b", "b^2+2*a*c+2*b*d+2*c*f+2*d*g-c", "2*b*c+2*a*d+2*b*f+2*c*g-d",
			"c^2+2*b*d+2*a*f+2*b*g-f"}},
		{"cyclic6", "a,b,c,d,f,g", []string{"a+b+c+d+f+g", "a*b+b*c+c*d+d*f+f*g+g*a", "a*b*c+b*c*d+c*d*f+d*f*g+f*g*a+g*a*b",
			"a*b*c*d+b*c*d*f+c*d*f*g+d*f*g*a+f*g*a*b+g*a*b*c", "a*b*c*d*f+b*c*d*f*g+c*d*f*g*a+d*f*g*a*b+f*g*a*b*c+g*a*b*c*d",
			"a*b*c*d*f*g-1"}},
	} {
		t.Run(sys.name, func(t *testing.T) {
			vars := strings.Split(sys.vars, ",")
			inputs, err := gbParseInputs(sys.polys, vars)
			if err != nil {
				t.Fatal(err)
			}
			want, err := groebnerBuchbergerStrings(inputs, vars, MonomialOrderGrevlex, nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			got, err := groebnerRationalsRaceCPUs(inputs, vars, MonomialOrderGrevlex, 1)
			if err != nil || strings.Join(got, "; ") != strings.Join(want, "; ") {
				t.Fatalf("race on one CPU: %v, %v", got, err)
			}
		})
	}
}

// TestGroebnerRaceLargeCoefficients: three dense quadrics in x, y, z with random 2000-digit
// coefficients. Their reduced basis needs more bits of numerators and denominators than the
// multi-modular route's 4096 primes of 31 bits can carry (already at 1000 digits: about 160,000
// bits; the route then stops with ErrNotStabilised after about 45 s), so that route can only fail.
// The default route must still answer, with the exact engine's basis. While the exact engine ran
// under a work budget of 2^21 units it stopped too (this system needs about twice that), and the
// default route declined, after 45 s, a system the exact engine solves in under a second. Now
// the exact engine is throttled instead (gbThrottle), and answers in a few seconds at most.
func TestGroebnerRaceLargeCoefficients(t *testing.T) {
	if testing.Short() {
		t.Skip("about a second of exact arithmetic on 2000-digit coefficients")
	}
	rng := rand.New(rand.NewSource(20261217))
	digit := func() byte { return byte('0' + rng.Intn(10)) }
	coefficient := func() string {
		b := make([]byte, 2000)
		b[0] = byte('1' + rng.Intn(9))
		for i := 1; i < len(b); i++ {
			b[i] = digit()
		}
		if rng.Intn(2) == 0 {
			return "-" + string(b)
		}
		return string(b)
	}
	monomials := []string{"x^2", "x*y", "x*z", "y^2", "y*z", "z^2", "x", "y", "z", "1"}
	polys := make([]string, 3)
	for i := range polys {
		terms := make([]string, len(monomials))
		for j, m := range monomials {
			terms[j] = "(" + coefficient() + ")*" + m
		}
		polys[i] = strings.Join(terms, "+")
	}
	vars := []string{"x", "y", "z"}
	want, err := GroebnerBasisStringsMethod(polys, vars, "degrevlex", nil, GroebnerMethodBuchberger)
	if err != nil {
		t.Fatalf("exact engine: %v", err)
	}
	got, err := GroebnerBasisStringsMethod(polys, vars, "degrevlex", nil, GroebnerMethodF4)
	if err != nil {
		t.Fatalf("default route: %v; the exact engine answers %d polynomials", err, len(want))
	}
	if strings.Join(got, "; ") != strings.Join(want, "; ") {
		t.Errorf("default route and exact engine differ (%d and %d polynomials)", len(got), len(want))
	}
	// On one CPU the exact engine is parked until the modular route has solved gbExactParkPrimes
	// primes, then throttled: it must still answer.
	inputs, err := gbParseInputs(polys, vars)
	if err != nil {
		t.Fatal(err)
	}
	got, err = groebnerRationalsRaceCPUs(inputs, vars, MonomialOrderGrevlex, 1)
	if err != nil {
		t.Fatalf("race on one CPU: %v", err)
	}
	if strings.Join(got, "; ") != strings.Join(want, "; ") {
		t.Errorf("race on one CPU and exact engine differ (%d and %d polynomials)", len(got), len(want))
	}
}
