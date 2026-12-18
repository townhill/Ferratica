package polynomial

import (
	"context"
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
	"time"

	"ferratica/internal/groebner"
	"ferratica/internal/groebner/modular"
)

// The default engine of the command-line 'groebner': Faugère's F4 (internal/groebner) over GF(p)
// and, over Q, the multi-modular lift of internal/groebner/modular, which computes the basis
// modulo random word-sized primes, combines the images by Chinese remaindering, recovers the
// rational coefficients by rational reconstruction and checks the result modulo a further random
// prime. That check is probabilistic, not a proof: for inputs that are not homogeneous no source in
// the repository certifies a multi-modular basis (CLAUDE.md, the Arnold and Idrees-Pfister-Steidel
// entries). GroebnerMethodBuchberger keeps the exact engine of groebner_fast.go.
//
// F4 runs for the degree orders (degrevlex, deglex) and moduli below 2^31; lex orders and larger
// moduli use the Buchberger engine. The reduced Gröbner basis is unique, so both engines print the
// same basis.

const (
	// GroebnerMethodF4 selects F4, multi-modular over Q (the default).
	GroebnerMethodF4 = "f4"
	// GroebnerMethodBuchberger selects Buchberger's algorithm, exact over Q.
	GroebnerMethodBuchberger = "buchberger"
)

// gbF4MaxModulus bounds the primes of the F4 engine, whose coefficients are 31-bit words.
const gbF4MaxModulus = 1 << 31

// gbUseF4 reports whether the F4 engine applies to the method and order.
func gbUseF4(method string, kind MonomialOrderKind) (bool, error) {
	switch strings.ToLower(strings.TrimSpace(method)) {
	case "", GroebnerMethodF4:
		_, ok := gbF4Order(kind)
		return ok, nil
	case GroebnerMethodBuchberger:
		return false, nil
	}
	return false, fmt.Errorf("groebner: the method must be f4 or buchberger, got %q", method)
}

func gbF4Order(kind MonomialOrderKind) (groebner.Order, bool) {
	switch kind {
	case MonomialOrderGrevlex:
		return groebner.DegRevLex, true
	case MonomialOrderGrLex:
		return groebner.DegLex, true
	}
	return 0, false
}

// gbAppendExps appends the exponent vector of a sparse-polynomial monomial key to dst.
func gbAppendExps(dst []uint16, key string, nvars int) ([]uint16, error) {
	start := len(dst)
	dst = append(dst, make([]uint16, nvars)...)
	idx, exp := spKeyPairs(key)
	deg := 0
	for j, v := range idx {
		dst[start+v] = uint16(exp[j]) // a key stores each exponent in 16 bits
		deg += exp[j]
	}
	if deg > 0xffff {
		return nil, errGroebnerDegree
	}
	return dst, nil
}

func gbEngineError(err error) error {
	if errors.Is(err, groebner.ErrDegree) {
		return errGroebnerDegree
	}
	return err
}

// groebnerF4ModP computes the basis over GF(modulus), modulus a prime below 2^31.
func groebnerF4ModP(inputs []*spPoly, vars []string, kind MonomialOrderKind, modulus *big.Int) ([]string, error) {
	ord, _ := gbF4Order(kind)
	nvars := len(vars)
	in := make([]groebner.Poly, 0, len(inputs))
	r := new(big.Int)
	for _, sp := range inputs {
		denInv := new(big.Int).ModInverse(sp.den, modulus)
		if denInv == nil {
			return nil, fmt.Errorf("groebner: a coefficient has a denominator divisible by %s", modulus)
		}
		var q groebner.Poly
		for key, c := range sp.terms {
			if r.Mul(c, denInv).Mod(r, modulus); r.Sign() == 0 {
				continue
			}
			exps, err := gbAppendExps(q.Exps, key, nvars)
			if err != nil {
				return nil, err
			}
			q.Exps, q.Coeffs = exps, append(q.Coeffs, uint32(r.Uint64()))
		}
		if len(q.Coeffs) > 0 {
			in = append(in, q)
		}
	}
	basis, err := groebner.BasisModP(context.Background(), in, nvars, ord, uint32(modulus.Uint64()))
	if err != nil {
		return nil, gbEngineError(err)
	}
	p := modulus.Uint64()
	out := make([]string, 0, len(basis))
	for _, f := range basis {
		coeffs := make([]*big.Rat, len(f.Coeffs))
		for i, c := range f.Coeffs {
			v := int64(c)
			if uint64(c) > p/2 { // symmetric residues, as the Buchberger engine prints them
				v -= int64(p)
			}
			coeffs[i] = big.NewRat(v, 1)
		}
		out = append(out, gbPolyText(vars, f.Exps, coeffs))
	}
	return out, nil
}

// gbExactHeadStart is the work, in coefficient words touched (gbMeter), that the exact engine does
// alone before the multi-modular route starts: one to six milliseconds at the measured 20,000 to
// 220,000 words per millisecond. A system finished within it runs exactly as it did alone; a
// shorter head start let the modular route's start-up slow the systems that finish just past it
// (by about 0.2 ms in 5.5), and a longer one delays the modular route on the systems it wins. A
// running-time choice, not a mathematical bound.
const gbExactHeadStart = 1 << 17

// gbExactFullSpeedWork is the work (gbMeter) the exact engine does at full speed beside the
// multi-modular route, 10 to 100 ms on the bench G systems: a system it finishes within that is
// answered exactly and as fast as before. Past it the engine is throttled (gbExactShareInverse)
// until the modular route has finished. A running-time choice, not a mathematical bound.
const gbExactFullSpeedWork = 1 << 21

// gbExactShareInverse: past gbExactFullSpeedWork, the exact engine runs at most a quarter of the
// elapsed time while the modular route is at work. That slows the modular route by at most 4/3 on
// one core (much less on several), and an input the modular route cannot do (a basis that needs
// more primes than it may draw) is still answered, in at most about four times the exact engine's
// remaining time. A running-time choice, not a mathematical bound.
const gbExactShareInverse = 4

// gbThrottle keeps a run active at most 1/gbExactShareInverse of the elapsed time from the moment
// its work passes after, by sleeping, until release is closed.
type gbThrottle struct {
	after   int64
	release <-chan struct{}
	start   time.Time // when the work passed after; zero before
	slept   time.Duration
}

// pause sleeps as long as the run is over its share; cancellation of ctx ends the run (gbAbort).
func (t *gbThrottle) pause(ctx context.Context, work int64) {
	if work < t.after {
		return
	}
	select {
	case <-t.release:
		return
	default:
	}
	now := time.Now()
	if t.start.IsZero() {
		t.start = now
		return
	}
	wall := now.Sub(t.start)
	wait := (wall-t.slept)*gbExactShareInverse - wall
	if wait <= 0 {
		return
	}
	timer := time.NewTimer(wait)
	defer timer.Stop()
	select {
	case <-ctx.Done():
		panic(gbAbort{ctx.Err()})
	case <-t.release:
	case <-timer.C:
	}
	t.slept += time.Since(now)
}

// groebnerRationalsRace computes the basis over Q with two engines at once: the exact Buchberger
// engine, on the caller's goroutine, and the multi-modular F4 route, which starts once the exact
// engine's work reaches gbExactHeadStart (a system finished within that runs exactly as it did
// alone). The exact engine runs at full speed up to gbExactFullSpeedWork and is then throttled
// (gbThrottle) until the modular route finishes. The first basis computed is returned and the
// other engine is cancelled; the reduced basis is unique, so both print the same text. On a small
// system the exact engine usually finishes first, and its result is exact; the multi-modular
// route's result is checked probabilistically. The exact engine is never stopped for its work: on
// a system whose basis needs more primes than the modular route may draw, it still answers (a
// budget that stopped it left such systems unanswered). If the modular route fails, the exact
// engine's outcome is the answer. A panic in the modular route is raised again on the caller's
// goroutine.
func groebnerRationalsRace(inputs []*spPoly, vars []string, kind MonomialOrderKind) ([]string, error) {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	type outcome struct {
		basis    []string
		err      error
		panicked any
	}
	modular := make(chan outcome, 1)
	modularDone := make(chan struct{})
	started := false
	// startModular starts the multi-modular route. The meter calls it once, on this goroutine, when
	// the exact engine's work reaches the head start. A success or a panic of the route cancels the
	// exact engine; a failure lets it run on at full speed.
	startModular := func() {
		started = true
		go func() {
			defer close(modularDone)
			defer func() {
				if v := recover(); v != nil {
					modular <- outcome{panicked: v}
					cancel()
				}
			}()
			b, err := groebnerF4Rationals(ctx, inputs, vars, kind)
			modular <- outcome{basis: b, err: err}
			if err == nil {
				cancel()
			}
		}()
	}
	meter := &gbMeter{ctx: ctx, headStartWork: gbExactHeadStart, onHeadStart: startModular,
		throttle: &gbThrottle{after: gbExactFullSpeedWork, release: modularDone}}
	basis, err := groebnerBuchbergerStrings(inputs, vars, kind, nil, meter)
	if err == nil || !started {
		return basis, err
	}
	// The exact engine was cancelled by the modular route, or failed on its own (an exponent out of
	// range); the modular route sends exactly one outcome in every case.
	m := <-modular
	if m.panicked != nil {
		panic(m.panicked)
	}
	if m.err == nil {
		return m.basis, nil
	}
	return nil, err
}

// groebnerF4Rationals computes the basis over Q by the multi-modular lift.
func groebnerF4Rationals(ctx context.Context, inputs []*spPoly, vars []string, kind MonomialOrderKind) ([]string, error) {
	ord, _ := gbF4Order(kind)
	nvars := len(vars)
	in := make([]modular.IntPoly, 0, len(inputs))
	for _, sp := range inputs {
		// The numerators over the common denominator generate the same ideal.
		type term struct {
			exps []uint16
			c    *big.Int
		}
		terms := make([]term, 0, len(sp.terms))
		for key, c := range sp.terms {
			exps, err := gbAppendExps(nil, key, nvars)
			if err != nil {
				return nil, err
			}
			terms = append(terms, term{exps, c})
		}
		sort.Slice(terms, func(a, b int) bool { return groebner.Compare(ord, terms[a].exps, terms[b].exps) > 0 })
		var q modular.IntPoly
		for _, t := range terms {
			q.Exps = append(q.Exps, t.exps...)
			q.Coeffs = append(q.Coeffs, new(big.Int).Set(t.c))
		}
		in = append(in, q)
	}
	basis, err := groebner.BasisQ(ctx, in, nvars, ord, modular.Options{})
	if err != nil {
		return nil, gbEngineError(err)
	}
	out := make([]string, 0, len(basis))
	for _, f := range basis {
		out = append(out, gbPolyText(vars, f.Exps, f.Coeffs))
	}
	return out, nil
}

// gbPolyText prints a polynomial whose term i has exponents exps[i*len(vars):] and coefficient
// coeffs[i], in the given term order.
func gbPolyText(vars []string, exps []uint16, coeffs []*big.Rat) string {
	nvars := len(vars)
	monos := make([]string, len(coeffs))
	for i := range coeffs {
		e := exps[i*nvars : (i+1)*nvars]
		monos[i] = gbMonoString(vars, func(v int) int { return int(e[v]) })
	}
	return gbTermsText(monos, coeffs)
}

// gbMonoString prints the monomial with exponents exp(v), "" for 1.
func gbMonoString(vars []string, exp func(v int) int) string {
	var parts []string
	for v := range vars {
		switch e := exp(v); {
		case e == 1:
			parts = append(parts, vars[v])
		case e > 1:
			parts = append(parts, fmt.Sprintf("%s^%d", vars[v], e))
		}
	}
	return strings.Join(parts, "*")
}

// gbTermsText prints a sum of terms c*m, signs folded into the separators, unit coefficients
// omitted.
func gbTermsText(monos []string, coeffs []*big.Rat) string {
	var b strings.Builder
	for i, mt := range monos {
		c := coeffs[i]
		switch {
		case i == 0 && c.Sign() < 0:
			b.WriteString("-")
		case i > 0 && c.Sign() < 0:
			b.WriteString(" - ")
		case i > 0:
			b.WriteString(" + ")
		}
		a := new(big.Rat).Abs(c)
		switch {
		case mt == "":
			b.WriteString(a.RatString())
		case a.Cmp(big.NewRat(1, 1)) == 0:
			b.WriteString(mt)
		default:
			b.WriteString(a.RatString() + "*" + mt)
		}
	}
	return b.String()
}
