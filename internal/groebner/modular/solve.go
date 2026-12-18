package modular

import (
	"context"
	"errors"
	"fmt"
	"sync"
	"time"
)

// modResult is the reduced basis modulo one prime.
type modResult struct {
	p     uint64
	basis []ModPoly
	// inputZero records that p divides some input coefficient. pTestSB (IPS p.675) uses only
	// primes that divide no coefficient of the input, so such a prime is never a pTest witness.
	inputZero bool
	how       solveKind // how basis was computed (replay.go)
	missed    bool      // the replay did not fit p, and basis was computed in full
	replay    Solver    // the replay Options.Learn returned with basis, if it was called
}

// solveBatch solves the primes in parallel, one goroutine each: in full by the Solver when witness
// is set (the batch serves as pTest witnesses), otherwise as the replay state says (replay.go). A
// solver error other than cancellation cancels the others and is returned; cancellation of ctx
// returns ctx.Err(). A panic in a solver cancels the others and is raised again here.
func (r *run) solveBatch(ctx context.Context, primes []uint32, witness bool) ([]modResult, error) {
	plan := r.tr.plan(witness, r.learn != nil)
	cctx, cancel := context.WithCancel(ctx)
	defer cancel()
	results := make([]modResult, len(primes))
	durations := make([]time.Duration, len(primes))
	var (
		wg       sync.WaitGroup
		mu       sync.Mutex
		firstErr error
		relay    panicRelay
	)
	for i, p := range primes {
		wg.Add(1)
		go func() {
			defer wg.Done()
			defer relay.catch(cancel)
			res, d, err := r.solveOne(cctx, uint64(p), plan)
			results[i], durations[i] = res, d
			if err == nil || cctx.Err() != nil && isCancellation(err) {
				return
			}
			mu.Lock()
			if firstErr == nil {
				firstErr = err
				cancel()
			}
			mu.Unlock()
		}()
	}
	wg.Wait()
	relay.rethrow()
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if firstErr != nil {
		return nil, firstErr
	}
	r.st.solved += len(primes)
	for _, d := range durations {
		r.st.inSolve += d
	}
	return results, nil
}

func isCancellation(err error) bool {
	return errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded)
}

// solveOne reduces the input modulo p, computes its basis as plan says (replay.go) and validates
// the answer.
func (r *run) solveOne(ctx context.Context, p uint64, plan solvePlan) (modResult, time.Duration, error) {
	in, zero := r.reduceInput(p)
	res := modResult{p: p, inputZero: zero}
	start := time.Now()
	var g []ModPoly
	var err error
	// A prime that divides an input coefficient is solved in full: its input has smaller supports
	// than the learned one.
	if plan.replay != nil && !zero {
		g, err = plan.replay(ctx, in, uint32(p))
		switch {
		case err == nil:
			res.how = solvedByReplay
		case errors.Is(err, ErrReplayMismatch):
			res.missed, err = true, nil
		}
	}
	if res.how != solvedByReplay && err == nil {
		if plan.learn && !zero && (plan.replay == nil || res.missed) {
			g, res.replay, err = r.learn(ctx, in, uint32(p))
			res.how = solvedByLearner
		} else {
			g, err = r.solve(ctx, in, uint32(p))
		}
	}
	d := time.Since(start)
	if err != nil {
		if isCancellation(err) {
			return modResult{}, d, err
		}
		return modResult{}, d, fmt.Errorf("modular: solver failed modulo %d: %w", p, err)
	}
	if err := r.checkModBasis(g, p); err != nil {
		return modResult{}, d, fmt.Errorf("modular: solver returned an invalid basis modulo %d: %w", p, err)
	}
	res.basis = g
	return res, d, nil
}

// reduceInput maps the input to GF(p), dropping terms whose coefficient vanishes; zero reports
// whether any did. Leading terms never vanish: drawBatch skips such primes.
func (r *run) reduceInput(p uint64) (out []ModPoly, zero bool) {
	nv := r.nvars
	out = make([]ModPoly, len(r.in))
	for i, f := range r.in {
		g := ModPoly{Exps: make([]uint16, 0, len(f.Exps)), Coeffs: make([]uint32, 0, len(f.Coeffs))}
		for j, c := range f.Coeffs {
			v := modInt(c, p)
			if v == 0 {
				zero = true
				continue
			}
			g.Exps = append(g.Exps, f.Exps[j*nv:(j+1)*nv]...)
			g.Coeffs = append(g.Coeffs, uint32(v))
		}
		out[i] = g
	}
	return out, zero
}

// checkModBasis checks the shape the Solver contract promises: monic elements with coefficients in
// [1, p), terms strictly decreasing, leading monomials strictly increasing. Reducedness is not
// checked (it would cost a divisibility test per term and element).
func (r *run) checkModBasis(g []ModPoly, p uint64) error {
	nv := r.nvars
	if len(g) == 0 {
		return errors.New("empty basis for a nonzero ideal")
	}
	for i, f := range g {
		n := len(f.Coeffs)
		if n == 0 || len(f.Exps) != n*nv {
			return fmt.Errorf("element %d has %d terms and %d exponents", i, n, len(f.Exps))
		}
		if f.Coeffs[0] != 1 {
			return fmt.Errorf("element %d is not monic", i)
		}
		for j, c := range f.Coeffs {
			if c == 0 || uint64(c) >= p {
				return fmt.Errorf("element %d has coefficient %d at term %d", i, c, j)
			}
			if j > 0 && r.cmp(f.Exps[(j-1)*nv:j*nv], f.Exps[j*nv:(j+1)*nv]) <= 0 {
				return fmt.Errorf("element %d is not in strictly decreasing order at term %d", i, j)
			}
		}
		if i > 0 && r.cmp(g[i-1].Exps[:nv], f.Exps[:nv]) >= 0 {
			return fmt.Errorf("leading monomials of elements %d and %d are not increasing", i-1, i)
		}
	}
	return nil
}
