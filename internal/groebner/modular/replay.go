package modular

import (
	"context"
	"errors"
)

// Learning a computation modulo one prime and replaying it modulo the others.
//
// Options.Learn solves the first suitable prime in full and returns with its basis a replay, a
// Solver that repeats the same computation modulo another prime. A replay is much faster than a
// full solve (in package groebner, about a tenth of the time on the large casbench systems), but it
// trusts one thing it does not check: that the steps of the computation that gave nothing modulo
// the learning prime (the rows that reduced to zero) give nothing modulo the new one. If that
// fails, the replayed basis is a set of polynomials of the ideal modulo p with the learned leading
// monomials, but it may miss elements of the reduced basis. A replay returns ErrReplayMismatch for
// a prime whose computation visibly leaves the learned one (a new element with another leading
// monomial or another support); Basis then solves that prime in full.
//
// So replayed bases are not independent evidence: when the learning prime p0 makes such a step
// vanish, every replay repeats the omission, consistently, and the replayed primes form a class of
// their own that the majority vote of IPS (p.675) cannot outvote. Basis therefore treats them as
// follows (derived here; the trace algorithm's sources, cited in package groebner, give no such
// safeguards):
//
//   - The pTest witness is always solved by the Solver, never by a replay, so a candidate is
//     checked against an independent computation, as without replays.
//   - When a witness's leading monomials differ from the candidate's, which is what a learning
//     prime that dropped an element produces (the witness then has the true leading monomials, or
//     is unlucky itself), the replays are abandoned for the rest of the run: the classes are
//     rebuilt from the primes that were solved in full, and every later prime is solved in full.
//     From then on Basis is the algorithm without replays.
//   - A replay that does not fit two primes in a row is replaced by the one learned from the
//     second: one prime it does not fit is probably unlucky, two in a row suggest the learning
//     prime was.
//
// A wrong answer with replays therefore needs a learning prime that drops an element, and a
// witness whose basis is the wrong candidate's image, which makes it unlucky in the same way. That
// is two unlucky primes that agree, where without replays it needs a majority class of them: the
// check is weaker in that respect, and it is still probabilistic, not a proof.

// Learner computes the reduced Gröbner basis of in modulo p like a Solver and also returns a
// replay of the computation for other primes, or nil if there is nothing to replay. The replay must
// be safe to call concurrently and must return ErrReplayMismatch (possibly wrapped) for a prime
// whose computation leaves the learned one.
type Learner func(ctx context.Context, in []ModPoly, p uint32) ([]ModPoly, Solver, error)

// ErrReplayMismatch is what a replay returns for a prime whose computation leaves the learned one.
var ErrReplayMismatch = errors.New("modular: the computation modulo this prime does not follow the learned one")

// replayMissesToSwitch is the number of consecutive primes a replay must fail to fit before it is
// replaced by a replay learned from the last of them.
const replayMissesToSwitch = 2

// solveKind says how a prime's basis was computed.
type solveKind uint8

const (
	solvedBySolver  solveKind = iota // the Solver
	solvedByLearner                  // Options.Learn, a full solve that also returned a replay
	solvedByReplay                   // the current replay
)

// traceState is the replay state of a run. It is read and written only on the goroutine that
// runs the loop; solveBatch passes the goroutines a solvePlan.
type traceState struct {
	replay Solver      // the current replay, or nil
	spare  Solver      // the replay learned from the last prime the current one did not fit
	misses int         // primes in a row the current replay did not fit
	off    bool        // the replays were abandoned: every prime is solved by the Solver
	used   bool        // a replayed basis was folded into a class
	full   []modResult // the bases solved in full while replays are in use
}

// solvePlan is what the goroutines of one batch need to know: the replay to try (nil: none), and
// whether a prime solved in full should be learned.
type solvePlan struct {
	replay Solver
	learn  bool
}

// plan returns the plan of the next batch. Witnesses are solved by the Solver.
func (t *traceState) plan(witness, canLearn bool) solvePlan {
	if witness || !canLearn || t.off {
		return solvePlan{}
	}
	return solvePlan{replay: t.replay, learn: true}
}

// active reports whether replays are in use.
func (t *traceState) active(canLearn bool) bool { return canLearn && !t.off }

// note updates the state after a batch, in the order of the primes; canLearn says whether
// Options.Learn is set.
func (t *traceState) note(results []modResult, st *stats, canLearn bool) {
	for _, res := range results {
		switch res.how {
		case solvedByReplay:
			st.replayed++
			t.misses = 0
			t.used = true
			continue
		case solvedByLearner:
			st.learned++
		}
		if res.missed {
			st.missed++
			t.misses++
			if res.replay != nil {
				t.spare = res.replay
			}
			if t.misses >= replayMissesToSwitch && t.spare != nil {
				t.replay, t.spare, t.misses = t.spare, nil, 0
				st.relearned++
			}
		} else if t.replay == nil && res.replay != nil {
			t.replay = res.replay
		}
		if t.active(canLearn) {
			t.full = append(t.full, res)
		}
	}
}

// distrusts reports whether a failed pTest against the witness res calls for abandoning the
// replays: a replayed basis was used, and the witness, which divides no input coefficient, has
// other leading monomials than the candidate.
func (t *traceState) distrusts(cand *class, res modResult, nvars int) bool {
	return t.used && !t.off && !res.inputZero && !cand.sameLeads(res.basis, nvars)
}

// abandonReplays turns the replays off and rebuilds the classes from the bases solved in full,
// which include the current batch (note runs before the pTests).
func (r *run) abandonReplays() {
	t := &r.tr
	t.off, t.replay, t.spare = true, nil, nil
	r.st.abandoned = 1
	r.classes = nil
	full := t.full
	t.full = nil
	r.fold(full)
}
