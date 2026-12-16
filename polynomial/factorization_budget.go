package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
)

// Deterministic resource control for FactorUnivariateQ (Ferratica-t5xp).
//
// THE DEFECT THIS ADDRESSES. FactorUnivariateQ terminates for any fixed finite input, so it is not
// "unbounded" in the literal sense. What it lacked is a caller-controlled resource contract:
// runtime grows arbitrarily with coefficient BIT LENGTH even at fixed degree and fixed
// modular-factor structure, and a caller holding its own budget had no way to bound the call.
//
// Measured, at fixed degree with recombination held minimal (n distinct linear factors, so every
// true factor is found among size-one subsets inside the brute-force tier):
//
//	n=16  128b 0.416s | 256b 0.953s | 512b 2.737s | 1024b 10.244s   (24.6x over 8x bits)
//	n=18  128b 0.624s | 256b 1.468s | 512b 4.313s | 1024b 16.378s   (26.2x)
//
// and in the LLL tier, which carries real additional cost of its own:
//
//	n=32  128b 4.907s | 256b 12.672s | 512b 41.077s | 1024b 172.255s (35.1x)
//
// WHY BITS AND NOT SUBSET COUNT. The recombination search is already bounded three ways --
// bruteForceRecombinationMaxFactors=18, tracePrunedRecombinationMaxFactors=26 under
// tracePrunedRecombinationSubsetBudget=40,000,000, then LLL under lllRecombinationMaxBits=100,000
// and lllBoundedMaxIterations=2000. Classical Berlekamp-Zassenhaus does have an exponential
// subset problem; this implementation put ceilings around it. What has no ceiling is the WIDTH of
// the exact arithmetic: landauBound = 2^deg*max|a_i| sets targetModulus = 2*bound*|lc|, and the
// Hensel lift advances one p-adic digit per iteration, so the number of lifting stages grows
// linearly in coefficient bit length while each stage manipulates wider integers.
//
// CURRENCY. Charges are in bit-operations: a schoolbook polynomial multiply over deg+1 terms with
// operands of w bits is priced at (deg+1)^2 * w. This is deliberately an over-estimate of any one
// step -- it prices every product as dense and schoolbook -- because the guard must be
// conservative in the direction of declining early rather than overshooting. It is deterministic
// and load-independent, unlike a wall clock, which is what the rest of this repository has
// repeatedly been burned by (Ferratica-qbz6, Ferratica-924g).

// ErrFactorizationWorkBudget is the sentinel for a declined factorization. Callers test it with
// errors.Is; the concrete *FactorizationWorkBudgetError carries which stage ran out and by how
// much, reachable with errors.As.
var ErrFactorizationWorkBudget = errors.New("polynomial: factorization work budget exceeded")

// FactorizationWorkBudgetError reports where a factorization stopped and how far over it went.
type FactorizationWorkBudgetError struct {
	Stage string // "hensel-admission", "hensel", "recombine-bruteforce", "recombine-trace", "lll"
	Spent uint64
	Limit uint64
}

func (e *FactorizationWorkBudgetError) Error() string {
	return fmt.Sprintf("%v: stage=%s spent=%d limit=%d", ErrFactorizationWorkBudget, e.Stage, e.Spent, e.Limit)
}

func (e *FactorizationWorkBudgetError) Unwrap() error { return ErrFactorizationWorkBudget }

// FactorizationOptions carries per-call controls. The zero value reproduces the historic
// behaviour exactly: unlimited work, no tracing.
type FactorizationOptions struct {
	// WorkBudget caps the bit-operations one FactorUnivariateQ call may perform. ZERO MEANS
	// UNLIMITED, which is what every pre-existing caller gets. This matters because
	// FactorUnivariateQ is a general repository primitive -- Galois theory, Puiseux, SPDE,
	// solving and integration all reach it -- so a mandatory finite limit would turn correct
	// answers into declines across the codebase.
	WorkBudget uint64

	// Tracer receives progress on expensive sub-steps. Nil is treated as NoOpTracer.
	Tracer Tracer
}

// factorWorkMeter accumulates charges against a budget. A nil meter, or one with limit 0, never
// declines, so the unbudgeted path pays only a few integer additions.
type factorWorkMeter struct {
	limit uint64
	spent uint64
}

func newFactorWorkMeter(limit uint64) *factorWorkMeter { return &factorWorkMeter{limit: limit} }

func (m *factorWorkMeter) unlimited() bool { return m == nil || m.limit == 0 }

// charge bills units and reports a typed error once the total passes the limit.
func (m *factorWorkMeter) charge(stage string, units uint64) error {
	if m.unlimited() {
		return nil
	}
	m.spent = saturatingAdd(m.spent, units)
	if m.spent > m.limit {
		return &FactorizationWorkBudgetError{Stage: stage, Spent: m.spent, Limit: m.limit}
	}
	return nil
}

// admit checks a PROJECTED cost without spending it, so an operation whose estimate cannot fit is
// declined BEFORE it starts. Charging after the fact would report the overrun accurately and still
// have paid for it, which is precisely the property t5xp exists to establish.
func (m *factorWorkMeter) admit(stage string, projected uint64) error {
	if m.unlimited() {
		return nil
	}
	if saturatingAdd(m.spent, projected) > m.limit {
		return &FactorizationWorkBudgetError{
			Stage: stage,
			Spent: saturatingAdd(m.spent, projected),
			Limit: m.limit,
		}
	}
	return nil
}

// saturatingAdd and saturatingMul cap at MaxUint64 so that an estimator overflow reads as "over
// budget" rather than wrapping around into a small number and admitting a huge operation.
func saturatingAdd(a, b uint64) uint64 {
	if a > math.MaxUint64-b {
		return math.MaxUint64
	}
	return a + b
}

func saturatingMul(a, b uint64) uint64 {
	if a == 0 || b == 0 {
		return 0
	}
	if a > math.MaxUint64/b {
		return math.MaxUint64
	}
	return a * b
}

// polyWorkUnits prices one dense schoolbook polynomial operation over deg+1 terms whose
// coefficients are bits wide.
func polyWorkUnits(deg int, bits int) uint64 {
	if deg < 0 {
		deg = 0
	}
	if bits < 1 {
		bits = 1
	}
	terms := uint64(deg) + 1
	return saturatingMul(saturatingMul(terms, terms), uint64(bits))
}

// henselLiftWorkEstimate conservatively prices a whole Hensel lift before it begins.
//
// HenselLift lifts the first modular factor against the product of the others and then recurses on
// the remainder, so m modular factors give (m-1) levels, each running (k-1) iterations. Every
// iteration is priced at final precision bitlen(p^k), which over-estimates the early low-precision
// steps -- deliberately, since this is an admission check.
func henselLiftWorkEstimate(deg, numModularFactors, k int, pk *big.Int) uint64 {
	if numModularFactors < 2 || k < 2 {
		return polyWorkUnits(deg, bitLenOf(pk))
	}
	levels := uint64(numModularFactors - 1)
	iters := uint64(k - 1)
	return saturatingMul(saturatingMul(levels, iters), polyWorkUnits(deg, bitLenOf(pk)))
}

func bitLenOf(x *big.Int) int {
	if x == nil {
		return 1
	}
	if b := x.BitLen(); b > 0 {
		return b
	}
	return 1
}
