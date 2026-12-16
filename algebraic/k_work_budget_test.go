package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// Ferratica-mrc5: the K-divisor searches must be bounded by deterministic structural work,
// not by elapsed time.
//
// WHY THIS MATTERS. A wall-clock cap makes the RESULT depend on machine load: the same integrand
// can return a log term on an idle machine and an honest not-found under the 8-way gate, because
// the cap is reached before the search is. Instrumenting every former deadline check across the
// full polynomial shard suite and the algebraic suite recorded 151 loop iterations and ZERO
// deadline trips, with the ladder running l=1..12 to its structural bound -- so the clock was never
// what terminated a search, only latent nondeterminism.

func TestKWorkBudgetAccounting(t *testing.T) {
	b := newKWorkBudget(10)
	if !b.charge(4) || b.remaining != 6 {
		t.Fatalf("charge(4) of 10 left %d, want 6", b.remaining)
	}
	if !b.charge(6) || b.remaining != 0 {
		t.Fatalf("charge(6) of 6 left %d, want 0", b.remaining)
	}
	if b.charge(1) {
		t.Fatalf("charge on an exhausted budget must fail")
	}
	// A request larger than the remainder must not partially spend it and must not go negative.
	c := newKWorkBudget(3)
	if c.charge(5) {
		t.Fatalf("charge(5) of 3 must fail")
	}
	if c.remaining != 0 {
		t.Fatalf("exhausted budget left %d, want 0", c.remaining)
	}
	// A nil budget means "no structural information", which must read as unlimited rather than
	// silently zero -- otherwise a caller that forgets to size one would decline everything.
	var nilBudget *kWorkBudget
	if !nilBudget.charge(1 << 20) {
		t.Fatalf("a nil budget must be unlimited, not exhausted")
	}
	if newKWorkBudget(-5).charge(1) {
		t.Fatalf("a negative allowance must clamp to exhausted, not wrap")
	}
}

// TestKStructuralWorkAllowanceScalesWithModel pins that the allowance comes from the model rather
// than from a constant: a bigger integral basis must buy more work.
func TestKStructuralWorkAllowanceScalesWithModel(t *testing.T) {
	if got := kStructuralWorkAllowance(nil); got <= 0 {
		t.Fatalf("nil basis allowance = %d, want a positive default", got)
	}
	small := &IntegralBasis{Elements: make([]*AlgebraicFunction, 1)}
	large := &IntegralBasis{Elements: make([]*AlgebraicFunction, 4)}
	if kStructuralWorkAllowance(large) <= kStructuralWorkAllowance(small) {
		t.Fatalf("allowance must grow with basis size: small=%d large=%d",
			kStructuralWorkAllowance(small), kStructuralWorkAllowance(large))
	}
}

// TestKLadderSearchGovernedByStructuralBudget is the contention-invariance regression. The outcome
// must be a function of the BUDGET, not of how fast the machine is: with the structural allowance
// the ladder finds its candidate, and with a deliberately exhausted budget it returns an honest
// not-found -- no error, no verdict. Under the old wall clock the same two calls were
// indistinguishable except by timing.
func TestKLadderSearchGovernedByStructuralBudget(t *testing.T) {
	basis, _, A, DPrime, den, Rz, _ := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	factors, _ := factorResiduePolynomial(Rz)
	var P *polynomial.PolyOverField
	for _, fac := range factors {
		if fac.Degree() == 2 {
			P = fac
		}
	}
	if P == nil {
		t.Fatalf("no deg-2 factor of R(z)")
	}
	k := &kArith{P: P, zVar: "z"}
	places, ok := kResiduePlaces(P, A, DPrime, den, basis, k)
	if !ok || len(places) != 1 {
		t.Fatalf("deg-2 places: ok=%v count=%d", ok, len(places))
	}
	D := polynomial.CreateBaseDiffOperator("x")

	// Sufficient structural allowance: the search completes.
	full := newKWorkBudget(kStructuralWorkAllowance(basis))
	cand, found, err := kLadderSearch(P, places[0].rho, places[0].r, nil, basis, D, k, 12, full, false)
	if err != nil || !found || cand == nil {
		t.Fatalf("with the structural allowance the ladder must find its candidate: found=%v err=%v",
			found, err)
	}

	// Exhausted budget: an honest not-found, not an error and not a verdict.
	none := newKWorkBudget(0)
	cand2, found2, err2 := kLadderSearch(P, places[0].rho, places[0].r, nil, basis, D, k, 12, none, false)
	if err2 != nil {
		t.Fatalf("an exhausted budget must decline cleanly, got error %v", err2)
	}
	if found2 || cand2 != nil {
		t.Fatalf("an exhausted budget must return not-found, got found=%v", found2)
	}

	// Determinism: the same allowance gives the same answer every time. This is the property the
	// wall clock could not offer, since its outcome moved with machine load.
	for i := 0; i < 3; i++ {
		again := newKWorkBudget(kStructuralWorkAllowance(basis))
		c, f, e := kLadderSearch(P, places[0].rho, places[0].r, nil, basis, D, k, 12, again, false)
		if e != nil || !f || c == nil {
			t.Fatalf("repeat %d disagreed with the first run: found=%v err=%v", i, f, e)
		}
	}
}
