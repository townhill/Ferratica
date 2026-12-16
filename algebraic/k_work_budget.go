package algebraic

// Deterministic structural work budget for the K-divisor constructions
// (Ferratica-mrc5, split from Ferratica-v154).
//
// WHY NOT A WALL CLOCK. The ladder and divisor-sum searches used to self-terminate on elapsed
// time (10s and 4s). That makes the RESULT depend on machine load: the same integrand can return a
// log term on an idle machine and an honest not-found under the 8-way gate, because the cap is
// reached before the search is. v154 measured that above roughly 4x contention, and the rest of
// the integration cascade has already moved to request-local structural work for the same reason.
//
// WHAT IS COUNTED. Only the operations whose cost actually grows with the problem:
//
//	one unit per ladder rung l              (the l-loop in kLadderSearch)
//	one unit per divisor-sum pole order B   (the B-loop in kDivisorSumLogTermL1)
//	kWorkVerifyCost per trace verification  (verifyLogPartDerivative)
//
// Verification is weighted because it is the step whose per-rung coefficient swell -- roughly 35x
// per order -- motivated the original cap.
//
// Both loops were ALREADY bounded structurally, by kLadderBudget and by dTotal+1; instrumenting
// every deadline check across the full polynomial shard suite and the algebraic suite recorded 151
// loop iterations and ZERO deadline trips, with the ladder running l=1..12 to its structural bound.
// So the wall clock was never what terminated a search here -- it was latent nondeterminism only.
//
// EXHAUSTION IS AN HONEST NOT-FOUND, never a verdict of non-elementarity: the Mazur bound does not
// apply over a number field, which is the same contract the wall-clock budgets carried.
type kWorkBudget struct{ remaining int }

// kWorkVerifyCost is what one trace verification costs against the budget.
const kWorkVerifyCost = 8

// kWorkUnitBase scales the allowance below. It is set so the allowance exceeds the worst per-call
// usage observed across the corpus (at most 12 ladder rungs plus a handful of verifications) by
// roughly an order of magnitude, so this conversion changes no existing result -- it removes the
// load dependence, it does not tighten the search.
const kWorkUnitBase = 64

// newKWorkBudget returns a budget of exactly n units; n <= 0 yields an already-exhausted budget.
func newKWorkBudget(n int) *kWorkBudget {
	if n < 0 {
		n = 0
	}
	return &kWorkBudget{remaining: n}
}

// charge deducts n units and reports whether the work may proceed. A nil budget is treated as
// unlimited, so a caller that has no structural information does not silently get zero.
func (b *kWorkBudget) charge(n int) bool {
	if b == nil {
		return true
	}
	if b.remaining < n {
		b.remaining = 0
		return false
	}
	b.remaining -= n
	return true
}

// kStructuralWorkAllowance sizes a budget from the MODEL rather than the clock. Both searches are
// bounded by the integral basis they run over: the ladder explores at most kLadderBudget rungs and
// the divisor sum at most one pole order per basis degree, and either may repeat across basis
// elements, so the allowance scales with the basis size and the genus that bound those loops.
func kStructuralWorkAllowance(basis *IntegralBasis) int {
	n := 1
	g := 0
	if basis != nil {
		if len(basis.Elements) > n {
			n = len(basis.Elements)
		}
		if gg := Genus(basis); gg > 0 {
			g = gg
		}
	}
	return kWorkUnitBase * (1 + g) * (1 + n)
}
