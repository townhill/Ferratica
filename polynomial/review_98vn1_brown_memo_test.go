package polynomial

// Ferratica-98vn1: what the Brown fallback memo may replay.
//
// polyMVGCDBrownFallback's outcome depends on the operands AND on the budget, which is 20,000
// evaluations by default and 400,000 inside a BrownFallbackScope. The process-global memo was
// keyed on the operands alone, so a default-budget DECLINE was replayed to a scoped caller that
// would have succeeded, and the gcd was lost for the rest of the process. Declines are now keyed
// on the budget. A SUCCESS is a certified gcd and stays shared with every caller: that sharing
// is what keeps TestVz4tMixedIndexSumDenominatorTerminates terminating (see the comment in
// polyMVGCDBrownFallback). Each subtest below uses its own operand pair, so its memo entries are
// cold and the outcome can only come from that subtest's own calls.

import (
	"math/big"
	"strconv"
	"testing"
)

// review98vn1Sparse builds ca*a^15 + cb*b^15 + cc*c^15 + cx*x^15 + c0.
func review98vn1Sparse(ca, cb, cc, cx, c0 int64) *PolyMV {
	out := NewPolyConst(big.NewRat(c0, 1))
	for _, term := range []struct {
		name  string
		coeff int64
	}{{"a", ca}, {"b", cb}, {"c", cc}, {"x", cx}} {
		pow := NewPolyConst(big.NewRat(1, 1))
		v := NewPolyVar(term.name)
		for i := 0; i < 15; i++ {
			pow = pow.Mul(v)
		}
		out = out.Add(NewPolyConst(big.NewRat(term.coeff, 1)).Mul(pow))
	}
	return out
}

// review98vn1RequireGCD checks that got is the gcd g of A = g*p and B = g*q up to a unit.
func review98vn1RequireGCD(t *testing.T, step string, got, g, A, B *PolyMV) {
	t.Helper()
	if got == nil || got.IsZero() {
		t.Fatalf("%s: nil or zero gcd", step)
	}
	if _, err := PolyMVExactDiv(A, got); err != nil {
		t.Fatalf("%s: result does not divide A: %v", step, err)
	}
	if _, err := PolyMVExactDiv(B, got); err != nil {
		t.Fatalf("%s: result does not divide B: %v", step, err)
	}
	// Associate of g: each divides the other.
	if _, err := PolyMVExactDiv(got, g); err != nil {
		t.Fatalf("%s: result %s is not a multiple of g: %v", step, got, err)
	}
	if _, err := PolyMVExactDiv(g, got); err != nil {
		t.Fatalf("%s: result %s does not divide g: %v", step, got, err)
	}
}

func TestReview98vn1BrownFallbackMemoKeysDeclinesOnBudget(t *testing.T) {
	// A = g*p and B = g*q have 4 variables of degree 30 each, so the dense lower bound on the
	// number of images, 31^3 = 29,791 over the three parameters, exceeds the default budget
	// (decline after a short probe) and fits the scoped one (success).
	if lower := 31 * 31 * 31; lower <= polyMVGCDBrownFallbackDefaultBudget || lower > polyMVGCDBrownFallbackScopedBudget {
		t.Fatalf("budgets changed (default %d, scoped %d): the lower bound %d no longer separates them; resize the operands",
			polyMVGCDBrownFallbackDefaultBudget, polyMVGCDBrownFallbackScopedBudget, lower)
	}

	t.Run("default-then-scoped-then-default", func(t *testing.T) {
		g := review98vn1Sparse(1, 1, 1, 1, 1)
		A := g.Mul(review98vn1Sparse(1, 2, 3, 4, 5))
		B := g.Mul(review98vn1Sparse(1, -1, 1, -1, 7))

		if got, ok := polyMVGCDBrownFallback(A, B); ok {
			t.Fatalf("default budget: fallback answered (%s), want a decline", got)
		}

		func() {
			release := BrownFallbackScope()
			defer release()
			got, ok := polyMVGCDBrownFallback(A, B)
			if !ok {
				t.Fatalf("scoped budget: fallback declined; the default-budget decline was replayed from the memo")
			}
			review98vn1RequireGCD(t, "scoped budget", got, g, A, B)
			// A second scoped call is a memo hit and must replay the same success.
			again, ok := polyMVGCDBrownFallback(A, B)
			if !ok || !again.Sub(got).IsZero() {
				t.Fatalf("scoped budget, second call: ok=%v, want the same gcd again", ok)
			}
		}()

		// The certified gcd found in the scope is shared with default-budget callers.
		got, ok := polyMVGCDBrownFallback(A, B)
		if !ok {
			t.Fatalf("default budget after a scoped success: fallback declined, want the certified gcd from the memo")
		}
		review98vn1RequireGCD(t, "default budget after a scoped success", got, g, A, B)
	})

	t.Run("a-default-decline-is-memoized-at-the-default-budget", func(t *testing.T) {
		g := review98vn1Sparse(1, 1, 1, 1, 3)
		A := g.Mul(review98vn1Sparse(1, 2, 3, 4, 9))
		B := g.Mul(review98vn1Sparse(1, -1, 1, -1, 11))
		for i := 0; i < 2; i++ {
			if got, ok := polyMVGCDBrownFallback(A, B); ok {
				t.Fatalf("default budget, call %d: fallback answered (%s), want a decline", i+1, got)
			}
		}
		if _, hit := brownFallbackMemo.Load(strconv.Itoa(polyMVGCDBrownFallbackDefaultBudget) + "|" + A.String() + "|" + B.String()); !hit {
			t.Fatalf("the default-budget decline was not recorded under its budget")
		}
	})

	t.Run("scoped-then-default", func(t *testing.T) {
		// A different pair (other constant terms), so nothing above has touched its memo entries.
		g := review98vn1Sparse(1, 1, 1, 1, 2)
		A := g.Mul(review98vn1Sparse(1, 2, 3, 4, 6))
		B := g.Mul(review98vn1Sparse(1, -1, 1, -1, 8))

		func() {
			release := BrownFallbackScope()
			defer release()
			got, ok := polyMVGCDBrownFallback(A, B)
			if !ok {
				t.Fatalf("scoped budget: fallback declined on a cold memo")
			}
			review98vn1RequireGCD(t, "scoped budget", got, g, A, B)
		}()

		got, ok := polyMVGCDBrownFallback(A, B)
		if !ok {
			t.Fatalf("default budget after a scoped success: fallback declined, want the certified gcd from the memo")
		}
		review98vn1RequireGCD(t, "default budget after a scoped success", got, g, A, B)
	})
}

// TestReview98vn1BrownOverrunMemoIsKeyedOnLimit covers the second memo of the bead:
// brownGCDPolyOverField remembers the inputs whose run hit a guardrail, and that memory was keyed
// on the operands alone, so an overrun at a small evaluation limit was replayed to every later
// call on the same pair, whatever its limit.
//
// A = (a*x+b)(c*x+d) and B = (a*x+b)(d*x+c) have degree 1 in each of the four parameters, so the
// dense lower bound is 2^4 = 16 images; but the leading coefficients share the factor a, and
// Algorithm P interpolates one more point for it (brownPCtx.gcd, Step (5): nubar is
// deg gbar + deg F), so the run needs more than 16. The limits between the two therefore pass
// the lower-bound check and overrun. The test raises the limit until the gcd is found: with the
// old key the first overrun made every later limit decline.
func TestReview98vn1BrownOverrunMemoIsKeyedOnLimit(t *testing.T) {
	params := []string{"a", "b", "c", "d"}
	G := brownTestPoly(t, "a*x+b", params)
	A := G.Mul(brownTestPoly(t, "c*x+d", params))
	B := G.Mul(brownTestPoly(t, "d*x+c", params))

	overruns := 0
	for limit := 1; limit <= brownMaxEvaluations; limit += 1 + limit/8 {
		before := brownOverrunCount.Load()
		g, ha, hb, ok := brownGCDPolyOverField(A, B, limit)
		if !ok {
			if brownOverrunCount.Load() > before {
				overruns++ // got past the lower-bound check and hit the evaluation limit
			}
			continue
		}
		if overruns == 0 {
			t.Fatalf("limit %d succeeded with no overrun before it: this pair no longer exercises the overrun memo, pick one "+
				"whose run needs more images than the dense lower bound", limit)
		}
		t.Logf("gcd found at limit %d after %d remembered overrun(s) at smaller limits", limit, overruns)
		requireBrownIdentity(t, A, g, ha)
		requireBrownIdentity(t, B, g, hb)
		requireSameUpToUnit(t, g, G)
		return
	}
	t.Fatalf("declined at every limit up to %d after %d overrun(s): an overrun remembered at a small limit is replayed at larger ones",
		brownMaxEvaluations, overruns)
}
