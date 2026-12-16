package polynomial

import (
	"bytes"
	"runtime"
	"strconv"
	"sync"
	"sync/atomic"
)

// brownFallbackMemo caches fallback outcomes: a certified gcd by operand strings, a decline (nil)
// by evaluation budget and operand strings (see polyMVGCDBrownFallback). It is bounded by
// brownFallbackMemoMaxEntries and simply stops recording when full.
var (
	brownFallbackMemo        sync.Map
	brownFallbackMemoEntries atomic.Int64
)

const brownFallbackMemoMaxEntries = 4096

func brownFallbackMemoStore(key string, g *PolyMV) {
	if brownFallbackMemoEntries.Load() >= brownFallbackMemoMaxEntries {
		return
	}
	if _, loaded := brownFallbackMemo.LoadOrStore(key, g); !loaded {
		brownFallbackMemoEntries.Add(1)
	}
}

// The fallback's evaluation budget depends on WHERE PolyMVGCD was called from. Brown's cost
// is the number of univariate images (Sec 5 of Brown 1971), 20-40 µs each here, so the full
// budget is up to ~15 s per call. Measured on the 47d15 rows: inside a Hermite reduction or
// the Euler symbolic route the rescues are few and decisive (∫(b+2cx)·sqrt(a+bx+cx²)/(d+ex)⁵dx needs seven of them at
// 2-4 s each to reach its verified answer, and ∫1/((d+ex)(a+bx+cx²)⁵)dx went from 5 TB to
// 22 s), whereas the parametric field PRS of a residue resultant (the AppellF1 family) and
// the squarefree step of a parametric polynomial ask for thousands of gcds of coprime or
// out-of-reach pairs, and burning the full budget on each turned a 22 s test into hours. So
// the full budget applies only inside a BrownFallbackScope, which the Hermite reductions and
// the Euler symbolic route open on their goroutine, and the residue resultants close again
// (BrownFallbackScopeDefault); everywhere else a small budget (with the memo above) keeps a hopeless
// call to a fraction of a second. Scopes are keyed by goroutine, so the choice depends only on
// the call stack, never on timing. All of this is an implementation guardrail (CLAUDE.md §7),
// never a verdict: past a budget the fallback declines and PolyMVGCD returns the PRS path's
// conservative divisor exactly as before.
const (
	polyMVGCDBrownFallbackScopedTerms   = 3000
	polyMVGCDBrownFallbackScopedBudget  = 400_000
	polyMVGCDBrownFallbackDefaultBudget = 20_000
)

// brownFallbackScopes maps a goroutine id to the budget its innermost open scope grants.
var brownFallbackScopes sync.Map

// goroutineID parses the runtime's goroutine header; it is only used on the rare fallback path.
func goroutineID() uint64 {
	var buf [64]byte
	n := runtime.Stack(buf[:], false)
	fields := bytes.Fields(buf[:n])
	if len(fields) < 2 {
		return 0
	}
	id, err := strconv.ParseUint(string(fields[1]), 10, 64)
	if err != nil {
		return 0
	}
	return id
}

// BrownFallbackScope grants PolyMVGCD's Brown fallback its full evaluation budget on the
// calling goroutine until the returned release function runs. Hermite reductions open it; a
// nested scope restores the previous budget on release.
func BrownFallbackScope() (release func()) {
	id := goroutineID()
	if id == 0 {
		return func() {}
	}
	prev, had := brownFallbackScopes.Load(id)
	brownFallbackScopes.Store(id, polyMVGCDBrownFallbackScopedBudget)
	return func() {
		if had {
			brownFallbackScopes.Store(id, prev)
		} else {
			brownFallbackScopes.Delete(id)
		}
	}
}

// BrownFallbackScopeDefault forces the default budget on the calling goroutine until release,
// inside an open full-budget scope: the residue resultants open it, because their parametric
// field PRS is exactly the path on which the full budget is wasted.
func BrownFallbackScopeDefault() (release func()) {
	id := goroutineID()
	if id == 0 {
		return func() {}
	}
	prev, had := brownFallbackScopes.Load(id)
	brownFallbackScopes.Store(id, polyMVGCDBrownFallbackDefaultBudget)
	return func() {
		if had {
			brownFallbackScopes.Store(id, prev)
		} else {
			brownFallbackScopes.Delete(id)
		}
	}
}

func polyMVGCDBrownFallbackBudget(a, b *PolyMV) int {
	if v, ok := brownFallbackScopes.Load(goroutineID()); ok {
		if budget, _ := v.(int); budget > 0 && countPolyMVTerms(a)+countPolyMVTerms(b) <= polyMVGCDBrownFallbackScopedTerms {
			return budget
		}
	}
	return polyMVGCDBrownFallbackDefaultBudget
}

// polyMVGCDBrownFallback computes gcd(a, b) by Brown's modular algorithm when the PRS path
// gave up. ok=false means "not decided here".
func polyMVGCDBrownFallback(a, b *PolyMV) (*PolyMV, bool) {
	if a == nil || b == nil || a.IsZero() || b.IsZero() || a.IsConstant() || b.IsConstant() {
		return nil, false
	}
	// The same operand pair recurs: a parametric field PRS re-normalizes identical fractions
	// at every step (one AppellF1 resultant asked 468 times for 9 distinct pairs, all declines),
	// and a decline that cost the whole budget must not be paid again. So outcomes are memoized,
	// under two different keys (Ferratica-98vn1):
	//
	//   - A DECLINE is a function of the operands AND of the evaluation budget, which differs by
	//     caller (default, or the full budget inside a BrownFallbackScope). It is keyed on both,
	//     so a default-budget decline is never replayed to a scoped caller that can compute the
	//     gcd. With the operands-only key it was, and the gcd was lost for the rest of the process.
	//   - A SUCCESS is a gcd certified by Brown's exact product identity (Step (13)), valid for
	//     every caller whatever budget found it. It is keyed on the operands alone and shared.
	//
	// Sharing successes means a default-budget caller can receive a gcd it could not have
	// computed itself, when a scoped caller met the same pair earlier in the process. That
	// history dependence is deliberate and only ever improves a result: a parametric compositum
	// such as 1/(((a+b*x)^(1/3)+sqrt(c+d*x))*sqrt(e+f*x)) asks for pairs needing 43,000-58,000
	// images first inside a Hermite reduction and then from default-budget code; keyed strictly
	// on the budget, the second group declined, the fractions stayed unreduced and grew to
	// 150,000-term operands (TestVz4tMixedIndexSumDenominatorTerminates: over 400 s against
	// 55 s). Removing the dependence altogether needs a request-scoped memo or a larger default
	// budget, not a narrower key.
	budget := polyMVGCDBrownFallbackBudget(a, b)
	pair := a.String() + "|" + b.String()
	successKey := "gcd|" + pair
	declineKey := strconv.Itoa(budget) + "|" + pair
	if cached, hit := brownFallbackMemo.Load(successKey); hit {
		if g, _ := cached.(*PolyMV); g != nil {
			return g, true
		}
	}
	if _, hit := brownFallbackMemo.Load(declineKey); hit {
		return nil, false
	}
	g, _, _, ok := brownGCDPolyMV(a, b, budget)
	if ok && g != nil && !g.IsZero() {
		brownFallbackMemoStore(successKey, g)
	} else {
		brownFallbackMemoStore(declineKey, nil)
	}
	if !ok || g == nil || g.IsZero() {
		return nil, false
	}
	return g, true
}
