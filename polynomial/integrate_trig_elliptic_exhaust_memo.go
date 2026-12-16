package polynomial

// Request-local memo of trig-elliptic runs that exhausted the work limit (ekCtx).
//
// One request can reach the one-radical engine several times with the SAME decomposition: the route's own
// radical splits produce it from two split forms, and the merged-square-root transport
// (integrate_merged_square_root_transport.go) resubmits the integrand with its two radicals merged. On RUBI
// 4.1.2.2 (g*cos(e+f*x))^(5/2)/((d*sin(e+f*x))^(9/2)*(a+b*sin(e+f*x))) the shift mode exhausted the limit
// four times, about a minute each, on two distinct decompositions.
//
// SOUNDNESS OF THE SKIP. After ellipticDecompose the charged work of ellipticParts.answer is a function of
// the decomposition alone: every charge is an operation of K = Q(parameters) on F, T, m, t0 under the mode's
// fixed ekCtx flags, and the nested requests of the answer phase are built from F, wExpr, phi and (outside
// the shift mode) TAST, all of which are in the key. The meter is deterministic (operand sizes, not a clock).
// So if the answer phase exhausted a remaining budget R on a decomposition, it exhausts every remaining
// budget R' <= R on the same decomposition, and the run can be declined without being repeated. A run with
// a LARGER remaining budget is not covered and runs. The skip therefore changes no outcome: it returns the
// decline ("not handled", never a verdict) that the run would have reached.

import (
	"crypto/sha256"
	"fmt"
	"sort"
	"strings"
	"sync"
)

type ellipticExhaustMemo struct {
	mu sync.Mutex
	// insufficient maps a decomposition key to the largest remaining budget (limit minus the work at the end
	// of the decomposition) that the answer phase is known to exhaust.
	insufficient map[[sha256.Size]byte]int64
	skipped      int // runs declined from the memo (diagnostics and tests)
}

func newEllipticExhaustMemo() *ellipticExhaustMemo {
	return &ellipticExhaustMemo{insufficient: map[[sha256.Size]byte]int64{}}
}

// knownInsufficient reports whether the answer phase is known to exhaust the remaining budget on key.
func (m *ellipticExhaustMemo) knownInsufficient(key [sha256.Size]byte, remaining int64) bool {
	if m == nil {
		return false
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	if r, ok := m.insufficient[key]; ok && remaining <= r {
		m.skipped++
		return true
	}
	return false
}

// record notes that the answer phase exhausted the remaining budget on key.
func (m *ellipticExhaustMemo) record(key [sha256.Size]byte, remaining int64) {
	if m == nil {
		return
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	if r, ok := m.insufficient[key]; !ok || remaining > r {
		m.insufficient[key] = remaining
	}
}

// ellipticExhaustMemoOf returns the request's memo, creating it on first use; nil without a request.
func ellipticExhaustMemoOf(opts *IntegrateOptions) *ellipticExhaustMemo {
	if opts == nil {
		return nil
	}
	if opts.ellipticExhaust == nil {
		opts.ellipticExhaust = newEllipticExhaustMemo()
	}
	return opts.ellipticExhaust
}

// shareEllipticExhaustMemo is the adjustment (integrateInnerOutcomeWith) that gives an inner request the
// parent's memo, so a decomposition the parent exhausted is not ground through again inside the image.
// Nothing else of the parent is shared: the inner request keeps its own deadline and route work.
func shareEllipticExhaustMemo(parent *IntegrateOptions) func(*IntegrateOptions) {
	memo := ellipticExhaustMemoOf(parent)
	if memo == nil {
		return nil
	}
	return func(inner *IntegrateOptions) { inner.ellipticExhaust = memo }
}

// exhaustKey fingerprints everything the charged work of the answer phase depends on (see the file comment).
func (p *ellipticParts) exhaustKey(params []string) [sha256.Size]byte {
	return sha256.Sum256([]byte(p.exhaustKeyText(params)))
}

func (p *ellipticParts) exhaustKeyText(params []string) string {
	var b strings.Builder
	rf := func(r *RationalFunc) {
		if r == nil {
			b.WriteString("nil")
		} else {
			b.WriteString(r.String())
		}
		b.WriteByte(';')
	}
	poly := func(q ekPoly) {
		for _, c := range q {
			rf(c)
		}
		b.WriteByte('|')
	}
	// The parameter list reaches the nested requests only, as a set: callers extract it in no fixed order.
	sorted := append([]string(nil), params...)
	sort.Strings(sorted)
	fmt.Fprintf(&b, "%d|%q|%q|", p.mode, p.variable, sorted)
	poly(p.T)
	for _, f := range p.F {
		poly(f.num)
		poly(f.den)
	}
	rf(p.m)
	rf(p.t0)
	b.WriteString(formatExpr(p.wExpr))
	b.WriteByte('|')
	b.WriteString(formatExpr(p.phi))
	b.WriteByte('|')
	if p.mode != ellipticModeShift {
		// quadOddElementary (not run in the shift mode) writes TAST into a nested request.
		b.WriteString(formatExpr(p.TAST))
	}
	return b.String()
}
