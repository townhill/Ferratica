package polynomial

import (
	"runtime"
	"strconv"
	"strings"
	"sync"
)

// Request-local memo of the reduced integrals of the square-factor route (Ferratica-8rv3v).
//
// THE REPEAT. Inside a by-parts recursion the same remainder is posed by several parents and in several
// spellings of its radicand, sqrt(x^4 - 2*x^2) and sqrt(x^4 + (-2)*x^2). Both reduce to one integrand in
// sqrt(x^2 - 2), which integrateSquareFactorReduced then integrated once per visit: 20-24 s each, four
// times over, on asec(x)/(x*(1+x)^(3/2)), all with the same decline.
//
// WHY REUSING THE OUTCOME IS FAITHFUL. With by-parts steps in progress the reduced integrand runs on a
// route work made by freshKeepingPrimitiveIBPSteps: budgets, depths and refutations of its own, no options
// and no deadline of the caller's. What is left to distinguish two calls is in the key:
//
//   - the text of the reduced integrand, never a canonical form: some routes answer only some spellings
//     (primitive_ibp_circular_step.go);
//   - the variable and the by-parts steps in progress, in order;
//   - the functions on the calling goroutine's stack, in order. Many routes ask which requests and routes
//     are above them (routeFramesOnStack, bppfLastResortRequest), so the same text may be answered under one
//     caller and declined under another. The whole list is kept, not only the functions that are asked about
//     today: a new stack gate then cannot make this memo wrong.
//
// The shared algebraic-core memo is not in the key, because its outcomes are functions of their own keys
// (shareAlgebraicCoreMemo). A decline is stored as the decline it is and never becomes a verdict. A stored
// answer is a candidate that the caller still verifies against its own integrand.
//
// SCOPE. The memo is reached through the request's route work, like the core memo, and passed on by
// freshKeepingPrimitiveIBPSteps only: it never spans two user requests. Without a by-parts step in progress
// the reduced integrand is a fresh request and is not memoized.
//
// NOT HERE. integrateStringWithStructuralWorkMode repeats itself too, but runs on the caller's budgets,
// which the earlier calls have spent: an identical later call can be declined where the first one answered.

// squareFactorMemoMaxEntries bounds the memo (CLAUDE.md §7): past it the reduced integrand simply runs.
const squareFactorMemoMaxEntries = 64

// squareFactorMemo holds the outcomes; runs and hits are diagnostics for the tests, not a control path.
type squareFactorMemo struct {
	mu         sync.Mutex
	entries    map[string]routeStringOutcome
	runs, hits int
}

// squareFactorReducedMemo returns w's memo, creating it on first use.
func (w *integrationRouteWork) squareFactorReducedMemo() *squareFactorMemo {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.squareFactor == nil {
		w.squareFactor = &squareFactorMemo{}
	}
	return w.squareFactor
}

// once returns the outcome of run for key, running it at most once. A nil memo or an empty key runs it
// directly. The lock is not held while run executes: run re-enters the pipeline, and this memo with it.
func (m *squareFactorMemo) once(key string, run func() (string, bool)) (string, bool) {
	if m == nil || key == "" {
		return run()
	}
	m.mu.Lock()
	if out, found := m.entries[key]; found {
		m.hits++
		m.mu.Unlock()
		return out.result, out.ok
	}
	m.runs++
	m.mu.Unlock()

	result, ok := run()

	m.mu.Lock()
	defer m.mu.Unlock()
	if m.entries == nil {
		m.entries = make(map[string]routeStringOutcome)
	}
	if len(m.entries) < squareFactorMemoMaxEntries {
		m.entries[key] = routeStringOutcome{result: result, ok: ok}
	}
	return result, ok
}

// squareFactorMemoKey is the key described above, every part quoted so that the parts cannot run into each
// other. It is empty, which means "do not memoize", when the stack is too deep to be read whole.
func squareFactorMemoKey(reduced, variable string, steps []primitiveIBPStep) string {
	stack, ok := callingFunctionNames()
	if !ok {
		return ""
	}
	var sb strings.Builder
	part := func(s string) {
		sb.WriteString(strconv.Quote(s))
		sb.WriteByte(' ')
	}
	part(reduced)
	part(variable)
	for _, step := range steps {
		part(step.cofactor)
		part(step.primitivePrime)
		part(step.variable)
	}
	sb.WriteString("@ ")
	for _, name := range stack {
		part(name)
	}
	return sb.String()
}

// callingFunctionNames lists the functions on the calling goroutine's stack, innermost first, this one and
// its caller excluded. ok is false when the stack exceeds routeReentryMaxFrames.
func callingFunctionNames() (names []string, ok bool) {
	pcs := make([]uintptr, routeReentryMaxFrames)
	n := runtime.Callers(3, pcs)
	if n == 0 || n == len(pcs) {
		return nil, false
	}
	frames := runtime.CallersFrames(pcs[:n])
	for {
		frame, more := frames.Next()
		names = append(names, frame.Function)
		if !more {
			return names, true
		}
	}
}
