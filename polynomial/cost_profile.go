package polynomial

import (
	"fmt"
	"hash/fnv"
	"math/big"
	"os"
	"runtime"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// Per-integrand cost profiling (Ferratica-13lz).
//
// PURPOSE. When an integrand is slow, answer one question fast: is this REDUNDANT WORK,
// which is a bug to fix, or genuinely expensive algebra, which is rare and only then
// worth a bound? Both stages fixed in e558bb876 were redundancy bugs and both cost
// considerable ad-hoc profiling to find. The 34ti dense-conversion pathology was another:
// 732M allocations for six integrands, which turned out to be a quadratic conversion
// doing no mathematics rather than expensive mathematics.
//
// The discriminator is repetition. Genuinely expensive algebra does a lot of DISTINCT
// work; a redundancy bug does the SAME work over and over. So alongside the volume
// counters this records an argument fingerprint per call and reports how many calls
// repeated a fingerprint already seen.
//
// COST WHEN DISABLED. Every hook is a single atomic load on a package-level flag that is
// false unless a profile is running, so the instrumented functions keep their behaviour
// and effectively their speed. Nothing here ever influences a result: the collector is
// write-only from the algorithms' point of view, and no code outside this file reads it.
// See polynomial/COST_PROFILING.md for the runbook.
//
// COST WHEN ENABLED is deliberately high. Fingerprinting serialises both operands, so a
// profiled run is much slower than a normal one. That is the right trade for a diagnostic
// aid: it is opt-in, and it answers a question sampling profilers answer badly.

// costProfileActive gates every hook. A plain atomic load keeps the disabled path cheap.
var costProfileActive atomic.Bool

var (
	// costProfileSessionMu serialises whole profiling sessions and is held for the
	// duration of the profiled function.
	costProfileSessionMu sync.Mutex
	// costProfileDataMu guards the collector itself and is taken only for the moment
	// a call is recorded. It MUST be distinct from the session mutex: a single mutex
	// held across the profiled function would self-deadlock on the first hook.
	costProfileDataMu  sync.Mutex
	costProfileCurrent *CostProfile
)

// CostOpStats accumulates the per-operation counters named in Ferratica-13lz.
type CostOpStats struct {
	// Calls is the number of instrumented invocations.
	Calls int64
	// Work is the operation's natural work unit summed over calls. For the dense
	// multiplications it is sum of len(a)*len(b), the Cartesian term count.
	Work int64
	// MaxCoeffBits is the largest single big.Rat coefficient seen, in bits
	// (numerator plus denominator). Cost scales with coefficient BITS at fixed
	// degree, so a term-count work unit alone is blind to the expensive cases.
	MaxCoeffBits int
	// TotalCoeffBits is the cumulative coefficient bit length across calls.
	TotalCoeffBits int64
	// Repeats counts calls whose argument fingerprint had already been seen.
	Repeats int64
	// fingerprints maps an argument fingerprint to how often it has been seen.
	fingerprints map[uint64]int64
	// RepeatStacks holds a goroutine stack captured the moment a fingerprint's repeat
	// count first crossed costProfileStackThreshold. This is the step after the repeat
	// fraction: it says WHERE the same work is being requested from. Capped at
	// costProfileMaxStacks entries per operation so a profiled run stays bounded.
	RepeatStacks []string
}

// DistinctArgs reports how many different argument fingerprints this operation saw.
func (s *CostOpStats) DistinctArgs() int { return len(s.fingerprints) }

// TopRepeat reports the highest number of times any single argument fingerprint recurred.
func (s *CostOpStats) TopRepeat() int64 {
	var top int64
	for _, n := range s.fingerprints {
		if n > top {
			top = n
		}
	}
	return top
}

// RepeatFraction is the share of calls that repeated earlier arguments, in [0,1].
// A value near 1 is the signature of a redundancy bug rather than genuine cost.
func (s *CostOpStats) RepeatFraction() float64 {
	if s.Calls == 0 {
		return 0
	}
	return float64(s.Repeats) / float64(s.Calls)
}

// CostProfile is one profiling session's totals.
type CostProfile struct {
	Ops          map[string]*CostOpStats
	Elapsed      time.Duration
	AllocObjects uint64
	AllocBytes   uint64
}

// costProfileRedundancyThreshold is the repeat fraction at or above which the report
// calls an operation out as redundancy-suspected. It is a reporting hint only.
const costProfileRedundancyThreshold = 0.5

// costProfileMinCallsForVerdict avoids labelling a handful of calls as a pattern.
const costProfileMinCallsForVerdict = 20

// costProfileStackThreshold is the repeat count at which a fingerprint earns a stack
// capture. High enough that incidental repetition is ignored, low enough to fire inside a
// short run.
const costProfileStackThreshold = 64

// costProfileMaxStacks bounds captured stacks per operation.
const costProfileMaxStacks = 3

// CostProfileEnabledByEnv reports whether BL_COST_PROFILE=1 is set. Callers that want to
// profile only on request can gate on this; RunCostProfile itself does not consult it, so
// a test can profile deliberately without touching the environment.
func CostProfileEnabledByEnv() bool { return os.Getenv("BL_COST_PROFILE") == "1" }

// RunCostProfile runs fn with cost profiling enabled and returns the collected profile.
//
// Only one profile may be collected at a time; the call serialises on a mutex, so
// concurrent callers queue rather than interleave. Work performed on OTHER goroutines
// during fn is still recorded, since the hooks are global, so run fn without unrelated
// background work if the numbers are to mean anything.
func RunCostProfile(fn func()) *CostProfile {
	costProfileSessionMu.Lock()
	defer costProfileSessionMu.Unlock()

	profile := &CostProfile{Ops: make(map[string]*CostOpStats)}
	costProfileDataMu.Lock()
	costProfileCurrent = profile
	costProfileDataMu.Unlock()
	costProfileActive.Store(true)

	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	started := time.Now()

	func() {
		defer func() {
			costProfileActive.Store(false)
			costProfileDataMu.Lock()
			costProfileCurrent = nil
			costProfileDataMu.Unlock()
		}()
		fn()
	}()

	profile.Elapsed = time.Since(started)
	runtime.ReadMemStats(&after)
	profile.AllocObjects = after.Mallocs - before.Mallocs
	profile.AllocBytes = after.TotalAlloc - before.TotalAlloc
	return profile
}

// costProfileRecord adds one call to the named operation. fingerprint identifies the
// arguments; coeffBits is the largest coefficient bit length involved, or 0 if unknown.
// It is a no-op unless a profile is running.
func costProfileRecord(op string, fingerprint uint64, work int64, coeffBits int, describe func() string) {
	if !costProfileActive.Load() {
		return
	}
	costProfileDataMu.Lock()
	defer costProfileDataMu.Unlock()
	profile := costProfileCurrent
	if profile == nil {
		return
	}
	stats := profile.Ops[op]
	if stats == nil {
		stats = &CostOpStats{fingerprints: make(map[uint64]int64)}
		profile.Ops[op] = stats
	}
	stats.Calls++
	stats.Work += work
	stats.TotalCoeffBits += int64(coeffBits)
	if coeffBits > stats.MaxCoeffBits {
		stats.MaxCoeffBits = coeffBits
	}
	if stats.fingerprints[fingerprint] > 0 {
		stats.Repeats++
	}
	stats.fingerprints[fingerprint]++
	if stats.fingerprints[fingerprint] == costProfileStackThreshold && len(stats.RepeatStacks) < costProfileMaxStacks {
		buf := make([]byte, 8192)
		n := runtime.Stack(buf, false)
		args := ""
		if describe != nil {
			args = describe()
		}
		stats.RepeatStacks = append(stats.RepeatStacks,
			fmt.Sprintf("fingerprint %#x reached %d repeats\nargs: %s\n%s",
				fingerprint, costProfileStackThreshold, args, buf[:n]))
	}
}

// costProfileRunning reports whether a hook should do its (expensive) fingerprinting.
// Instrumented functions must call this before computing a fingerprint, never after.
func costProfileRunning() bool { return costProfileActive.Load() }

// ratBitLen measures a rational coefficient's size as numerator bits plus denominator
// bits. Coefficient growth at fixed degree is a common cost driver that a term count
// cannot see, so it is reported separately.
func ratBitLen(r *big.Rat) int {
	if r == nil {
		return 0
	}
	return r.Num().BitLen() + r.Denom().BitLen()
}

// densePolyFingerprint canonically hashes a dense polynomial: keys are already packed and
// are sorted here so the hash does not depend on map iteration order. Coefficients are
// included, since the redundancy this detects is the same VALUES being recomputed.
func densePolyFingerprint(p densePoly) (uint64, int) {
	keys := make([]string, 0, len(p))
	for key := range p {
		keys = append(keys, key)
	}
	sort.Strings(keys)

	h := fnv.New64a()
	maxBits := 0
	for _, key := range keys {
		h.Write([]byte(key))
		h.Write([]byte{0xff})
		coeff := p[key]
		if bits := ratBitLen(coeff); bits > maxBits {
			maxBits = bits
		}
		if coeff != nil {
			h.Write([]byte(coeff.RatString()))
		}
		h.Write([]byte{0xfe})
	}
	return h.Sum64(), maxBits
}

// combineFingerprints mixes two operand hashes into one argument fingerprint. The two
// sides are mixed asymmetrically so that a*b and b*a are distinguishable, which matters
// when only one order is actually being recomputed.
func combineFingerprints(a, b uint64) uint64 {
	const prime64 = 1099511628211
	h := a ^ 0xcbf29ce484222325
	h *= prime64
	h ^= b
	h *= prime64
	return h
}

// polyMVFingerprint hashes a recursive polynomial by its printed form. This is slower
// than the dense path but the recursive form has no packed canonical key to reuse.
func polyMVFingerprint(p *PolyMV) (uint64, int) {
	h := fnv.New64a()
	if p == nil {
		h.Write([]byte("<nil>"))
		return h.Sum64(), 0
	}
	text := p.String()
	h.Write([]byte(text))
	return h.Sum64(), 0
}

// String renders the profile, ordered by work descending, with an explicit
// redundancy verdict per operation. See polynomial/COST_PROFILING.md for how to read it.
func (p *CostProfile) String() string {
	if p == nil {
		return "<nil cost profile>"
	}
	var b strings.Builder
	fmt.Fprintf(&b, "cost profile: elapsed=%s allocs=%d alloc_bytes=%d (%.2f GiB)\n",
		p.Elapsed.Round(time.Millisecond), p.AllocObjects, p.AllocBytes,
		float64(p.AllocBytes)/(1<<30))

	if len(p.Ops) == 0 {
		b.WriteString("  (no instrumented operations were called)\n")
		return b.String()
	}

	names := make([]string, 0, len(p.Ops))
	for name := range p.Ops {
		names = append(names, name)
	}
	sort.Slice(names, func(i, j int) bool {
		si, sj := p.Ops[names[i]], p.Ops[names[j]]
		if si.Work != sj.Work {
			return si.Work > sj.Work
		}
		return names[i] < names[j]
	})

	for _, name := range names {
		s := p.Ops[name]
		fmt.Fprintf(&b, "  %-28s calls=%-9d work=%-12d distinct=%-8d repeats=%-9d (%.1f%%)  max_coeff_bits=%d\n",
			name, s.Calls, s.Work, s.DistinctArgs(), s.Repeats, 100*s.RepeatFraction(), s.MaxCoeffBits)
		if s.Calls >= costProfileMinCallsForVerdict && s.RepeatFraction() >= costProfileRedundancyThreshold {
			fmt.Fprintf(&b, "      REDUNDANCY SUSPECTED: %.1f%% of calls repeat earlier arguments; "+
				"one fingerprint recurred %d times. Look for a recomputation, not a bound.\n",
				100*s.RepeatFraction(), s.TopRepeat())
		}
	}
	return b.String()
}

// RedundancySuspects lists the instrumented operations whose repeat fraction crosses the
// reporting threshold on a meaningful number of calls, worst first. An empty result means
// the run's cost looks like genuine distinct work.
func (p *CostProfile) RedundancySuspects() []string {
	if p == nil {
		return nil
	}
	var out []string
	for name, s := range p.Ops {
		if s.Calls >= costProfileMinCallsForVerdict && s.RepeatFraction() >= costProfileRedundancyThreshold {
			out = append(out, name)
		}
	}
	sort.Slice(out, func(i, j int) bool {
		return p.Ops[out[i]].RepeatFraction() > p.Ops[out[j]].RepeatFraction()
	})
	return out
}

// costProfileDenseMul records one dense multiplication. The work unit is the Cartesian
// term count len(a)*len(b), which is what the inner loop actually executes, and the
// coefficient bit length is tracked alongside it because cost grows with coefficient
// SIZE at fixed degree and a term count cannot see that.
func costProfileDenseMul(op string, a, b densePoly) {
	if !costProfileRunning() {
		return
	}
	fa, bitsA := densePolyFingerprint(a)
	fb, bitsB := densePolyFingerprint(b)
	maxBits := bitsA
	if bitsB > maxBits {
		maxBits = bitsB
	}
	costProfileRecord(op, combineFingerprints(fa, fb), int64(len(a))*int64(len(b)), maxBits,
		func() string { return densePolyDescribe(a) + "  *  " + densePolyDescribe(b) })
}

// costProfilePolyPair records one two-argument operation on recursive polynomials, such
// as a top-level GCD. Work is counted as one call: unlike a dense multiplication there is
// no cheap a-priori work unit, and the useful signal here is repetition -- the same GCD
// being recomputed is exactly the redundancy shape that motivated this bead.
func costProfilePolyPair(op string, a, b *PolyMV) {
	if !costProfileRunning() {
		return
	}
	fa, _ := polyMVFingerprint(a)
	fb, _ := polyMVFingerprint(b)
	costProfileRecord(op, combineFingerprints(fa, fb), 1, 0,
		func() string { return polyMVDescribe(a) + "  ,  " + polyMVDescribe(b) })
}

// densePolyDescribe renders a dense polynomial compactly for a capture record. Long
// polynomials are truncated: the point is to identify what is being recomputed, not to
// reproduce it.
func densePolyDescribe(p densePoly) string {
	keys := make([]string, 0, len(p))
	for key := range p {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for i, key := range keys {
		if i >= 6 {
			parts = append(parts, fmt.Sprintf("...+%d more", len(keys)-i))
			break
		}
		shown := strings.ReplaceAll(key, "\x00", "^")
		if shown == "" {
			shown = "1"
		}
		parts = append(parts, fmt.Sprintf("%s*[%s]", p[key].RatString(), shown))
	}
	return "{" + strings.Join(parts, " + ") + "}"
}

// polyMVDescribe renders a recursive polynomial compactly for a capture record.
func polyMVDescribe(p *PolyMV) string {
	if p == nil {
		return "<nil>"
	}
	s := p.String()
	if len(s) > 120 {
		return s[:120] + "..."
	}
	return s
}
