package polynomial

import (
	"testing"
	"time"
)

func init() {
	BLRegisterSubprocCase("radical-relation-index-cost", checkRadicalRelationIndexCost)
}

// radicalRelationDefect runs on every final answer, so what it costs must not depend on the size of a
// number printed in the answer. It built the relation s^Q = R by Q multiplications before looking at
// whether the answer had anything to examine (Codex review of PR #286), which added about 5 s to
// a^(1/1000000) and could not finish a^(1/1000000000). A huge exponent inside an x-free denominator
// was the same defect through the builder, which expands the power.
//
// The bound is a subprocess hang bound, not a timing assertion: every row takes well under a
// millisecond, and the deadline only stops a regression from hanging the gate.
func TestRadicalRelationDefectCostDoesNotGrowWithTheIndex(t *testing.T) {
	BLRunBounded(t, "radical-relation-index-cost", 60*time.Second)
}

func checkRadicalRelationIndexCost(t *testing.T) {
	for _, tc := range []struct {
		name, answer string
		params       []string
		want         bool
	}{
		// Nothing to examine: no relation is built at all.
		{"huge index, no denominator", "x*a^(1/1000000000)", []string{"a"}, false},
		{"huge index, polynomial", "a^(1/1000000000)*x^2 + x", []string{"a"}, false},
		{"huge numeric index", "x + 2^(1/1000000000)", nil, false},

		// Something to examine, over the bound: not read, which is no hit.
		{"huge index in a denominator", "1/(sqrt(a) + a^(1/1000000000))", []string{"a"}, false},
		{"huge index in a log argument", "x*log(sqrt(a) + a^(1/1000000000))", []string{"a"}, false},
		{"huge index in a root sum", "Σ_{z: z^2 + a^(1/1000000000) = 0} z*log(x - z)", []string{"a"}, false},
		{"huge integer power in a denominator", "1/(sqrt(a) + (a + 1)^1000000000)", []string{"a"}, false},
		{"huge negative power", "x*(sqrt(a) + (a + 1)^1000000000)^(-1)", []string{"a"}, false},
		{"an lcm past any machine integer", "1/(a^(1/999999937) + a^(1/999999929) + a^(1/999999893))", []string{"a"}, false},

		// Tamper controls: within the bound the check still fires, one symbol from a correct answer.
		{"largest index in the corpus", "1/((a^(1/33))^33 - a)", []string{"a"}, true},
		{"control: largest index in the corpus", "1/((a^(1/33))^33 - a + 1)", []string{"a"}, false},
		{"at the bound", "1/((a^(1/256))^256 - a)", []string{"a"}, true},
		{"control: at the bound", "1/((a^(1/256))^256 - a + 1)", []string{"a"}, false},
		{"root sum at the bound", "Σ_{z: ((a^(1/256))^256 - a)*z^2 + 1 = 0} z*log(x - z)", []string{"a"}, true},
		{"over the bound is not read", "1/((a^(1/257))^257 - a)", []string{"a"}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			witness, got := radicalRelationDefect(tc.answer, "x", tc.params)
			if got != tc.want {
				t.Fatalf("radicalRelationDefect(%s) = %v (%s), want %v", tc.answer, got, witness, tc.want)
			}
		})
	}
}
