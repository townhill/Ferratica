package polynomial

import (
	"sort"
	"strings"
	"testing"
)

// Ferratica-ldjf6: the case renames of the inner call (oddParityCaseRenames) keep each renamed
// parameter where it sorted. The polynomial variable order follows the names, and with the earlier
// spelling qacap1 the inner integration of sqrt(c+d*tan)*(A+B*tan+C*tan^2)/(a+b*tan)^2 took 15 s
// instead of 2.4 s (RUBI 4.3.4 row 94).
func TestOddParityCaseRenamesKeepOrderLdjf6(t *testing.T) {
	for _, params := range [][]string{
		{"A", "B", "C", "a", "b", "c", "d", "f"},
		{"A", "B", "a", "b", "c", "d"},
		{"A", "a", "c", "d", "e", "f"},
		{"Ab", "aB", "ab", "c"},
	} {
		renames := oddParityCaseRenames(params, "u", "x")
		renamed := make([]string, len(params))
		seen := map[string]bool{"u": true, "x": true}
		for i, p := range params {
			renamed[i] = p
			if to, ok := renames[p]; ok {
				if !strings.HasPrefix(to, p) {
					t.Fatalf("%v: rename %s -> %s does not start with the name it replaces", params, p, to)
				}
				renamed[i] = to
			}
			low := strings.ToLower(renamed[i])
			if seen[low] {
				t.Fatalf("%v: %s collides case-insensitively after renaming (%v)", params, renamed[i], renames)
			}
			seen[low] = true
		}
		sortedOrig := append([]string(nil), params...)
		sort.Strings(sortedOrig)
		sortedRenamed := append([]string(nil), renamed...)
		sort.Strings(sortedRenamed)
		for i := range sortedOrig {
			want := sortedOrig[i]
			if to, ok := renames[want]; ok {
				want = to
			}
			if sortedRenamed[i] != want {
				t.Fatalf("%v: renaming changed the order: %v (renames %v)", params, sortedRenamed, renames)
			}
		}
	}
	// A fresh name never reuses an existing parameter, case-insensitively.
	renames := oddParityCaseRenames([]string{"A", "a", "aqcap1"}, "u", "x")
	if renames["A"] == "Aqcap1" || strings.EqualFold(renames["A"], "aqcap1") {
		t.Fatalf("fresh name collides with an existing parameter: %v", renames)
	}
}
