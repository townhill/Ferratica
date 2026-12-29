package ast

import (
	"strings"
	"testing"
)

// TestFunctionTable: every spelling with each of its numbers of arguments has one key, which is a spelling or belongs to a
// function whose spelling is shared.
func TestFunctionTable(t *testing.T) {
	seen := map[string]string{}
	for _, f := range FunctionTable() {
		if f.Key != strings.ToLower(f.Key) || len(f.Spellings) == 0 {
			t.Errorf("key %q with the spellings %v", f.Key, f.Spellings)
		}
		counts := f.Args
		if len(counts) == 0 {
			counts = []int{AnyArgs}
		}
		for _, s := range f.Spellings {
			if s != strings.ToLower(s) {
				t.Errorf("the spelling %q is not in lower case", s)
			}
			for _, n := range counts {
				at := s + "/" + string(rune('a'+n))
				if old, ok := seen[at]; ok {
					t.Errorf("%s with %d arguments is both %s and %s", s, n, old, f.Key)
				}
				seen[at] = f.Key
				if got := FunctionKey(strings.ToUpper(s), n); got != f.Key && s != "gamma" {
					t.Errorf("%s with %d arguments has the key %s, want %s", s, n, got, f.Key)
				}
			}
		}
	}
}

func TestFunctionKey(t *testing.T) {
	for _, tc := range []struct {
		name string
		args int
		key  string
	}{
		{"elliptic_f", 2, "ellipticf"}, {"EllipticF", 2, "ellipticf"}, {"EllipticE", 1, "completeelliptice"}, {"elliptic_e", 2, "elliptice"},
		{"elliptic_pi", 2, "completeellipticpi"}, {"EllipticPi", 3, "ellipticpi"}, {"AiryAi", 1, "airyai"}, {"airy_ai", 1, "airyai"},
		{"Gamma", 2, "gammainc"}, {"GAMMA", 2, "gammainc"}, {"gamma", 2, "gammalower"}, {"GAMMA", 1, "gamma"},
		{"psi", 1, "digamma"}, {"psi", 2, "polygamma"}, {"trigamma", 1, "trigamma"}, {"Ei", 2, "expintegrale"}, {"zeta", 2, "hurwitzzeta"},
		{"ProductLog", 2, "lambertw"}, {"inverf", 1, "erfinv"}, {"asin", 1, "arcsin"}, {"f", 1, "f"}, {"catalan", 1, "catalan"},
	} {
		if got := FunctionKey(tc.name, tc.args); got != tc.key {
			t.Errorf("%s with %d arguments: %s, want %s", tc.name, tc.args, got, tc.key)
		}
	}
}

func TestCatalanName(t *testing.T) {
	if !IsCatalanName("catalan") || !IsCatalanName(CatalanName) || IsCatalanName("cat") {
		t.Error("the names of Catalan's constant")
	}
}
