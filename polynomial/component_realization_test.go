package polynomial

// Tests for Ferratica-81g2 stage 2 (component_realization.go): which components of a
// function algebra occur on C. See that file's header for the math and sources.

import (
	"fmt"
	"sort"
	"testing"

	"ferratica/parser"
)

// realizedCodesOf runs realizedSqrtComponents on expr's own split and returns the sorted set of
// realized codes, failing the test if the split or the realization computation declines.
func realizedCodesOf(t *testing.T, expr string) map[int][]componentRealizationCell {
	t.Helper()
	a, errs := parser.Parse(expr)
	if len(errs) > 0 || a == nil {
		t.Fatalf("%s: parse errors: %v", expr, errs)
	}
	params := radicalTransportParams("x", a)
	split, ok := computeSqrtComponentSplit(a, "x", params)
	if !ok {
		t.Fatalf("%s: computeSqrtComponentSplit declined", expr)
	}
	realized, ok := realizedSqrtComponents(split)
	if !ok {
		t.Fatalf("%s: realizedSqrtComponents declined", expr)
	}
	return realized
}

func sortedCodes(m map[int][]componentRealizationCell) []int {
	var codes []int
	for c, cells := range m {
		if len(cells) > 0 {
			codes = append(codes, c)
		}
	}
	sort.Ints(codes)
	return codes
}

func TestComponentRealizationTable(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want []int
	}{
		{"sqrt(1-x)*sqrt(1+x) + sqrt(1-x^2)", []int{0}},
		// sqrt(1/x) = -1/sqrt(x) exactly for x < 0 (Corless-Jeffrey p.32): the component eps = -1 occurs
		// only ON the real axis, which the real-axis CAD of Ferratica-k0co7 realizes. It used to
		// be pinned as {0}, a verdict about open regions of C that is wrong on the real half line.
		{"1/sqrt(x) + sqrt(1/x)", []int{0, 1}},
		{"sqrt(x)*sqrt(x+1) + sqrt(x^2+x)", []int{0, 1}},
		{"sqrt(x^2)", []int{0, 1}},
		{"sqrt(x^2-1)*sqrt(x^2+1) + sqrt(x^4-1)", []int{0, 1}},
		{"sqrt(x)*sqrt(x+1)*sqrt(x+2) + sqrt(x*(x+1)*(x+2))", []int{0, 1}},
		{"sqrt(a^2*x) + sqrt(x)", []int{0, 1}},
		{"sqrt(1-a*x)*sqrt(1+a*x) + sqrt(1-a^2*x^2)", []int{0}},
		{"sqrt(x)*sqrt(x+1) + sqrt(x^2+x) + sqrt(1-x)*sqrt(1+x) + sqrt(1-x^2)", []int{0, 1}},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			realized := realizedCodesOf(t, tc.expr)
			got := sortedCodes(realized)
			t.Logf("%s: realized codes = %v", tc.expr, got)
			if fmt.Sprint(got) != fmt.Sprint(tc.want) {
				t.Fatalf("%s: realized codes = %v, want %v", tc.expr, got, tc.want)
			}
		})
	}
}

// TestComponentRealizationSqrtXSquaredSignPinsFix double-checks the "sqrt(x^2)" case against the
// SIGN OF u at each cell realizing a given code: code 0 (eps=+1) cells must all have u>0 (Re x>0),
// code 1 (eps=-1) cells must all have u<0 (Re x<0). This is the same content-projection fix stage
// 1 pinned via TestOpenCADContentPinsMPPFix, now exercised through the real Im((u+iv)^2)=2uv
// polynomial built from an actual radicand.
func TestComponentRealizationSqrtXSquaredSignPinsFix(t *testing.T) {
	realized := realizedCodesOf(t, "sqrt(x^2)")
	for code, wantSign := range map[int]int{0: 1, 1: -1} {
		cells, ok := realized[code]
		if !ok || len(cells) == 0 {
			t.Fatalf("code %d: no realizing cells found", code)
		}
		for _, c := range cells {
			if got := c.u.Sign(); got != wantSign {
				t.Fatalf("code %d: cell sample u=%s has sign %d, want %d", code, c.u.RatString(), got, wantSign)
			}
		}
	}
}

// TestComponentRealizationParametricSignEveryCell checks the "sqrt(a^2*x) + sqrt(x)" case's
// documented invariant directly: every cell realizing code 0 has a>0, every cell realizing code 1
// has a<0 (the task spec's own annotation for this table row).
func TestComponentRealizationParametricSignEveryCell(t *testing.T) {
	realized := realizedCodesOf(t, "sqrt(a^2*x) + sqrt(x)")
	for code, wantSign := range map[int]int{0: 1, 1: -1} {
		cells, ok := realized[code]
		if !ok || len(cells) == 0 {
			t.Fatalf("code %d: no realizing cells found", code)
		}
		for _, c := range cells {
			aVal, ok := c.params["a"]
			if !ok {
				t.Fatalf("code %d: cell has no binding for parameter a: %+v", code, c)
			}
			if got := aVal.Sign(); got != wantSign {
				t.Fatalf("code %d: cell has a=%s (sign %d), want sign %d", code, aVal.RatString(), got, wantSign)
			}
		}
	}
}
