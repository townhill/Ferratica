package polynomial

import (
	"testing"
	"time"
)

func sampledComponentsOf(t *testing.T, expr string) (sqrtComponentSplit, map[int][]componentRealizationCell, bool) {
	t.Helper()
	parsed := numericComponentsParse(t, expr)
	split, ok := computeSqrtComponentSplit(parsed, "x", radicalTransportParams("x", parsed))
	if !ok || len(split.deps) == 0 {
		t.Fatalf("%s: no dependent radicals", expr)
	}
	found, complete := sampledSqrtComponents(split)
	return split, found, complete
}

// When every component has a witness, the open CAD finds the same components, and the dependencies have the signs of the
// component at the witness.
func TestSampledComponentsAgreeWithTheCAD(t *testing.T) {
	for _, expr := range []string{
		"1/(x+sqrt((x+2)^2))",
		"1/(x+sqrt((x+a)^2))",
		"sqrt(x)*sqrt(x+1)+sqrt(x^2+x)",
		"1/(2+x^2+sqrt((x-a)^2))",
		"sqrt(x^2-a^2)+sqrt(x-a)*sqrt(x+a)",
		"1/(1+sqrt(1/x)*sqrt(x))", // the second component occurs on the real axis only
	} {
		split, found, complete := sampledComponentsOf(t, expr)
		realized, ok := realizedSqrtComponents(split)
		if !ok {
			t.Errorf("%s: the CAD did not decide", expr)
			continue
		}
		total := 1 << uint(len(nonExactComponentDeps(split)))
		if !complete || len(found) != total || len(realized) != total {
			t.Errorf("%s: sampled %d (complete %v), CAD %d of %d", expr, len(found), complete, len(realized), total)
		}
		for code, cells := range found {
			x := gaussRat{re: cells[0].u, im: cells[0].v}
			got, ok := componentEpsCodeAt(nonExactComponentDeps(split), "x", cells[0].params, x)
			if !ok || got != code || cells[0].onRealAxis != (cells[0].v.Sign() == 0) {
				t.Errorf("%s: the witness %v of component %d has code %d, %v", expr, cells[0], code, got, ok)
			}
		}
	}
}

// A component that does not occur has no witness, which decides nothing: the CAD is asked. sqrt((x+1)^2) = -(x+1) together
// with sqrt((x-2)^2) = x-2 would need Re x < -1 and Re x > 2.
func TestSampledComponentsDeclineWhenOneIsMissing(t *testing.T) {
	for _, expr := range []string{"1/(2+x^2+sqrt((x+1)^2)*sqrt((x-2)^2))", "sqrt((x+1)^2)/(x+sqrt((x-2)^2))"} {
		split, found, complete := sampledComponentsOf(t, expr)
		if complete || found != nil {
			t.Errorf("%s: %v", expr, found)
		}
		if realized, ok := realizedSqrtComponents(split); !ok || len(realized) != 3 {
			t.Errorf("%s: the CAD found %d components, %v", expr, len(realized), ok)
		}
	}
	if found, ok := sampledSqrtComponents(sqrtComponentSplit{}); ok || found != nil {
		t.Errorf("no dependencies: %v", found)
	}
}

// The open CAD of these does not end or takes minutes: its polynomials have the degree of the radicand.
func TestHighPowersAreSplitWithoutACAD(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt((x+2)^24)",
		"1/sqrt((x+sqrt(2))^24)",
		"1/sqrt((x+sqrt(2)+sqrt(3))^12)",
		"sqrt((x^12+sqrt(2)*x+1)^2)/x",
	} {
		start := time.Now()
		out := g9bqrIntegrateWithParams(t, expr, nil)
		if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
			t.Errorf("%s: %s, %s: %s", expr, out.Status, out.Semantics, out.Formatted)
		}
		if took := time.Since(start); took > 2*time.Minute {
			t.Errorf("%s: %v", expr, took)
		}
	}
}
