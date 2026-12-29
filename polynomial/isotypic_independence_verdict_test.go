package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-5rze: over K(x) the radicals are read by the independence test of the tower split,
// and a proved independence lets one certified term decide a sum of isotypic terms.
func TestRadicalSplitOverKxScope(t *testing.T) {
	for _, tc := range []struct {
		name  string
		steps []towerStep
		want  bool
	}{
		{"independent", []towerStep{{"y1", "2", "x"}, {"y2", "2", "x^3 + x + 1"}}, true},
		{"different indices", []towerStep{{"y1", "3", "x^3 + 1"}, {"y2", "2", "x + 2"}}, true},
		{"a common factor, still independent", []towerStep{{"y1", "2", "x*(x + 1)"}, {"y2", "2", "x*(x + 2)"}}, true},
		{"one radical", []towerStep{{"y1", "2", "x^3 + 1"}}, true},
		{"the same square class", []towerStep{{"y1", "2", "x"}, {"y2", "2", "4*x"}}, false},
		{"dependent only over the closure of Q", []towerStep{{"y1", "2", "x"}, {"y2", "2", "3*x"}}, false},
		{"a product of the others", []towerStep{{"y1", "2", "x"}, {"y2", "2", "x + 1"}, {"y3", "2", "x^2 + x"}}, false},
		{"dependent powers", []towerStep{{"y1", "4", "x^2"}, {"y2", "2", "x + 1"}}, false},
		{"a cube root of a square", []towerStep{{"y1", "3", "x^2"}, {"y2", "3", "x"}}, false},
		{"nested", []towerStep{{"y1", "2", "x + 6"}, {"y2", "2", "x + y1"}}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got := readRadicalSplit(equationTower(t, nil, tc.steps...)) != nil; got != tc.want {
				t.Errorf("independent = %v, want %v", got, tc.want)
			}
		})
	}
	// The tower split keeps its own scope: it needs a transcendental generator below the radicals.
	if newRadicalTowerSplit(equationTower(t, nil, towerStep{"y1", "2", "x"}, towerStep{"y2", "2", "x + 1"})) != nil {
		t.Error("the tower split took a field with no transcendental generator")
	}
}

// One term of each sum is non-elementary (genus 1 or 2) and the others are elementary. Each sum was
// undecided before: the split declined to transfer the term's verdict without the independence proof.
func TestIsotypicSumsAreDecidedByOneTerm(t *testing.T) {
	for _, expr := range []string{
		"sqrt(x)*sqrt(x^3+x+1)+sqrt(x)",
		"(x*sqrt(x^3+x+1)+x)/sqrt(x)",
		"sqrt(x+1)*sqrt(x^5+2)+x/sqrt(x+1)",
		"sqrt(x)*sqrt(x^3+a*x+1)+sqrt(x)", // for generic a
	} {
		t.Run(expr, func(t *testing.T) {
			out, err := IntegrateExpr(expr, "x", nil)
			if err != nil || out == nil {
				t.Fatalf("no outcome: %v", err)
			}
			if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("got %s/%s: %s, want the proof", out.Status, out.Semantics, out.Formatted)
			}
			if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "the radicals are independent over K(x)") {
				t.Fatalf("the verdict does not come from the independence of the radicals: %+v", out.ExactResult)
			}
		})
	}
}

// The same splits keep answering the elementary sums. Dependent radicals are refused by the scope test
// above; the builder already merges the obvious ones (sqrt(4*x) is read as 2*sqrt(x)).
func TestIsotypicSumsKeepAnswers(t *testing.T) {
	for _, expr := range []string{"sqrt(x)*sqrt(x+1)+sqrt(x)", "1/(sqrt(x)*sqrt(x+1))+sqrt(x)"} {
		out, err := IntegrateExpr(expr, "x", nil)
		if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
			t.Errorf("%s: want an antiderivative, got %+v (err %v)", expr, out, err)
		}
	}
}
