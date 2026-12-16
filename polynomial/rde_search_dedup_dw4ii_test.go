package polynomial

import (
	"fmt"
	"testing"
)

// Ferratica-dw4ii: performance-only deduplication of repeated Risch DE searches.

func TestDw4iiHistoricNoSolutionIsFinal(t *testing.T) {
	info := func(k MonomialType) *MonomialInfo { return &MonomialInfo{Type: k} }
	tests := []struct {
		name        string
		isNonCancel bool
		info        *MonomialInfo
		n, degC     int
		want        bool
	}{
		{"exp below degC", false, info(MonomialTypeHyperexponential), 2, 3, false},
		{"exp at degC", false, info(MonomialTypeHyperexponential), 3, 3, true},
		{"prim at degC", false, info(MonomialTypePrimitive), 3, 3, false},
		{"prim at degC+1", false, info(MonomialTypePrimitive), 4, 3, true},
		{"hypertangent", false, info(MonomialTypeHypertangent), 99, 3, false},
		{"nonlinear", false, info(MonomialTypeNonlinear), 99, 3, false},
		{"non-cancellation", true, info(MonomialTypeHyperexponential), 99, 3, false},
		{"nil info", false, nil, 99, 3, false},
	}
	for _, tc := range tests {
		if got := historicNoSolutionIsFinal(tc.isNonCancel, tc.info, tc.n, tc.degC); got != tc.want {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.want)
		}
	}
}

// dw4iiCountingRDE replaces rischDEGeneralFn by a stub that counts calls per (f, g) and answers
// every nonzero g with answer.
func dw4iiCountingRDE(t *testing.T, answer func(f, g *RationalFunc) (*RischDEResultRational, error)) map[string]int {
	t.Helper()
	calls := map[string]int{}
	saved := rischDEGeneralFn
	rischDEGeneralFn = func(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, fieldVar string) (*RischDEResultRational, error) {
		if g == nil || g.IsZero() {
			return &RischDEResultRational{Y: rationalZero, HasSolution: true}, nil
		}
		calls[f.String()+"|"+g.String()]++
		return answer(f, g)
	}
	t.Cleanup(func() { rischDEGeneralFn = saved })
	return calls
}

func dw4iiRequireOnce(t *testing.T, calls map[string]int) {
	t.Helper()
	for key, n := range calls {
		if n > 1 {
			t.Errorf("equation %s solved %d times; calls: %v", key, n, calls)
		}
	}
	if len(calls) == 0 {
		t.Fatalf("the stub was never called")
	}
}

func TestDw4iiUndecidedCoefficientRDESolvedOnce(t *testing.T) {
	calls := dw4iiCountingRDE(t, func(f, g *RationalFunc) (*RischDEResultRational, error) {
		return nil, rdeUndecidedError("dw4ii stub: Dy + (%v)*y = %v undecided", f, g)
	})
	fb := no1e4ExpField(t, "x^2")
	res, _, _, err := no1e4Integrate(t, fb, "t")
	no1e4RequireDecline(t, "undecided coefficient RDE", res, err)
	dw4iiRequireOnce(t, calls)
	if testing.Verbose() {
		fmt.Println("dw4ii undecided calls:", calls)
	}
}

func TestDw4iiDecidedNoSolutionCoefficientRDESolvedOnce(t *testing.T) {
	calls := dw4iiCountingRDE(t, func(f, g *RationalFunc) (*RischDEResultRational, error) {
		return &RischDEResultRational{HasSolution: false}, nil
	})
	fb := no1e4ExpField(t, "x^2")
	res, _, _, err := no1e4Integrate(t, fb, "t")
	no1e4RequireDecidedNegative(t, "decided coefficient RDE", res, err)
	dw4iiRequireOnce(t, calls)
}
