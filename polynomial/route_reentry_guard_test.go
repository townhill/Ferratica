package polynomial

import (
	"reflect"
	"runtime"
	"strings"
	"testing"
)

// routeReentryProbe records routeFramesOnStack for its own name at each recursion level.
func routeReentryProbe(depth int, name string, counts *[]int) {
	*counts = append(*counts, routeFramesOnStack(name))
	if depth > 1 {
		routeReentryProbe(depth-1, name, counts)
	}
}

// The re-entry guards of Ferratica-sb2wq count route frames on the goroutine's stack.
func TestRouteFramesOnStackCountsReentry(t *testing.T) {
	for name, suffix := range map[string]string{
		derivativeDividesFallbackFuncName: ".derivativeDividesFallbackOutcome",
		innerOutcomeFuncName:              ".integrateInnerOutcomeWith",
	} {
		if !strings.HasSuffix(name, suffix) {
			t.Fatalf("guarded route name %q, want suffix %q", name, suffix)
		}
	}
	probe := runtime.FuncForPC(reflect.ValueOf(routeReentryProbe).Pointer()).Name()
	var counts []int
	routeReentryProbe(3, probe, &counts)
	if want := []int{1, 2, 3}; !reflect.DeepEqual(counts, want) {
		t.Fatalf("frame counts per level = %v, want %v", counts, want)
	}
	if got := routeFramesOnStack(derivativeDividesFallbackFuncName); got != 0 {
		t.Fatalf("derivative divides is not on this stack, counted %d", got)
	}
}

// One level of images runs the post-failure chain; the image of an image is a nested request, while
// an additive split keeps its pieces at the caller's level (innerOutcomeRescueLevels,
// Ferratica-sb2wq).
func TestInnerOutcomeNestingLevels(t *testing.T) {
	saved := innerIntegrateExprFn
	defer func() { innerIntegrateExprFn = saved }()

	run := func(steps []string) []bool {
		var nested []bool
		innerIntegrateExprFn = func(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
			nested = append(nested, opts.nestedWork)
			if k := len(nested); k < len(steps) {
				var err error
				if steps[k] == "split" {
					_, err = integrateInnerSplitOutcome(expr, variable, nil)
				} else {
					_, err = integrateInnerOutcome(expr, variable, nil)
				}
				if err != nil {
					return nil, err
				}
			}
			return &IntegrationOutcome{Expr: expr, Variable: variable}, nil
		}
		var err error
		if steps[0] == "split" {
			_, err = integrateInnerSplitOutcome("x", "x", nil)
		} else {
			_, err = integrateInnerOutcome("x", "x", nil)
		}
		if err != nil {
			t.Fatal(err)
		}
		return nested
	}
	for _, tc := range []struct {
		steps []string
		want  []bool
	}{
		{[]string{"image", "image", "image"}, []bool{false, true, true}},
		// The hyperbolic collapse, the conjugate split of its image, the exp-carrier split of each part.
		{[]string{"image", "split", "split"}, []bool{false, false, false}},
		{[]string{"split", "image", "image"}, []bool{false, false, true}},
		{[]string{"image", "image", "split"}, []bool{false, true, true}},
	} {
		if got := run(tc.steps); !reflect.DeepEqual(got, tc.want) {
			t.Errorf("%v: nestedWork per call = %v, want %v", tc.steps, got, tc.want)
		}
	}
}
