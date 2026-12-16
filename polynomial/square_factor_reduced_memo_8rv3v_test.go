package polynomial

import (
	"fmt"
	"testing"
)

// Ferratica-8rv3v: the request-local memo of the square-factor route's reduced integrals
// (square_factor_reduced_memo.go).

func optionsWithStep8rv3v() *IntegrateOptions {
	work := newIntegrationRouteWork()
	work.primitiveIBPSteps = []primitiveIBPStep{{cofactor: "1/(x-1)", primitivePrime: "1/x", variable: "x"}}
	return &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, routeWork: work}
}

// The same reduced integrand posed again from the same place is run once, whether it was answered or
// declined, and the second outcome is the first.
func TestSquareFactorReducedMemoReusesOutcome8rv3v(t *testing.T) {
	for _, tc := range []struct {
		reduced string
		wantOK  bool
	}{
		{"x*sqrt(x^2-2)", true},
		{"1/(x*sqrt(x^2-2))", true},
		{"exp(x)/x/log(x)", false},
	} {
		t.Run(tc.reduced, func(t *testing.T) {
			opts := optionsWithStep8rv3v()
			var results [2]routeStringOutcome
			for i := range results {
				results[i].result, results[i].ok = integrateSquareFactorReduced(tc.reduced, "x", opts)
			}
			if results[0].ok != tc.wantOK || results[0] != results[1] {
				t.Errorf("outcomes %+v, want ok = %v twice", results, tc.wantOK)
			}
			if memo := opts.routeWork.squareFactor; memo == nil || memo.runs != 1 || memo.hits != 1 {
				t.Errorf("memo %+v, want one run and one hit", memo)
			}
			fresh, freshOK := integrateSquareFactorReduced(tc.reduced, "x", nil)
			if freshOK != tc.wantOK || (fresh == "") != (results[0].result == "") {
				t.Errorf("a fresh request gives %q, %v; the memo gave %+v", fresh, freshOK, results[0])
			}
		})
	}
}

// Requests nested below the reduced integral share the memo; other user requests, and requests without a
// by-parts step in progress, do not have one.
func TestSquareFactorReducedMemoScope8rv3v(t *testing.T) {
	first, second := optionsWithStep8rv3v(), optionsWithStep8rv3v()
	inner := first.routeWork.freshKeepingPrimitiveIBPSteps()
	if inner.squareFactor == nil || inner.squareFactor != first.routeWork.squareFactor {
		t.Error("the inner request does not share the memo")
	}
	if inner.freshKeepingPrimitiveIBPSteps().squareFactor != first.routeWork.squareFactor {
		t.Error("the memo is lost one level further down")
	}
	integrateSquareFactorReduced("x*sqrt(x^2-2)", "x", first)
	integrateSquareFactorReduced("x*sqrt(x^2-2)", "x", second)
	if memo := second.routeWork.squareFactor; memo == first.routeWork.squareFactor || memo.runs != 1 || memo.hits != 0 {
		t.Errorf("two user requests share a memo: %+v", memo)
	}

	noStep := &IntegrateOptions{routeWork: newIntegrationRouteWork()}
	integrateSquareFactorReduced("x*sqrt(x^2-2)", "x", noStep)
	if noStep.routeWork.squareFactor != nil {
		t.Error("a request with no by-parts step in progress was memoized")
	}
}

// The key separates everything that can change the outcome of the reduced request.
func TestSquareFactorMemoKey8rv3v(t *testing.T) {
	step := primitiveIBPStep{cofactor: "1/(x-1)", primitivePrime: "1/x", variable: "x"}
	other := primitiveIBPStep{cofactor: "1/(x-1)", primitivePrime: "1/(x+1)", variable: "x"}
	key := func(reduced, variable string, steps ...primitiveIBPStep) string {
		return squareFactorMemoKey(reduced, variable, steps)
	}
	base := key("sqrt(x^2-2)", "x", step)
	if base == "" || key("sqrt(x^2-2)", "x", step) != base {
		t.Fatalf("the key of one request is not stable: %q", base)
	}
	for name, got := range map[string]string{
		"spelling":          key("sqrt(x^2 - 2)", "x", step),
		"variable":          key("sqrt(x^2-2)", "t", step),
		"no step":           key("sqrt(x^2-2)", "x"),
		"another step":      key("sqrt(x^2-2)", "x", other),
		"one more step":     key("sqrt(x^2-2)", "x", step, other),
		"order of steps":    key("sqrt(x^2-2)", "x", other, step),
		"text moved across": key("sqrt(x^2-2)\" \"x", "", step),
	} {
		if got == base {
			t.Errorf("%s: the key does not see it", name)
		}
	}
	if key("sqrt(x^2-2)", "x", step, other) == key("sqrt(x^2-2)", "x", other, step) {
		t.Error("the key does not see the order of the steps")
	}

	// Under another function the routes' stack gates may answer differently.
	var under string
	func() { under = key("sqrt(x^2-2)", "x", step) }()
	if under == base {
		t.Error("the key does not see the calling functions")
	}
}

// A stack that cannot be read whole gives no key, and no key means no memo.
func TestSquareFactorMemoDeepStack8rv3v(t *testing.T) {
	var descend func(depth int) string
	descend = func(depth int) string {
		if depth == 0 {
			return squareFactorMemoKey("sqrt(x^2-2)", "x", nil)
		}
		return descend(depth - 1)
	}
	if got := descend(routeReentryMaxFrames); got != "" {
		t.Errorf("a truncated stack was used as a key (%d bytes)", len(got))
	}
	memo := &squareFactorMemo{}
	calls := 0
	for i := 0; i < 2; i++ {
		memo.once("", func() (string, bool) { calls++; return "", false })
	}
	if calls != 2 || len(memo.entries) != 0 {
		t.Errorf("an empty key was memoized: %d calls, %d entries", calls, len(memo.entries))
	}
}

// Past the cap a request runs every time; the stored ones keep being reused.
func TestSquareFactorMemoCap8rv3v(t *testing.T) {
	memo := &squareFactorMemo{}
	runs := 0
	ask := func(i int) {
		want := fmt.Sprint(i)
		if got, ok := memo.once(want, func() (string, bool) { runs++; return want, true }); !ok || got != want {
			t.Fatalf("request %d: %q, %v", i, got, ok)
		}
	}
	const extra = 3
	for round := 0; round < 2; round++ {
		for i := 0; i < squareFactorMemoMaxEntries+extra; i++ {
			ask(i)
		}
	}
	if want := squareFactorMemoMaxEntries + 2*extra; runs != want || len(memo.entries) != squareFactorMemoMaxEntries {
		t.Errorf("%d runs and %d entries, want %d and %d", runs, len(memo.entries), want, squareFactorMemoMaxEntries)
	}
}
