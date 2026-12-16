package polynomial

import (
	"testing"

	"ferratica/parser"
)

// The polylogarithm ladder (epEngine.integrate) collects its terms from three int-keyed maps into an
// insertion-ordered list. Walked in Go's random map order, the same answer came out with its summands
// permuted from run to run: RUBI 5.6 acsc(a+b*x)/x^5 gave 5 orders in 8 runs, and the exact check of one
// order cost three times the other (a PASS / VERIFY-TIMEOUT flip). Each integrand is integrated several
// times in one process and must print the same string every time; a map with two or more keys repeats
// one order across five walks with probability at most 1/16, so the unsorted walk fails this test.
func TestExpPolylogAnswerTermOrderIsDeterministic(t *testing.T) {
	const runs = 5
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"acsc(a+b*x)/x^3", []string{"a", "b"}},
		{"acsc(a+b*x)/x^4", []string{"a", "b"}},
		{"asec(a+b*x)/x^3", []string{"a", "b"}},
		{"acsc(2+3*x)/x^3", nil},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			first, ok := bppfThetaRun(parsed, "x", tc.params)
			if !ok || first == "" {
				t.Fatalf("the theta-substitution route does not answer this row, so it tests nothing")
			}
			for i := 1; i < runs; i++ {
				again, ok := bppfThetaRun(parsed, "x", tc.params)
				if !ok {
					t.Fatalf("run %d: no answer", i+1)
				}
				if again != first {
					t.Fatalf("run %d printed a different answer:\n%s\nfirst run:\n%s", i+1, again, first)
				}
			}
		})
	}
}
