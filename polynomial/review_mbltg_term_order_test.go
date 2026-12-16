package polynomial

import (
	"errors"
	"math/big"
	"sort"
	"strings"
	"testing"
)

var errMbltgDeclined = errors.New("the helper returned no answer")

// Ferratica-mbltg: four loops ranged over a map while appending answer text, so the
// printed antiderivative changed term order from call to call (and from process to process).
// The loops now walk the exponents highest first.
//
// These tests pin only that the text is stable, non-empty and an answer. They deliberately do
// not pin the text itself. Go randomizes the start of every map range, so repeating a call in
// one process is enough to see the fault.

// mbltgRequireStable calls f the given number of times and requires one distinct answer.
func mbltgRequireStable(t *testing.T, what string, calls int, f func() (string, error)) {
	t.Helper()
	seen := map[string]int{}
	for i := 0; i < calls; i++ {
		out, err := f()
		if err != nil {
			t.Fatalf("%s: call %d failed: %v", what, i, err)
		}
		out = strings.TrimSpace(out)
		if out == "" {
			t.Fatalf("%s: call %d returned an empty answer", what, i)
		}
		if strings.HasPrefix(out, "Non-elementary") {
			t.Fatalf("%s: call %d returned %q", what, i, out)
		}
		seen[out]++
	}
	if len(seen) == 1 {
		return
	}
	outputs := make([]string, 0, len(seen))
	for out := range seen {
		outputs = append(outputs, out)
	}
	sort.Strings(outputs)
	t.Fatalf("%s: %d distinct answers in %d calls:\n  %s", what, len(seen), calls, strings.Join(outputs, "\n  "))
}

func TestMbltgPolynomialOverSqrtQuadraticAnswerIsStable(t *testing.T) {
	const calls = 60
	for _, expr := range []string{
		// tryIntegratePolynomialOverSqrtNegQuadraticGeneral (shifted square).
		"x/sqrt(3-2*x-x^2)",
		"(x^2+x+1)/sqrt(1-x-x^2)",
		// tryIntegratePolynomialOverSqrtConstMinusXSquared.
		"(x^3+2*x^2+3*x+5)/sqrt(4-x^2)",
	} {
		t.Run(expr, func(t *testing.T) {
			mbltgRequireStable(t, expr, calls, func() (string, error) {
				return IntegrateString(expr, "x")
			})
		})
	}
}

// One IntegrateString call on sin(x)^7/sin(2*x)^(7/2), the integrand whose answer differed
// between processes, takes several seconds. So the two trig helpers that held the map ranges are
// called directly, on inputs whose polynomial quotient has more than one term.
func TestMbltgTrigRationalQuotientAnswerIsStable(t *testing.T) {
	const calls = 60
	t.Run("integrateRationalizedTrigBinomial", func(t *testing.T) {
		// v^8/(1+v^4) = v^4 - 1 + 1/(1+v^4): a two-term quotient, the polynomial part
		// (1/5)*v^5 - v printed for sin(x)^7/sin(2*x)^(7/2) with v = sqrt(tan(x)).
		// v^10/(1+v^2) = v^8 - v^6 + v^4 - v^2 + 1 - 1/(1+v^2): a five-term quotient.
		for _, tc := range []struct{ K, D, p int64 }{{8, 2, -1}, {10, 1, -1}} {
			what := "integrateRationalizedTrigBinomial(" + i64(tc.K) + ", " + i64(tc.D) + ", " + i64(tc.p) + ")"
			mbltgRequireStable(t, what, calls, func() (string, error) {
				out, ok := integrateRationalizedTrigBinomial(tc.K, tc.D, tc.p)
				if !ok {
					return "", errMbltgDeclined
				}
				return out, nil
			})
		}
	})
	t.Run("integrateRationalMapPreferLinearSplit", func(t *testing.T) {
		// v^4/(v-1) = v^3 + v^2 + v + 1 + 1/(v-1): a four-term quotient.
		num := map[int64]*big.Rat{4: big.NewRat(1, 1)}
		den := map[int64]*big.Rat{1: big.NewRat(1, 1), 0: big.NewRat(-1, 1)}
		mbltgRequireStable(t, "integrateRationalMapPreferLinearSplit(v^4, v-1)", calls, func() (string, error) {
			out, ok := integrateRationalMapPreferLinearSplit(num, den)
			if !ok {
				return "", errMbltgDeclined
			}
			return out, nil
		})
	})
}
