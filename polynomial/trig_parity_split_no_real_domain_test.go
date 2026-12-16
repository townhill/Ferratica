package polynomial

import (
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// Ferratica-qte3: the trig-carrier mixed-parity split must run for integrands that have no
// real domain.
//
// THE BUG. tryIntegrateTrigOddCofactorSubstitution gated its mixed-parity split on
// integrandHasRealSamples. Real samples are needed only to VERIFY the assembled sum, not to justify
// the split, so an integrand whose radicand is negative for every real x -- which has none -- was
// sent down the single-chart path that the split exists to avoid. A single carrier chart cannot
// absorb a numerator of mixed parity, and the route shipped a WRONG antiderivative for
//
//	(-2cos^3(x)(-1+sin x) + cos(2x)sin x) / (sin^2(x)*sqrt(-5+sin^2 x))
//
// whose two parity halves each integrate correctly on their own.
//
// A second, independent defect had to be fixed with it: splitTrigParityTermGroups abandoned the
// split whenever ANY term had unknown parity in either coordinate. Here the first term is odd in
// cos but has no definite parity in sin, because of its (-1 + sin x) factor, so the split never
// happened even once the gate was lifted.
//
// WHY THE ORACLE HERE IS PATH INTEGRATION AND NOT COMPLEX AD. The production gate that admits these
// answers is itself complex AD, so checking them with complex AD would be circular. This test
// integrates the integrand numerically along a straight complex path and compares with
// A(x1) - A(x0), which shares no machinery with the gate -- it uses cevalRadicalSum rather than
// cdEval, and no symbolic differentiation at all.
func trigParitySplitPathRelErr(t *testing.T, answer, integrand string) (float64, bool) {
	t.Helper()
	aast, e1 := parser.Parse(answer)
	iast, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || aast == nil || iast == nil {
		return 0, false
	}
	const n = 20000 // Simpson panels; the integrands here are smooth on this segment
	x0, x1 := complex(0.60, 0.10), complex(0.80, 0.10)
	h := (x1 - x0) / complex(float64(n), 0)
	var acc complex128
	for k := 0; k <= n; k++ {
		z := x0 + complex(float64(k), 0)*h
		v, ok := cevalRadicalSum(iast, z)
		if !ok || cmplx.IsNaN(v) {
			return 0, false
		}
		w := complex(2, 0)
		if k == 0 || k == n {
			w = complex(1, 0)
		} else if k%2 == 1 {
			w = complex(4, 0)
		}
		acc += w * v
	}
	integral := acc * h / complex(3, 0)
	a1, ok1 := cevalRadicalSum(aast, x1)
	a0, ok2 := cevalRadicalSum(aast, x0)
	if !ok1 || !ok2 || cmplx.IsNaN(a1) || cmplx.IsNaN(a0) {
		return 0, false
	}
	return cmplx.Abs((a1-a0)-integral) / (1 + cmplx.Abs(integral)), true
}

func TestTrigParitySplitNoRealDomain(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		// The reported witness.
		{"witness -5", "(-2*cos(x)^3*(-1+sin(x))+cos(2*x)*sin(x))/(sin(x)^2*sqrt(-5+sin(x)^2))"},

		// Family: the same shape with a different negative shift, so the radicand is still
		// negative everywhere but the algebra differs.
		{"shift -7", "(-2*cos(x)^3*(-1+sin(x))+cos(2*x)*sin(x))/(sin(x)^2*sqrt(-7+sin(x)^2))"},

		// Family: opposite sign on the cos-odd term, and (1+sin x) instead of (-1+sin x), so the
		// unknown-sin-parity factor is still present but different.
		{"sign flip", "(cos(x)^3*(1+sin(x))+cos(2*x)*sin(x))/(sin(x)^2*sqrt(-5+sin(x)^2))"},

		// Family: the simplest mixed-parity numerator over a no-real-domain radical -- cos^3 is
		// odd in cos, sin(x) is even in cos, and there is no denominator to carry parity.
		{"simple mixed", "(cos(x)^3+sin(x))/sqrt(-5+sin(x)^2)"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			// Non-vacuity: these must genuinely have no real sample, or the test is not
			// exercising the path it was written for.
			e, perr := parseStandaloneExpr(tc.expr)
			if perr != nil {
				t.Fatalf("parse: %v", perr)
			}
			if integrandHasRealSamples(e, "x") {
				t.Fatalf("%q has real samples, so it does not exercise the no-real-domain path",
					tc.expr)
			}

			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("pipeline errored: %v", err)
			}
			if got == "" || isNonElementaryOutputString(got) {
				t.Fatalf("no elementary answer for %q: %q", tc.expr, got)
			}

			rel, ok := trigParitySplitPathRelErr(t, got, tc.expr)
			if !ok {
				t.Fatalf("path oracle could not evaluate %q\n  answer: %s", tc.expr, got)
			}
			if rel > 1e-9 {
				t.Fatalf("answer disagrees with the numerically integrated path: relative error "+
					"%.3e\n  integrand: %s\n  answer:    %s", rel, tc.expr, got)
			}
		})
	}
}

// TestTrigParitySplitGroupsUnknownParity pins the second half of the fix directly: a numerator
// whose terms differ in cos parity must be split even when one of them has UNKNOWN sin parity.
// Without this, the witness above silently stops splitting and the end-to-end test above is the
// only thing that would notice.
func TestTrigParitySplitGroupsUnknownParity(t *testing.T) {
	// (-2cos^3(x)(-1+sin x) + (-1 + 2cos^2 x) sin x) / (sin^2 x * sqrt(-5 + sin^2 x)),
	// i.e. the witness after cos(2x) has been expanded, which is the form the splitter sees.
	src := "((-2)*cos(x)^3*(-1 + sin(x)) + (-1 + 2*cos(x)^2)*sin(x))/(sin(x)^2*sqrt(-5 + sin(x)^2))"
	e, err := parseStandaloneExpr(src)
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	parts, ok := splitTrigParityTermGroups(e, "x", "x")
	if !ok {
		t.Fatalf("splitTrigParityTermGroups declined a mixed-parity numerator; the first term is " +
			"odd in cos with UNKNOWN sin parity (the -1 + sin x factor), which must group rather " +
			"than veto the split")
	}
	if len(parts) != 2 {
		t.Fatalf("expected 2 parity groups, got %d", len(parts))
	}
}
