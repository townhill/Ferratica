package polynomial

// Ferratica-ayism: RUBI 1.1.3.2 (batch 04) rows x^3/(a+b*x^(1/3))^3, x^2/(a+b/x^(1/3))^3 (a
// correct core candidate vetoed by the float64 branch-safe check over a degree-3 tower) and
// x^(k/2)/sqrt(a+b*x^5) (no route) are decided by the last-resort affine pullback y^n = L.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// The collector takes one affine radicand among other single-level radicals, and nothing nested.
func TestCollectAffineRadicalsAmongOthersGateAyism(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		want      bool
		n         int64
	}{
		{"x^3/(a+b*x^(1/3))^3", true, 3},
		{"x^(13/2)/sqrt(a+b*x^5)", true, 2},
		{"sqrt(x)*cbrt(x)/(1+x^2)", true, 6},
		{"1/(sqrt(1+x)*sqrt(2+x^2))", true, 2},
		{"1/sqrt(1+x^2)", false, 0},       // no affine radicand
		{"sqrt(1+x)/sqrt(2-x)", false, 0}, // two affine radicands: the Mobius pair shape
		{"sqrt(1+sqrt(x))", false, 0},     // nested
		{"x^(1/13)/(1+x)", false, 0},      // index above the bound
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			info, ok := collectAffineRadicalsAmongOthers(parsed, "x")
			if ok != tc.want {
				t.Fatalf("collectAffineRadicalsAmongOthers = %v, want %v", ok, tc.want)
			}
			if ok && info.n != tc.n {
				t.Fatalf("n = %d, want %d", info.n, tc.n)
			}
		})
	}
}

// Numeric instances: right at real x of both signs (x^(1/3) and sqrt(x) take principal complex
// values for x < 0) and at complex samples.
func TestAffineRadicalPullbackRealLineAyism(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		xs        []float64
	}{
		{"x^3/(2+3*x^(1/3))^3", []float64{0.2, 1, 5, -0.3, -2, -7}},
		{"x^2/(3-2/x^(1/3))^3", []float64{0.2, 1, 5, -0.3, -2}},
		{"x^(3/2)/sqrt(2+3*x^5)", []float64{0.2, 0.9, 3, -0.4, -1.5}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", tc.integrand, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", tc.integrand, got)
			}
			if !answerHasRootSum(got) {
				if bad := ve7d1Mismatches(t, tc.integrand, got, ve7d1Reals(tc.xs...)); len(bad) > 0 {
					t.Fatalf("%q: wrong on the real line:\n  %s\nanswer: %.300s", tc.integrand, strings.Join(bad, "\n  "), got)
				}
			}
			if v := verifyRenderedAnswerNumeric(tc.integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%q: complex-sample verdict %v, want Match\nanswer: %.300s", tc.integrand, v, got)
			}
		})
	}
}

// The RUBI rows, through the harness entry point: decided by this hook, matching the integrand at
// complex samples; the answer scaled by 101/100 does not (negative control).
func TestAffineRadicalPullbackRubiRowsAyism(t *testing.T) {
	for _, row := range []string{
		"x^3/(a+b*x^(1/3))^3",
		"x^2/(a+b/x^(1/3))^3",
		"x^(3/2)/sqrt(a+b*x^5)",
		"x^(13/2)/sqrt(a+b*x^5)",
		"x^(23/2)/sqrt(a+b*x^5)",
	} {
		row := row
		t.Run(row, func(t *testing.T) {
			out, err := integrateStringOutcome(row, "x", []string{"a", "b"}, AlgebraicLogDisplayExplicit)
			if err != nil || out == nil {
				t.Fatalf("integrateStringOutcome(%q): %v", row, err)
			}
			got := publicIntegrationText(out)
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row, got)
			}
			if c := out.Certificate; c == nil || c.Method != "affine-radical-pullback-after-decline" {
				t.Fatalf("%q: certificate %+v, want the post-decline affine pullback", row, c)
			}
			if v := verifyRenderedAnswerNumeric(row, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %.300s", row, v, got)
			}
			if v := verifyRenderedAnswerNumeric(row, "(101/100)*("+got+")", "x"); v == renderedMatch {
				t.Fatalf("%q: the verifier accepted the answer scaled by 101/100", row)
			}
		})
	}
}
