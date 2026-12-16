package polynomial

// Ferratica-vt04y: RUBI 1.1.3.3 (batch 04) rows 1/(sqrt(1+x)*sqrt(-1-sqrt(x))*sqrt(-1+sqrt(x)))
// and 1/(sqrt(a^2+b^2*x)*sqrt(a-b*sqrt(x))*sqrt(a+b*sqrt(x))) merge the conjugate pair through the
// locally constant lambda = sqrt(A)*sqrt(B)/sqrt(A*B), lambda^2 = 1.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestSubstituteMergedRadicalPairsGateVt04y(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		want      bool
	}{
		{"1/(sqrt(1+x)*sqrt(-1-sqrt(x))*sqrt(-1+sqrt(x)))", true},
		{"sqrt(a-b*sqrt(x))*sqrt(a+b*sqrt(x))/x", true},
		{"1/(sqrt(1+sqrt(x))*sqrt(2+sqrt(x)))", false}, // the product keeps sqrt(x)
		{"sqrt(1-sqrt(x))/sqrt(1+sqrt(x))", false},     // opposite sides of the fraction bar
		{"1/(sqrt(1+x)*sqrt(1-x))", false},             // not nested: other routes' shape
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			_, _, ok := substituteMergedRadicalPairs(parsed, "x", []string{"a", "b"})
			if ok != tc.want {
				t.Fatalf("substituteMergedRadicalPairs = %v, want %v", ok, tc.want)
			}
		})
	}
}

// Numeric instances: right at real x of both signs (sqrt(x) is imaginary for x < 0) and at complex
// samples.
func TestMergedRadicalPairsRealLineVt04y(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		xs        []float64
	}{
		{"1/(sqrt(1+x)*sqrt(-1-sqrt(x))*sqrt(-1+sqrt(x)))", []float64{0.1, 0.5, 0.9, -0.3, -0.8}},
		{"1/(sqrt(4+9*x)*sqrt(2-3*sqrt(x))*sqrt(2+3*sqrt(x)))", []float64{0.05, 0.2, 0.4, -0.1, -0.4}},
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
			if bad := ve7d1Mismatches(t, tc.integrand, got, ve7d1Reals(tc.xs...)); len(bad) > 0 {
				t.Fatalf("%q: wrong on the real line:\n  %s\nanswer: %.300s", tc.integrand, strings.Join(bad, "\n  "), got)
			}
			if v := verifyRenderedAnswerNumeric(tc.integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%q: complex-sample verdict %v, want Match\nanswer: %.300s", tc.integrand, v, got)
			}
		})
	}
}

// The RUBI rows, through the harness entry point, with the 101/100 negative control.
func TestMergedRadicalPairsRubiRowsVt04y(t *testing.T) {
	for _, row := range []struct {
		integrand string
		params    []string
	}{
		{"1/(sqrt(1+x)*sqrt(-1-sqrt(x))*sqrt(-1+sqrt(x)))", nil},
		{"1/(sqrt(a^2+b^2*x)*sqrt(a-b*sqrt(x))*sqrt(a+b*sqrt(x)))", []string{"a", "b"}},
	} {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			out, err := integrateStringOutcome(row.integrand, "x", row.params, AlgebraicLogDisplayExplicit)
			if err != nil || out == nil {
				t.Fatalf("integrateStringOutcome(%q): %v", row.integrand, err)
			}
			got := publicIntegrationText(out)
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.integrand, got)
			}
			if c := out.Certificate; c == nil || c.Method != "inner-constant-ratio-radical-after-decline" {
				t.Fatalf("%q: certificate %+v, want the locally constant parameter substitution", row.integrand, c)
			}
			if v := verifyRenderedAnswerNumeric(row.integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %.300s", row.integrand, v, got)
			}
			if v := verifyRenderedAnswerNumeric(row.integrand, "(101/100)*("+got+")", "x"); v == renderedMatch {
				t.Fatalf("%q: the verifier accepted the answer scaled by 101/100", row.integrand)
			}
		})
	}
}
