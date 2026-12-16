package polynomial

// Ferratica-pykai: RUBI 1.1.3.2 (batch 04) rows x^m*sqrt(a+c/x+b*sqrt(d/x))^(+-1) were
// undecided: the nested branch of the linear radical reparametrization required an AFFINE innermost
// radicand, and d/x is a Mobius quotient. With y = sqrt(d/x), x = d/y^2 and dx = -2d/y^3 dy, the
// image is a one-level y^k*sqrt(a + b*y + (c/d)*y^2)^(+-1) over K(y).

import (
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// The collector accepts one shared Mobius innermost radicand in a nested integrand and nothing else.
func TestCollectInnermostMobiusRadicalsGatePykai(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		want      bool
	}{
		{"sqrt(a+c/x+b*sqrt(d/x))", true},
		{"x^2/sqrt(a+c/x+b*sqrt(d/x))", true},
		{"sqrt(1+sqrt((1-x)/(1+x)))", true},
		{"sqrt(a+b*sqrt(x))", false},                 // affine: the linear collector's case
		{"sqrt(d/x)", false},                         // not nested
		{"sqrt(1+sqrt(d/x))*sqrt(1+sqrt(x))", false}, // two different innermost radicands
		{"sqrt(1+sqrt(x^2/(1+x)))", false},           // P not affine
		{"sqrt(1+sqrt((2*x+2)/(x+1)))", false},       // det = 0: P/Q is constant
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			_, mob, ok := collectInnermostMobiusRadicals(parsed, "x")
			if ok != tc.want || (ok && mob == nil) {
				t.Fatalf("collectInnermostMobiusRadicals = %v (mob %v), want %v", ok, mob != nil, tc.want)
			}
		})
	}
}

// Numeric instances: the answer's derivative equals the integrand at real x of BOTH signs (for x < 0
// the radicand d/x is negative, on the cut of sqrt, read from above) and at complex samples.
func TestNestedMobiusRadicalRealLinePykai(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		xs        []float64
	}{
		{"sqrt(2+5/x+3*sqrt(7/x))", []float64{0.3, 1, 4, -0.4, -2, -9}},
		{"1/(x*sqrt(2+5/x+3*sqrt(7/x)))", []float64{0.3, 1, 4, -0.4, -2, -9}},
		{"x*sqrt(2+5/x+3*sqrt(7/x))", []float64{0.3, 1, 4, -0.4, -2}},
		{"1/(x^2*sqrt(3+1/x-2*sqrt(5/x)))", []float64{0.5, 2, 7, -0.6, -3}},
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

// The RUBI rows: each integrates through the Mobius branch and matches the integrand at complex
// samples of both signs; the answer scaled by 101/100 does not (negative control).
func TestNestedMobiusRadicalRubiRowsPykai(t *testing.T) {
	rows := []struct {
		integrand string
		slow      bool
	}{
		{"sqrt(a+c/x+b*sqrt(d/x))", false},
		{"1/(x*sqrt(a+c/x+b*sqrt(d/x)))", false},
		{"x^2*sqrt(a+c/x+b*sqrt(d/x))", true},
		{"x*sqrt(a+c/x+b*sqrt(d/x))", true},
		{"sqrt(a+c/x+b*sqrt(d/x))/x", true},
		{"sqrt(a+c/x+b*sqrt(d/x))/x^2", true},
		{"sqrt(a+c/x+b*sqrt(d/x))/x^3", true},
		{"sqrt(a+c/x+b*sqrt(d/x))/x^4", true},
		{"x^2/sqrt(a+c/x+b*sqrt(d/x))", true},
		{"x/sqrt(a+c/x+b*sqrt(d/x))", true},
		{"1/sqrt(a+c/x+b*sqrt(d/x))", true},
		{"1/(x^2*sqrt(a+c/x+b*sqrt(d/x)))", true},
		{"1/(x^3*sqrt(a+c/x+b*sqrt(d/x)))", true},
		{"1/(x^4*sqrt(a+c/x+b*sqrt(d/x)))", true},
	}
	slowOK := os.Getenv("BL_SLOW_TESTS") == "1"
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			if row.slow && !slowOK {
				t.Skip("set BL_SLOW_TESTS=1 for the whole family")
			}
			// The entry point of IntegrateStringWithParams, which the RUBI harness calls.
			out, err := integrateStringOutcome(row.integrand, "x", []string{"a", "b", "c", "d"}, AlgebraicLogDisplayExplicit)
			if err != nil || out == nil {
				t.Fatalf("integrateStringOutcome(%q): %v", row.integrand, err)
			}
			got := publicIntegrationText(out)
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.integrand, got)
			}
			if c := out.Certificate; c == nil || c.Method != "nested-mobius-radical-reparametrization" {
				t.Fatalf("%q: certificate %+v, want the nested Mobius reparametrization", row.integrand, c)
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
