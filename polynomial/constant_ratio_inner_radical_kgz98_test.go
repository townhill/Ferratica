package polynomial

// Ferratica-kgz98: RUBI 1.1.3.2 (batch 04) rows with an inner radical R^(p/q), R = c*Q^q,
// sqrt(a+b*sqrt(c*x^2))/x^k, sqrt(a+b*(c*x^2)^(3/2))/x^4 and 1/(1+(x^3)^(2/3)), are decided by
// substituting the locally constant lambda = R^(1/q)/Q.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestConstantTimesPerfectPowerKgz98(t *testing.T) {
	for _, tc := range []struct {
		radicand string
		q        int64
		want     bool
	}{
		{"c*x^2", 2, true},
		{"x^3", 3, true},
		{"5*x^4/(a*x^2)", 2, true},
		{"(1+x)^6*c", 3, true},
		{"x^3", 2, false},
		{"c*x", 2, false},
		{"x^2+1", 2, false},
		{"c", 2, false},
	} {
		tc := tc
		t.Run(tc.radicand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.radicand)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			if _, ok := constantTimesPerfectPower(parsed, "x", tc.q); ok != tc.want {
				t.Fatalf("constantTimesPerfectPower(%q, %d) = %v, want %v", tc.radicand, tc.q, ok, tc.want)
			}
		})
	}
}

// Every occurrence of one radicand shares one parameter, and the parameter names avoid every symbol.
func TestSubstituteInnerConstantRatiosKgz98(t *testing.T) {
	parsed, errs := parser.Parse("sqrt(a+b*sqrt(c*x^2))*(c*x^2)^(3/2)/kq1")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	image, ratios, ok := substituteInnerConstantRatios(parsed, "x", []string{"a", "b", "c"})
	if !ok || len(ratios) != 1 {
		t.Fatalf("ok=%v ratios=%d, want one ratio", ok, len(ratios))
	}
	if ratios[0].name == "kq1" {
		t.Fatal("the fresh parameter reused a name of the integrand")
	}
	text := formatExpr(image)
	if strings.Contains(text, "c*x^2") || !strings.Contains(text, ratios[0].name) {
		t.Fatalf("image %q still carries the radicand or lacks the parameter", text)
	}
}

// Numeric instances: right at real x of both signs and at complex samples.
func TestInnerConstantRatioRealLineKgz98(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		xs        []float64
	}{
		{"sqrt(2+3*sqrt(5*x^2))/x^2", []float64{0.3, 1, 4, -0.3, -1, -4}},
		{"sqrt(2-3*sqrt(5*x^2))/x^4", []float64{0.2, 1, 3, -0.2, -1, -3}},
		{"1/(1+(x^3)^(2/3))", []float64{0.4, 1, 3, -0.4, -1, -3}},
		{"sqrt(2+3*(5*x^2)^(3/2))/x^4", []float64{0.3, 1, 2, -0.3, -1, -2}},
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

// The RUBI rows, through the harness entry point, with the 101/100 negative control.
func TestInnerConstantRatioRubiRowsKgz98(t *testing.T) {
	for _, row := range []struct {
		integrand string
		params    []string
	}{
		{"sqrt(a+b*sqrt(c*x^2))/x^2", []string{"a", "b", "c"}},
		{"sqrt(a+b*sqrt(c*x^2))/x^4", []string{"a", "b", "c"}},
		{"sqrt(a+b*sqrt(c*x^2))/x^6", []string{"a", "b", "c"}},
		{"sqrt(a+b*(c*x^2)^(3/2))/x^4", []string{"a", "b", "c"}},
		{"1/(1+(x^3)^(2/3))", nil},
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
				t.Fatalf("%q: certificate %+v, want the inner constant-ratio substitution", row.integrand, c)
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
