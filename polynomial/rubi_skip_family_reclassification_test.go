package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-gnil: audit of the RUBI SKIP families recorded in test_suites/rubi_anal.md.
//
// The analysis attributed the skips to a constant-division bug in Hermite/Risch processing, which
// made the RDE solver misread an internal failure as proof that no elementary solution exists.
// Every family it lists is now integrated. This pins that, so the reclassification cannot silently
// regress, and records the two findings the audit turned up.
//
// ACCEPTANCE, in the bead's terms: each row below is "implemented elementary" or "certified
// special function". None remains an unproved SKIP.

// TestRubiSkipPolynomialsAreNotNonElementary covers the analysis's section B: two SKIP rows were
// TRIVIAL POLYNOMIALS reported as non-elementary, which the report traced to Divide(A(x), 1)
// returning nil. A polynomial is elementary by the power rule, so a non-elementary verdict here
// is unambiguously a bug.
func TestRubiSkipPolynomialsAreNotNonElementary(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"1+x+x^2", "(1/3)*x^3 + (1/2)*x^2 + x"},
		{"x*(1+2*x+x^2)", "(1/4)*x^4 + (2/3)*x^3 + (1/2)*x^2"},
	} {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s is a polynomial and must integrate by the power rule: %v", tc.expr, err)
		}
		if got != tc.want {
			t.Fatalf("%s:\n got  %s\n want %s", tc.expr, got, tc.want)
		}
	}
}

// TestRubiSkipFamiliesIntegrate covers families A (irrational/algebraic radicals), B (logarithmic)
// and the three performance rows the report timed at 2.20s, 7.02s and 28.96s.
func TestRubiSkipFamiliesIntegrate(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		note   string
	}{
		{"sqrt(1+x^8)/(x*(1+x^8))", nil, "family A"},
		{"1/(x*sqrt(1-x^3))", nil, "family A"},
		{"x/sqrt(-71-96*x+10*x^2+x^4)", nil, "family A"},
		{"x^4/(1-x^2)^(5/2)", nil, "family A"},
		// The report labels this "(True non-elementary)". It is NOT: u = sqrt(1+x) gives
		// x = u^2-1 and the integrand becomes 2*u*sqrt(u^2+u-1)/(u^2-1)^2, a rational function
		// of u and the square root of a quadratic, which is Euler-integrable.
		{"sqrt(x+sqrt(1+x))/x^2", nil, "family A, mislabelled non-elementary"},
		{"log(2+3*x^2)", nil, "family B"},
		{"log(x)/(x^2*sqrt(1-x^2))", nil, "family B"},
		{"e^x/(2+3*e^(2*x))", nil, "report: 2.20s"},
		{"e^(2*x)/(A+e^(4*x)*B)", []string{"A", "B"}, "report: 7.02s"},
		{"sqrt(A^2+B^2*sin(x)^2)/sin(x)", []string{"A", "B"}, "report: 28.96s"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("%s (%s) must integrate: %v", tc.expr, tc.note, err)
			}
			if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s (%s) must not be reported non-elementary, got %q", tc.expr, tc.note, got)
			}
		})
	}
}

// TestRubiSkipSpecialFunctionRouting covers the bead's named exemplar and its family: these are
// not elementary but have certified special-function closed forms, which is the third acceptance
// category. exp(2t)/(t-1) is the shifted Ei the bead names: with u = t-1,
// INT e^(2(u+1))/u du = e^2 * Ei(2u).
func TestRubiSkipSpecialFunctionRouting(t *testing.T) {
	for _, tc := range []struct{ expr, wantContains string }{
		{"exp(2*t)/(t-1)", "Ei("},
		{"exp(t)/t", "Ei("},
		{"exp(3*t)/(t+2)", "Ei("},
		{"1/log(t)", "li("},
		{"sin(t)/t", "Si("},
		{"exp(-t^2)", "erf("},
	} {
		got, err := IntegrateString(tc.expr, "t")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if !strings.Contains(got, tc.wantContains) {
			t.Fatalf("%s: expected a certified %s form, got %q", tc.expr, tc.wantContains, got)
		}
	}
	// The exemplar's exact shape, since e^2 * Ei(2(t-1)) is what the hand derivation gives.
	got, _ := IntegrateString("exp(2*t)/(t-1)", "t")
	if !strings.Contains(got, "exp(2)") || !strings.Contains(got, "2*(t - 1)") {
		t.Fatalf("exp(2*t)/(t-1): expected exp(2)*Ei(2*(t-1)), got %q", got)
	}
}
