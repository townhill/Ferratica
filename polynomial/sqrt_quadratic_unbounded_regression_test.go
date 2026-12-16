package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-uv3l, RUBI Hearn parametric family): two families of
// quadratic-radical integrands returned WRONG "Non-elementary integral" verdicts.
//
// (1) Non-monic UNBOUNDED radicands with a linear term — x/sqrt(2x²−2x−1) — carried no
// off-curve denominator factor and had a>0, so neither the bounded certified preempt
// nor any first-kind handler fired. tryIntegrateSqrtQuadraticLastResort now runs the
// Bronstein Ch. 5 decomposition without the bounded-scope/off-curve routing gates at the
// final give-up point; every emission passes the numeric derivative verification inside
// the decomposition.
//
// (2) Parametric radicands whose leading coefficient contains a SOURCE CONSTANT
// (r/sqrt(−α²−2kr+2e·r²), e Euler's constant): the field builder renames e to an
// internal constant-field variable (c1), and the symbolic Euler route built its
// candidate over sqrt(2*c1), which could never verify against the e-integrand. The
// route now maps internal constant names back to their source spellings before
// building any strings.
type sqrtQuadraticUnboundedCase struct {
	integrand string
	v         string
	params    []string
	wantSub   string // optional component the primitive must contain
}

var sqrtQuadraticUnboundedCases = []sqrtQuadraticUnboundedCase{
	// (1) parameter-free non-monic unbounded family
	// uv3l reproducer. The radical must appear; its spelling depends on which route answers
	// (the core has answered it natively since the Trager §4.2 point-at-infinity shift,
	// Ferratica-1qub, and prints sqrt(2*x^2 - 2*x - 1)); the numeric derivative check
	// below is what establishes correctness.
	{"x/sqrt(2*x^2-2*x-1)", "x", nil, "sqrt(2*x^2"},
	{"x/sqrt(2*x^2-2*x+1)", "x", nil, ""},            // complex-root twin
	{"(x^2+3*x)/sqrt(2*x^2-2*x-1)", "x", nil, ""},    // polynomial numerator
	{"1/((x-3)*sqrt(2*x^2-2*x-1))", "x", nil, "log"}, // off-curve pole, a>0
	{"x/sqrt(-2*x^2+3*x+1)", "x", nil, "arcsin"},     // bounded twin: canonical form preserved
	{"x/sqrt(x^2-3*x+1)", "x", nil, "log"},           // monic control: existing route unchanged
	// (2) parametric with source-constant leading coefficient (RUBI Hearn)
	{"r/sqrt(-alpha^2-2*k*r+2*e*r^2)", "r", []string{"alpha", "k"}, "sqrt(2*e)"},
	{"1/sqrt(-alpha^2-2*k*r+2*e*r^2)", "r", []string{"alpha", "k"}, "sqrt(2*e)"},
	{"r/sqrt(-alpha^2-2*k*r+2*b*r^2)", "r", []string{"alpha", "k", "b"}, "sqrt(2*b)"}, // symbolic twin: unchanged
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, c := range sqrtQuadraticUnboundedCases {
		c := c
		BLRegisterSubprocCase(blPolySubprocKey("sqrt-quadratic-unbounded", c.integrand), func(t *testing.T) {
			got, err := IntegrateString(c.integrand, c.v)
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", c.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", c.integrand, got)
			}
			if c.wantSub != "" && !strings.Contains(got, c.wantSub) {
				t.Fatalf("primitive for %q = %q missing expected component %q", c.integrand, got, c.wantSub)
			}
			if !verifyAntiderivativeNumeric(c.integrand, got, c.v, c.params) {
				t.Fatalf("primitive for %q = %q failed numeric derivative check", c.integrand, got)
			}
		})
	}
}

func TestSqrtQuadraticUnboundedAndConstantCoeffFamily(t *testing.T) {
	for _, c := range sqrtQuadraticUnboundedCases {
		c := c
		t.Run(c.integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("sqrt-quadratic-unbounded", c.integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
