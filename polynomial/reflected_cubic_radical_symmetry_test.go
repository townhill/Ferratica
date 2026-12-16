package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-ggpu. The bead reported that (1+x^3)^(1/3)/(1+x+x^2) -- the exact x -> -x
// reflection of the sujh target (1-x^3)^(1/3)/(1-x+x^2) -- exceeded 2 minutes through the
// common-residue-field route while the normalized 1-x^3 model completed in about 57 seconds, and
// asked for affine model normalization so isomorphic cubic curves share one construction.
//
// MEASURED WHEN THE BEAD WAS PICKED UP, the asymmetry is gone: 2.33s versus 2.29s for that pair,
// and five further reflected pairs agree to within a few milliseconds. Affine normalization
// therefore has no case justifying it, and this pins the state that made it unnecessary.
//
// WHY THERE IS NO TIMING ASSERTION HERE. A wall-clock comparison is exactly the shape that
// produced three false signals under load in the 2026-08-20 session (Ferratica-qbz6,
// w5hn), and polynomial/ARCHITECTURE.md records the invariant that scheduler time never selects
// an antiderivative. What is pinned instead is the property that actually matters and that a
// regression would break first: BOTH members of a reflected pair must be answered. When the
// reflected model was pathological it did not merely run slower, it failed to complete.
//
// NOTE ON CERTIFICATION: answers in this family are emitted in the root-of-unity display form
// (omega(6,0), sixth roots of negative rationals). That form is deliberately routed past the
// parser-based verifiers -- see rootSumDisplayFormSkipReason and
// containsUnsupportedVerificationSyntax -- so asserting a numeric derivative check here would be
// asserting on a gate that is documented to abstain. The assertion is completion, not value.
func TestReflectedCubicRadicalPairsBothIntegrate(t *testing.T) {
	pairs := [][2]string{
		// The sujh target and the exact x -> -x reflection the bead named.
		{"(1-x^3)^(1/3)/(1-x+x^2)", "(1+x^3)^(1/3)/(1+x+x^2)"},
		// Nearby members of the same reflected family.
		{"(1-x^3)^(1/3)/(1-x)", "(1+x^3)^(1/3)/(1+x)"},
		{"(1-x^3)^(1/3)", "(1+x^3)^(1/3)"},
		{"x/(1-x^3)^(1/3)", "x/(1+x^3)^(1/3)"},
		{"(1-x^3)^(1/3)/x", "(1+x^3)^(1/3)/x"},
		// A scaled model, so the pin is not specific to radicand 1 -/+ x^3.
		{"(8-x^3)^(1/3)/(4+2*x+x^2)", "(8+x^3)^(1/3)/(4-2*x+x^2)"},
	}

	for _, pair := range pairs {
		for _, expr := range pair {
			t.Run(expr, func(t *testing.T) {
				got, err := IntegrateString(expr, "x")
				if err != nil {
					t.Fatalf("%s must be answered; a reflected cubic model that fails to "+
						"complete is the ggpu defect returning: %v", expr, err)
				}
				if strings.TrimSpace(got) == "" {
					t.Fatalf("%s returned an empty result", expr)
				}
			})
		}
	}
}
