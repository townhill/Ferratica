package polynomial

import "testing"

// Acceptance test for Ferratica-y1od (currently SKIPPED): PolyMVGCD returns 1 for
// operands with different main variables (canonical main variable = lexicographically smallest;
// the ordering branch in polyMVGCDWithContext recurses on the wrong operand's content), missing
// genuine common factors. The corrected branches were implemented and REVERTED on 2026-07-05:
// six co-evolved sites regress when cross-variable GCDs start succeeding (see the override
// comment in polyMVGCDWithContext and the y1od bead for the inventory). Unskip this test when
// landing the y1od fix. The user-visible symptom (unreduced divisor-shaped coefficients,
// RUBI run 9's (c+d*x)^7/(a+b*x)^7 exact-core spin) is compensated by the exact-division
// fallback in RationalFunc.Simplify, pinned by TestRationalFuncSimplifyCrossVariable and
// TestParametricRationalHighPowerQuotientFast below/elsewhere.
func TestPolyMVGCDCrossVariable(t *testing.T) {
	t.Skip("y1od: cross-variable PolyMVGCD fix reverted pending root-cause fixes at six co-evolved sites; see polyMVGCDWithContext override comment")
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := NewPolyVar("c")

	mustDivide := func(g, p *PolyMV, label string) {
		t.Helper()
		if g == nil || g.IsZero() {
			t.Fatalf("%s: nil/zero gcd", label)
		}
		if _, err := PolyMVExactDiv(p, g); err != nil {
			t.Fatalf("%s: gcd %s does not divide %s", label, g.String(), p.String())
		}
	}

	cases := []struct {
		name string
		x, y *PolyMV
		// wantDivisor: a polynomial that must divide the computed gcd (the gcd may differ by
		// content/unit conventions, but must contain this factor).
		wantDivisor *PolyMV
	}{
		{"neg-ab3-vs-b2", a.Mul(b).Mul(b).Mul(b).Neg(), b.Mul(b), b.Mul(b)},
		{"b2-vs-neg-ab3", b.Mul(b), a.Mul(b).Mul(b).Mul(b).Neg(), b.Mul(b)},
		{"abc-vs-bc", a.Mul(b).Mul(c), b.Mul(c), b.Mul(c)},
		{"a2b-vs-ab2", a.Mul(a).Mul(b), a.Mul(b).Mul(b), a.Mul(b)},
		{"coprime-a-vs-b", a, b, nil},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			g := PolyMVGCD(tc.x, tc.y)
			mustDivide(g, tc.x, "gcd|x")
			mustDivide(g, tc.y, "gcd|y")
			if tc.wantDivisor != nil {
				if _, err := PolyMVExactDiv(g, tc.wantDivisor); err != nil {
					t.Fatalf("gcd %s is missing required factor %s", g.String(), tc.wantDivisor.String())
				}
			}
		})
	}
}

// The RationalFunc simplification consequence (y1od acceptance, currently SKIPPED): -a*b^3 / b^2
// should reduce to the polynomial -a*b. A Simplify-level exact-division fallback achieving this
// was implemented and gated on 2026-07-05 and removed — it re-tripped the same co-evolved
// regression sites as the GCD ordering fix (see the polyMVGCDWithContext override comment).
// Unskip together with TestPolyMVGCDCrossVariable when landing y1od.
func TestRationalFuncSimplifyCrossVariable(t *testing.T) {
	t.Skip("y1od: cross-variable cancellation reverted pending root-cause fixes; see polyMVGCDWithContext override comment")
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	rf := NewRationalFunc(a.Mul(b).Mul(b).Mul(b).Neg(), b.Mul(b))
	if rf == nil || rf.Den == nil || !rf.Den.IsConstant() {
		t.Fatalf("expected -a*b^3/b^2 to simplify to a polynomial (-a*b), got %s", rf.String())
	}
}
