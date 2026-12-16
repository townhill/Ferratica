package algebraic_test

// Residues at BOTH the finite poles and the places over x = infinity
// (Ferratica-hoqq).
//
// THE INTEGRANDS. On y^3 = 1-x^3 with a pole at x = -1, int x/((1+x)*y) dx has residues in two
// places at once: -2^(-1/3)*w^(-j) at the three places over x = -1, and w^(-k) at the three places
// over x = infinity. Neither construction applies on its own. The finite machinery declined
// because a term built from the finite orbit cannot supply the residues at infinity, and every
// exact single-term gate on that path is unsatisfiable for exactly that reason; the infinity
// construction declined because it only runs when there is no finite pole to account for.
//
// WHY THE SPLIT IS THE ALGORITHM AND NOT A SHORTCUT. Trager Ch.5 §5.2 (printed p.276) builds the
// log part from "a basis for the vector space spanned by the roots of R over the rationals" and
// §5.3 attaches one divisor to each basis element. Split each of those divisors into its finite
// part and its infinity part: both halves carry the SAME basis coefficient, so using both in place
// of the whole reproduces every residue exactly. It is the same log part written with more
// divisors than basis elements, which §5.3 nowhere forbids. What the halves need is DEGREE ZERO,
// since only degree-zero divisors can be principal, and the degree of the finite half is the sum
// of the finite residue coordinates -- so every half is degree zero exactly when the residues at
// the finite places sum to zero, equivalently (residue theorem) when those at infinity do.
//
// The condition is therefore a BALANCE condition, not an independence one. The two sets may share
// residue values or span the same Q-space and the split still holds; what it cannot survive is a
// nonzero net residue on one side, where a divisor genuinely has to reach from the finite places
// across to infinity to close up. The boundary test below pins that direction.
//
// THE ANSWER's SHAPE is the evidence the construction is right rather than fitted. The infinity
// block comes out as
//
//	sum over z with z^3 = 1 of (z^2/3)*log(x + z^2*y),
//
// which is the divisor identity (x+y)(x+w*y)(x+w^2*y) = x^3 + y^3 = 1 on this curve: the three
// lines are units, so div(x + z^2*y) = 2*Q(z) - Q(z') - Q(z''), and 3 is the order at which the
// basis divisor becomes principal. (Here rho(z) = z^2 is the residue at Q(z); the coefficient is
// rho over that order, and it is only because rho happens to equal the same z^2 that appears in
// the line that this reads as one sum over cube roots of unity.) The finite block is the order-2
// ladder generator on the same curve. Nothing about either was chosen to make this integrand
// come out.
//
// Verified externally: the printed answer is re-parsed by the gaqc complex-AD harness, which
// shares no code with the integrator, and differentiated by the chain rule off the real axis
// (these answers carry cbrt and complex logs, whose branch cuts sit on the real axis).

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// mixedResidueSamples avoid the real axis and the poles at x = 0, -1, 1.
var mixedResidueSamples = []complex128{
	complex(0.45, 0.22), complex(0.85, -0.19), complex(1.8, 0.24),
	complex(-0.4, 0.28), complex(2.6, -0.21), complex(-1.6, 0.23),
	complex(0.6, -0.16),
}

func assertMixedResiduePrimitive(t *testing.T, integrand string) string {
	t.Helper()
	rendered, err := polynomial.IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("%s: integration failed: %v", integrand, err)
	}
	if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
		t.Fatalf("%s: expected an elementary primitive, got %q", integrand, rendered)
	}
	t.Logf("%s\n  = %.300s", integrand, rendered)

	checked := 0
	for _, x := range mixedResidueSamples {
		got, e1 := derivativeOfRendered(rendered, x)
		if e1 != nil {
			t.Fatalf("%s: differentiating printed answer at x=%v: %v\nrendered: %s",
				integrand, x, e1, rendered)
		}
		want, e2 := evalIntegrandComplex(integrand, x)
		if e2 != nil {
			t.Fatalf("%s: evaluating integrand at x=%v: %v", integrand, x, e2)
		}
		if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
			continue
		}
		if d := cmplx.Abs(got - want); d > 1e-6*(1+cmplx.Abs(want)) {
			t.Fatalf("%s: PRINTED answer does not differentiate to the integrand\n"+
				"  x=%v\n  d/dx(printed) = %v\n  integrand     = %v\n  |difference|  = %.3e\n"+
				"  rendered: %s", integrand, x, got, want, d, rendered)
		}
		checked++
	}
	if checked < 5 {
		t.Fatalf("%s: only %d usable samples; need at least 5", integrand, checked)
	}
	return rendered
}

// TestMixedFiniteInfinityResidueReportedFailure is the Welz case that motivated the split.
func TestMixedFiniteInfinityResidueReportedFailure(t *testing.T) {
	rendered := assertMixedResiduePrimitive(t, "x/((1+x)*(1-x^3)^(1/3))")
	// The infinity block must actually be present: without it the finite orbit alone would be
	// the whole answer, which is the state this fix replaced.
	if !strings.Contains(rendered, "z^3 - 1 = 0") {
		t.Fatalf("expected the infinity block Σ_{z³=1} in the answer, got: %s", rendered)
	}
}

// TestMixedFiniteInfinityResidueFamilyVariations sweeps the numerator over the same curve and
// pole, so the route cannot be satisfied by anything tuned to the reported point.
//
// The numerator is what scales the residues at infinity while leaving the lines alone -- rho(mu)
// is 1, 2, 3, 1 and -1 times mu^2 across these -- so they exercise precisely the part of the
// construction that has to index the coefficient by the PLACE rather than by the residue value.
func TestMixedFiniteInfinityResidueFamilyVariations(t *testing.T) {
	for _, integrand := range []string{
		"(1+2*x)/((1+x)*(1-x^3)^(1/3))",
		"(2*x)/((1+x)*(1-x^3)^(1/3))",
		"(3*x-1)/((1+x)*(1-x^3)^(1/3))",
		"(x+2)/((1+x)*(1-x^3)^(1/3))",
		"(1-x)/((1+x)*(1-x^3)^(1/3))",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertMixedResiduePrimitive(t, integrand)
		})
	}
}

// TestMixedFiniteInfinityResidueRootSumBlock covers the case whose answer the split SHORTENS
// rather than creates, and it is here because a golden-string pin cannot do this job.
//
// int (1-x^3)^(1/3)/(1-x+x^2) dx already came out before the split, through the residue-lattice
// pipeline, as three degree-6 RootSum blocks; polynomial/mixed_residue_cubic_regression_test.go
// pinned that string by sha256. Splitting the divisors replaces those three blocks with the single
// block over z^3 = 1 and the answer drops from 20119 to 15081 characters.
//
// The pin says only that the output did not drift. This says it is RIGHT, by re-parsing the
// printed answer and differentiating it with no access to any internal object -- and the
// difference is stark: the split answer agrees to ~1e-14 while the three-block answer it replaced
// reached only ~1e-6, which is what float64 root-finding costs on degree-6 polynomials whose
// coefficients run down to 283/918330048. The check needs omega(n,k) support in the harness, added
// with this test; before that, no answer whose residues need a root of unity of order 5 or more
// could be verified here at all.
func TestMixedFiniteInfinityResidueRootSumBlock(t *testing.T) {
	rendered := assertMixedResiduePrimitive(t, "(1-x^3)^(1/3)/(1-x+x^2)")
	if n := strings.Count(rendered, "Σ"); n != 1 {
		t.Fatalf("expected the split's single Σ block, got %d (the three-block form is back)", n)
	}
}

// TestMixedFiniteInfinityResidueBoundary pins the two directions in which the split must not
// produce an answer, and they are different failures worth keeping apart.
//
// (x + (1-x^3)^(1/3))/(x*(1+x)) is the CONDITION failing. Its residues at the three places over
// infinity are the roots of z^3+3z^2+3z and do not sum to zero, so the finite and infinity halves
// of every basis divisor have nonzero degree and neither can be principal. No assignment of
// coefficients to the lines can produce a nonzero net residue at infinity either, so the
// construction declines at that check rather than at a verification.
//
// x/((2+x)*(1-x^3)^(1/3)) is the other kind of limit and is kept distinct: the condition HOLDS --
// both sides balance -- but the finite half is not realizable by any generator search available
// here, and the balance promises nothing about that. Its pure-finite analogue
// 1/((2+x)*(1-x^3)^(1/3)) declines for the same reason. Both must decline rather than assemble a
// log part whose divisors were never shown to be principal.
//
// (x+1)/(x*(1-x^3)^(1/3)) USED TO SIT HERE, as a balanced case whose finite half the core could
// not build. It now comes out, so it has moved to TestMultiOrbitRetryRenderedFamily below rather
// than being deleted: what changed is that the multi-orbit retry can revisit an orbit's first
// candidate, and on that curve the first candidate for the rational orbit is x -- whose divisor is
// the whole fibre over x = 0 -- while the generator is y-1 at order 3.
func TestMixedFiniteInfinityResidueBoundary(t *testing.T) {
	cases := []struct {
		integrand string
		why       string
	}{
		{"(x + (1-x^3)^(1/3))/(x*(1+x))", "residues at infinity do not sum to zero, so the halves cannot have degree zero"},
		{"x/((2+x)*(1-x^3)^(1/3))", "balanced, but the finite block is out of the ladder's reach"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Logf("declined with error (acceptable): %v", err)
				return
			}
			if polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Logf("declines, as expected (%s)", tc.why)
				return
			}
			// If a later change makes one of these come out, it must be RIGHT.
			t.Logf("now answered, verifying: %s", rendered)
			// derivativeOfRendered has no Appell F1: the branch-aware certificate decides that form,
			// and a wrong copy of the answer must not pass it.
			if strings.Contains(rendered, "AppellF1(") {
				if !polynomial.RubiResultEquivalent(tc.integrand, "x", rendered, "") {
					t.Fatalf("%s: the answer is not certified: %s", tc.integrand, rendered)
				}
				if polynomial.RubiResultEquivalent(tc.integrand, "x", "(11/10)*("+rendered+")", "") {
					t.Fatalf("%s: the 11/10 copy of the answer was certified", tc.integrand)
				}
				return
			}
			assertMixedResiduePrimitive(t, tc.integrand)
		})
	}
}

func TestMultiOrbitRetryRenderedFamily(t *testing.T) {
	for _, integrand := range []string{
		"(x+1)/(x*(1-x^3)^(1/3))",
		"(2*x-3)/(x*(1-x^3)^(1/3))",
		"(x+2)/((x-1)*(1-(x-1)^3)^(1/3))",
		"(x+1)/(x*(8-x^3)^(1/3))",
	} {
		t.Run(integrand, func(t *testing.T) { assertMixedResiduePrimitive(t, integrand) })
	}
}
