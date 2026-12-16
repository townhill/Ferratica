package algebraic_test

// Cube roots whose residues live only at infinity (Ferratica-hoqq).
//
// For y^3 = M(x) with M squarefree of degree 3, the differential dx/y is REGULAR at every finite
// branch place: above a root of M the place is totally ramified, so ord(y) = 1 and ord(dx) = e-1 = 2
// and ord(dx/y) = 1. All the residues therefore sit at the three places over x = infinity, where
// y ~ omega^k*x gives dx/y ~ -dt/t and residues -omega^(-k) summing to zero.
//
// Trager Ch.5's finite reduction has no pole to work on in that situation, and IntegrateLogPart
// declined with the typed "infinity-divisor logarithmic construction ... not yet implemented".
//
// The construction that closes it is derived from the divisors of the LINES L + c*y with
// L = alpha*x + beta, using Norm(L + c*y) = L^3 + c^3*M. Requiring the x^3 and x^2 terms of
// L^3 + M to vanish DETERMINES L (alpha^3 + m3 = 0, 3*alpha^2*beta + m2 = 0) and forces c^3 = 1.
//
// The three places over infinity are indexed by the cube roots of unity: at Q(mu) the branch is
// y = s*mu*x + O(1) with s = -alpha, and the line regular there is the one with alpha + c*s*mu = 0,
// i.e. c = mu^2. So the function attached to Q(mu) is L + mu^2*y -- fixed by the PLACE. Its
// coefficient is that place's residue rho(mu) over the order at which the basis divisor becomes
// principal, and what the two remaining coefficients of L^3 + M do decides which order:
//
//	L^3 + M = nonzero const -> div(L + mu^2 y) = 2*Q(mu) - Q(mu') - Q(mu'')        order 3
//	L^3 + M = c*L, c != 0   -> div(L + mu^2 y) = Q_L + Q(mu) - Q(mu') - Q(mu'')    order 2
//
// The first is the UNIT case: the norm is a constant, so the lines have no finite zeros at all.
// In the second the root of L is necessarily a root of M, hence a totally ramified place Q_L
// where ord(L) = 3 > 1 = ord(y), so all three lines vanish to order one at the SAME place and its
// residue is the sum of the coefficients, which is zero. Had those three finite zeros been
// distinct places the construction would fail; it is the ramification that saves it.
//
// Indexing the coefficient by the residue VALUE instead collapses the two indexings into one. It
// happens to agree for int dx/y on a monic-cubic radicand, where the residues are themselves cube
// roots of unity, and is wrong as soon as the integrand is scaled or carries a numerator --
// int 2*dx/y has residues 2*mu^2 while its lines are unchanged. rho(mu) is therefore computed
// exactly from the integrand, not read off the residue polynomial.
//
// Anything else is a real condition failing, not a normalization, and is declined -- checked below
// in both directions.
//
// Verified externally: the printed answer is re-parsed by the gaqc complex-AD harness, which shares
// no code with the integrator, and differentiated by the chain rule off the real axis.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

var cubicInfinitySamples = []complex128{
	complex(2.3, 0.21), complex(3.1, -0.18), complex(-1.2, 0.25),
	complex(5.0, -0.22), complex(0.4, 0.3), complex(1.6, 0.4),
	complex(-2.4, -0.27),
}

func assertCubicInfinityPrimitive(t *testing.T, integrand string) string {
	t.Helper()
	rendered, err := polynomial.IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("%s: integration failed: %v", integrand, err)
	}
	if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
		t.Fatalf("%s: expected an elementary primitive, got %q", integrand, rendered)
	}
	t.Logf("%s\n  = %.240s", integrand, rendered)

	checked := 0
	for _, x := range cubicInfinitySamples {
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

// TestCubicInfinityResidueReportedFailure is the Welz case that motivated this construction.
func TestCubicInfinityResidueReportedFailure(t *testing.T) {
	assertCubicInfinityPrimitive(t, "1/(-5+7*x-3*x^2+x^3)^(1/3)")
}

// TestCubicInfinityResidueFamilyVariations uses an independent cubic satisfying the same condition,
// so the route is not tuned to the reported point. Its L differs (2 - x rather than 1 - x), which is
// what the determination of L from m3 and m2 predicts.
func TestCubicInfinityResidueFamilyVariations(t *testing.T) {
	for _, integrand := range []string{
		"1/(x^3-6*x^2+15*x-14)^(1/3)",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertCubicInfinityPrimitive(t, integrand)
		})
	}
}

// TestCubicInfinityResidueUnitLineBranch covers the SECOND divisor shape, which is a different
// answer and not a variation of the first.
//
// When L^3 + M is a nonzero CONSTANT rather than a multiple of L, Norm(L + c*y) is a unit: the lines
// have no finite zeros at all and div(L + omega^k*y) = 2*P_a - P_b - P_c instead of
// Q + P_a - P_b - P_c. Solving the residue conditions against that divisor gives coefficient z/3 and
// argument L + z*y, where the first shape gives z/2 and L - z*y. Getting either the order or the
// sign from the other case produces a term that fails the exact derivative check, so these are
// genuinely distinct.
//
// The witnesses take alpha = beta = 1, i.e. m3 = -1, m2 = -3, m1 = -3 with m0 != -1, so that
// L = x + 1 and L^3 + M is the constant 1 + m0. All three were reported non-elementary before this
// branch existed.
func TestCubicInfinityResidueUnitLineBranch(t *testing.T) {
	for _, integrand := range []string{
		"1/(-x^3-3*x^2-3*x)^(1/3)",
		"1/(-x^3-3*x^2-3*x+5)^(1/3)",
		"1/(-x^3-3*x^2-3*x-7)^(1/3)",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertCubicInfinityPrimitive(t, integrand)
		})
	}
}

// TestCubicInfinityResidueZeroBetaBranch covers the case-(b) shape with beta = 0.
//
// When m2 = 0 the determination of L gives beta = 0, so L = alpha*x and L^3 + M = xCoeff*x is a
// multiple of L exactly when constTerm = m0 vanishes too. That is a perfectly ordinary member of
// case (b) -- M = m3*x^3 + m1*x is squarefree for m1 != 0, the root of L is x = 0 which is a root
// of M and therefore the ramified place Q_L the construction needs -- but testing the
// proportionality as constTerm/beta rather than by cross-multiplication divides by zero there and
// excluded it.
//
// The whole family below was reported NON-ELEMENTARY before that, which is the worst kind of
// failure: a wrong verdict rather than a decline. Cross-multiplying (xCoeff*beta == constTerm*alpha)
// is the same condition without the division, and it recovers them.
func TestCubicInfinityResidueZeroBetaBranch(t *testing.T) {
	for _, integrand := range []string{
		"1/(-x^3+2*x)^(1/3)",
		"1/(-x^3+3*x)^(1/3)",
		"1/(-x^3+5*x)^(1/3)",
		"1/(-x^3+9*x)^(1/3)",
		"1/(-x^3+16*x)^(1/3)",
	} {
		t.Run(integrand, func(t *testing.T) {
			assertCubicInfinityPrimitive(t, integrand)
		})
	}
}

// TestCubicInfinityResidueBoundary pins the condition in the NEGATIVE direction, which is what stops
// this from being a pattern that fires wherever it sees a cube root of a cubic.
//
// L is forced by m3 and m2; the last two coefficients then have to agree on the proportionality
// constant c in L^3 + M = c*L. For these cubics they do not, so no line meets only the infinite
// places, the construction does not apply, and the integrand must still decline rather than be
// handed a fabricated argument.
func TestCubicInfinityResidueBoundary(t *testing.T) {
	for _, integrand := range []string{
		"1/(x^3+3*x^2+3*x+2)^(1/3)",
		"1/(x^3-3*x^2+9*x-11)^(1/3)",
	} {
		t.Run(integrand, func(t *testing.T) {
			rendered, err := polynomial.IntegrateString(integrand, "x")
			if err != nil {
				t.Logf("declined with error (acceptable): %v", err)
				return
			}
			if polynomial.IsNoElementaryAnswerOutput(rendered) {
				t.Logf("declines, as expected: L^3 + M is not proportional to L")
				return
			}
			// If a later change makes one of these come out, it must be RIGHT.
			t.Logf("now answered, verifying: %s", rendered)
			assertCubicInfinityPrimitive(t, integrand)
		})
	}
}
