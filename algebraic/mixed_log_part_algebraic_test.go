package algebraic

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests of the mixed-case log part with algebraic residues (mixed_log_part_algebraic.go,
// Ferratica-klnpt).
//
// THE ELEMENTARY FAMILY. On y² = x² + u, with u in Q(x, θ), put t = y²/x². Then
//
//	d/dx Σ_{P(c)=0} c·log(y − c·x)
//
// has the residues c at the places where y = c·x, so its residue polynomial is P(z) up to the
// factors of the places at infinity. For an even P(z) = Q(z²) the sum is Σ_{Q(s)=0} √s·log((y −
// √s·x)/(y + √s·x)) and the integrand is (x·u' − 2u)/(x²·y)·(t·Q'(t)/Q(t) − deg Q).
//
// THE NON-ELEMENTARY CONTROLS all use one construction and one argument, which does not use the
// code's point counts. Take a monic m(θ) in Z[θ] of degree 2 or 3 and q(θ) in Z[θ], and
//
//	y² = g(θ) = θ³ + (lower terms) with g ≡ x²·q(θ) modulo m(θ),   f = y/(x²·m(θ)) (θ = log x).
//
// At a root a of m the curve has the two points P± = (a, ±c·x) with c² = q(a), and f has the
// constant residues ±c/m'(a) there (dθ = dx/x) and no others. So the residue divisor of the root
// c/m'(a) is X = P₊ − P₋. Since div(θ − a) = P₊ + P₋ − 2·O, X ~ 2·(P₊ − O): X is a torsion divisor
// iff the point P₊ of the elliptic curve y² = g(θ) over K(x), K = Q(c), is a torsion point.
//
// P₊ is not a torsion point:
//
//	(1) Specialize x to a prime q with g squarefree modulo q and q − 1 > [K:Q]. The fibre
//	    E_q: y² = g(θ)|_{x=q} is an elliptic curve over K, and specialization E(K(x)) → E_q(K) is a
//	    homomorphism (Silverman, AEC 2nd ed., Prop. VII.2.1, p.188, for the valuation ord_{x−q},
//	    whose residue field is K). So it is enough that P = (a, c·q) is not torsion on E_q.
//	(2) Let 𝔮 be a prime of K over q. E_q has integral coefficients and g|_{x=q} ≡ g|_{x=0}
//	    modulo q is squarefree, so the model is minimal with good reduction at 𝔮. P reduces to
//	    (ā, 0), a point of order 2, so [2]P lies in the kernel of reduction E_1(K_𝔮), and
//	    [2]P ≠ O because y(P) = c·q ≠ 0.
//	(3) E_1(K_𝔮) is the formal group Ê(𝔐) (Prop. VII.2.2, p.191), which has no torsion: none of
//	    order prime to q (Prop. IV.3.2(b)), and a point of order q^n has v(x) ≤ v(q)/(q^n −
//	    q^(n−1)) ≤ e/(q − 1) < 1 (Thm IV.6.1, p.129), while v(x) ≥ 1 on 𝔐. Here e ≤ [K:Q] < q − 1.
//
// So [2]P, hence P, hence P₊, has infinite order and no multiple of X is principal. Each control
// below names m, q(θ), K and q. (Checked numerically as well: the norm of x([2]P) has q^(2[K:Q])
// in its denominator in each case.) In TestMixedAlgebraicResidueNonElementaryControls the residues
// ±c/m'(a) are Q-independent of the others: that is what makes X one of the divisors D_i of
// Prop. 2.13. TestMixedAlgebraicResidueDependentControls has the dependent ones.

// TestMixedAlgebraicResidueTargets: the four integrands of docs/klnpt_residue_gap_prompt.md. The
// first two have the residues ±√(1 ± √2) (z⁴ − 2z² − 1) on a genus-0 curve; the last two the
// roots of (z³ − z − 1)(z³ − z + 1).
func TestMixedAlgebraicResidueTargets(t *testing.T) {
	for _, expr := range []string{
		"(1-2*log(x))*(4*x^2+2*log(x))/((log(x)^2-2*x^4)*sqrt(x^2+log(x)))",
		"(x-2)*exp(x)*(4*x^2+2*exp(x))/((exp(2*x)-2*x^4)*sqrt(x^2+exp(x)))",
		"(1-2*log(x))/(x^2*sqrt(x^2+log(x)))*(((x^2+log(x))/x^2)*((3*((x^2+log(x))/x^2)^2-4*((x^2+log(x))/x^2)+1))/((((x^2+log(x))/x^2)^3-2*((x^2+log(x))/x^2)^2+((x^2+log(x))/x^2)-1))-3)",
		"(x-2)*exp(x)/(x^2*sqrt(x^2+exp(x)))*(((x^2+exp(x))/x^2)*((3*((x^2+exp(x))/x^2)^2-4*((x^2+exp(x))/x^2)+1))/((((x^2+exp(x))/x^2)^3-2*((x^2+exp(x))/x^2)^2+((x^2+exp(x))/x^2)-1))-3)",
	} {
		t.Run(expr, func(t *testing.T) { marExpectElementary(t, expr) })
	}
}

// marExpectElementary integrates expr and requires an exactly verified elementary answer with a
// logarithm in it.
func marExpectElementary(t *testing.T, expr string) *polynomial.IntegrationOutcome {
	t.Helper()
	o := mlcIntegrate(t, expr)
	if o.Semantics != polynomial.IntegrationSemanticProvedElementary || o.ExactResult == nil || !o.ExactResult.IsElementary {
		t.Fatalf("semantics %v status %v, want proved_elementary", o.Semantics, o.Status)
	}
	if !strings.Contains(o.Formatted, "log(") {
		t.Fatalf("answer %q has no logarithm", o.Formatted)
	}
	return o
}

// TestMixedAlgebraicResidueVariations: the family beyond the four targets.
func TestMixedAlgebraicResidueVariations(t *testing.T) {
	cases := []struct {
		name, expr string
		slow       bool // BL_SLOW_TESTS=1 only: the same mathematics, more wall time
	}{
		// Q-DEPENDENT roots of one factor: z⁴ − 2 (c, ic) and z⁶ − 2 (the roots c·ω^k have
		// c + c·ω² + c·ω⁴ = 0). Each δ(c) − δ(−c) is principal here, so the sum over the factor is
		// the answer whether or not the roots are independent.
		{"z^4 - 2", "(1-2*log(x))/(x^2*sqrt(x^2+log(x)))*4/(((x^2+log(x))/x^2)^2-2)", false},
		{"z^6 - 2", "(1-2*log(x))/(x^2*sqrt(x^2+log(x)))*6/(((x^2+log(x))/x^2)^3-2)", false},
		// Higher-degree and non-monic u, and a tower log(log(x)).
		{"u = log(x)^2 + 1", "(2*log(x)-2*log(x)^2-2)/(x^2*sqrt(x^2+log(x)^2+1))*(2*((x^2+log(x)^2+1)/x^2)+2)/(((x^2+log(x)^2+1)/x^2)^2-2*((x^2+log(x)^2+1)/x^2)-1)", false},
		{"u = 3*log(x)", "(3-6*log(x))/(x^2*sqrt(x^2+3*log(x)))*(2*((x^2+3*log(x))/x^2)+2)/(((x^2+3*log(x))/x^2)^2-2*((x^2+3*log(x))/x^2)-1)", false},
		{"u = exp(2x) + 1", "(2*x*exp(2*x)-2*exp(2*x)-2)/(x^2*sqrt(x^2+exp(2*x)+1))*(2*((x^2+exp(2*x)+1)/x^2)+2)/(((x^2+exp(2*x)+1)/x^2)^2-2*((x^2+exp(2*x)+1)/x^2)-1)", false},
		{"u = log(log(x))", "(1/log(x)-2*log(log(x)))/(x^2*sqrt(x^2+log(log(x))))*(2*((x^2+log(log(x)))/x^2)+2)/(((x^2+log(log(x)))/x^2)^2-2*((x^2+log(log(x)))/x^2)-1)", false},
		// Genus 1 (u = log(x)³): the paired divisor is principal, found by the torsion test over
		// Q[z]/(z⁴ − 2z² − 1).
		{"genus 1, z^4 - 2z^2 - 1", "(3*log(x)^2-2*log(x)^3)/(x^2*sqrt(x^2+log(x)^3))*(2*((x^2+log(x)^3)/x^2)+2)/(((x^2+log(x)^3)/x^2)^2-2*((x^2+log(x)^3)/x^2)-1)", false},
		// UNPAIRED residues: −c is not a residue, so the divisor is anchored at the places over
		// θ = ∞ (d/dx Σ c·log(y − c·x) for z³ − z − 1, z⁴ + z − 1 and z⁵ − z − 1).
		{"unpaired z^3 - z - 1, log", "(x*(4*x^2*log(x) - 2*x^2 + 6*log(x)^2 - 3*log(x))/(2*(x^6 - x^2*log(x)^2 - log(x)^3))) + ((3*x^4*(1 - 2*log(x)) - 2*(x^2 + log(x))*(2*log(x) - 1)*log(x))/(2*(-x^6 + x^2*log(x)^2 + log(x)^3)))/sqrt(x^2 + log(x))", false},
		{"unpaired z^3 - z - 1, exp", "(x*(-2*x^3 + 4*x^2 - 3*x*exp(x) + 6*exp(x))*exp(x)/(2*(x^6 - x^2*exp(2*x) - exp(3*x)))) + ((-3*x^5 + 6*x^4 - 2*x^3*exp(x) + 4*x^2*exp(x) - 2*x*exp(2*x) + 4*exp(2*x))*exp(x)/(2*(x^6 - x^2*exp(2*x) - exp(3*x))))/sqrt(x^2 + exp(x))", false},
		{"unpaired z^4 + z - 1", "(x*(-8*x^4*log(x) + 4*x^4 - 12*x^2*log(x)^2 + 6*x^2*log(x) - 6*log(x)^3 + 3*log(x)^2)/(2*(x^8 + x^6*log(x) - 4*x^4*log(x)^2 - 4*x^2*log(x)^3 - log(x)^4))) + (x^2*(6*x^4*log(x) - 3*x^4 + 22*x^2*log(x)^2 - 11*x^2*log(x) + 8*log(x)^3 - 4*log(x)^2)/(2*(x^8 + x^6*log(x) - 4*x^4*log(x)^2 - 4*x^2*log(x)^3 - log(x)^4)))/sqrt(x^2 + log(x))", true},
		{"unpaired z^3 - z - 1, genus 1", "(x*(4*x^2*log(x) - 6*x^2 + 6*log(x)^4 - 9*log(x)^3)*log(x)^2/(2*(x^6 - x^2*log(x)^6 - log(x)^9))) + ((3*x^4*(3 - 2*log(x)) - 2*(x^2 + log(x)^3)*(2*log(x) - 3)*log(x)^3)*log(x)^2/(2*(-x^6 + x^2*log(x)^6 + log(x)^9)))/sqrt(x^2 + log(x)^3)", true},
		{"unpaired z^5 - z - 1", "(x^3*(8*x^4*log(x) - 4*x^4 + 20*x^2*log(x)^2 - 10*x^2*log(x) + 10*log(x)^3 - 5*log(x)^2)/(2*(x^10 - 4*x^6*log(x)^2 - 8*x^4*log(x)^3 - 5*x^2*log(x)^4 - log(x)^5))) + (x^2*(10*x^6*log(x) - 5*x^6 + 16*x^4*log(x)^2 - 8*x^4*log(x) + 24*x^2*log(x)^3 - 12*x^2*log(x)^2 + 8*log(x)^4 - 4*log(x)^3)/(2*(x^10 - 4*x^6*log(x)^2 - 8*x^4*log(x)^3 - 5*x^2*log(x)^4 - log(x)^5)))/sqrt(x^2 + log(x))", true},
	}
	slowTests := os.Getenv("BL_SLOW_TESTS") == "1"
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if tc.slow && !slowTests {
				t.Skip("set BL_SLOW_TESTS=1")
			}
			marExpectElementary(t, tc.expr)
		})
	}
}

// TestMixedAlgebraicResidueRootSumShape: the log part of the first target at the driver, as one
// term summed over the roots of the residue polynomial: coefficient z/2, the roots of
// z⁴ − 2z² − 1, and an argument in Q(z)(x, θ, y) with no radical of a constant in it.
func TestMixedAlgebraicResidueRootSumShape(t *testing.T) {
	field := mirLogField(t)
	D := field.DerivOp
	x, th := sfVar("x"), sfVar("t1")
	x2 := x.Mul(x)
	ext := mirRadical(x2.Add(th), 2)
	// f = (1 − 2θ)(4x² + 2θ)/((θ² − 2x⁴)·y), written on the basis {1, y} with 1/y = y/(x² + θ).
	num := sfConst(1, 1).Sub(sfConst(2, 1).Mul(th)).Mul(sfConst(4, 1).Mul(x2).Add(sfConst(2, 1).Mul(th)))
	den := th.Mul(th).Sub(sfConst(2, 1).Mul(x2).Mul(x2)).Mul(x2.Add(th))
	f := mirElem(ext, nil, num.Div(den))
	basis := mirBasis(ext)
	res, ok := mixedLogCaseOutcome(f, basis, D, field)
	if !ok || res == nil {
		t.Fatalf("the driver declined")
	}
	if !res.IsElementary || !res.VerifiedExactly {
		t.Fatalf("elementary=%v verified=%v, want an exactly verified elementary result", res.IsElementary, res.VerifiedExactly)
	}
	if !verifyIntegrationResultExactly(f, res, basis, D, field) {
		t.Fatalf("the result does not differentiate back to f")
	}
	if len(res.LogTerms) != 1 {
		t.Fatalf("%d log terms, want one sum over the roots", len(res.LogTerms))
	}
	term := res.LogTerms[0]
	if term.CoeffPoly == nil || term.CoeffPoly.Degree() != 4 || term.AlgArgument == nil || term.Coeff != nil {
		t.Fatalf("term %+v is not a sum over the roots of a quartic", term)
	}
	want := hzToPOF(hzPoly{big.NewRat(-1, 1), new(big.Rat), big.NewRat(-2, 1), new(big.Rat), big.NewRat(1, 1)}, term.CoeffPoly.Var)
	if !term.CoeffPoly.Sub(want.Mul(polynomial.NewPolyOverFieldConst(term.CoeffPoly.LeadingCoeff()))).IsZero() {
		t.Fatalf("roots of %v, want those of z^4 - 2z^2 - 1", term.CoeffPoly)
	}
}

// TestMixedAlgebraicResidueNonElementaryControls: see the head of this file for the construction
// and the argument. In each case g ≡ x²·q(θ) mod m, and g|_{x=0} is squarefree modulo the prime
// named (its discriminant is given).
func TestMixedAlgebraicResidueNonElementaryControls(t *testing.T) {
	cases := []struct {
		name, expr, mixedCase, equation, prop string
	}{
		// m = θ² − 2, q = θ + 2: c² = a + 2, K = Q(c) of degree 4 (c⁴ − 4c² + 2). q = 7:
		// disc(θ³ − 2θ) = 32.
		{"m = θ^2 - 2, q = θ + 2", "sqrt(log(x)^3-2*log(x)+x^2*(log(x)+2))/(x^2*(log(x)^2-2))", "logarithmic", "(E₂)", "2.13"},
		// m = θ² − 3, q = θ + 3: K = Q(c), c⁴ − 6c² + 6. q = 7: disc(θ³ − 3θ) = 108.
		{"m = θ^2 - 3, q = θ + 3", "sqrt(log(x)^3-3*log(x)+x^2*(log(x)+3))/(x^2*(log(x)^2-3))", "logarithmic", "(E₂)", "2.13"},
		// m = θ³ − θ − 1, q = θ + 2: K = Q(c) of degree 6. q = 11: disc(θ³ − θ − 1) = −23.
		{"m = θ^3 - θ - 1, q = θ + 2", "sqrt(log(x)^3-log(x)-1+x^2*(log(x)+2))/(x^2*(log(x)^3-log(x)-1))", "logarithmic", "(E₂)", "2.13"},
		// θ = exp(x), f = y/(x·m(θ)): f dx = y/(x·θ·m(θ)) dθ, with the residues ±c/(a·m'(a)) at
		// the roots of m and the rational ones ±1/2·… at θ = 0, where g(0) = x²·q(0) = x² is a
		// square. m = θ² − 2, q = θ + 1: K = Q(c), c⁴ − 2c² − 1. q = 7. The exponential case's
		// statement is Prop. 2.24.
		{"exp: m = θ^2 - 2, q = θ + 1", "sqrt(exp(3*x)-2*exp(x)+x^2*(exp(x)+1))/(x*(exp(2*x)-2))", "exponential", "(E₄)", "2.24"},
		// The same with q = θ + 2, the curve of the first control: K = Q(c), c⁴ − 4c² + 2, q = 7.
		// Here g(0) = 2x² is NOT a square, so the two special places over θ = 0 carry ∓1/√2
		// (mixed_outer_places.go). √2 = c² − 2 lies in K, but c is not in the Q-span of 1, √2 and
		// its conjugate c³ − 3c, so ±c/4 is still Q-independent of the other residues. Until the
		// outer places were handled this integrand was a pinned decline.
		{"exp: m = θ^2 - 2, q = θ + 2, irrational special residue", "sqrt(exp(3*x)-2*exp(x)+x^2*(exp(x)+2))/(x*(exp(2*x)-2))", "exponential", "(E₄)", "2.24"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary || o.ExactResult == nil {
				t.Fatalf("semantics %v, want proved_non_elementary", o.Semantics)
			}
			reason := o.ExactResult.NonElementaryReason
			for _, want := range []string{tc.mixedCase + " mixed case", "log part", "no positive multiple of it is principal",
				"Trager Thm 6.4", "residue degree one", "is not a Q-combination of the other residues", tc.equation + " has no solution", "Props 2.6 and " + tc.prop} {
				if !strings.Contains(reason, want) {
					t.Fatalf("reason %q lacks %q", reason, want)
				}
			}
			// The mark is the LOGARITHMIC mixed case's (polynomial/integrate.go).
			if tc.mixedCase == "logarithmic" && !o.ExactResult.NonElementaryByMixedLogCase {
				t.Fatalf("the proof is not marked as the mixed case's")
			}
		})
	}
}

// TestMixedAlgebraicResidueDependentControls: non-elementary integrands whose residues are
// Q-DEPENDENT, so that no single X(c) is a D_i of Prop 2.13 and the proof comes from the divisor
// of a linear form (mixed_log_part_trace.go).
//
// The curve is y² = g(θ) = m(θ) + x²·l(θ)², m a monic cubic and l of degree ≤ 1, and
// f = y/(x²·m(θ)). At a root a of m the places are P±(a) = (a, ±x·l(a)) with the residues
// ±l(a)/m'(a), which sum to 0 over the three roots (Σ a^k/m'(a) = 0 for k ≤ 1). The three points
// P₊(a_k) are the intersection of the curve with the LINE y = x·l(θ), so P₊(a₁) + P₊(a₂) +
// P₊(a₃) = O in the group of the curve (Silverman Prop. III.2.2(a), p.51), and
// X_k = P₊(a_k) − P₋(a_k) ~ 2·(P₊(a_k) − O). A Q-basis of the residues is {ρ₁, ρ₂}, with
// D₁ = X₁ − X₃ and D₂ = X₂ − X₃. If both had a principal multiple, so would
// 2·D₁ − D₂ = 2X₁ − X₂ − X₃ ~ 6·(P₊(a₁) − O). But
// P₊(a₁) is not a torsion point, by the argument at the head of this file with K = Q(a₁) of
// degree 3 and q = 7: it reduces to the point (a₁, 0) of order 2, m is squarefree modulo 7, and
// 7 − 1 > 3. So ∫f is not elementary.
//
// The cases with a second term add the derivative of log m(θ), which is elementary: the sum is
// elementary iff f is. The residues become 1 ± l(a)/m'(a), and the negative of a residue is no
// longer one (the anchored branch of the orbit test).
func TestMixedAlgebraicResidueDependentControls(t *testing.T) {
	cases := []struct {
		name, expr, mixedCase, equation, extra string
	}{
		// m = θ³ − 2, l = θ: disc(m) = −108 = −2²·3³.
		{"m = θ^3 - 2, l = θ", "sqrt(log(x)^3-2+x^2*log(x)^2)/(x^2*(log(x)^3-2))", "logarithmic", "(E₂)", ""},
		// l = θ + 1.
		{"m = θ^3 - 2, l = θ + 1", "sqrt(log(x)^3-2+x^2*(log(x)+1)^2)/(x^2*(log(x)^3-2))", "logarithmic", "(E₂)", ""},
		// m = θ³ − 3: disc(m) = −243 = −3⁵. At x = 2 the curve y² = θ³ + 4θ² − 3 has the point
		// (−1, 0) of order 2, so every Jacobian order there is even and the bound needs a second
		// specialization (refineJacobianBoundAcross).
		{"m = θ^3 - 3, l = θ", "sqrt(log(x)^3-3+x^2*log(x)^2)/(x^2*(log(x)^3-3))", "logarithmic", "(E₂)",
			"at map[x:2/1] the Jacobian orders 10 mod 11 and 16 mod 17, 20 mod 23, 32 mod 29, 36 mod 41, 48 mod 47; at map[x:3/1] 8 mod 11 and 10 mod 17, 27 mod 23 force any torsion order to divide 1"},
		// f + D log(θ³ − 2).
		{"m = θ^3 - 2, l = θ, unpaired", "sqrt(log(x)^3-2+x^2*log(x)^2)/(x^2*(log(x)^3-2))+3*log(x)^2/(x*(log(x)^3-2))", "logarithmic", "(E₂)", ""},
		// The first control of TestMixedAlgebraicResidueNonElementaryControls plus D log(θ² − 2):
		// the residues are 1 ± c over a quartic field, dependent through the rational residue at
		// infinity (their sum is 4), and no negative of one is a residue.
		{"m = θ^2 - 2, q = θ + 2, unpaired", "sqrt(log(x)^3-2*log(x)+x^2*(log(x)+2))/(x^2*(log(x)^2-2))+2*log(x)/(x*(log(x)^2-2))", "logarithmic", "(E₂)", ""},
		// θ = exp(x), f = y/(x·m(θ)): f dx = y/(x·θ·m(θ)) dθ has the residues ±l(a)/(a·m'(a)) =
		// ±1/m'(a) at the same points of the same curve, and they sum to 0. The residues at the
		// special places are rational (the stage checks that before the orbit test runs), so
		// the forms vanish on them. The statement used is Prop. 2.24.
		{"exp: m = θ^3 - 2, l = θ", "sqrt(exp(3*x)-2+x^2*exp(2*x))/(x*(exp(3*x)-2))", "exponential", "(E₄)", ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary || o.ExactResult == nil {
				t.Fatalf("semantics %v, want proved_non_elementary", o.Semantics)
			}
			reason := o.ExactResult.NonElementaryReason
			for _, want := range []string{tc.mixedCase + " mixed case", "log part", "λ = μ ∘ Tr_{L/E}/[L:E]", "μ(1) = 0", "is a Q-linear form on the residues that vanishes on Q",
				"no positive multiple of it is principal", "Trager Thm 6.4", "residue degree one", "If " + tc.equation + " had a solution", "Lang, Algebra, VI §5 Thm 5.1", tc.extra} {
				if !strings.Contains(reason, want) {
					t.Fatalf("reason %q lacks %q", reason, want)
				}
			}
		})
	}
}

// marCubicSibling returns the curve y² = θ³ − θ + 1 over Q(x)(θ), θ = log x, and
// f(w) = 6·Dw/(w³ − 2) = D Σ_{a³=2} a·log(w − a) for w = (1 + s·y)/θ, s = ±1.
//
// div(w − a) = δ(a) − S − ∞ with S = (0, s) the finite pole of w and δ(a) of degree 2, so the
// residues of f(w) are rational multiples of the three a, at the places of δ(a), and no −a:
// they are Q-dependent (Σ a = 0), and the anchored divisor δ(a) − 2·∞ ~ S − ∞ is no multiple of
// a principal divisor unless S is a torsion point. But ∫f(w) IS elementary.
//
// The curve has constant coefficients on purpose. With x² in place of 1 the same construction
// has coefficients of degree near 100 in x, one cut over Q(a)(x)[θ] takes half a minute, and the
// work limit ends the orbit before the divisor is built (scope item 5 of
// mixed_log_part_algebraic.go).
func marCubicSibling(t *testing.T) (*polynomial.DifferentialField, *AlgebraicExtension, func(sign int64) *AlgebraicFunction) {
	t.Helper()
	field := mirLogField(t)
	x, th := sfConst(1, 1), sfVar("t1")
	ext := mirRadical(th.Mul(th).Mul(th).Sub(th).Add(x.Mul(x)), 2)
	f := func(sign int64) *AlgebraicFunction {
		w := mirElem(ext, x.Div(th), sfConst(sign, 1).Div(th))
		dw, err := w.Deriv(field.DerivOp)
		if err != nil {
			t.Fatalf("Dw: %v", err)
		}
		inv, err := w.Mul(w).Mul(w).Add(mirElem(ext, sfConst(-2, 1))).Inv()
		if err != nil {
			t.Fatalf("1/(w^3 - 2): %v", err)
		}
		return dw.Mul(inv).Scale(sfConst(6, 1))
	}
	return field, ext, f
}

// TestMixedTraceElementarySiblings: the elementary integrands that sit beside the dependent
// controls. Their one-root divisors have no principal multiple, their trace divisors are
// principal, and nothing may be proved. Two shapes: f(w) alone (no residue is the negative of
// another), and f(w) − f(w̄) with w̄ the conjugate of w under y → −y (the residues ±a, and
// X(a) = δ(a) − δ̄(a) ~ S − S̄ ~ 2·(S − ∞)).
//
// The test first checks the divisor itself: 2δ(a₁) − δ(a₂) − δ(a₃) = div((w − a₁)²/((w − a₂)(w −
// a₃))) must be found principal, with the places of a₂ and a₃ cut out together by the quadratic
// factor of R over Q(a₁). A wrong sheet or a wrong multiplicity in cutPoly would give a divisor
// that is not principal, and then a false proof.
func TestMixedTraceElementarySiblings(t *testing.T) {
	field, ext, sibling := marCubicSibling(t)
	D := field.DerivOp
	basis := mirBasis(ext)
	minus := func(a, b *AlgebraicFunction) *AlgebraicFunction { return a.Add(b.Scale(sfConst(-1, 1))) }
	cases := []struct {
		name string
		f    *AlgebraicFunction
	}{
		{"no negative residue", sibling(1)},
		{"paired residues", minus(sibling(1), sibling(-1))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			T, why := mixedPoleDenominator(tc.f, ext.BaseVar)
			if T == nil {
				t.Fatalf("pole denominator: %s", why)
			}
			in, why := newMixedResultantInput(tc.f, T, D, field)
			if in == nil {
				t.Fatalf("resultant input: %s", why)
			}
			R, why := in.residuePolynomial()
			if R == nil {
				t.Fatalf("R(z): %s", why)
			}
			factors, why := mixedResidueFactorization(R)
			if why != "" {
				t.Fatalf("factors of R: %s", why)
			}
			data, why := newMixedPlaceData(in)
			if why != "" {
				t.Fatalf("place data: %s", why)
			}
			var cubic hzPoly
			for _, fac := range factors {
				if hzDeg(fac.P) == 3 && cubic == nil {
					cubic = fac.P
				} else if hzDeg(fac.P) > 1 && hzDeg(fac.P) != 3 {
					t.Fatalf("a factor of R of degree %d", hzDeg(fac.P))
				}
			}
			if cubic == nil {
				t.Fatalf("R = %v has no cubic factor", R)
			}
			F, err := newMxField(hzToPOF(cubic, "zz"))
			if err != nil {
				t.Fatalf("newMxField: %v", err)
			}
			e := &mixedOrbitEngine{data: data, factors: factors}
			var tor *MixedTorsionResult
			if err := mxFieldGuard(func() error {
				pieces, ok := e.tracePieces(F)
				if !ok {
					return fmt.Errorf("tracePieces declined")
				}
				// Every root sum is a rational multiple of z: one form, 2·δ(z) − δ_G (and its
				// mirror image when −z is a residue).
				forms := traceForms(pieces, F.degree())
				if len(forms) != 1 || forms[0].coeffs[0].Cmp(big.NewInt(2)) != 0 || forms[0].coeffs[1].Cmp(big.NewInt(-1)) != 0 {
					return fmt.Errorf("forms %+v, want the one with 2·δ(z) − δ_G", forms)
				}
				divisor := e.traceDivisor(pieces, forms[0].coeffs)
				if len(divisor) == 0 {
					return fmt.Errorf("the form gives no divisor")
				}
				curve, err := newMixedRadicalCurveOver(F, in.n, ext.MinimalPoly.Const.Neg(), ext.BaseVar, ext.ExtVar)
				if err != nil {
					return err
				}
				tor, err = curve.DecideTorsion(divisor)
				return err
			}); err != nil {
				t.Fatal(err)
			}
			if tor == nil || tor.Status != MixedTorsionFinite || tor.Order != 1 {
				t.Fatalf("the trace divisor: %+v, want principal", tor)
			}
			res, ok := mixedLogCaseOutcome(tc.f, basis, D, field)
			if ok && res != nil && !res.IsElementary {
				t.Fatalf("an elementary integrand was proved non-elementary: %+v", res.Certificate)
			}
			if ok && res != nil && !verifyIntegrationResultExactly(tc.f, res, basis, D, field) {
				t.Fatalf("the result does not differentiate back to f")
			}
			t.Logf("driver decided: %v", ok && res != nil)
		})
	}
}

// TestMixedTraceForms: the forms are the rows of the reduced row echelon form, as primitive
// integer vectors, and μ is carried along.
func TestMixedTraceForms(t *testing.T) {
	piece := func(count int, coords ...int64) mixedTracePiece {
		p := mixedTracePiece{cut: &mixedResidueCut{count: count}}
		for i := 0; i < len(coords); i += 2 {
			p.coords = append(p.coords, big.NewRat(coords[i], coords[i+1]))
		}
		return p
	}
	show := func(forms []mixedTraceForm) string {
		var parts []string
		for _, f := range forms {
			var mu []string
			for _, v := range f.mu {
				mu = append(mu, v.RatString())
			}
			parts = append(parts, fmt.Sprintf("%v by μ = (%s)", f.coeffs, strings.Join(mu, ", ")))
		}
		return strings.Join(parts, "; ")
	}
	// A cubic with root sum 0 over E = Q(z): w − z and a quadratic with root sum −z.
	cubic := []mixedTracePiece{piece(1, 0, 1, 1, 1, 0, 1), piece(2, 0, 1, -1, 2, 0, 1)}
	if got, want := show(traceForms(cubic, 3)), "[2 -1] by μ = (2, 0)"; got != want {
		t.Errorf("cubic: %s, want %s", got, want)
	}
	// Four roots z, 2 − z, 3 − 3z² + z³ and −1 + 3z² − z³ of a quartic that splits over E: the
	// coordinates of z² and z³ give the same divisor, and the reduced rows are the two
	// differences, not 3·(δ₃ − δ₄).
	quartic := []mixedTracePiece{piece(1, 0, 1, 1, 1, 0, 1, 0, 1), piece(1, 2, 1, -1, 1, 0, 1, 0, 1),
		piece(1, 3, 1, 0, 1, -3, 1, 1, 1), piece(1, -1, 1, 0, 1, 3, 1, -1, 1)}
	if got, want := show(traceForms(quartic, 4)), "[1 -1 0 0] by μ = (1, 0, 0); [0 0 1 -1] by μ = (0, -1/3, 0)"; got != want {
		t.Errorf("quartic: %s, want %s", got, want)
	}
	// Root sums in Q: no form.
	if forms := traceForms([]mixedTracePiece{piece(1, 5, 1, 0, 1, 0, 1)}, 3); len(forms) != 0 {
		t.Errorf("rational root sums: %s, want no form", show(forms))
	}
}

// TestMixedPlaceCutPoly: the places whose residue is a root of G are those of its roots taken one
// at a time, on the first target (R = z²·(z⁴ − 2z² − 1), n·deg T = 6).
func TestMixedPlaceCutPoly(t *testing.T) {
	field := mirLogField(t)
	D := field.DerivOp
	x, th := sfVar("x"), sfVar("t1")
	x2 := x.Mul(x)
	ext := mirRadical(x2.Add(th), 2)
	num := sfConst(1, 1).Sub(sfConst(2, 1).Mul(th)).Mul(sfConst(4, 1).Mul(x2).Add(sfConst(2, 1).Mul(th)))
	den := th.Mul(th).Sub(sfConst(2, 1).Mul(x2).Mul(x2)).Mul(x2.Add(th))
	f := mirElem(ext, nil, num.Div(den))
	T, why := mixedPoleDenominator(f, ext.BaseVar)
	if T == nil {
		t.Fatalf("pole denominator: %s", why)
	}
	in, why := newMixedResultantInput(f, T, D, field)
	if in == nil {
		t.Fatalf("resultant input: %s", why)
	}
	data, why := newMixedPlaceData(in)
	if why != "" {
		t.Fatalf("place data: %s", why)
	}
	F := marField(t, -1, 0, -2, 0, 1)
	c, one, zero := F.gen(), polynomial.NewRationalOne(), polynomial.NewRationalZero()
	same := func(a, b *mixedPlaceCut) bool {
		return a.count == b.count && mxEqual(a.ram, b.ram) && mxEqual(a.whole, b.whole) && mxEqual(a.half, b.half) && mxEqual(a.shift, b.shift)
	}
	if err := mxFieldGuard(func() error {
		plus, ok1 := data.cut(F, c)
		minus, ok2 := data.cut(F, c.Neg())
		lin, ok3 := data.cutPoly(F, []*polynomial.RationalFunc{c.Neg(), one})
		quad, ok4 := data.cutPoly(F, []*polynomial.RationalFunc{F.cmul(c, c).Neg(), zero, one})
		if !ok1 || !ok2 || !ok3 || !ok4 {
			return fmt.Errorf("a cut failed")
		}
		if plus.count != 1 || minus.count != 1 || !same(plus, lin) {
			return fmt.Errorf("G = w - c: count %d, the value c has %d and -c has %d", lin.count, plus.count, minus.count)
		}
		// The residues ±c sit on the two sheets over one root of θ² − 2x⁴: a whole fibre.
		if quad.count != 2 || mxDeg(quad.whole) != 1 || mxDeg(quad.half) != 0 {
			return fmt.Errorf("G = w^2 - c^2: count %d, whole of degree %d, half of degree %d", quad.count, mxDeg(quad.whole), mxDeg(quad.half))
		}
		return nil
	}); err != nil {
		t.Fatal(err)
	}
	// Over Q: all four irrational residues at once, and with the value 0 every root of R.
	all, ok := data.cutPoly(nil, []*polynomial.RationalFunc{sfConst(-1, 1), zero, sfConst(-2, 1), zero, one})
	null, ok2 := data.cut(nil, zero)
	if !ok || !ok2 || all.count != 4 || all.count+null.count != in.n*in.T.Degree() {
		t.Fatalf("the quartic: count %d, the value 0: %d, n·deg T = %d", all.count, null.count, in.n*in.T.Degree())
	}
}

// TestMixedAlgebraicResidueDeclines pins the limits that decline (never a verdict), stated in
// the SCOPE of mixed_log_part_algebraic.go.
func TestMixedAlgebraicResidueDeclines(t *testing.T) {
	cases := []struct{ name, expr string }{
		// A symbolic parameter under the radical: the residues ±√a at the places over θ = ∞ are
		// algebraic over Q(a), not algebraic numbers. (An irrational NUMBER at a special place
		// was pinned here until mixed_outer_places.go; it is now the last control above.)
		{"parameter in the residue at infinity", "(log(x)-2)/(x*sqrt(a*log(x)^2+x))"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Semantics == polynomial.IntegrationSemanticProvedNonElementary || o.Semantics == polynomial.IntegrationSemanticProvedElementary {
				t.Fatalf("semantics %v: this case is outside what the orbit test decides (if it is now decided, move it to the tests above with its argument)", o.Semantics)
			}
		})
	}
}

// marField builds Q[z]/(P) for integer coefficients, lowest degree first.
func marField(t *testing.T, coeffs ...int64) *mxField {
	t.Helper()
	p := make(hzPoly, len(coeffs))
	for i, c := range coeffs {
		p[i] = big.NewRat(c, 1)
	}
	F, err := newMxField(hzToPOF(p, mixedResultantZVar))
	if err != nil {
		t.Fatalf("newMxField: %v", err)
	}
	return F
}

// TestMxFieldFractionFreeArithmetic: the fraction-free product, inverse and normal form agree
// with the generic arithmetic of kArith, for elements with x in numerator and denominator.
func TestMxFieldFractionFreeArithmetic(t *testing.T) {
	for _, P := range [][]int64{{-2, 0, 1}, {-1, -1, 0, 1}, {-1, 0, -2, 0, 1}, {-1, -1, 0, 0, 0, 1}} {
		F := marField(t, P...)
		z, x := F.gen(), sfVar("x")
		elems := []*polynomial.RationalFunc{
			z.Add(x),
			z.Mul(z).Mul(x).Sub(sfConst(3, 2)).Div(x.Add(sfConst(1, 1))),
			z.Mul(x.Mul(x)).Add(sfConst(5, 1)).Div(x.Mul(x).Sub(sfConst(2, 1))),
			z.Mul(z).Add(z.Mul(x)).Add(sfConst(1, 3)),
		}
		eq := func(a, b *polynomial.RationalFunc) bool { return F.k.red(a.Sub(b)).IsZero() }
		for i, a := range elems {
			if c, ok := F.canonFractionFree(a.Mul(a).Mul(a)); !ok || !eq(c, a.Mul(a).Mul(a)) {
				t.Fatalf("P=%v: canonFractionFree(a%d^3) = %v, ok=%v", P, i, c, ok)
			}
			inv, ok := F.invFractionFree(F.canon(a))
			if !ok {
				t.Fatalf("P=%v: invFractionFree(a%d) declined", P, i)
			}
			generic, err := F.k.inv(F.canon(a))
			if err != nil || !eq(inv, generic) || !eq(F.cmul(inv, F.canon(a)), sfConst(1, 1)) {
				t.Fatalf("P=%v: 1/a%d = %v, generic %v (err %v)", P, i, inv, generic, err)
			}
			for j, b := range elems {
				prod, ok := F.mulCanonical(F.canon(a), F.canon(b))
				if !ok || !eq(prod, F.k.mul(a, b)) {
					t.Fatalf("P=%v: a%d·a%d = %v, ok=%v, generic %v", P, i, j, prod, ok, F.k.mul(a, b))
				}
			}
		}
	}
}

// TestMxFieldDegreeOnePrimes: a prime is used for the torsion bound only with a valuation of
// residue degree one, i.e. a SIMPLE root of P modulo it (Trager Ch.6 §6.3, p.284).
func TestMxFieldDegreeOnePrimes(t *testing.T) {
	F := marField(t, -2, 0, 1) // Q(√2): 2 is a square modulo 7 and 17, not modulo 3 and 5
	for p, want := range map[int64]bool{2: false, 3: false, 5: false, 7: true, 17: true} {
		if got := F.primeHasDegreeOneValuation(p); got != want {
			t.Errorf("z^2 - 2 at %d: %v, want %v", p, got, want)
		}
	}
	// z³ − z − 1 has discriminant −23: the double root modulo 23 is refused, the simple one kept
	// (z³ − z − 1 ≡ (z − 3)(z − 10)² mod 23).
	G := marField(t, -1, -1, 0, 1)
	if !G.primeHasDegreeOneValuation(23) || !G.primeHasDegreeOneValuation(5) || G.primeHasDegreeOneValuation(2) {
		t.Errorf("z^3 - z - 1: 23 -> %v, 5 -> %v, 2 -> %v; want true, true, false",
			G.primeHasDegreeOneValuation(23), G.primeHasDegreeOneValuation(5), G.primeHasDegreeOneValuation(2))
	}
	if mxRationals.primeHasDegreeOneValuation(3) != true {
		t.Errorf("over Q every prime has residue degree one")
	}
	// A factor of R is monic over Q, not over Z: z³ + 1/54 is 54z³ + 1 in primitive form. A
	// prime that divides the leading coefficient is refused (the reduction loses a root to
	// infinity); 5 and 11 give z³ ≡ 1 with the simple root 1, and 4 is no cube modulo 7.
	H := marField(t, 1, 0, 0, 54)
	for p, want := range map[int64]bool{2: false, 3: false, 5: true, 7: false, 11: true} {
		if got := H.primeHasDegreeOneValuation(p); got != want {
			t.Errorf("54z^3 + 1 at %d: %v, want %v", p, got, want)
		}
	}
}

// TestMixedOrbitIndependent: the certificate that a root c of P is no Q-combination of the other
// roots of R (and of 1), by the root sums of the factors of R over Q(c).
func TestMixedOrbitIndependent(t *testing.T) {
	poly := func(coeffs ...int64) hzPoly {
		p := make(hzPoly, len(coeffs))
		for i, c := range coeffs {
			p[i] = big.NewRat(c, 1)
		}
		return p
	}
	cases := []struct {
		name        string
		P           []int64
		others      []hzPoly
		withOne     bool
		independent bool
	}{
		// z⁴ − 2z² − 1: the other roots are −c and ±c' with c' ∉ Q(c) (the splitting field has
		// degree 8), so they span nothing of c beyond −c, which the paired divisor accounts for.
		{"z^4 - 2z^2 - 1", []int64{-1, 0, -2, 0, 1}, nil, true, true},
		{"z^4 - 2", []int64{-2, 0, 0, 0, 1}, nil, true, true},
		// z³ − 2: the roots sum to 0.
		{"z^3 - 2", []int64{-2, 0, 0, 1}, nil, false, false},
		// z⁶ − 2: c = −(c·ω² + c·ω⁴).
		{"z^6 - 2", []int64{-2, 0, 0, 0, 0, 0, 1}, nil, false, false},
		// z³ − z − 1: the roots sum to 0 as well, so one root is minus the sum of the other two.
		{"z^3 - z - 1", []int64{-1, -1, 0, 1}, nil, false, false},
		// Another factor of R with a root in Q(c): z² − 8 beside z² − 2 (Schultz (3.5), p.6).
		{"z^2 - 2 beside z^2 - 8", []int64{-2, 0, 1}, []hzPoly{poly(-8, 0, 1)}, false, false},
		{"z^2 - 2 beside z^2 - 3", []int64{-2, 0, 1}, []hzPoly{poly(-3, 0, 1)}, true, true},
		// (z + 1)² − 2 has the roots −1 ± c, whose difference is 2c.
		{"z^2 - 2 beside (z+1)^2 - 2", []int64{-2, 0, 1}, []hzPoly{poly(-1, 2, 1)}, false, false},
		// z³ − z² − 1: the roots sum to 1, so c₁ = 1 − c₂ − c₃ needs a rational residue elsewhere;
		// without one the three roots are independent (the Galois group is S₃ and the trace is not 0).
		{"z^3 - z^2 - 1, with 1", []int64{-1, 0, -1, 1}, nil, true, false},
		{"z^3 - z^2 - 1, without 1", []int64{-1, 0, -1, 1}, nil, false, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			F := marField(t, tc.P...)
			factors := []mixedResidueFactor{{P: poly(tc.P...), mult: 1}}
			for _, o := range tc.others {
				factors = append(factors, mixedResidueFactor{P: o, mult: 1})
			}
			why := mixedOrbitIndependent(F, factors, tc.withOne)
			if (why == "") != tc.independent {
				t.Fatalf("independent=%v (%q), want %v", why == "", why, tc.independent)
			}
		})
	}
}

// TestMixedResidueFactorization: R is split into certified irreducible factors with their
// multiplicities, and the pairing P(z) ↔ ±P(−z) is found.
func TestMixedResidueFactorization(t *testing.T) {
	// 3·(z³ − z − 1)(z³ − z + 1)²·z
	a := hzPoly{big.NewRat(-1, 1), big.NewRat(-1, 1), new(big.Rat), big.NewRat(1, 1)}
	b := hzPoly{big.NewRat(1, 1), big.NewRat(-1, 1), new(big.Rat), big.NewRat(1, 1)}
	R := hzMul(hzMul(hzMul(a, hzPow(b, 2)), hzPoly{new(big.Rat), big.NewRat(1, 1)}), hzInt(3))
	factors, why := mixedResidueFactorization(hzToPOF(R, mixedResultantZVar))
	if why != "" {
		t.Fatalf("declined: %s", why)
	}
	mult := map[string]int{}
	for _, f := range factors {
		mult[hzToPOF(f.P, "z").String()] = f.mult
	}
	if len(factors) != 3 || mult[hzToPOF(a, "z").String()] != 1 || mult[hzToPOF(b, "z").String()] != 2 ||
		mult[hzToPOF(hzPoly{new(big.Rat), big.NewRat(1, 1)}, "z").String()] != 1 {
		t.Fatalf("factors %v", mult)
	}
	if !hzEq(mixedNegatedFactor(a), b) || !hzEq(mixedNegatedFactor(b), a) {
		t.Fatalf("P(-z) of z^3 - z - 1 is %v, want z^3 - z + 1", mixedNegatedFactor(a))
	}
}

// TestMxFieldWorkLimitDeclines: past mxFieldWorkLimit the arithmetic gives up with a failure that
// mxFieldGuard turns into an error, so the caller declines (a cost limit, never a verdict).
func TestMxFieldWorkLimitDeclines(t *testing.T) {
	F := marField(t, -2, 0, 1)
	if err := mxFieldGuard(func() error { F.cmul(F.gen(), F.gen()); return nil }); err != nil {
		t.Fatalf("within the limit: %v", err)
	}
	F.work = mxFieldWorkLimit
	err := mxFieldGuard(func() error { F.cmul(F.gen(), F.gen()); return nil })
	if err == nil || !strings.Contains(err.Error(), "work limit") {
		t.Fatalf("past the limit: err = %v, want a work-limit failure", err)
	}
}
