package algebraic

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests of the mixed-case log part with algebraic residues at the places over θ = ∞ and at the
// special places (mixed_outer_places.go, Ferratica-klnpt).
//
// THE ELEMENTARY FAMILY AT INFINITY. On y^n = a·θ^n + b, a in Q not an n-th power and b in k, let
// ω^n = a. Then Π_ω (y − ω·θ) = b has no zero or pole on the curve over k(θ), and y − ω·θ has a
// simple pole at each of the other n − 1 places over θ = ∞, so
//
//	div(y − ω·θ) = n·P_ω − B,   B = Σ_ω P_ω.
//
// d/dx Σ_ω c(ω)·log(y − ω·θ) therefore has its only residues at the places over θ = ∞, where they
// are algebraic numbers of degree n. The same holds with θ and b exchanged (y − ω'·b^(1/n)-type
// arguments at θ = 0) when b is an n-th power times a rational number, which gives the special
// places over θ = 0 of the exponential case. The integrands below were derived from these sums;
// each answer is accepted only by its exact verification.
//
// THE FINITE FAMILY ON THE SAME CURVE. On y² = u, d/dx Σ_{c²=s} c·log(y − c·x) =
// s·(x·u' − 2u)/(y·(u − s·x²)), with the residues ±√s at the finite places where u = s·x². With
// u = 2θ² + x and s = 2 they share the orbit of ±√2 with the places over θ = ∞.
//
// THE NON-ELEMENTARY CONTROLS. Both arguments are by hand and use no point count.
//
// (A) y² = 2θ⁴ + θ + x, the differential θ·dθ/y. For θ = log x it is log(x)/(x·y) dx, and for
// θ = exp x it is exp(2x)/y dx. It has no finite pole, and at the two places P± over θ = ∞
// (y ~ ±√2·θ²) its residues are ∓1/√2. So V = Q·√2 and the divisor of Prop 2.13 / 2.24 is
// X = P₊ − P₋. From (y − √2θ²)(y + √2θ²) = θ + x:
//
//	div(y − √2θ²) = P₊ + R₊ − 2P₋,   div(y + √2θ²) = P₋ + R₋ − 2P₊,   R± = (−x, ±√2x²),
//
// (P₊ is a simple zero of y − √2θ², P₋ a double pole, and θ = −x gives the one finite zero). The
// first gives X ~ P₋ − R₊ and the second 2P₊ − P₋ ~ R₋, hence
//
//	3X = X + 2X ~ (P₋ − R₊) + 2(P₊ − P₋) = 2P₊ − P₋ − R₊ ~ R₋ − R₊.
//
// The curve has genus 1 and R₊ ≠ R₋ for x ≠ 0, so 3X is NOT principal. At x = 0 the
// curve y² = 2θ⁴ + θ is still smooth of genus 1 (2θ⁴ + θ is squarefree), R₊ = R₋ = (0, 0), so
// 3X₀ is principal, and X₀ is not (P₊ ≠ P₋): X₀ has order exactly 3. Specialization at a place of
// good reduction is injective on torsion of order prime to the residue characteristic, here 0
// (Trager Ch.6 Thm 6.4, p.283; for genus 1, Silverman Prop VII.3.1, p.192). So if X had finite
// order m, X₀ would have order m, m = 3, and 3X would be principal. X is not a torsion divisor.
//
// (B) y³ = 2θ³ + θ + x, the differential dθ/y: 1/(x·y) dx for θ = log x and exp(x)/y dx for
// θ = exp x. At the place P_ω over θ = ∞ (y ~ ω·θ, ω³ = 2) the residue is −1/ω, a root of
// z³ + 1/2. The three residues sum to zero, so they are Q-DEPENDENT and V has dimension 2: no
// single δ(c) − δ(c') is forced, and the proof is by the form λ with λ(−1/ω₁) = 2 and
// λ(−1/ω₂) = λ(−1/ω₃) = −1, D_λ = 2P₁ − P₂ − P₃ = 3P₁ − B. From Π_ω (y − ω·θ) = θ + x:
// div(y − ω₁θ) = P₁ + R₁ − P₂ − P₃ with R₁ = (−x, −ω₁x), so D_λ ~ P₁ − R₁, and
// 2·D_λ ~ 2P₁ − 2R₁ ~ B − 3R₁ (again by div(y − ω₁θ)): 2·D_λ is principal iff R₁ is a flex.
// On the tangent at R₁, θ = −x + 3ω₁²x²·s, y = −ω₁x + (6x² + 1)·s, the equation becomes
// −3ω₁x(12x² + 1)·s² + (…)·s³, so R₁ is a flex only for x = 0 (or 12x² = −1). Generically
// 2·D_λ is not principal. At x = 0 the cubic y³ = 2θ³ + θ is smooth, R₁ = (0, 0) is a flex, and
// D_λ ~ P₁ − R₁ is not principal: order exactly 2. By the injectivity of specialization on
// torsion, as in (A), D_λ is not a torsion divisor.

// TestMixedOuterResidueTargets: elementary integrands whose algebraic residues sit at the places
// over θ = ∞ (logarithmic case) or at the special places (exponential case). poly names the
// minimal polynomials the conjugate sums run over.
func TestMixedOuterResidueTargets(t *testing.T) {
	cases := []struct {
		name, expr string
		polys      []string
	}{
		// d/dx (√2/2)·log((y − √2θ)/(y + √2θ)) on y² = 2θ² + x: genus 0, anchored divisor.
		{"log, sqrt, genus 0", "(log(x)-2)/(x*sqrt(2*log(x)^2+x))", []string{"z^2 - 2"}},
		// y² = 2θ⁴ + x, genus 1: P₊ − P₋ has order 2 (paired divisor).
		{"log, sqrt, genus 1", "(log(x)^2-4*log(x))/(x*sqrt(2*log(x)^4+x))", []string{"z^2 - 8"}},
		// y³ = 2θ³ + x, d/dx Σ ω²·log(y − ω·θ): three conjugate places over ∞, the value
		// (3/2)·ω² once the factor 2 is taken out, a root of z³ − 27/2.
		{"log, cube root, value in ω^2", "2*(log(x)-3)/(x*(2*log(x)^3+x)^(1/3))", []string{"z^3 - 27/2"}},
		// The same places with d/dx Σ ω·log(y − ω·θ): the value (3/2)·ω, a root of z³ − 27/4.
		{"log, cube root, value in ω", "2*log(x)*(log(x)-3)*(2*log(x)^3+x)^(1/3)/(x*(2*log(x)^3+x))", []string{"z^3 - 27/4"}},
		// y² = 2x²θ⁴ + 1: the fibre constant moves with x (W² = 2x², scale x).
		{"log, moving scale", "(0-4)*log(x)*(log(x)+2)/sqrt(2*x^2*log(x)^4+1)", []string{"z^2 - 2"}},
		// Two orbits: ±√3 at finite places, ±√2 over ∞.
		{"log, finite and infinite orbits", "(log(x)-2)/(x*sqrt(2*log(x)^2+x)) + 3*(4*log(x)-4*log(x)^2-x)/((2*log(x)^2+x-3*x^2)*sqrt(2*log(x)^2+x))", []string{"z^2 - 3", "z^2 - 2"}},
		// ONE orbit ±√2 with places both finite and over ∞.
		{"log, one orbit on finite and infinite places", "(log(x)-2)/(x*sqrt(2*log(x)^2+x)) + 2*(4*log(x)-4*log(x)^2-x)/((2*log(x)^2+x-2*x^2)*sqrt(2*log(x)^2+x))", []string{"z^2 - 2"}},
		// The log term plus d/dx y.
		{"log, with an algebraic part", "(log(x)-2)/(x*sqrt(2*log(x)^2+x)) + (4*log(x)+x)/(2*x*sqrt(2*log(x)^2+x))", []string{"z^2 - 2"}},
		// θ = exp x: the places over θ = ∞ are special places.
		{"exp, sqrt, over ∞", "exp(x)*(1-2*x)/(x*sqrt(2*exp(2*x)+x))", []string{"z^2 - 2"}},
		{"exp, cube root, value in ω^2", "2*exp(x)*(1-3*x)/(x*(2*exp(3*x)+x)^(1/3))", []string{"z^3 - 27/2"}},
		{"exp, cube root, value in ω", "2*exp(2*x)*(1-3*x)*(2*exp(3*x)+x)^(1/3)/(x*(2*exp(3*x)+x))", []string{"z^3 - 27/4"}},
		// Irrational values over θ = 0 AND over θ = ∞: the reference place of Def 2.21 has an
		// irrational value itself.
		{"exp, sqrt, over 0 and ∞", "2*(x-1)*(2*x-3*exp(x))/(x*sqrt(3*exp(2*x)+2*x^2))", []string{"z^2 - 2", "z^2 - 3"}},
		{"exp, cube root, over 0 and ∞", "3*(x-1)*(2*x-3*exp(x))/(x*(3*exp(3*x)+2*x^3)^(1/3))", []string{"z^3 - 4", "z^3 - 9"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			o := marExpectElementary(t, tc.expr)
			for _, p := range tc.polys {
				if !strings.Contains(o.Formatted, "Σ_{z: "+p+" = 0}") {
					t.Fatalf("answer %q has no conjugate sum over %s", o.Formatted, p)
				}
			}
		})
	}
}

// TestMixedOuterResidueRemainderProofs: the log part exists and is verified, and the integral of
// what is left is proved non-elementary by the algebraic part (Prop 2.15). The first has no pole
// over a finite θ at all.
func TestMixedOuterResidueRemainderProofs(t *testing.T) {
	cases := []struct{ name, expr, poly string }{
		{"no finite pole", "sqrt(2*log(x)^2+x)/x^2", "z^2 - 1/8"},
		{"genus 1", "log(x)/(x*sqrt(2*log(x)^4+x))", "z^2 - 1/2"},
		{"cube root", "1/(x*(2*log(x)^3+x)^(1/3))", "z^3 + 1/2"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary || o.ExactResult == nil {
				t.Fatalf("semantics %v, want proved_non_elementary", o.Semantics)
			}
			reason := o.ExactResult.NonElementaryReason
			for _, want := range []string{"logarithmic mixed case", "algebraic part", "verified conjugate sums of logarithms", "for a root z of " + tc.poly, "(E₃) has no solution"} {
				if !strings.Contains(reason, want) {
					t.Fatalf("reason %q lacks %q", reason, want)
				}
			}
		})
	}
}

// TestMixedOuterResidueNonElementaryControls: see (A) and (B) at the head of this file.
func TestMixedOuterResidueNonElementaryControls(t *testing.T) {
	const oneDivisor, form = "is not a Q-combination of the other residues", "is a Q-linear form on the residues that vanishes on Q"
	cases := []struct {
		name, expr, mixedCase, definition, equation, poly, kind string
	}{
		{"A, log", "log(x)/(x*sqrt(2*log(x)^4+log(x)+x))", "logarithmic", "Def 2.10", "(E₂)", "z^2 - 1/2", oneDivisor},
		{"A, exp", "exp(2*x)/sqrt(2*exp(4*x)+exp(x)+x)", "exponential", "Def 2.21", "(E₄)", "z^2 - 1/2", oneDivisor},
		{"B, log", "1/(x*(2*log(x)^3+log(x)+x)^(1/3))", "logarithmic", "Def 2.10", "(E₂)", "z^3 + 1/2", form},
		{"B, exp", "exp(x)/(2*exp(3*x)+exp(x)+x)^(1/3)", "exponential", "Def 2.21", "(E₄)", "z^3 + 1/2", form},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary || o.ExactResult == nil {
				t.Fatalf("semantics %v, want proved_non_elementary", o.Semantics)
			}
			reason := o.ExactResult.NonElementaryReason
			for _, want := range []string{tc.mixedCase + " mixed case", "log part", tc.definition, "for a root z of " + tc.poly,
				"no positive multiple of it is principal", "Trager Thm 6.4", tc.kind, tc.equation} {
				if !strings.Contains(reason, want) {
					t.Fatalf("reason %q lacks %q", reason, want)
				}
			}
		})
	}
}

// TestMixedOuterResidueDeclines pins what stays undecided (never a verdict): a symbolic parameter
// in the fibre constant makes the value an algebraic constant that is not an algebraic number
// (SCOPE of mixed_outer_places.go).
func TestMixedOuterResidueDeclines(t *testing.T) {
	// The logarithmic sibling, (log(x)-2)/(x*sqrt(a*log(x)^2+x)), is pinned in
	// TestMixedAlgebraicResidueDeclines.
	for _, expr := range []string{
		"exp(x)*(1-2*x)/(x*sqrt(a*exp(2*x)+x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := mlcIntegrate(t, expr)
			if o.Semantics == polynomial.IntegrationSemanticProvedNonElementary || o.Semantics == polynomial.IntegrationSemanticProvedElementary {
				t.Fatalf("semantics %v: outside what the outer places decide (if it is now decided, move it to the tests above with its argument)", o.Semantics)
			}
		})
	}
}

// mopPoly builds a polynomial over Q from "num/den" strings, lowest degree first.
func mopPoly(t *testing.T, coeffs ...string) hzPoly {
	t.Helper()
	p := make(hzPoly, len(coeffs))
	for i, c := range coeffs {
		r, ok := new(big.Rat).SetString(c)
		if !ok {
			t.Fatalf("bad coefficient %q", c)
		}
		p[i] = r
	}
	return p
}

// TestMixedOuterPlaceValueMinPoly: the minimal polynomial of v(ω) and the number e of conjugate
// places per root, including a value in a proper subfield of Q(ω) and a rational one.
func TestMixedOuterPlaceValueMinPoly(t *testing.T) {
	cases := []struct {
		name       string
		phi, value []string
		want       []string
		e          int
	}{
		{"ω on Z^2 - 2", []string{"-2", "0", "1"}, []string{"0", "1/2"}, []string{"-1/2", "0", "1"}, 1},
		{"ω on Z^3 - 2", []string{"-2", "0", "0", "1"}, []string{"0", "1"}, []string{"-2", "0", "0", "1"}, 1},
		{"ω^2 on Z^3 - 2", []string{"-2", "0", "0", "1"}, []string{"0", "0", "1"}, []string{"-4", "0", "0", "1"}, 1},
		{"ω^2 on Z^4 - 2: a quadratic subfield", []string{"-2", "0", "0", "0", "1"}, []string{"0", "0", "1"}, []string{"-2", "0", "1"}, 2},
		{"1 + ω on Z^2 - 2", []string{"-2", "0", "1"}, []string{"1", "1"}, []string{"-1", "-2", "1"}, 1},
		{"a rational value", []string{"-2", "0", "0", "1"}, []string{"3"}, []string{"-3", "1"}, 3},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := &mixedOuterPlace{ram: 1, power: 1, phi: mopPoly(t, tc.phi...), value: mopPoly(t, tc.value...)}
			P, e, ok := p.valueMinPoly()
			if !ok {
				t.Fatalf("declined")
			}
			if !hzEq(P, mopPoly(t, tc.want...)) || e != tc.e {
				t.Fatalf("got P = %v, e = %d; want %v, e = %d", P, e, tc.want, tc.e)
			}
		})
	}
	// No ω: a decline, not a value.
	if _, _, ok := (&mixedOuterPlace{ram: 1, power: 1, phi: mopPoly(t, "1"), value: mopPoly(t, "1")}).valueMinPoly(); ok {
		t.Fatalf("a constant φ gave a minimal polynomial")
	}
}

// TestMixedOuterPlaceCut: ψ_G = gcd(φ, G(v(W))) picks the conjugate places whose value is a root
// of G, and the factor of the fibre polynomial is s^(deg ψ)·ψ(W^m/s).
func TestMixedOuterPlaceCut(t *testing.T) {
	one, zero := polynomial.NewRationalOne(), polynomial.NewRationalZero()
	x := sfVar("x")
	// W⁴ = 2 on the fibre, value ω²: over E = Q(z), z² = 2, the value z is taken at the two places
	// with ω² = z.
	quartic := &mixedOuterPlace{atInfinity: true, ram: 1, power: 1, scale: one, phi: mopPoly(t, "-2", "0", "0", "0", "1"), value: mopPoly(t, "0", "0", "1")}
	// W² = 2x² on the fibre (W = x·ω... as W^1 = s·ω, s = x), value ω/2.
	moving := &mixedOuterPlace{atInfinity: true, ram: 1, power: 1, scale: x, phi: mopPoly(t, "-2", "0", "1"), value: mopPoly(t, "0", "1/2")}
	// W⁶ = 2x²: W³ = x·ω, ω² = 2 (m = 3), value ω.
	power := &mixedOuterPlace{atInfinity: true, ram: 1, power: 3, scale: x, phi: mopPoly(t, "-2", "0", "1"), value: mopPoly(t, "0", "1")}
	F := marField(t, -2, 0, 1)
	z := F.gen()
	if err := mxFieldGuard(func() error {
		cut, none, ok := quartic.cutOuter(F, []*polynomial.RationalFunc{z.Neg(), one})
		if !ok || none || cut.weight() != 2 || !mxEqual(cut.psi, mxPoly{z.Neg(), zero, one}) || !mxEqual(cut.factor, mxPoly{z.Neg(), zero, one}) {
			return fmt.Errorf("quartic, G = w - z: %+v none=%v ok=%v", cut, none, ok)
		}
		// G = w² − 2 has both ±z as roots: the whole fibre.
		cut, none, ok = quartic.cutOuter(F, []*polynomial.RationalFunc{sfConst(-2, 1), zero, one})
		if !ok || none || cut.weight() != 4 {
			return fmt.Errorf("quartic, G = w^2 - 2: weight %d none=%v ok=%v", cut.weight(), none, ok)
		}
		// 5 is not a value.
		if _, none, ok = quartic.cutOuter(F, []*polynomial.RationalFunc{sfConst(-5, 1), one}); !ok || !none {
			return fmt.Errorf("quartic, G = w - 5: none=%v ok=%v", none, ok)
		}
		// value ω/2 = z/2 at ω = z: ψ = W − z, factor W − z·x.
		half := F.cmul(z, polynomial.NewRationalConst(big.NewRat(1, 2)))
		cut, none, ok = moving.cutOuter(F, []*polynomial.RationalFunc{half.Neg(), one})
		if !ok || none || cut.weight() != 1 || !mxEqual(cut.factor, mxPoly{F.canon(z.Mul(x)).Neg(), one}) {
			return fmt.Errorf("moving scale: %+v none=%v ok=%v", cut, none, ok)
		}
		// m = 3: one conjugate place of degree 3, factor W³ − z·x.
		cut, none, ok = power.cutOuter(F, []*polynomial.RationalFunc{z.Neg(), one})
		if !ok || none || cut.weight() != 3 || !mxEqual(cut.factor, mxPoly{F.canon(z.Mul(x)).Neg(), zero, zero, one}) {
			return fmt.Errorf("power 3: %+v none=%v ok=%v", cut, none, ok)
		}
		return nil
	}); err != nil {
		t.Fatal(err)
	}
	// Over Q itself (nil field) a polynomial with every value as a root takes the whole fibre.
	cut, none, ok := quartic.cutOuter(nil, []*polynomial.RationalFunc{sfConst(-2, 1), zero, one})
	if !ok || none || cut.weight() != 4 {
		t.Fatalf("over Q: weight %d none=%v ok=%v", cut.weight(), none, ok)
	}
	// deg G < 1 is a decline.
	if _, _, ok := quartic.cutOuter(nil, []*polynomial.RationalFunc{one}); ok {
		t.Fatalf("a constant G was cut")
	}
}

// TestMixedOuterFactors: the outer weights join the factor of R with the same minimal polynomial,
// and a value that is no root of R gets a factor of its own.
func TestMixedOuterFactors(t *testing.T) {
	finite := []mixedResidueFactor{{P: mopPoly(t, "-2", "0", "1"), mult: 1}}
	outer := []mixedOuterPlace{
		{ram: 1, power: 1, phi: mopPoly(t, "-2", "0", "1"), value: mopPoly(t, "0", "1")},                // ±√2, weight 1
		{ram: 2, power: 3, phi: mopPoly(t, "-2", "0", "0", "0", "1"), value: mopPoly(t, "0", "0", "1")}, // ±√2 twice each, weight 2·3·2
		{ram: 1, power: 1, phi: mopPoly(t, "-3", "0", "1"), value: mopPoly(t, "0", "1")},                // ±√3
	}
	got, ok := mixedOuterFactors(finite, outer)
	if !ok || len(got) != 2 {
		t.Fatalf("got %+v ok=%v", got, ok)
	}
	if !hzEq(got[0].P, finite[0].P) || got[0].mult != 1 || got[0].outer != 13 {
		t.Fatalf("z^2 - 2: %+v, want mult 1 and outer 13", got[0])
	}
	if !hzEq(got[1].P, mopPoly(t, "-3", "0", "1")) || got[1].mult != 0 || got[1].outer != 1 {
		t.Fatalf("z^2 - 3: %+v, want mult 0 and outer 1", got[1])
	}
	if finite[0].outer != 0 {
		t.Fatalf("the input factors were changed")
	}
	if _, ok := mixedOuterFactors(finite, []mixedOuterPlace{{ram: 1, power: 1, phi: mopPoly(t, "1"), value: mopPoly(t, "1")}}); ok {
		t.Fatalf("a place without ω was accepted")
	}
}
