package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-5qyf: reducedResidueEliminationTarget drops the radicand factor from Trager's
// residue resultant modulus, because that factor contributes only a power of z to R(z) (all its
// places carry residue 0). These are the deterministic guards: the reduction must fire when its
// three preconditions hold and must NOT fire when any of them fails, since dropping a factor that
// carries genuine residues would silently lose logarithms.
//
// The end-to-end effect (a hang over Q(sqrt d) becoming seconds) is covered by
// TestReducedEliminationTargetUnblocksAlgebraicConstantPoles in package polynomial.

func retX() *polynomial.PolyMV { return polynomial.NewPolyVar("x") }

func retConst(n int64) *polynomial.PolyMV {
	return polynomial.NewPolyConst(big.NewRat(n, 1))
}

// retXPow returns x^n as a PolyMV.
func retXPow(n int) *polynomial.PolyMV {
	r := retConst(1)
	for i := 0; i < n; i++ {
		r = r.Mul(retX())
	}
	return r
}

// retRadicalExt builds the pure-radical extension y^deg = g(x).
func retRadicalExt(g *polynomial.PolyMV, deg int) *AlgebraicExtension {
	yD := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), deg)
	gRat := polynomial.NewRationalFunc(g, retConst(1))
	return NewAlgebraicExtension(yD.Add(polynomial.NewPolyOverFieldConst(gRat.Neg())), "x", "y")
}

// retOverField converts a PolyMV in x to a PolyOverField in x.
func retOverField(t *testing.T, p *polynomial.PolyMV) *polynomial.PolyOverField {
	t.Helper()
	out := polynomial.PolyMVToPolyOverField(p, "x")
	if out == nil {
		t.Fatalf("PolyMVToPolyOverField returned nil for %v", p)
	}
	return out
}

// retNumerator builds A = coeff(x)*y^yExp (+ constY0 at y^0 when nonzero).
func retNumerator(ext *AlgebraicExtension, yExp int, withY0 bool) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), yExp)
	if withY0 {
		rep = rep.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	}
	return NewAlgebraicFunction(rep, ext)
}

func TestReducedResidueEliminationTargetFiresAndGuards(t *testing.T) {
	// Built ONCE for the whole table: the constant-field builder is not re-entrant
	// (Ferratica-c6nh), and every subtest wants the same K = Q(sqrt 3) anyway.
	kField, _, _ := quadraticConstantField(t)
	if !kField.HasAlgebraicConstants() {
		t.Fatal("quadraticConstantField produced no algebraic constants; test would be vacuous")
	}

	// F = x^4+1 (the y^2 = x^4+1 elliptic model that motivated the fix).
	quartic := retXPow(4).Add(retConst(1))
	// F = x^2-2 (the y^3 = x^2-2 cube-root model, so the argument is exercised beyond n=2).
	quadratic := retXPow(2).Add(retConst(-2))

	cases := []struct {
		name string
		// extension y^extDeg = radicand
		radicand *polynomial.PolyMV
		extDeg   int
		// denom, as a product of PolyMV factors
		denom *polynomial.PolyMV
		// numerator shape
		yExp   int
		withY0 bool
		// rationalField drops the coefficient field, exercising the scope gate.
		rationalField bool
		// expectation
		wantReduced bool
		wantDegree  int // degree of the returned target
	}{
		{
			// The motivating shape: denom = (x+3)*(x^4+1), numerator purely in y.
			// gcd(denom, F) = x^4+1 must go, leaving the genuine pole factor x+3.
			name:        "quartic radicand factor is dropped",
			radicand:    quartic,
			extDeg:      2,
			denom:       retX().Add(retConst(3)).Mul(quartic),
			yExp:        1,
			wantReduced: true,
			wantDegree:  1,
		},
		{
			// Cube root: y^3 = x^2-2, denom = (x+1)*(x^2-2). Same conclusion, n=3.
			name:        "cube-root radicand factor is dropped",
			radicand:    quadratic,
			extDeg:      3,
			denom:       retX().Add(retConst(1)).Mul(quadratic),
			yExp:        1,
			wantReduced: true,
			wantDegree:  1,
		},
		{
			// Precondition (2) fails: a nonzero y^0 component means N(r,z) = (a_0(r) - z*D'(r))^n
			// is not a pure power of z, so the radicand places carry genuine residues.
			name:        "nonzero y^0 component blocks the reduction",
			radicand:    quartic,
			extDeg:      2,
			denom:       retX().Add(retConst(3)).Mul(quartic),
			yExp:        1,
			withY0:      true,
			wantReduced: false,
			wantDegree:  5,
		},
		{
			// No common factor: gcd(denom, F) is a unit, nothing to drop.
			name:        "denominator coprime to the radicand is unchanged",
			radicand:    quartic,
			extDeg:      2,
			denom:       retX().Add(retConst(3)).Mul(retX().Add(retConst(5))),
			yExp:        1,
			wantReduced: false,
			wantDegree:  2,
		},
		{
			// denom == F: the quotient would be a unit, so there is no pole factor left to
			// eliminate against and the reduction must stand down.
			name:        "denominator equal to the radicand is unchanged",
			radicand:    quartic,
			extDeg:      2,
			denom:       quartic,
			yExp:        1,
			wantReduced: false,
			wantDegree:  4,
		},
		{
			// Precondition (3) fails: denom = (x^4+1)^2 shares roots with D', so the discarded
			// factor would not be C*z^(n*deg g) with C != 0.
			name:        "repeated radicand factor blocks the reduction",
			radicand:    quartic,
			extDeg:      2,
			denom:       quartic.Mul(quartic),
			yExp:        1,
			wantReduced: false,
			wantDegree:  8,
		},
		{
			// Scope gate: over Q the reduction is sound but deliberately not taken, because a
			// smaller R(z) reroutes the downstream log-part construction and measurably regressed
			// the rational parametric tests. Everything else here is the firing case.
			name:          "rational coefficient field keeps the historic path",
			radicand:      quartic,
			extDeg:        2,
			denom:         retX().Add(retConst(3)).Mul(quartic),
			yExp:          1,
			rationalField: true,
			wantReduced:   false,
			wantDegree:    5,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ext := retRadicalExt(tc.radicand, tc.extDeg)
			A := retNumerator(ext, tc.yExp, tc.withY0)
			denom := retOverField(t, tc.denom)
			DPrime, err := denom.Differentiate()
			if err != nil {
				t.Fatalf("Differentiate(denom): %v", err)
			}

			field := kField
			if tc.rationalField {
				field = nil
			}
			got := reducedResidueEliminationTarget(A, denom, DPrime, ext, field)
			if got == nil {
				t.Fatal("reducedResidueEliminationTarget returned nil")
			}
			if got.Degree() != tc.wantDegree {
				t.Fatalf("target degree = %d, want %d (target=%s, denom=%s)",
					got.Degree(), tc.wantDegree, got, denom)
			}
			reduced := got.Degree() != denom.Degree()
			if reduced != tc.wantReduced {
				t.Fatalf("reduced = %v, want %v (target=%s, denom=%s)",
					reduced, tc.wantReduced, got, denom)
			}
			if !tc.wantReduced {
				// Must be the untouched denominator, not merely a same-degree polynomial.
				if diff := got.Sub(denom); diff != nil && !diff.IsZero() {
					t.Fatalf("declined case must return denom verbatim, got %s vs %s", got, denom)
				}
				return
			}
			// The dropped part must divide denom exactly: denom = target * g.
			if _, rem, err := polynomial.PolyDivide(denom, got); err != nil || rem == nil || !rem.IsZero() {
				t.Fatalf("target %s does not divide denom %s exactly (rem=%v err=%v)", got, denom, rem, err)
			}
			// And the dropped part must be the radicand gcd, nothing else.
			g, _, err := polynomial.PolyDivide(denom, got)
			if err != nil {
				t.Fatalf("PolyDivide(denom, target): %v", err)
			}
			F := retOverField(t, tc.radicand)
			wantG, err := polynomial.PolyGCD(denom, F)
			if err != nil {
				t.Fatalf("PolyGCD(denom, F): %v", err)
			}
			gm, _, err := polynomial.PolyMonic(g)
			if err != nil {
				t.Fatalf("PolyMonic(g): %v", err)
			}
			wm, _, err := polynomial.PolyMonic(wantG)
			if err != nil {
				t.Fatalf("PolyMonic(wantG): %v", err)
			}
			if diff := gm.Sub(wm); diff != nil && !diff.IsZero() {
				t.Fatalf("dropped factor = %s, want gcd(denom,F) = %s", gm, wm)
			}
		})
	}
}

// TestConstantFieldIsNumberFieldRejectsParametricRadicals pins the scope discriminator that the
// plain HasAlgebraicConstants check gets wrong. A parametric radical such as sqrt(1+a^2) is an
// algebraic constant by that predicate, so gating on it alone still reroutes parametric integrands
// -- measured as TestGPE6WelzParametricRelationAwareLogarithmicIntegral going from 22s to past its
// 90s budget, the exact over-reach Ferratica-770u recorded. Only a minimal polynomial with
// rational coefficients means K is a number field.
func TestConstantFieldIsNumberFieldRejectsParametricRadicals(t *testing.T) {
	field, _, _ := quadraticConstantField(t)
	if !constantFieldIsNumberField(field) {
		t.Fatal("Q(sqrt 3) must be recognised as a number field")
	}

	// z^2 - (1 + a^2): the minimal polynomial of sqrt(1+a^2), whose coefficients carry the
	// parameter a. Same shape as the Welz integrand's constant.
	zVar := field.ConstField.AlgebraicConstants[0].MinimalPoly.Var
	z := polynomial.NewPolyVar(zVar)
	a := polynomial.NewPolyVar("a")
	parametricMin := z.Mul(z).Sub(retConst(1).Add(a.Mul(a)))
	parametric := polynomial.NewAlgebraicNumber(parametricMin, z, 0)
	if parametric == nil {
		t.Fatal("NewAlgebraicNumber returned nil for z^2-(1+a^2)")
	}

	paramField := &polynomial.DifferentialField{
		ConstField: &polynomial.ConstantFieldSpec{
			AlgebraicConstants: []*polynomial.AlgebraicNumber{parametric},
			ConstVar:           zVar,
		},
	}
	if !paramField.HasAlgebraicConstants() {
		t.Fatal("test is vacuous: parametric field must still look like it has algebraic constants")
	}
	if constantFieldIsNumberField(paramField) {
		t.Fatal("a parametric radical minimal polynomial must NOT count as a number field")
	}

	// And the reduction must stand down for it, even though every other precondition holds.
	quartic := retXPow(4).Add(retConst(1))
	ext := retRadicalExt(quartic, 2)
	A := retNumerator(ext, 1, false)
	denom := retOverField(t, retX().Add(retConst(3)).Mul(quartic))
	DPrime, err := denom.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate(denom): %v", err)
	}
	got := reducedResidueEliminationTarget(A, denom, DPrime, ext, paramField)
	if got == nil || got.Degree() != denom.Degree() {
		t.Fatalf("parametric coefficient field must keep the full denominator, got %v", got)
	}
}

// TestReducedResidueEliminationTargetRejectsNonRadicalExtension pins the (1) precondition: the
// factorisation N(r,z) = (a_0(r) - z*D'(r))^n uses y^n = F, so a minimal polynomial that is not a
// pure radical must not be reduced even when everything else lines up.
func TestReducedResidueEliminationTargetRejectsNonRadicalExtension(t *testing.T) {
	kField, _, _ := quadraticConstantField(t)
	// y^2 + x*y - (x^4+1): has a middle y-term, so it is not y^n = F.
	quartic := retXPow(4).Add(retConst(1))
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	xy := polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(retX(), retConst(1)), 1)
	gRat := polynomial.NewRationalFunc(quartic, retConst(1))
	minPoly := y2.Add(xy).Add(polynomial.NewPolyOverFieldConst(gRat.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	if _, ok := extensionRadicand(ext); ok {
		t.Fatal("extensionRadicand accepted a non-radical minimal polynomial; test is vacuous")
	}

	A := retNumerator(ext, 1, false)
	denom := retOverField(t, retX().Add(retConst(3)).Mul(quartic))
	DPrime, err := denom.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate(denom): %v", err)
	}
	got := reducedResidueEliminationTarget(A, denom, DPrime, ext, kField)
	if got == nil || got.Degree() != denom.Degree() {
		t.Fatalf("non-radical extension must keep the full denominator, got %v", got)
	}
}
