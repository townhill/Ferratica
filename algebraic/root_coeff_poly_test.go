package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// splitFieldQSqrt2Sqrt3 builds K = Q(sqrt2, sqrt3), dimension 4 over Q. This is the smallest
// field exhibiting the situation that blocks Trager emission in practice: sqrt2 lies in K but
// generates only the degree-2 subfield Q(sqrt2), so it cannot serve as a RootSum parameter.
func splitFieldQSqrt2Sqrt3(t *testing.T) (*polynomial.SplitField, *polynomial.PolyOverField) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	mk := func(c int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial("z", one, 2).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c, 1))))
	}
	z2m2, z2m3 := mk(-2), mk(-3)
	sf, ok, err := polynomial.BuildSplitField(z2m2.Mul(z2m3), "z", 64)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitField((z^2-2)(z^2-3)): ok=%v err=%v", ok, err)
	}
	if sf.Dim != 4 {
		t.Fatalf("[K:Q] = %d, want 4", sf.Dim)
	}
	return sf, z2m2
}

// TestKPrimitiveElementForNonPrimitiveResidue pins the Primitive Element Theorem step that
// Trager's construction needs (Ch. 6 p.281: a log term is attached to each element of a Q-basis
// for the residues, with NO requirement that the residue be primitive).
//
// sqrt2 in Q(sqrt2, sqrt3) is the witness: it is a perfectly good residue, but the bare-z
// encoding cannot represent it because it generates a proper subfield. The test checks that
//   - sqrt2 is indeed rejected as a RootSum parameter (rank-deficient power matrix),
//   - a primitive theta is nevertheless found,
//   - sqrt2 is recovered exactly as c(theta), verified by evaluating c at theta in K.
func TestKPrimitiveElementForNonPrimitiveResidue(t *testing.T) {
	sf, z2m2 := splitFieldQSqrt2Sqrt3(t)

	roots, ok, err := sf.RootsOfPolynomialInField(z2m2, "z")
	if err != nil || !ok || len(roots) == 0 {
		t.Fatalf("roots of z^2-2 in K: ok=%v err=%v n=%d", ok, err, len(roots))
	}
	sqrt2 := roots[0]

	// sqrt2 generates Q(sqrt2) != K, so it must NOT pass the primitivity test.
	powers, okP := kPowers(sf, sqrt2, sf.Dim)
	if !okP {
		t.Fatalf("kPowers(sqrt2) failed")
	}
	if _, okB := kPowerBasisSolver(sf, powers); okB {
		t.Fatalf("sqrt2 reported primitive in Q(sqrt2,sqrt3); the rank test is not separating subfields")
	}

	// A primitive element must still exist and be found.
	theta, tPowers, express, okT := kPrimitiveElement(sf)
	if !okT {
		t.Fatalf("kPrimitiveElement found no primitive element of Q(sqrt2,sqrt3)")
	}
	if sf.IsZeroVec(theta) {
		t.Fatalf("kPrimitiveElement returned zero")
	}

	// sqrt2 = c(theta) for some c, and c must be non-constant since sqrt2 is irrational.
	c, okC := express(sqrt2)
	if !okC {
		t.Fatalf("cannot express sqrt2 in the power basis of theta")
	}
	nonConstant := false
	for i := 1; i < len(c); i++ {
		if c[i] != nil && c[i].Sign() != 0 {
			nonConstant = true
			break
		}
	}
	if !nonConstant {
		t.Fatalf("sqrt2 expressed as a rational constant %v", c)
	}

	// Verify c(theta) == sqrt2 exactly, by evaluating the polynomial in K.
	got := make([]*big.Rat, sf.Dim)
	for i := range got {
		got[i] = new(big.Rat)
	}
	for i, ci := range c {
		if ci == nil || ci.Sign() == 0 || i >= len(tPowers) {
			continue
		}
		kVecAddScaled(got, tPowers[i], ci)
	}
	for i := range got {
		want := new(big.Rat)
		if i < len(sqrt2) && sqrt2[i] != nil {
			want.Set(sqrt2[i])
		}
		if got[i].Cmp(want) != 0 {
			t.Fatalf("c(theta) != sqrt2 at coordinate %d: got %v want %v", i, got[i], want)
		}
	}
}

// TestKTraceMatchesFieldDegree pins Tr_{K/Q} against hand values in Q(sqrt2, sqrt3):
// Tr(1) = [K:Q] = 4, and Tr(sqrt2) = Tr(sqrt3) = 0 because each has zero trace already over
// its own quadratic subfield. This is the quantity a z-free RootSum argument collapses to, and
// the bare-z shortcut (the z^{d-1} coefficient of the minimal polynomial) is wrong for exactly
// these non-primitive elements.
func TestKTraceMatchesFieldDegree(t *testing.T) {
	sf, z2m2 := splitFieldQSqrt2Sqrt3(t)

	trOne, ok := kTrace(sf, sf.One())
	if !ok {
		t.Fatalf("kTrace(1) failed")
	}
	if trOne.Cmp(big.NewRat(4, 1)) != 0 {
		t.Fatalf("Tr(1) = %v, want 4", trOne)
	}

	roots, ok, err := sf.RootsOfPolynomialInField(z2m2, "z")
	if err != nil || !ok || len(roots) == 0 {
		t.Fatalf("roots of z^2-2: ok=%v err=%v", ok, err)
	}
	tr, ok := kTrace(sf, roots[0])
	if !ok {
		t.Fatalf("kTrace(sqrt2) failed")
	}
	if tr.Sign() != 0 {
		t.Fatalf("Tr(sqrt2) = %v, want 0", tr)
	}
}

// TestRootCoeffPolyAgreesWithBareZ is the cross-check that protects the generalization: with
// c(z) = z the two encodings denote the SAME sum Σ_{P(z)=0} z·log(v), so their exact
// derivatives must be equal. The nil path takes the tower-inverse/direct fast routes while the
// c(z) path takes the general power-sum trace, so this compares two independent
// implementations of the same trace on y^3 = x.
//
// Variations cover the family rather than a single instance: several residue polynomials of
// different degrees and several log arguments, including one with no z-dependence.
func TestRootCoeffPolyAgreesWithBareZ(t *testing.T) {
	ext, basis := cubeRootOfXExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	D := polynomial.CreateBaseDiffOperator("x")
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	cz := polynomial.NewPolyOverFieldMonomial("z", one, 1) // c(z) = z

	konst := func(c int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c, 1)))
	}
	// Residue polynomials: z^2+z+1, z^2-2, z^3-2.
	residues := []*polynomial.PolyOverField{
		polynomial.NewPolyOverFieldMonomial("z", one, 2).
			Add(polynomial.NewPolyOverFieldMonomial("z", one, 1)).
			Add(polynomial.NewPolyOverFieldConst(one)),
		polynomial.NewPolyOverFieldMonomial("z", one, 2).Add(konst(-2)),
		polynomial.NewPolyOverFieldMonomial("z", one, 3).Add(konst(-2)),
	}
	// Arguments: y - z, y + z, y^2 - z, and y - 1 (z-free).
	args := []*polynomial.PolyOverField{
		polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(polynomial.NewPolyOverFieldConst(zRF.Neg())),
		polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(polynomial.NewPolyOverFieldConst(zRF)),
		polynomial.NewPolyOverFieldMonomial("y", one, 2).Add(polynomial.NewPolyOverFieldConst(zRF.Neg())),
		polynomial.NewPolyOverFieldMonomial("y", one, 1).Add(konst(-1)),
	}

	checked := 0
	for pi, P := range residues {
		for ai, v := range args {
			bare, okBare, errBare := algebraicLogTermDerivative(P, v, nil, basis, D, nil)
			if errBare != nil || !okBare || bare == nil {
				continue // shape unsupported on both paths; nothing to compare
			}
			gen, okGen, errGen := algebraicLogTermDerivative(P, v, cz, basis, D, nil)
			if errGen != nil {
				t.Fatalf("P#%d arg#%d: c(z)=z path errored: %v", pi, ai, errGen)
			}
			if !okGen || gen == nil {
				t.Fatalf("P#%d arg#%d: bare-z path succeeded but c(z)=z path declined", pi, ai)
			}
			diff := gen.Add(bare.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
			if !algebraicFunctionIsZero(diff) {
				t.Fatalf("P#%d arg#%d: c(z)=z derivative %v differs from bare-z derivative %v",
					pi, ai, gen.Rep, bare.Rep)
			}
			checked++
		}
	}
	if checked == 0 {
		t.Fatalf("no (residue, argument) pair exercised the comparison")
	}
	_ = ext
}

// TestRootCoeffPolyConstantIsNorm pins the c(z) = 1 case against an independent identity:
// Σ_{P(z)=0} 1·log(v(z)) = log(∏_z v(z)) = log(Norm(v)), so the derivative must equal
// Norm(v)'/Norm(v). Taking P = z^2-2 and v = y-z gives Norm(v) = y^2-2 on y^3 = x, whose
// logarithmic derivative is (2y·y')/(y^2-2) with y' = 1/(3y^2) — i.e. 2/(3y(y^2-2)).
//
// This exercises a coefficient that is NOT the bare root, so it cannot be produced by the old
// encoding at all.
func TestRootCoeffPolyConstantIsNorm(t *testing.T) {
	ext, basis := cubeRootOfXExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	D := polynomial.CreateBaseDiffOperator("x")
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))

	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-2, 1))))
	v := polynomial.NewPolyOverFieldMonomial("y", one, 1).
		Add(polynomial.NewPolyOverFieldConst(zRF.Neg()))
	cOne := polynomial.NewPolyOverFieldConst(one)

	got, ok, err := algebraicLogTermDerivative(P, v, cOne, basis, D, nil)
	if err != nil || !ok || got == nil {
		t.Fatalf("c(z)=1 derivative failed: ok=%v err=%v", ok, err)
	}

	// Independent construction: d/dx log(y^2 - 2) with y^3 = x.
	norm := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-2, 1))))
	nf := NewAlgebraicFunction(norm, ext)
	dn, err := nf.Deriv(D)
	if err != nil {
		t.Fatalf("Deriv(norm): %v", err)
	}
	nInv, err := nf.Inv()
	if err != nil {
		t.Fatalf("Inv(norm): %v", err)
	}
	want := dn.Mul(nInv)

	diff := got.Add(want.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !algebraicFunctionIsZero(diff) {
		t.Fatalf("c(z)=1 trace = %v, want Norm'/Norm = %v", got.Rep, want.Rep)
	}
}
