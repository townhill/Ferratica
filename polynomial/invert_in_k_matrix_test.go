package polynomial

import (
	"math/big"
	"testing"
)

// Regression for Ferratica-sujh.
//
// Inversion in K(x) = k(x)[z]/(P) used a classical extended Euclidean remainder sequence
// (polyOverFieldExtGCD, and PolyXGCD on the algebraic side). That is mathematically correct
// but returns a wildly unreduced result, because RationalFunc.Add/Mul cross multiply instead
// of reducing — a/b + c/d becomes (ad+cb)/(bd) even when b = d. Every remainder step then
// divides by a leading coefficient, so the coefficients swell and PolyMVGCD is handed
// ever-larger multivariate operands. For the degree-6 residue field of the cubic-radical
// family (27z⁶+4, from residues z = y/(2x−1) on y³ = 1−x³) that never returned.
//
// These tests pin the replacement: a multiplication-matrix solve, whose cost is fixed by
// deg(P) rather than by a remainder sequence, and whose output is in lowest terms.

// invKHelper inverts a and returns the reduced product a·a⁻¹ mod minPoly.
func invKHelper(t *testing.T, a, minPoly *PolyOverField, algVar string) (*PolyOverField, *PolyOverField) {
	t.Helper()
	inv, err := InvertModMinimalPolynomial(a, minPoly, algVar)
	if err != nil {
		t.Fatalf("InvertModMinimalPolynomial(%v) failed: %v", a, err)
	}
	prod := reduceModMinPoly(reduceModMinPoly(a, minPoly, algVar).Mul(inv), minPoly, algVar)
	return inv, prod
}

// TestInvertModMinimalPolynomial_ResidueFieldDegreeSix is the shape that hung: the degree-6
// residue field with constant coefficients.
func TestInvertModMinimalPolynomial_ResidueFieldDegreeSix(t *testing.T) {
	// P(z) = 27z⁶ + 4.
	P := NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(27, 1)), 6).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))))

	cases := []struct {
		name string
		a    *PolyOverField
	}{
		{
			// The element actually produced for this family.
			name: "162z^5-162z^3+108z",
			a: NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(162, 1)), 5).
				Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-162, 1)), 3)).
				Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(108, 1)), 1)),
		},
		{
			name: "z",
			a:    NewPolyOverFieldMonomial("z", NewRationalOne(), 1),
		},
		{
			name: "z^4-scaled",
			a:    NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(9, 16)), 4),
		},
		{
			name: "constant",
			a:    NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 3))),
		},
		{
			name: "z^5+z+1",
			a: NewPolyOverFieldMonomial("z", NewRationalOne(), 5).
				Add(NewPolyOverFieldMonomial("z", NewRationalOne(), 1)).
				Add(NewPolyOverFieldConst(NewRationalOne())),
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			inv, prod := invKHelper(t, tc.a, P, "z")
			if !polyOverFieldIsOne(prod) {
				t.Fatalf("a·a⁻¹ = %v, want 1 (a=%v, inv=%v)", prod, tc.a, inv)
			}
			if inv.Degree() >= P.Degree() {
				t.Fatalf("inverse degree %d not reduced below deg(P)=%d", inv.Degree(), P.Degree())
			}
		})
	}
}

// TestInvertModMinimalPolynomial_CoefficientsInQOfX covers the case the Euclidean route
// actually swelled on: coefficients that are rational functions of x, not constants.
func TestInvertModMinimalPolynomial_CoefficientsInQOfX(t *testing.T) {
	// The cube-root tower: y³ − (1 − x³), i.e. y³ + x³ − 1.
	x3 := NewPolyVar("x").Mul(NewPolyVar("x")).Mul(NewPolyVar("x"))
	constTerm := NewRationalFunc(x3.Add(NewPolyConst(big.NewRat(-1, 1))), polyOne)
	minPoly := NewPolyOverFieldMonomial("y", NewRationalOne(), 3).
		Add(NewPolyOverFieldConst(constTerm))

	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	cases := []struct {
		name string
		a    *PolyOverField
	}{
		{"y", NewPolyOverFieldMonomial("y", NewRationalOne(), 1)},
		{"y+x", NewPolyOverFieldMonomial("y", NewRationalOne(), 1).Add(NewPolyOverFieldConst(xRF))},
		{"x*y^2+1", NewPolyOverFieldMonomial("y", xRF, 2).Add(NewPolyOverFieldConst(NewRationalOne()))},
		{"y^2-x*y+x", NewPolyOverFieldMonomial("y", NewRationalOne(), 2).
			Add(NewPolyOverFieldMonomial("y", xRF.Neg(), 1)).
			Add(NewPolyOverFieldConst(xRF))},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			inv, prod := invKHelper(t, tc.a, minPoly, "y")
			if !polyOverFieldIsOne(prod) {
				t.Fatalf("a·a⁻¹ = %v, want 1 (a=%v, inv=%v)", prod, tc.a, inv)
			}
		})
	}
}

// TestInvertModMinimalPolynomial_RejectsNonInvertible checks that a zero divisor is reported
// rather than silently returning a wrong "inverse". The multiplication matrix is singular in
// that case, and a solver that reports free variables as zero would otherwise hand back
// something that fails a·a⁻¹ = 1.
func TestInvertModMinimalPolynomial_RejectsNonInvertible(t *testing.T) {
	// Reducible modulus: z² − 1 = (z−1)(z+1). Then z−1 is a zero divisor.
	P := NewPolyOverFieldMonomial("z", NewRationalOne(), 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))))
	a := NewPolyOverFieldMonomial("z", NewRationalOne(), 1).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))))

	if inv, err := InvertModMinimalPolynomial(a, P, "z"); err == nil {
		t.Fatalf("expected a zero divisor to be rejected, got inverse %v", inv)
	}

	// Zero is never invertible.
	if _, err := InvertModMinimalPolynomial(NewPolyOverFieldZero(), P, "z"); err == nil {
		t.Fatal("expected inverting zero to be rejected")
	}
}

// TestInvertModMinimalPolynomial_AgreesWithInvertInK checks the exported entry point and the
// InvertInK wrapper agree, so the RationalFunc-level API keeps its contract.
func TestInvertModMinimalPolynomial_AgreesWithInvertInK(t *testing.T) {
	P := NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(27, 1)), 6).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))))

	// a = z² + 2 as a RationalFunc in z.
	zz := NewPolyVar("z").Mul(NewPolyVar("z"))
	aRF := NewRationalFunc(zz.Add(NewPolyConst(big.NewRat(2, 1))), polyOne)

	got, err := InvertInK(aRF, P, "z")
	if err != nil {
		t.Fatalf("InvertInK failed: %v", err)
	}
	// Multiplying back in K must give 1.
	prod := MultiplyInK(aRF, got, P, "z")
	if prod == nil || !prod.Sub(NewRationalOne()).Simplify().IsZero() {
		t.Fatalf("InvertInK: a·a⁻¹ = %v, want 1", prod)
	}
}

func TestInvertInK_RationalDenominator(t *testing.T) {
	P := NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(27, 1)), 6).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))))

	zSquaredPlusTwo := NewPolyVar("z").Mul(NewPolyVar("z")).
		Add(NewPolyConst(big.NewRat(2, 1)))
	xPlusOne := NewPolyVar("x").Add(NewPolyConst(big.NewRat(1, 1)))
	a := NewRationalFunc(zSquaredPlusTwo, xPlusOne)

	inverse, err := InvertInK(a, P, "z")
	if err != nil {
		t.Fatalf("InvertInK failed: %v", err)
	}
	product := MultiplyInK(a, inverse, P, "z")
	if product == nil || !product.Sub(NewRationalOne()).Simplify().IsZero() {
		t.Fatalf("InvertInK: a*a^-1 = %v, want 1", product)
	}
}
