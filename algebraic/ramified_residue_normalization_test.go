package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-oljs / tk9j: the residue, the place count and the principality order l only
// give a correct coefficient TOGETHER. Both integrals below are correct today AND were correct
// before the ramification work — by cancellation of two errors — so a green pipeline proves
// nothing on its own. These tests pin the INTERMEDIATE triple against the hand computation.
//
// y² = x³ (cusp), ∫dx/x: normalise x = t², y = t³. Then f dx = 2 dt/t, so the residue at the
// single place over x = 0 is 2, δ(2) is that place with multiplicity one, and div(x) = 2(P − Q)
// gives l = 2. The term is (2/2)·log(x) = log(x).
//
// y² = x³ + x (genus 1), ∫dx/x: the place over x = 0 is the 2-torsion point (0,0), so again
// e = 2, the residue is 2, and div(x) = 2P − 2P_∞ gives l = 2 and the term log(x).

func ramifiedTripleFixture(t *testing.T, radicand *polynomial.PolyOverField) (*IntegralBasis, *AlgebraicExtension) {
	t.Helper()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			radicand.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	return basis, ext
}

func TestRamifiedResidueDivisorOrderTriple(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")

	// wantOrder is the LEAST l with l*D principal. On the genus-1 curve y^2 = x^3 + x the class
	// P - P_inf is the 2-torsion point (0,0): l = 2, generator x. On the cusp y^2 = x^3, a RATIONAL
	// curve (x = t^2, y = t^3, t = y/x), P - Q is already principal -- div(y/x) = P - Q -- so the
	// least l is 1, with the term (z/l) log(gen) = 2 log(y/x) = log(x). The pin used to say l = 2
	// there because the incomplete heuristic span could not produce y/x (a pole at the cusp in
	// raw y-coordinates) and only reached x at order 2; (z, l) = (2, 2) with generator x and
	// (2, 1) with generator t name the same function up to a square, exactly as
	// TestRamifiedLogPartDerivativeIsExact records for y^3 = x^2. Ferratica-2uww: the exact
	// Riemann-Roch space contains y/x, so the true least order is found.
	cases := []struct {
		name        string
		radicand    *polynomial.PolyOverField
		wantRam     int
		wantResidue int64
		wantPlaces  int
		wantOrder   int
	}{
		{"y^2=x^3", polynomial.PolyPow(x, 3), 2, 2, 1, 1},
		{"y^2=x^3+x", polynomial.PolyPow(x, 3).Add(x), 2, 2, 1, 2},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			basis, ext := ramifiedTripleFixture(t, tc.radicand)

			denom := polynomial.NewPolyOverFieldVar("x")
			groups := residuePolynomialRamificationGroups(denom, ext)
			if len(groups) != 1 {
				t.Fatalf("pole prime x must fall in ONE ramification class, got %d", len(groups))
			}
			if _, ok := groups[tc.wantRam]; !ok {
				t.Fatalf("ramification classes %v, want the single class %d", groups, tc.wantRam)
			}

			// f = 1/x, i.e. A = 1 over denom = x. R(z) must report the TRUE residue.
			A := NewAlgebraicFunction(
				polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
			DPrime, Rz, _, err := computeResiduePolynomialWithRamification(A, denom, basis, nil, nil)
			if err != nil {
				t.Fatalf("computeResiduePolynomialWithRamification: %v", err)
			}
			val, evalErr := evalPolyOverFieldAtRat(Rz, "z", big.NewRat(tc.wantResidue, 1))
			if evalErr != nil || val == nil || !val.IsZero() {
				t.Fatalf("R(%d) = %v (err %v), want 0; R(z) = %v",
					tc.wantResidue, val, evalErr, Rz)
			}

			// The divisor is built from eq (4.10)'s scaled numerator, carries multiplicity one
			// per place, and its principality order supplies the l in z/l.
			scaledA := eq410Numerator(A, tc.wantRam)
			c := polynomial.NewRationalConst(big.NewRat(tc.wantResidue, 1))
			div, derr := residueDivisorWithPuiseux(scaledA, DPrime, denom, basis, c,
				polynomial.CreateBaseDiffOperator("x"))
			if derr != nil || div == nil {
				t.Fatalf("residueDivisorWithPuiseux: %v", derr)
			}
			if got := len(div.Coeffs); got != tc.wantPlaces {
				t.Fatalf("residue divisor has %d places, want %d: %v", got, tc.wantPlaces, div)
			}
			for pl, n := range div.Coeffs {
				if n != 1 {
					t.Fatalf("place %v carries multiplicity %d; Schultz's δ(z) collects places "+
						"with multiplicity ONE", pl, n)
				}
			}

			gen, order, ok, gerr := principalDivisorGeneratorWithOrder(basis, div)
			if gerr != nil || !ok || gen == nil {
				t.Fatalf("principalDivisorGeneratorWithOrder: ok=%v gen=%v err=%v", ok, gen, gerr)
			}
			if order != tc.wantOrder {
				t.Fatalf("principality order l = %d, want %d (gen = %v)", order, tc.wantOrder, gen)
			}

			// z/l * log(gen) must be log(x) whatever the generator: coefficient 1 with gen = x
			// (l = 2), coefficient 2 with gen = y/x = t, t^2 = x (l = 1, the cusp's rational
			// parametrization). Both are pinned.
			coeff := new(big.Rat).SetFrac64(tc.wantResidue, int64(order))
			wantCoeff := big.NewRat(1, 1)
			if tc.wantOrder == 1 {
				wantCoeff = big.NewRat(2, 1)
				yOverX := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y",
					polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x")), 1), ext)
				if !hessSpansEqual(t, []*AlgebraicFunction{gen}, []*AlgebraicFunction{yOverX}) {
					t.Fatalf("generator %v is not a multiple of y/x, the function with divisor P - Q", gen)
				}
			}
			if coeff.Cmp(wantCoeff) != 0 {
				t.Fatalf("z/l = %v, want %v", coeff, wantCoeff)
			}
		})
	}
}

// TestRamifiedLogPartDerivativeIsExact is the end-to-end half of the same oracle, and the one
// that is generator-independent: whichever generator the principality search finds, the emitted
// z/l must differentiate back to the integrand exactly.
//
// The coefficient alone is NOT a valid oracle across curves. On y³ = x² (a rational curve) both
// (z, l) = (3, 3) with generator x and (z, l) = (3, 1) with generator x/y = t are correct — they
// name the same function up to a cube — so only the derivative pins the answer.
func TestRamifiedLogPartDerivativeIsExact(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewRationalOne()

	for _, tc := range []struct {
		name     string
		deg      int
		radicand *polynomial.PolyOverField
	}{
		{"y^2=x^3", 2, polynomial.PolyPow(x, 3)},
		{"y^2=x^3+x", 2, polynomial.PolyPow(x, 3).Add(x)},
		{"y^3=x^2", 3, x.Mul(x)},
		{"y^2=x", 2, x},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			minPoly := polynomial.NewPolyOverFieldMonomial("y", one, tc.deg).
				Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
					tc.radicand.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
			ext := NewAlgebraicExtension(minPoly, "x", "y")
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			D := polynomial.CreateBaseDiffOperator("x")
			xRat := polynomial.NewRationalFunc(
				polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
			f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRat.Inv()), ext)

			terms, err := IntegrateLogPart(f, basis, D, nil, nil)
			if err != nil {
				t.Fatalf("IntegrateLogPart: %v", err)
			}
			if len(terms) == 0 {
				t.Fatalf("no log term for the ramified pole of dx/x")
			}
			verified, mismatch, verr := verifyLogPartDerivative(f, terms, basis, D)
			if verr != nil || !verified || mismatch {
				t.Fatalf("log part %v failed exact derivative verification: verified=%v mismatch=%v err=%v",
					terms, verified, mismatch, verr)
			}
		})
	}
}
