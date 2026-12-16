package algebraic

import (
	"math/big"
	"strconv"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-htue: the first/second-kind obstruction certificate used to decline every
// hyperelliptic curve of genus >= 3. That was a scope gate, not a capability limit -- the
// certificate is written throughout in terms of g, and the holomorphic basis of y^2 = f is
// classical and genus-uniform:
//
//	f squarefree of degree d  =>  g = floor((d-1)/2)  and  Omega_1 = span{x^j dx/y : 0 <= j <= g-1}.
//
// The code represents dx/y by the coefficient function y/f (valid since 1/y = y/f on the curve),
// so the basis it emits is {x^j * y/f}.
//
// AN OFF-BY-ONE HERE IS FAIL-CLOSED, which is why the size assertion below is worth having on its
// own: CertifyFirstSecondKindObstruction rejects any basis with len != g, so emitting one element
// too many or too few DISABLES the certificate rather than producing a wrong verdict.

func hyperellipticCurve(t *testing.T, d int) (*AlgebraicExtension, *IntegralBasis) {
	t.Helper()
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	radicand := polynomial.PolyPow(x, d).Add(one) // x^d + 1, squarefree for every d here
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			radicand.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis for y^2 = x^%d+1: %v", d, err)
	}
	return ext, basis
}

// TestHyperellipticHolomorphicBasisMatchesGenus pins dim Omega_1 = g = floor((d-1)/2) across the
// hyperelliptic family, through and past the old g <= 2 cap.
func TestHyperellipticHolomorphicBasisMatchesGenus(t *testing.T) {
	for _, tc := range []struct {
		d       int
		wantGen int
	}{
		{3, 1}, {4, 1}, // elliptic
		{5, 2}, {6, 2}, // genus 2 -- the old ceiling
		{7, 3}, {8, 3}, // genus 3 -- declined before htue
		{9, 4}, {10, 4}, // genus 4
	} {
		tc := tc
		t.Run("y^2=x^"+strconv.Itoa(tc.d)+"+1", func(t *testing.T) {
			_, basis := hyperellipticCurve(t, tc.d)
			if g := Genus(basis); g != tc.wantGen {
				t.Fatalf("y^2 = x^%d+1 has genus %d, want floor((d-1)/2) = %d", tc.d, g, tc.wantGen)
			}
			w1s, ok := knownHolomorphicBasis(basis)
			if !ok {
				t.Fatalf("no holomorphic basis for y^2 = x^%d+1 (genus %d)", tc.d, tc.wantGen)
			}
			if len(w1s) != tc.wantGen {
				t.Fatalf("dim Omega_1 = %d for y^2 = x^%d+1, want g = %d", len(w1s), tc.d, tc.wantGen)
			}
		})
	}
}

// TestHyperellipticObstructionCertificateBothDirections is the soundness oracle, and it is the
// one that matters: a certificate that fired on everything would also "pass" the size test above.
//
//	POSITIVE. dx/y is a first-kind (holomorphic) differential, and a nonzero holomorphic
//	  differential on a curve of genus >= 1 is never exact -- an antiderivative would be
//	  everywhere regular, hence constant. The certificate must produce that verdict at every
//	  genus, including 3 and 4 where it previously declined.
//
//	NEGATIVE. d(y)/dx = (d/2)*x^(d-1)/y, so (d/2)*x^(d-1)*dx/y is EXACT with primitive
//	  y = sqrt(x^d+1). The certificate must DECLINE it -- it asserts non-elementarity, so
//	  firing here would be a wrong verdict, not a missed one.
func TestHyperellipticObstructionCertificateBothDirections(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")

	for _, d := range []int{3, 4, 5, 6, 7, 8, 9, 10} {
		d := d
		t.Run("y^2=x^"+strconv.Itoa(d)+"+1", func(t *testing.T) {
			ext, basis := hyperellipticCurve(t, d)
			M, okM := extensionRadicand(ext)
			if !okM {
				t.Fatalf("no radicand for y^2 = x^%d+1", d)
			}
			// omega = 1/y, i.e. the coefficient function y/M: the differential dx/y.
			omega := NewAlgebraicFunction(
				polynomial.NewPolyOverFieldMonomial("y",
					polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), M), 1), ext)

			cert, ok, err := CertifyFirstSecondKindObstruction(omega, basis, D)
			if err != nil {
				t.Fatalf("CertifyFirstSecondKindObstruction(dx/y): %v", err)
			}
			if !ok || cert == nil {
				t.Fatalf("dx/y on y^2 = x^%d+1 (genus %d) is holomorphic and therefore never "+
					"exact, but the certificate declined", d, Genus(basis))
			}

			// (d/2)*x^(d-1)*dx/y = d(y), exact.
			xPow := polynomial.NewPolyVar("x")
			for k := 1; k < d-1; k++ {
				xPow = xPow.Mul(polynomial.NewPolyVar("x"))
			}
			scale := polynomial.NewRationalFunc(xPow, polynomial.NewPolyConst(big.NewRat(1, 1))).
				Mul(polynomial.NewRationalFunc(
					polynomial.NewPolyConst(big.NewRat(int64(d), 2)),
					polynomial.NewPolyConst(big.NewRat(1, 1))))
			exactOmega := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(scale), ext).Mul(omega)

			if _, ok, err := CertifyFirstSecondKindObstruction(exactOmega, basis, D); err == nil && ok {
				t.Fatalf("(%d/2)*x^%d*dx/y on y^2 = x^%d+1 is EXACT with primitive y, but the "+
					"certificate asserted non-elementarity", d, d-1, d)
			}
		})
	}
}
