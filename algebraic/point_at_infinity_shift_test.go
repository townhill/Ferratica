package algebraic

// Unit tests for tryIntegrateByPointAtInfinityShift (Trager Ch.4 §4.2, printed p.265): moving a
// regular finite point to infinity by x = a0 + 1/s so that a Hermite remainder with a
// higher-order pole above x = infinity becomes an ordinary finite-pole remainder in s.
//
// The inputs are the Hermite remainders the pipeline actually hands over (in the normalised
// model y^2 = A x^2 + B), taken from the traces of the end-to-end integrands
//
//	int((3+2/x)^3/(2+5/x^2)^(5/2), x)   and   int((c+d/x)^2/(a+b/x^2)^(3/2), x),
//
// which printed "Non-elementary integral" before (Ferratica-1qub). Their finite residues
// are all zero; every residue sits at the two places over x = infinity, where the remainder
// still has poles of order > 1.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func TestPointAtInfinityShiftIntegratesHermiteRemainders(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")
	for _, tc := range []struct{ radicand, coeff string }{
		{"2*x^2+5", "(27*x+54)/(8*x^2+20)"},
		{"a*x^2+b", "(x*c^2+2*d*c)/(x^2*a^2+b*a)"},
	} {
		ext := rrmRadicalExt(t, 2, tc.radicand)
		h := rrmMonomial(ext, rrmRat(t, tc.coeff), 1)
		res, ok := tryIntegrateByPointAtInfinityShift(h, D, nil)
		if !ok || res == nil || !res.IsElementary {
			t.Fatalf("h = (%s)·y on y^2 = %s: shift declined (ok=%v res=%+v)", tc.coeff, tc.radicand, ok, res)
		}
		// The routine only returns results it verified exactly; check the contract from outside
		// too: h − D(rational part) must equal the sum of the log derivatives.
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatal(err)
		}
		dR, err := res.RationalPart.Deriv(D)
		if err != nil {
			t.Fatal(err)
		}
		rem := h.Add(dR.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
		verified, mismatch, verr := verifyLogPartDerivative(rem, res.LogTerms, basis, D, polynomial.NewDifferentialField("x"))
		if verr != nil || !verified || mismatch {
			t.Fatalf("h = (%s)·y on y^2 = %s: result does not verify (verified=%v mismatch=%v err=%v)", tc.coeff, tc.radicand, verified, mismatch, verr)
		}
	}
}

// Negative control: y^2 = x^3+1 is genus 1 and 1/y has no elementary antiderivative, so the shift
// must not fabricate one (its output is re-verified exactly, so ok=true would mean the gate is
// unsound).
func TestPointAtInfinityShiftDeclinesNonElementary(t *testing.T) {
	ext := rrmRadicalExt(t, 2, "x^3+1")
	h := rrmMonomial(ext, rrmRat(t, "1/(x^3+1)"), 1) // = 1/y
	if _, ok := tryIntegrateByPointAtInfinityShift(h, polynomial.CreateBaseDiffOperator("x"), nil); ok {
		t.Fatal("1/sqrt(x^3+1): the shift must decline a genus-1 non-elementary integrand")
	}
}

// ∫dx/(x·sqrt(A+B·x^2)): residues ±1/sqrt(A) at the places over x = 0, orbit A·z^2 − 1 (NOT
// monic). The argument y − A·z vanishes to order 2 there (the norm is −B·x^2), so the RootSum
// coefficient must be z/2 (Trager Ch.5 §5.3). The tangent-contact reader required a monic
// residue polynomial and left the coefficient at z — twice the residue — so the core only
// integrated these when a later repair route happened to apply, and never over Q(A).
func TestCoreQuadraticTangentCoefficientForNonMonicOrbit(t *testing.T) {
	for _, radicand := range []string{"2+5*x^2", "a+5*x^2", "3+b*x^2", "a+b*x^2"} {
		ext := rrmRadicalExt(t, 2, radicand)
		h := rrmMonomial(ext, rrmRat(t, "1/(x*("+radicand+"))"), 1) // = 1/(x·y)
		res, err := IntegrateWithField(h, nil, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x"))
		if err != nil || res == nil || !res.IsElementary || len(res.LogTerms) == 0 {
			t.Fatalf("∫dx/(x·sqrt(%s)): core did not integrate (err=%v res=%+v)", radicand, err, res)
		}
	}
}
