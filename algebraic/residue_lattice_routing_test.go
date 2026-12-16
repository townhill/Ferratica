package algebraic

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// TestResidueLatticeRoutesOverKForAlgebraicConstant is the ROUTING regression for
// Ferratica-0e20.
//
// The coefficient-field machinery (BuildCommonResidueFieldOverK / CertifyCommonResidueLatticeOverK)
// was built and unit-tested in stage 5, but nothing in the integration pipeline ever called it:
// TryMixedResidueLatticeCertificateOutcome went through the rational entry point, which opens with
// FactorUnivariateQ and fails outright on a residue polynomial over K = Q(sqrt3) with
//
//	BuildCommonResidueField: factor R: constant term must be constant
//
// Every stage-5/6/7 test passed while the integral could not reach any of them, because those
// tests feed Rz and the orbits DIRECTLY into the stage under test. This test closes that hole by
// pinning the dispatch itself: the rational path must fail on this input AND the dispatcher must
// still certify the lattice. Unwiring the K path fails this test even though every stage test
// keeps passing.
func TestResidueLatticeRoutesOverKForAlgebraicConstant(t *testing.T) {
	Rz, _, field := welzResiduePolynomial(t)

	// Precondition: this really is the K != Q case.
	if polynomial.PolyOverFieldHasRationalCoeffs(Rz) {
		t.Fatalf("expected a residue polynomial with coefficients outside Q, got %v", Rz)
	}
	if !residuePolynomialNeedsCoefficientField(Rz, field) {
		t.Fatalf("dispatcher does not classify R as needing the coefficient-field path")
	}

	// The rational entry point must FAIL here. If it ever starts succeeding this test is no
	// longer pinning the defect, and the assertion below would pass for the wrong reason.
	if _, _, ok, err := CertifyCommonResidueLattice(Rz, 100000, 60*time.Second); ok && err == nil {
		t.Fatalf("rational entry point unexpectedly certified R over K; this test no longer pins the routing defect")
	}

	bundle, status, ok, err, overKField := certifyResidueLatticeForField(Rz, field, 60*time.Second)
	if err != nil {
		t.Fatalf("certifyResidueLatticeForField: %v", err)
	}
	if !ok || bundle == nil {
		t.Fatalf("residue lattice declined for K != Q: status=%q", status)
	}
	if overKField == nil {
		t.Fatalf("lattice certified but NOT through the coefficient-field route; downstream stages would lose K")
	}
	if bundle.Field == nil || bundle.Field.SF == nil {
		t.Fatalf("certified bundle carries no common residue field")
	}
	if bundle.Lattice == nil {
		t.Fatalf("certified bundle carries no residue lattice")
	}

	// Hand-verified in the plan: the nonzero part of R is z^6 + C, whose roots are
	// rho*zeta_6^k -- six residues spanning a TWO-dimensional Q-space, because
	// 1 + zeta_3 + zeta_3^2 = 0 forces rho*zeta = rho + rho*zeta^2. Trager's Q-basis step
	// (p.277) therefore yields rank 2, i.e. two candidate divisors rather than six.
	if bundle.Lattice.Rank != 2 {
		t.Fatalf("residue lattice rank = %d, want 2 (the hand-verified <rho, rho*zeta^2> span)", bundle.Lattice.Rank)
	}
	if got := len(bundle.Field.Roots); got != 6 {
		t.Fatalf("nonzero residue count = %d, want 6", got)
	}
}

// TestResidueLatticeRationalPathUnchanged pins that the dispatcher does not disturb the ordinary
// rational case: a residue polynomial with rational coefficients must not be classified as
// needing the coefficient field, whether or not a field is supplied.
func TestResidueLatticeRationalPathUnchanged(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// z^2 + z + 1 over Q.
	Rz := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", one, 1)).
		Add(polynomial.NewPolyOverFieldConst(one))

	if residuePolynomialNeedsCoefficientField(Rz, nil) {
		t.Fatalf("rational R with no field must not route to the coefficient-field path")
	}

	// With a genuine algebraic-constant field present, a RATIONAL R must still stay on the
	// rational path -- the dispatch keys on where R's coefficients live, not on the field alone.
	_, _, field := welzResiduePolynomial(t)
	if residuePolynomialNeedsCoefficientField(Rz, field) {
		t.Fatalf("rational R must stay on the rational path even when K != Q is available")
	}
}
