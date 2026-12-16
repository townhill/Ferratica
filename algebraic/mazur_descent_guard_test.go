package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Regression for Ferratica-2e36: the Mazur torsion bound was applied without establishing
// its hypothesis.
//
// THE BUG. principalDivisorGeneratorWithOrder searches orders l = 1..12 and, on exhausting them,
// returns a NonElementaryLogPartError asserting the class is NON-TORSION. That inference is
// Mazur's theorem, which bounds the order of a torsion point in E(Q) by 12, and it is valid ONLY
// for a class in J(Q). The function guarded only on genus == 1.
//
// WHY THAT WOULD BE A WRONG ANSWER, not a missed one. Over a number field the uniform bound is
// degree-dependent (Merel, Parent), and orders above 12 occur already over QUADRATIC fields:
// order 16 over Q(sqrt(-15)) and order 18 over Q(sqrt(33)). For a class of exact order 16, every
// rung l = 1..12 is genuinely non-principal while 16[D] = 0 -- the class IS torsion, the
// logarithmic part IS elementary (coefficient scaled by 1/16, argument the generator of 16D), and
// the certificate asserts the opposite.
//
// A CURVE OVER Q IS NOT ENOUGH. Bruin-Najman: elliptic curves over quadratic fields with a C_16
// subgroup are base changes of curves defined over Q. "The curve equation has rational
// coefficients" therefore does not license Mazur. What must be proved is the field of definition
// of the CLASS, which is what DivisorDescent records.
//
// SCOPE OF THESE TESTS, stated plainly. No fixture in this repository currently exhausts all
// twelve rungs with every rung exactly decided -- searched across the Mordell cubic y^3 = x^2+1
// with finite places x+c for c in {0,+-1,+-2,+-3,5} at multiplicities 1..3, every case came back
// either FOUND (order 1 or 2) or undecided. That matches the bead's "LATENT, not currently
// triggered" classification and means the certificate path cannot be driven end to end from here.
// These tests therefore pin the guard at the level it CAN be verified: the descent certificate's
// default, its propagation rules, and the ambient-field proof obligation. The end-to-end
// counterexample -- a Q-defined genus-one curve whose class acquires exact order 16 only over a
// quadratic extension -- is recorded as the mathematical target for a later integration test.

// TestDivisorDescentFailsClosed pins the default. Anything that has not PROVED descent must not be
// able to license a Q-only conclusion, so the zero value has to be Unknown.
func TestDivisorDescentFailsClosed(t *testing.T) {
	d := NewDivisor(nil)
	if d.Descent != DivisorDescentUnknown {
		t.Fatalf("NewDivisor must default to DivisorDescentUnknown so unproved provenance fails "+
			"closed, got %v", d.Descent)
	}
	if DivisorDescentUnknown != 0 {
		t.Fatal("DivisorDescentUnknown must be the zero value, or a zero-initialised Divisor " +
			"would silently claim a descent proof it does not have")
	}
}

// TestDivisorDescentPropagation covers the transformations the ladder actually applies, and the
// one it must NOT carry the certificate through.
func TestDivisorDescentPropagation(t *testing.T) {
	// Scaling preserves descent: the Galois action is a group homomorphism, so [D] in J(Q)
	// implies n[D] in J(Q). This is required -- the ladder scales the target at every rung, and
	// dropping the proof there would disable the certificate entirely.
	q := markDivisorDescentQ(NewDivisor(nil))
	if got := scaleDivisorCoeffs(q, 7); got.Descent != DivisorDescentQ {
		t.Fatalf("scaling must preserve a proved descent, got %v", got.Descent)
	}

	// Scaling must not UPGRADE a number-field class.
	nf := NewDivisor(nil)
	nf.Descent = DivisorDescentNumberField
	if got := scaleDivisorCoeffs(nf, 3); got.Descent != DivisorDescentNumberField {
		t.Fatalf("scaling must not upgrade a number-field divisor to Q, got %v", got.Descent)
	}

	// Nor an unknown one.
	if got := scaleDivisorCoeffs(NewDivisor(nil), 5); got.Descent != DivisorDescentUnknown {
		t.Fatalf("scaling must not invent a descent proof, got %v", got.Descent)
	}
}

// TestAmbientFieldRationalityIsConservative checks the second half of the descent proof.
//
// A rational residue alone does NOT prove the class descends: an automorphism of Qbar/Q fixes a
// rational residue while still moving the coefficients of the curve or differential when those
// live over a proper extension. So the ambient constant field must be Q, and missing information
// must read as "not proved" rather than "fine".
func TestAmbientFieldRationalityIsConservative(t *testing.T) {
	if ambientFieldIsRationalOverQ() {
		t.Fatal("no field supplied is not a proof of rationality; the check must be conservative")
	}
	if ambientFieldIsRationalOverQ(nil) {
		t.Fatal("a nil field is not a proof of rationality")
	}
	if ambientFieldIsRationalOverQ(nil, nil) {
		t.Fatal("nil fields are not a proof of rationality")
	}
}

// TestMazurLadderStillFindsPositiveOrders is the non-vacuity guard, and the most important
// regression here: the fix must not have been achieved by disabling the search.
//
// Finding a generator for l*D proves l[D] = 0 over ANY field, so positive discoveries are sound
// regardless of provenance and must remain UNGATED. This is the order-2 class on the Mordell
// cubic, and it must still be found with the descent certificate absent.
func TestMazurLadderStillFindsPositiveOrders(t *testing.T) {
	ext, basis := mordellCubicExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xPrime := polynomial.NewPolyOverFieldMonomial("x", one, 1)
	P := Place{Kind: PlaceFinite, Prime: xPrime, BranchIdx: 0}
	inf := InfinitePlace(ext)

	d := NewDivisor(ext)
	d.AddPlace(P, 1)
	d.AddPlace(inf, -1)
	if d.Descent != DivisorDescentUnknown {
		t.Fatalf("precondition: this divisor carries no descent proof, got %v", d.Descent)
	}

	gen, order, ok, err := principalDivisorGeneratorWithOrder(basis, d)
	if err != nil || !ok || gen == nil {
		t.Fatalf("a POSITIVE discovery must not be gated on descent -- l[D]=0 is provable over "+
			"any field. ok=%v err=%v", ok, err)
	}
	if order != 2 {
		t.Fatalf("order = %d, want 2 (E(Q) = Z/2 on y^3 = x^2+1)", order)
	}
}

// TestMazurCertificateNeverEmittedWithoutDescent sweeps the divisors reachable on this curve and
// asserts that none of them produces the Q-only certificate while carrying no descent proof.
//
// Weaker than an exhausting fixture would be -- see the scope note above -- but it does pin the
// invariant across every class this curve can currently present to the ladder.
func TestMazurCertificateNeverEmittedWithoutDescent(t *testing.T) {
	ext, basis := mordellCubicExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	inf := InfinitePlace(ext)

	for _, shift := range []int64{0, 1, -1, 2, -2, 3, -3, 5} {
		for _, mult := range []int{1, 2, 3} {
			pr := polynomial.NewPolyOverFieldMonomial("x", one, 1).
				Add(polynomial.NewPolyOverFieldConst(
					polynomial.NewRationalConst(big.NewRat(shift, 1))))
			d := NewDivisor(ext)
			d.AddPlace(Place{Kind: PlaceFinite, Prime: pr, BranchIdx: 0}, mult)
			d.AddPlace(inf, -mult)

			_, _, _, err := principalDivisorGeneratorWithOrder(basis, d)
			var nonElem *NonElementaryLogPartError
			if errors.As(err, &nonElem) {
				t.Fatalf("Mazur certificate emitted for x%+d (mult %d) with NO descent proof.\n"+
					"Exhausting orders 1..12 certifies non-torsion only in J(Q); over a quadratic "+
					"field a class of order 16 or 18 passes every rung and is still torsion.\n"+
					"got: %v", shift, mult, err)
			}
		}
	}
}
