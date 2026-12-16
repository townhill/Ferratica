package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-bb8w: the per-place verification in divisorMatchesAtPlaces can only
// interrogate places the Puiseux enumeration produced, and that enumeration silently omits
// branches with irrational leading coefficients and places of residue degree > 1
// (Ferratica-q4zy). A candidate with a zero or pole at an omitted place passes it.
//
// The norm has no such blind spot: v_p(Norm(f)) = sum over ALL places P above p of f_P*v_P(f).
// normSupportWithinTarget uses that to impose a necessary condition -- every finite prime under
// a zero or pole of f must lie in the target's support -- which is independent of how many
// branches were enumerated.
//
// WORKED CASE, on y^2 = x^3 + x. The place over x = 0 is the 2-torsion point (0,0), and
//
//	div(x) = 2*P_0 - 2*inf,   div(y) = P_0 + Q - 3*inf,
//
// where Q is the degree-2 place over x^2 + 1 (the other two 2-torsion points, conjugate over Q).
// So x realises 2*P_0 - 2*inf and y does NOT realise P_0 - inf: it drags in Q. Norm(y) = -(x^3+x)
// = -x*(x^2+1), and x^2+1 is exactly the prime under Q -- visible in the norm even though the
// rational-only branch machinery never enumerates Q itself.
func TestNormSupportRejectsGeneratorWithUnenumeratedSupport(t *testing.T) {
	basis, _ := ellipticBasisY2EqX3PlusX(t)
	ext := basis.Extension

	xPrime := polynomial.NewPolyOverFieldVar("x")
	P0 := Place{Kind: PlaceFinite, Prime: xPrime, BranchIdx: 0}
	inf := InfinitePlace(ext)

	xf := NewAlgebraicFunction(polynomial.NewPolyOverFieldVar("x"), ext)
	yf := NewAlgebraicFunction(polynomial.NewPolyOverFieldVar("y"), ext)

	// The prime x^2+1 under Q must not even be enumerable as a rational branch; if it becomes
	// so, this test still holds but the blind spot it guards has closed.
	t.Run("y is rejected for P_0 - inf", func(t *testing.T) {
		target := NewDivisor(ext)
		target.AddPlace(P0, 1)
		target.AddPlace(inf, -1)

		ok, err := normSupportWithinTarget(yf, target, ext)
		if err != nil {
			t.Fatalf("normSupportWithinTarget: %v", err)
		}
		if ok {
			t.Fatalf("y has a zero at the degree-2 place over x^2+1, which is not in the " +
				"target support; Norm(y) = -x*(x^2+1) shows it")
		}
		matched, merr := divisorMatchesAtPlaces(yf, target, basis)
		if merr == nil && matched {
			t.Fatalf("divisorMatchesAtPlaces accepted y as a generator of P_0 - inf")
		}
	})

	// Positive control: x really does realise 2*P_0 - 2*inf, and the check must not reject it.
	t.Run("x is accepted for 2P_0 - 2inf", func(t *testing.T) {
		target := NewDivisor(ext)
		target.AddPlace(P0, 2)
		target.AddPlace(inf, -2)

		ok, err := normSupportWithinTarget(xf, target, ext)
		if err != nil {
			t.Fatalf("normSupportWithinTarget: %v", err)
		}
		if !ok {
			t.Fatalf("Norm(x) = x^2 is supported entirely on the target prime x; a genuine " +
				"generator must never be rejected")
		}
		matched, merr := divisorMatchesAtPlaces(xf, target, basis)
		if merr != nil || !matched {
			t.Fatalf("divisorMatchesAtPlaces rejected the true generator x: matched=%v err=%v",
				matched, merr)
		}
	})

	// THE CASE THAT MOTIVATES THE CHECK: a candidate whose valuations at every ENUMERATED
	// place match the target exactly, while its extra zeros and poles sit on degree-2 places
	// that the rational-only branch machinery never enumerates.
	//
	//	f = x*(x^2+1)/(x^2+4)
	//
	// v_{P_0}(f) = 2 and v_inf(f) = -2, exactly the target, so the per-place loop accepts it.
	// But f also vanishes at the degree-2 place over x^2+1 and has poles over x^2+4, so
	// div(f) != 2*P_0 - 2*inf. Norm(f) = x^2*(x^2+1)^2/(x^2+4)^2 exposes both primes.
	t.Run("extra support on unenumerated degree-2 places is rejected", func(t *testing.T) {
		target := NewDivisor(ext)
		target.AddPlace(P0, 2)
		target.AddPlace(inf, -2)

		xv := polynomial.NewPolyVar("x")
		one := polynomial.NewPolyConst(big.NewRat(1, 1))
		four := polynomial.NewPolyConst(big.NewRat(4, 1))
		num := xv.Mul(xv.Mul(xv).Add(one)) // x*(x^2+1)
		den := xv.Mul(xv).Add(four)        // x^2+4
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(num, den)), ext)

		// The per-place evidence agrees with the target -- this is the blind spot.
		if v, err := valuationAtPlaceWithPuiseux(f, P0, basis); err != nil || v != 2 {
			t.Fatalf("v_P0(f) = %d (err %v), want 2: the fixture must actually pass the "+
				"per-place check, or it does not exercise the norm condition", v, err)
		}
		if v, err := valuationAtPlaceWithPuiseux(f, inf, basis); err != nil || v != -2 {
			t.Fatalf("v_inf(f) = %d (err %v), want -2", v, err)
		}

		ok, err := normSupportWithinTarget(f, target, ext)
		if err != nil {
			t.Fatalf("normSupportWithinTarget: %v", err)
		}
		if ok {
			t.Fatalf("f vanishes over x^2+1 and has poles over x^2+4, neither in the target " +
				"support; Norm(f) = x^2*(x^2+1)^2/(x^2+4)^2 shows both")
		}
		if matched, merr := divisorMatchesAtPlaces(f, target, basis); merr == nil && matched {
			t.Fatalf("divisorMatchesAtPlaces accepted a candidate whose divisor differs from " +
				"the target at places the enumeration never produced")
		}
	})
}
