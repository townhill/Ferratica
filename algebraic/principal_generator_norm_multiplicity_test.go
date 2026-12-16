package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// A principal-divisor generator must have the target's divisor, not merely agree with it at the
// places the Puiseux enumeration happened to find (Ferratica-uufb).
//
// divisorMatchesAtPlaces checks orders place by place, and it can only interrogate places
// ComputePuiseuxPlacesAbove produced. That enumeration expands branches with ℚ-rational
// coefficients, so over x = 0 on y^3 = 1-x^3 it finds only y = 1 and misses y = w and y = w^2 --
// ONE place where the extension has degree 3. The per-branch loop then verifies nothing about the
// missing two and the prime is skipped, which reads as "no objection".
//
// The consequence was a wrong generator, not a missed one. For int dx/(x*y) the residue 1 sits at
// the single place P_0 = (0,1), so the divisor is P_0 (completed to P_0 - Q_0). The function x was
// accepted for it at order 1, although div(x) = P_0+P_1+P_2 - (Q_0+Q_1+Q_2), and the log part came
// back as log(x) carrying residues at P_1 and P_2 that the integrand does not have. The exact
// derivative gate rejected the assembly downstream, so no wrong answer shipped -- but the whole
// multi-orbit log part was lost with it.
//
// The norm has no such blind spot: v_p(Norm(f)) = sum over P|p of f_P*v_P(f) counts every place
// above p. Over a degree-one prime the expected value is exact, because an enumerated place has a
// rational branch (hence residue field ℚ and f_P = 1) and an unmentioned place must contribute
// v_P(f) = 0. Here that is 3 against an expected 1.

// fermatCubicBasis builds y^3 = 1 - x^3 (the Fermat cubic, genus 1).
func fermatCubicBasis(t *testing.T) *IntegralBasis {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// y^3 + x^3 - 1
	x3 := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Mul(polynomial.NewPolyVar("x")),
		polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(x3)).
		Sub(polynomial.NewPolyOverFieldConst(one))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil || basis == nil {
		t.Fatalf("integral basis for y^3 = 1-x^3: %v", err)
	}
	return basis
}

func TestNormMultiplicityRejectsWholeFibreGenerator(t *testing.T) {
	basis := fermatCubicBasis(t)
	ext := basis.Extension

	// target = 1*P_0, the single place over x = 0 with y = 1.
	prime := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 1)
	target := NewDivisor(ext)
	target.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 0}, 1)

	// x itself: vanishes to order 1 at P_0 as the target asks, but ALSO at the two conjugate
	// places over x = 0, so its divisor is the whole fibre and it is not a generator.
	xFunc := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))), ext)

	ok, err := normMultiplicityMatchesTarget(xFunc, target, ext)
	if err != nil {
		t.Fatalf("normMultiplicityMatchesTarget: %v", err)
	}
	if ok {
		t.Fatal("x accepted as a generator of P_0: the whole-fibre divisor was not detected")
	}

	// And the full check must reject it too, which is the behaviour that matters.
	match, err := divisorMatchesAtPlaces(xFunc, target, basis)
	if err != nil {
		t.Fatalf("divisorMatchesAtPlaces: %v", err)
	}
	if match {
		t.Fatal("divisorMatchesAtPlaces accepted x as a generator of P_0")
	}

	// The generator search must not return x (the whole fibre) for P_0 - inf_0, and whatever it
	// does return must be a REAL generator of l*(P_0 - inf_0).
	//
	// This used to pin "found == false": the incomplete heuristic span lost every generator, so the
	// search found nothing at any order up to the Mazur bound. That was an artifact, not a theorem.
	// On this curve (y^3 = 1 - x^3, the Fermat cubic, the image of y^3 = x^3 + 1 under x -> -x) the
	// three rational points (0,1), (1,0) and the rational place at infinity sum to zero in a group of
	// order 3 (E(Q) = Z/3, riemann_roch_hess_test.go derives it from div(y-1) = 3P - R - R2 and
	// div(y-x) = 2R - R2), so P_0 - inf_0 is a class of order EXACTLY 3 and a generator of
	// 3(P_0 - inf_0) exists. The exact route (Ferratica-2uww) finds it. The pin's real
	// purpose -- never accept the whole-fibre function x -- is kept, and strengthened: the returned
	// function must have exactly the divisor order*(P_0 - inf_0), checked independently of the
	// search by (a) an exact Puiseux expansion at P_0 (order 3), (b) its exact norm c*x^3 (zeros
	// only over x = 0, total 3 = the order already used up at P_0) and (c) its membership in the
	// exact L(-3(P_0 - inf_0)) of weighted degree 0, which forces (gen) = 3(P_0 - inf_0).
	gen, order, found, err := principalDivisorGeneratorWithOrder(basis, target)
	if err != nil {
		t.Fatalf("principalDivisorGeneratorWithOrder: %v", err)
	}
	if !found {
		t.Fatalf("no generator found: P_0 - inf_0 is 3-torsion on the Fermat cubic, so 3(P_0 - inf_0) has one")
	}
	if order != 3 {
		t.Fatalf("order %d, want exactly 3 (P_0 != inf_0 on a genus-1 curve, so the class is not trivial; E(Q) has order 3)", order)
	}
	if hessSpansEqual(t, []*AlgebraicFunction{gen}, []*AlgebraicFunction{xFunc}) {
		t.Fatalf("the whole-fibre function x was returned as the generator")
	}
	// (a) exact order 3 at P_0.
	if v, okv := hessSeriesValuation(gen, ext, 0, 0); !okv || v != 3 {
		t.Errorf("exact Puiseux order of the generator at P_0 = %d (ok=%v), want 3", v, okv)
	}
	// (b) norm = c * x^3.
	norm, nerr := gen.Norm()
	if nerr != nil {
		t.Fatalf("Norm: %v", nerr)
	}
	nn, nd, okn := hessRFToDense(norm, "x")
	if !okn || hzDeg(nd) != 0 || hzDeg(nn) != 3 || !hzIsZero(hzSub(nn, hzShiftUp(hzConst(hzLead(nn)), 3))) {
		t.Errorf("Norm(generator) = %v, want c*x^3", norm)
	}
	// (c) membership in the exact L(-3(P_0 - inf_0)).
	inf0 := InfinitePlace(ext)
	scaled := NewDivisor(ext)
	scaled.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 0}, -3)
	scaled.AddPlace(inf0, 3)
	exactSpace, _, _, okE, errE := hessRiemannRochBasis(scaled, basis)
	if errE != nil || !okE || len(exactSpace) != 1 {
		t.Fatalf("exact L(3 inf_0 - 3 P_0): ok=%v err=%v dim=%d, want dimension 1", okE, errE, len(exactSpace))
	}
	if !hessSpansEqual(t, []*AlgebraicFunction{gen}, exactSpace) {
		t.Errorf("the generator is not the element of the exact L(3 inf_0 - 3 P_0)")
	}
}

// TestNormMultiplicityAcceptsGenuineGenerator pins the other direction: the check must not reject
// a function whose divisor really is the target, or it would silently narrow every construction
// that depends on it. div(x) over the prime x IS the whole fibre, so ask for exactly that.
func TestNormMultiplicityAcceptsGenuineGenerator(t *testing.T) {
	basis := fermatCubicBasis(t)
	ext := basis.Extension
	prime := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 1)

	xFunc := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))), ext)

	// Norm(x) = x^3, so the total order over the prime x is 3: a target asking for 3 must pass.
	target := NewDivisor(ext)
	target.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 0}, 3)
	ok, err := normMultiplicityMatchesTarget(xFunc, target, ext)
	if err != nil {
		t.Fatalf("normMultiplicityMatchesTarget: %v", err)
	}
	if !ok {
		t.Fatal("rejected a target whose order over the prime matches the norm exactly")
	}
}

// TestNormMultiplicityIgnoresHigherDegreePrimes pins the scope. Over a prime of degree > 1 the
// residue degrees are not pinned by the rational-branch argument, so the expected norm order would
// be a guess; the check must stay silent there rather than reject on one.
func TestNormMultiplicityIgnoresHigherDegreePrimes(t *testing.T) {
	basis := fermatCubicBasis(t)
	ext := basis.Extension
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// x^2 + x + 1, irreducible over Q.
	quad := polynomial.NewPolyOverFieldMonomial("x", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("x", one, 1)).
		Add(polynomial.NewPolyOverFieldConst(one))
	target := NewDivisor(ext)
	target.AddPlace(Place{Kind: PlaceFinite, Prime: quad, BranchIdx: 0}, 1)

	xFunc := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))), ext)
	ok, err := normMultiplicityMatchesTarget(xFunc, target, ext)
	if err != nil {
		t.Fatalf("normMultiplicityMatchesTarget: %v", err)
	}
	if !ok {
		t.Fatal("degree-2 prime was judged, but the check has no exact expectation there")
	}
}
