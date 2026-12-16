package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// The order ladder's torsion rung must emit a candidate whose FINITE divisor is exactly l*P_z
// (Ferratica-uufb).
//
// The l zero conditions the nullspace imposes only force ord_{P_z}(u) >= l. They say nothing about
// the other places over the same x, nor about zeros elsewhere, so the nullspace routinely contains
// functions with the right order at P_z and a divisor that is not l*P_z. On y^3 = 1-x^3 at the
// place (0,1) the l = 1 nullspace offers x BEFORE y-1, and
//
//	div(x) = P_0 + P_1 + P_2 - (Q_0 + Q_1 + Q_2)
//
// so Sum (alpha/l) log u would carry residues at P_1 and P_2 that the integrand has not got. The
// generator is y-1, at l = 3, where div(y-1) = 3*P_0 - (Q_0+Q_1+Q_2) and the coefficient 1/3 is
// right as well.
//
// The norm decides it exactly, because v_q(Norm(u)) counts every place above q -- including the
// two here that the Puiseux enumeration cannot represent, y = w and y = w^2 having irrational
// leading coefficients. Measured on the l = 3 rung of this curve the six nullspace candidates have
// norms x^9, -x^3, -x^6, -x^9, x^6-2x^3 and x^9-2x^6, so the condition Norm = c*(x-rho)^l leaves
// exactly one: y-1.

func fermatPlaceZeroOne(t *testing.T) (*IntegralBasis, *polynomial.RationalFunc, *polynomial.RationalFunc, *kArith) {
	t.Helper()
	basis := fermatCubicBasis(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	P := polynomial.NewPolyOverFieldMonomial("z", one, 1).
		Sub(polynomial.NewPolyOverFieldConst(one))
	k := &kArith{P: P, zVar: "z"}
	rho := polynomial.NewRationalConst(big.NewRat(0, 1))
	r := polynomial.NewRationalConst(big.NewRat(1, 1))
	return basis, rho, r, k
}

func TestLadderExactDivisorFilterSeparatesFibreFromGenerator(t *testing.T) {
	basis, rho, _, k := fermatPlaceZeroOne(t)
	ext := basis.Extension
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))

	xFunc := polynomial.NewPolyOverFieldConst(xRF)                   // x
	yMinus1 := polynomial.NewPolyOverFieldMonomial("y", one, 1).Sub( // y - 1
		polynomial.NewPolyOverFieldConst(one))

	cases := []struct {
		name string
		u    *polynomial.PolyOverField
		l    int
		want bool
		why  string
	}{
		{"x at l=1", xFunc, 1, false, "Norm(x) = x^3, so x vanishes on the whole fibre, not at P_0 alone"},
		{"y-1 at l=1", yMinus1, 1, false, "Norm(y-1) = -x^3: order 3 at P_0, so l = 1 is the wrong rung"},
		{"y-1 at l=2", yMinus1, 2, false, "same, and l = 2 would give the wrong coefficient"},
		{"y-1 at l=3", yMinus1, 3, true, "div(y-1) = 3*P_0 - (Q_0+Q_1+Q_2): the generator, at its own order"},
		// Judged in isolation the condition is weaker than div(u) = 3*P_0: x satisfies it,
		// because Norm(x) = x^3 counts three zeros over the prime x whatever their distribution.
		// It is sufficient for the ladder because candidates come from the nullspace and already
		// vanish to order >= l at P_z, which x does not at l = 3 -- it is not an l = 3 candidate
		// at all. Pinned so the contract is not misread as a standalone divisor test.
		{"x at l=3, outside the nullspace contract", xFunc, 3, true,
			"the norm counts three zeros over x; only the nullspace's order-3 condition excludes x"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := kCandidateFiniteDivisorIsExact(tc.u, ext, rho, tc.l, k)
			if got != tc.want {
				t.Fatalf("kCandidateFiniteDivisorIsExact(%s, l=%d) = %v, want %v (%s)",
					tc.u, tc.l, got, tc.want, tc.why)
			}
		})
	}
}

// TestLadderReturnsGeneratorNotFibre is the behavioural pin: the search itself must now come back
// with y-1 at l = 3 instead of x at l = 1. Without the filter it returned x for every budget,
// which is what made the multi-orbit assembly for int dx/(x*y) unrecoverable.
func TestLadderReturnsGeneratorNotFibre(t *testing.T) {
	basis, rho, r, k := fermatPlaceZeroOne(t)
	ext := basis.Extension
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	P := polynomial.NewPolyOverFieldMonomial("z", one, 1).
		Sub(polynomial.NewPolyOverFieldConst(one))

	// h = 1/(x*y) = y^2/(x*(1-x^3)); only used if requireVerify, which is false here.
	den := polynomial.NewPolyVar("x").Mul(
		polynomial.NewPolyConst(big.NewRat(1, 1)).Sub(
			polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Mul(polynomial.NewPolyVar("x"))))
	h := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y",
			polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den), 2), ext)

	term, found, err := kLadderSearch(P, rho, r, h, basis, D, k, 4, newKWorkBudget(100000), false)
	if err != nil {
		t.Fatalf("kLadderSearch: %v", err)
	}
	if !found || term == nil {
		t.Fatal("ladder found nothing; the generator y-1 exists at l = 3")
	}
	arg := term.AlgArgument.String()
	if arg == "x" {
		t.Fatal("ladder returned x: the whole-fibre candidate is being emitted again")
	}
	// At l = 3 the coefficient polynomial's roots are alpha/3, so P_3(z) = 3z - 1.
	t.Logf("ladder returned coeffPoly=%s argument=%s", term.CoeffPoly, arg)
	if arg != "y - 1" {
		t.Fatalf("expected the generator y - 1, got %s", arg)
	}
}

func TestMultiOrbitRetriesPastRelativeFibre(t *testing.T) {
	basis, _, _, _ := fermatPlaceZeroOne(t)
	ext := basis.Extension
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)

	// Build h = 1/(x*y) directly, bypassing the service-level x^n substitution.
	den := polynomial.NewPolyVar("x").Mul(
		polynomial.NewPolyConst(big.NewRat(1, 1)).Sub(
			polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Mul(polynomial.NewPolyVar("x"))))
	h := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y",
			polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den), 2), ext)

	terms, ok := rebuildMultiOrbitLogPart(h, basis, D, nil)
	if !ok {
		t.Fatal("core did not construct the finite log part")
	}
	verified, _, err := verifyLogPartDerivative(h, terms, basis, D)
	if err != nil || !verified {
		t.Fatalf("unverified log part: %v", err)
	}
	for _, term := range terms {
		if term.CoeffPoly == nil || term.CoeffPoly.Degree() < 1 {
			t.Fatalf("missing residue polynomial: %+v", term)
		}
		t.Logf("coefficient polynomial=%s argument=%s", term.CoeffPoly, term.AlgArgument)
	}
	// dx/y^2 is a nonzero holomorphic differential on this smooth plane cubic.
	// Adding it preserves every residue but destroys elementary integrability;
	// matching the finite divisors alone must therefore not accept the sum.
	m := polynomial.NewPolyConst(big.NewRat(1, 1)).Sub(
		polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Mul(polynomial.NewPolyVar("x")))
	holomorphic := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), m), 1), ext)
	if _, ok := rebuildMultiOrbitLogPart(h.Add(holomorphic), basis, D, nil); ok {
		t.Fatal("accepted the same residues with a nonzero holomorphic remainder")
	}
}
