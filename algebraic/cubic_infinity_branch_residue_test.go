package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// cubicInfinityBranchResidue is the arithmetic the whole infinity construction rests on: it says
// which residue sits at which of the three places over x = infinity, indexed by the branch root z
// (z^3 = 1) rather than by the residue value. Getting it wrong does not produce a wrong answer --
// the exact derivative gate catches that -- but it silently narrows coverage to the integrands
// whose residues happen to BE cube roots of unity, which is how the first version of this
// construction behaved.
//
// It is tested directly, on constructed differentials, because the end-to-end tests can only show
// that some answer came out; they cannot show that the pairing of place to residue is the right
// one, and a compensating sign error in two places would pass them.
//
// The formula: with y = s*z*x + O(1) and t = 1/x, a term c_k(x)*y^k*dx contributes
// -l_k*(s*z)^k * t^(-deg(c_k)-k-2) dt, which meets t^(-1) exactly when deg(c_k)+k = -1.

// cubicRadicalFunction builds c_2*y^2 + c_1*y + c_0 on y^3 = M(x) from rational-function
// coefficients given as numerator/denominator polynomial pairs in x.
func cubicRadicalFunction(t *testing.T, M *polynomial.PolyOverField, coeffs [3]*polynomial.RationalFunc) *AlgebraicFunction {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Sub(polynomial.NewPolyOverFieldConst(polyOverFieldToRationalFunc(M)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	rep := polynomial.NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if k == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(c))
			continue
		}
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y", c, k))
	}
	return NewAlgebraicFunction(rep, ext)
}

func polyOverFieldToRationalFunc(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(polyOverFieldToPolyMV(p), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// cbrXPow returns x^n as a rational function.
func cbrXPow(n int) *polynomial.RationalFunc {
	num := polynomial.NewPolyConst(big.NewRat(1, 1))
	for i := 0; i < n; i++ {
		num = num.Mul(polynomial.NewPolyVar("x"))
	}
	return polynomial.NewRationalFunc(num, polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// cbrInvXPow returns c/x^n as a rational function.
func cbrInvXPow(c *big.Rat, n int) *polynomial.RationalFunc {
	den := polynomial.NewPolyConst(big.NewRat(1, 1))
	for i := 0; i < n; i++ {
		den = den.Mul(polynomial.NewPolyVar("x"))
	}
	return polynomial.NewRationalFunc(polynomial.NewPolyConst(new(big.Rat).Set(c)), den)
}

func TestCubicInfinityBranchResidue(t *testing.T) {
	// M = 1 - x^3, so m3 = -1, alpha = 1 and s = -alpha = -1. This is the curve of every
	// end-to-end case, so the expected values below can be checked by hand against them.
	M := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))).
		Sub(polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 3))
	s := big.NewRat(-1, 1)

	cases := []struct {
		name   string
		coeffs [3]*polynomial.RationalFunc
		want   map[int]*big.Rat // exponent of z -> coefficient of rho
		why    string
	}{
		{
			name:   "y^2/x^3",
			coeffs: [3]*polynomial.RationalFunc{nil, nil, cbrInvXPow(big.NewRat(1, 1), 3)},
			// deg = -3, k = 2, deg+k = -1: contributes -l_2*s^2*z^2 = -1*z^2.
			want: map[int]*big.Rat{2: big.NewRat(-1, 1)},
			why:  "the only k that meets t^(-1)",
		},
		{
			name:   "scaling the integrand scales rho and nothing else",
			coeffs: [3]*polynomial.RationalFunc{nil, nil, cbrInvXPow(big.NewRat(5, 1), 3)},
			want:   map[int]*big.Rat{2: big.NewRat(-5, 1)},
			why:    "rho is linear in the integrand; the lines are unchanged",
		},
		{
			name:   "y/x^2",
			coeffs: [3]*polynomial.RationalFunc{nil, cbrInvXPow(big.NewRat(1, 1), 2), nil},
			// deg = -2, k = 1: contributes -l_1*s*z = -1*(-1)*z = +z.
			want: map[int]*big.Rat{1: big.NewRat(1, 1)},
			why:  "s = -1 flips the sign for odd k",
		},
		{
			name: "two branches contribute at once",
			coeffs: [3]*polynomial.RationalFunc{
				nil, cbrInvXPow(big.NewRat(1, 1), 2), cbrInvXPow(big.NewRat(1, 1), 3),
			},
			want: map[int]*big.Rat{1: big.NewRat(1, 1), 2: big.NewRat(-1, 1)},
			why:  "rho need not be a monomial in z, which is exactly what indexing by the residue value cannot express",
		},
		{
			name:   "regular at infinity",
			coeffs: [3]*polynomial.RationalFunc{nil, nil, cbrInvXPow(big.NewRat(1, 1), 4)},
			// deg = -4, k = 2, deg+k = -2 < -1: no residue.
			want: map[int]*big.Rat{},
			why:  "deg+k < -1 is regular, not a residue",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			h := cubicRadicalFunction(t, M, tc.coeffs)
			rho, ok := cubicInfinityBranchResidue(h, "x", "z", s)
			if !ok {
				t.Fatalf("cubicInfinityBranchResidue declined (%s)", tc.why)
			}
			for exp := 0; exp <= 2; exp++ {
				want := tc.want[exp]
				if want == nil {
					want = new(big.Rat)
				}
				got := new(big.Rat)
				if exp == 0 {
					if rho.Const != nil && rho.Const.Num != nil && rho.Const.Num.Const != nil {
						got = rho.Const.Num.Const
					}
				} else {
					for term := rho.Head; term != nil; term = term.Next {
						if term.Exp == exp && term.Coeff != nil && term.Coeff.Num != nil &&
							term.Coeff.Num.Const != nil {
							got = term.Coeff.Num.Const
						}
					}
				}
				if got.Cmp(want) != 0 {
					t.Errorf("rho: coefficient of z^%d = %s, want %s (%s); rho = %s",
						exp, got, want, tc.why, rho)
				}
			}
		})
	}
}

// TestCubicInfinityBranchResidueDeclinesOnHigherOrderPole pins the guard: deg(c_k)+k > -1 is a
// pole of order at least 2 at infinity, so the differential is not logarithmic there and no
// residue construction applies. Treating it as a residue would attach a log term to a
// second-kind pole.
func TestCubicInfinityBranchResidueDeclinesOnHigherOrderPole(t *testing.T) {
	M := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))).
		Sub(polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 3))
	s := big.NewRat(-1, 1)

	// c_2 = x^0: deg + k = 0 + 2 = 2 > -1.
	h := cubicRadicalFunction(t, M, [3]*polynomial.RationalFunc{nil, nil, cbrXPow(0)})
	if _, ok := cubicInfinityBranchResidue(h, "x", "z", s); ok {
		t.Fatal("expected a decline for a pole of order > 1 at infinity")
	}
	// c_0 = x: deg + k = 1 > -1.
	h = cubicRadicalFunction(t, M, [3]*polynomial.RationalFunc{cbrXPow(1), nil, nil})
	if _, ok := cubicInfinityBranchResidue(h, "x", "z", s); ok {
		t.Fatal("expected a decline for a pole of order > 1 at infinity")
	}
}

// TestCubicInfinityResidueLogTermRequiresBalance pins the balance condition on the construction
// itself: the three lines' divisors carry the same total weight at infinity, so any combination of
// them has total infinity residue zero and no coefficient assignment can produce a nonzero sum.
// Sum over the cube roots of unity of rho is 3*rho_0, so the condition is that rho has no constant
// term -- and a differential whose rho does have one must be declined, not scaled to fit.
func TestCubicInfinityResidueLogTermRequiresBalance(t *testing.T) {
	M := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))).
		Sub(polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 3))

	// c_0 = 1/x contributes to z^0, so sum(rho) = 3*rho_0 != 0.
	unbalanced := cubicRadicalFunction(t, M, [3]*polynomial.RationalFunc{
		cbrInvXPow(big.NewRat(1, 1), 1), nil, cbrInvXPow(big.NewRat(1, 1), 3),
	})
	basis := &IntegralBasis{Extension: unbalanced.Extension}
	if _, ok := cubicInfinityResidueLogTermCandidate(unbalanced, basis, "z"); ok {
		t.Fatal("expected a decline: the residues at infinity do not sum to zero")
	}

	// The same integrand without the y^0 term is balanced and must be accepted.
	balanced := cubicRadicalFunction(t, M, [3]*polynomial.RationalFunc{
		nil, nil, cbrInvXPow(big.NewRat(1, 1), 3),
	})
	basis = &IntegralBasis{Extension: balanced.Extension}
	if _, ok := cubicInfinityResidueLogTermCandidate(balanced, basis, "z"); !ok {
		t.Fatal("expected the balanced differential to be accepted")
	}
}
