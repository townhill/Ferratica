package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-4r0j: splitSquarefreeViaKronecker's Q-coefficient branch must return only
// NON-CONSTANT components. FactorUnivariateQ carries the sign and content of T as a separate
// constant factor at index 0 (its product is now exactly T), so counting the list with len() would
// return the constant as a "component" and report an irreducible T as split: -y^3+2 came back as
// [-1, y^3-2], and the non-primitive 2y^3-4 as [2, y^3-2] even before 4r0j.

// faSgnPoly builds sum_e coeffs[e] y^e over Q.
func faSgnPoly(coeffs map[int]*big.Rat) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for e, c := range coeffs {
		if c.Sign() == 0 {
			continue
		}
		if e == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(new(big.Rat).Set(c))))
		} else {
			out = out.Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(new(big.Rat).Set(c)), e))
		}
	}
	return out
}

func faSgnLin(root int64) *polynomial.PolyOverField {
	return faSgnPoly(map[int]*big.Rat{1: big.NewRat(1, 1), 0: big.NewRat(-root, 1)})
}

func TestSplitSquarefreeViaKroneckerQBranchIgnoresConstantFactor(t *testing.T) {
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	neg := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(r(-1, 1)))
	half := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(r(1, 2)))

	cases := []struct {
		name      string
		T         *polynomial.PolyOverField
		wantComps int // number of returned components; 1 means T itself, unsplit
	}{
		// Irreducible over Q: never split, whatever the sign or content.
		{"y^3-2", faSgnPoly(map[int]*big.Rat{3: r(1, 1), 0: r(-2, 1)}), 1},
		{"-y^3+2", faSgnPoly(map[int]*big.Rat{3: r(-1, 1), 0: r(2, 1)}), 1},
		{"2y^3-4", faSgnPoly(map[int]*big.Rat{3: r(2, 1), 0: r(-4, 1)}), 1},
		{"-(1/3)y^3+(2/3)", faSgnPoly(map[int]*big.Rat{3: r(-1, 3), 0: r(2, 3)}), 1},
		// Reducible: split into the non-constant factors only.
		{"(y-1)(y-2)(y-3)", faSgnLin(1).Mul(faSgnLin(2)).Mul(faSgnLin(3)), 3},
		{"-(y-1)(y-2)(y-3)", neg.Mul(faSgnLin(1)).Mul(faSgnLin(2)).Mul(faSgnLin(3)), 3},
		{"(1/2)(y^2+1)(y-5)", half.Mul(faSgnPoly(map[int]*big.Rat{2: r(1, 1), 0: r(1, 1)})).Mul(faSgnLin(5)), 2},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			comps, err := splitSquarefreeViaKronecker(c.T, "")
			if err != nil {
				t.Fatalf("splitSquarefreeViaKronecker: %v", err)
			}
			for _, g := range comps {
				if g == nil || g.Degree() < 1 {
					t.Fatalf("returned a constant component %v (all %v)", g, comps)
				}
				if _, rem, derr := polynomial.PolyDivide(c.T, g); derr != nil || rem == nil || !rem.IsZero() {
					t.Fatalf("component %v does not divide T (rem=%v err=%v)", g, rem, derr)
				}
			}
			if len(comps) != c.wantComps {
				t.Fatalf("got %d components %v, want %d", len(comps), comps, c.wantComps)
			}
			if c.wantComps == 1 && comps[0] != c.T {
				t.Fatalf("an irreducible T must come back unchanged, got %v", comps[0])
			}
		})
	}
}
