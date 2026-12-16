package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// hyperellipticExt builds the extension y^2 = c(x) from c's coefficients, lowest degree first.
func hyperellipticExt(t *testing.T, cCoeffs []int64) *AlgebraicExtension {
	t.Helper()
	xVar, yVar := "x", "y"
	c := polynomial.NewPolyOverFieldZero()
	for i, v := range cCoeffs {
		if v == 0 {
			continue
		}
		c = c.Add(polynomial.NewPolyOverFieldMonomial(xVar,
			polynomial.NewRationalConst(big.NewRat(v, 1)), i))
	}
	negC := c.Neg()
	negCRat := polynomial.NewRationalFunc(negC.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	f := polynomial.NewPolyOverFieldMonomial(yVar, polynomial.NewRationalOne(), 2)
	f = f.Add(polynomial.NewPolyOverFieldConst(negCRat))
	return NewAlgebraicExtension(f, xVar, yVar)
}

func dfStrings(df []*polynomial.PolyOverField) []string {
	out := make([]string, 0, len(df))
	for _, k := range df {
		out = append(out, k.String())
	}
	return out
}

// TestVanHoeijCandidatePrimes_SquarefreeRadicandGivesEmptyDf pins the structural fact that makes
// this algorithm a no-op on the curves in the current open bug set.
//
// For f = y^2 - c(x) the paper's discriminant is
//
//	D = Res_y(y^2 - c, 2y) = lc(f)^deg(g) * prod_{f(a)=0} g(a) = (2*sqrt(c))*(-2*sqrt(c)) = -4c
//
// so D is squarefree exactly when c is, and then df = {} and the integral basis is {1, y} with no
// Puiseux expansion computed. Journal p.355-356.
func TestVanHoeijCandidatePrimes_SquarefreeRadicandGivesEmptyDf(t *testing.T) {
	cases := []struct {
		name string
		c    []int64 // c(x) coefficients, lowest first
	}{
		// Ferratica-525l's curve: y^2 = 2 - x^2. Roots +-sqrt(2), distinct.
		{"525l: 2 - x^2", []int64{2, 0, -1}},
		// Ferratica-x8rb's curve: y^2 = 3 - x - 10x^2, discriminant 1 + 120 = 121 != 0.
		{"x8rb: 3 - x - 10x^2", []int64{3, -1, -10}},
		// A squarefree cubic: genuinely genus 1, still no singular finite place.
		{"x^3 + 1", []int64{1, 0, 0, 1}},
		{"x^3 - x", []int64{0, -1, 0, 1}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := hyperellipticExt(t, tc.c)
			df, disc, err := vanHoeijCandidatePrimes(ext)
			if err != nil {
				t.Fatalf("vanHoeijCandidatePrimes: %v", err)
			}
			if disc == nil || disc.IsZero() {
				t.Fatalf("discriminant must be nonzero for a squarefree f, got %v", disc)
			}
			if len(df) != 0 {
				t.Fatalf("df must be empty for a squarefree radicand, got %v (disc %s)",
					dfStrings(df), disc.String())
			}
		})
	}
}

// TestVanHoeijCandidatePrimes_SingularCurves checks df on curves with a genuine singular finite
// place, where the algorithm actually has work to do.
//
// Cusp y^2 = x^3:   D = -4x^3, so x occurs with multiplicity 3 >= 2 and df = {x}.
// Node y^2 = x^3+x^2: D = -4x^2(x+1), so x occurs with multiplicity 2 and df = {x}; the factor
// (x+1) is simple and must NOT appear.
//
// Both are confirmed by the known bases: (y/x)^2 = x for the cusp and (y/x)^2 = x+1 for the node,
// so y/x is integral in each and the denominator is x to the first power.
func TestVanHoeijCandidatePrimes_SingularCurves(t *testing.T) {
	cases := []struct {
		name string
		c    []int64
		want []string
	}{
		{"cusp y^2 = x^3", []int64{0, 0, 0, 1}, []string{"x"}},
		{"node y^2 = x^3 + x^2", []int64{0, 0, 1, 1}, []string{"x"}},
		{"tacnode-ish y^2 = x^4", []int64{0, 0, 0, 0, 1}, []string{"x"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := hyperellipticExt(t, tc.c)
			df, disc, err := vanHoeijCandidatePrimes(ext)
			if err != nil {
				t.Fatalf("vanHoeijCandidatePrimes: %v", err)
			}
			got := dfStrings(df)
			if len(got) != len(tc.want) {
				t.Fatalf("df = %v, want %v (disc %s)", got, tc.want, disc.String())
			}
			for i := range got {
				if got[i] != tc.want[i] {
					t.Fatalf("df = %v, want %v (disc %s)", got, tc.want, disc.String())
				}
			}
		})
	}
}

// TestVanHoeijDiscriminant_NonSquarefreeDeclines pins the p.362 requirement: f must be
// squarefree, otherwise D = 0 and the algorithm does not work. It must decline, not guess.
func TestVanHoeijDiscriminant_NonSquarefreeDeclines(t *testing.T) {
	// f = y^2 - 2xy + x^2 = (y - x)^2 is monic in y and NOT squarefree, so D = 0.
	xVar, yVar := "x", "y"
	x := polynomial.NewPolyOverFieldMonomial(xVar, polynomial.NewRationalOne(), 1)
	xRat := polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	x2 := polynomial.NewPolyOverFieldMonomial(xVar, polynomial.NewRationalOne(), 2)
	x2Rat := polynomial.NewRationalFunc(x2.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))

	f := polynomial.NewPolyOverFieldMonomial(yVar, polynomial.NewRationalOne(), 2)
	f = f.Add(polynomial.NewPolyOverFieldMonomial(yVar,
		polynomial.NewRationalConst(big.NewRat(-2, 1)).Mul(xRat), 1))
	f = f.Add(polynomial.NewPolyOverFieldConst(x2Rat))

	ext := NewAlgebraicExtension(f, xVar, yVar)
	_, _, err := vanHoeijCandidatePrimes(ext)
	if err == nil {
		t.Fatal("expected an honest decline for non-squarefree f (D = 0), got success")
	}
	t.Logf("declined as required: %v", err)
}
