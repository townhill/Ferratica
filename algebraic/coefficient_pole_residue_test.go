package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-l2bv: residues where the pole is carried by a COEFFICIENT rather than by the
// overall valuation, so scaling by (x-alpha)^m does not clear it.
//
// WHY THE OLD CODE DECLINED. higherOrderPuiseuxResidue clears the pole with g = (x-alpha)^m * f,
// m = ceil(-val/e). That is always sufficient when |InitialExp*e| = 1: the branch offsets s_j then
// lie in a window narrower than e, so the coefficient with the largest denominator order also
// carries the most negative valuation, forcing m >= max_j r_j. For |InitialExp*e| > 1 the ordering
// breaks. On y^3 = x^2 at x = 0 (e = 3, InitialExp = 2/3) the function
//
//	f = 1/x + y^2/x^2
//
// has val = -3, hence m = 1, while the y^2 coefficient needs 2 -- so the scaled function still had
// a denominator vanishing at 0 and the local expansion refused it.
//
// THE CURVE. y^3 = x^2, local coordinates x = t^3, y = t^2, e = 3, one place above x = 0.
//
// THE ORACLES.
//  1. Hand expansion: f = 1/x + y^2/x^2 = t^-3 + t^-2, so res = e*[t^-e]f = 3*1 = 3. Equivalently
//     f dx = (t^-3 + t^-2)*3t^2 dt = (3t^-1 + 3) dt, whose t^-1 coefficient is 3.
//  2. Trace identity, independent of the Puiseux machinery: Tr(y) = Tr(y^2) = 0 and Tr(1) = 3, so
//     for f = sum_j c_j y^j we get Tr(f) = 3*c_0 and, with a single place above x = 0,
//     res = 3 * [x^-1] c_0. Only c_0 can contribute at t^-3 anyway: c_1*y sits at exponents
//     congruent to 2 mod 3 and c_2*y^2 at 1 mod 3, while -3 = 0 mod 3.
func coefficientPoleCurve(t *testing.T) (*AlgebraicExtension, *PuiseuxPlace) {
	t.Helper()
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x2 := polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x"))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(x2.Neg(), one)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil || places == nil || len(places.Places) != 1 {
		t.Fatalf("expected one place above x=0 on y^3=x^2: %v", err)
	}
	p := places.Places[0]
	if p.Ramification != 3 {
		t.Fatalf("expected e=3, got %d", p.Ramification)
	}
	if p.PuiseuxBranch == nil || p.PuiseuxBranch.InitialExp == nil ||
		p.PuiseuxBranch.InitialExp.Cmp(big.NewRat(2, 3)) != 0 {
		t.Fatalf("expected InitialExp = 2/3 (|InitialExp*e| > 1 is the whole point), got %v",
			p.PuiseuxBranch.InitialExp)
	}
	return ext, p
}

func TestCoefficientPolePuiseuxResidue(t *testing.T) {
	ext, place := coefficientPoleCurve(t)
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }

	xPow := func(k int) *polynomial.PolyMV {
		p := polynomial.NewPolyConst(big.NewRat(1, 1))
		for i := 0; i < k; i++ {
			p = p.Mul(polynomial.NewPolyVar("x"))
		}
		return p
	}
	poly := func(cs []*big.Rat) *polynomial.PolyMV {
		p := polynomial.NewPolyZero()
		pw := polynomial.NewPolyConst(big.NewRat(1, 1))
		for _, c := range cs {
			if c != nil && c.Sign() != 0 {
				p = p.Add(polynomial.NewPolyConst(c).Mul(pw))
			}
			pw = pw.Mul(polynomial.NewPolyVar("x"))
		}
		return p
	}

	// coefficient j is num_j(x) / x^den_j
	type coeff struct {
		j   int
		num []*big.Rat
		den int
	}
	mk := func(cs []coeff) *AlgebraicFunction {
		rep := polynomial.NewPolyOverFieldZero()
		for _, c := range cs {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y",
				polynomial.NewRationalFunc(poly(c.num), xPow(c.den)), c.j))
		}
		return NewAlgebraicFunction(rep, ext)
	}

	cases := []struct {
		name    string
		cs      []coeff
		wantVal int
		wantRes string
		// c0Num/c0Den describe c_0 for the trace oracle: res = 3 * [x^-1] c_0.
		c0Num []*big.Rat
		c0Den int
	}{
		// THE CASE THE ISSUE IS ABOUT: val = -3 = -e gives m = 1, but y^2/x^2 needs 2.
		{"1/x + y^2/x^2", []coeff{{0, []*big.Rat{r(1, 1)}, 1}, {2, []*big.Rat{r(1, 1)}, 2}},
			-3, "3", []*big.Rat{r(1, 1)}, 1},

		// c_0 has no x^-1 term, so the residue vanishes even though the pole is deep.
		{"1/x^2 + y^2/x^2", []coeff{{0, []*big.Rat{r(1, 1)}, 2}, {2, []*big.Rat{r(1, 1)}, 2}},
			-6, "0", []*big.Rat{r(1, 1)}, 2},

		// (1+x)/x^2 = 1/x^2 + 1/x: the x^-1 term is back, so the residue is 3 again.
		{"(1+x)/x^2 + y^2/x^2", []coeff{{0, []*big.Rat{r(1, 1), r(1, 1)}, 2}, {2, []*big.Rat{r(1, 1)}, 2}},
			-6, "3", []*big.Rat{r(1, 1), r(1, 1)}, 2},

		// A y^1 coefficient instead, and a non-unit numerator: res = 3*2 = 6.
		{"2/x + y/x", []coeff{{0, []*big.Rat{r(2, 1)}, 1}, {1, []*big.Rat{r(1, 1)}, 1}},
			-3, "6", []*big.Rat{r(2, 1)}, 1},

		// (3x-1)/x^2 = 3/x - 1/x^2: res = 3*3 = 9.
		{"(3x-1)/x^2 + y^2/x^2", []coeff{{0, []*big.Rat{r(-1, 1), r(3, 1)}, 2}, {2, []*big.Rat{r(1, 1)}, 2}},
			-6, "9", []*big.Rat{r(-1, 1), r(3, 1)}, 2},

		// val = -2 > -e: the ordinary branch-limit case, included so the fallback cannot be
		// mistaken for the only path that works.
		{"y^2/x^2", []coeff{{2, []*big.Rat{r(1, 1)}, 2}}, -2, "0", nil, 0},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f := mk(tc.cs)

			val, err := place.PuiseuxValuation(f)
			if err != nil {
				t.Fatalf("valuation: %v", err)
			}
			if val != tc.wantVal {
				t.Fatalf("v_P(f) = %d, want %d (hand expansion)", val, tc.wantVal)
			}

			res, err := computePuiseuxResidue(f, place, nil)
			if err != nil {
				t.Fatalf("residue must be computed on a coefficient-carried pole, got: %v", err)
			}
			got, ok := ratFromConstRationalFunc(res)
			if !ok {
				t.Fatalf("residue %v is not a rational constant", res)
			}

			want := new(big.Rat)
			if _, ok := want.SetString(tc.wantRes); !ok {
				t.Fatalf("bad expected value %q", tc.wantRes)
			}
			if got.Cmp(want) != 0 {
				t.Fatalf("residue = %v, want %v (hand expansion)", got, want)
			}

			// Trace oracle: res = 3 * [x^-1] c_0, i.e. 3 * (coefficient of x^(c0Den-1) in c0Num).
			traceWant := new(big.Rat)
			if idx := tc.c0Den - 1; idx >= 0 && idx < len(tc.c0Num) && tc.c0Num[idx] != nil {
				traceWant.Mul(tc.c0Num[idx], big.NewRat(3, 1))
			}
			if got.Cmp(traceWant) != 0 {
				t.Fatalf("residue %v contradicts the trace identity res = 3*[x^-1]c_0 = %v",
					got, traceWant)
			}
		})
	}
}

// TestCoefficientPoleExpansionIsLaurent pins the mechanism: branchSeriesExpansion must now expand a
// function whose coefficient denominators vanish at the place, and report a NEGATIVE base rather
// than declining.
func TestCoefficientPoleExpansionIsLaurent(t *testing.T) {
	ext, place := coefficientPoleCurve(t)
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xp := polynomial.NewPolyVar("x")

	// f = 1/x + y^2/x^2
	rep := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(one, xp))
	rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(one, xp.Mul(xp)), 2))
	f := NewAlgebraicFunction(rep, ext)

	exp, ok := place.branchSeriesExpansion(f, big.NewRat(0, 1), 12)
	if !ok {
		t.Fatalf("branchSeriesExpansion must handle a vanishing coefficient denominator")
	}
	if exp.BaseExp >= 0 {
		t.Fatalf("expected a negative absolute base for a Laurent expansion, got %d", exp.BaseExp)
	}
	// f = t^-3 + t^-2 exactly.
	if c := exp.coeffAtUnit(-3); c == nil || c.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("[t^-3] = %v, want 1", c)
	}
	if c := exp.coeffAtUnit(-2); c == nil || c.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("[t^-2] = %v, want 1", c)
	}
	if c := exp.coeffAtUnit(-1); c != nil && c.Sign() != 0 {
		t.Fatalf("[t^-1] = %v, want 0", c)
	}
}
