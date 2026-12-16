package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// Ferratica-fidq. Three coefficient-field defects made the algebraic core report a FALSE
// non-elementary verdict for parametric quadratic radicals such as sqrt(a^2-x^2)/x^2:
//
//   - monicReciprocalExtension routed through buildScaledReciprocalModel, whose [][]*big.Rat
//     coefficient table cannot hold a parametric coefficient, so no monic model at infinity
//     existed and Schultz Eq. (4.11) never ran;
//   - normalizedConstantTermAtVarZero narrowed its samples to *big.Rat, and its caller recorded
//     an inextractable sample as the value ZERO -- interpolating R_inf(z) = 0, i.e. "no residues
//     at infinity", for a differential whose residues are +-i;
//   - the quadratic-radical log constructor extracted A, B, C as *big.Rat behind a
//     p.Var == baseVar test that PolyMV's canonical variable ordering defeats, then GUESSED
//     A = 1 when extraction failed.
//
// The same guess also made the arcsin branch ignore B outright, which is a WRONG ANSWER rather
// than a false verdict: y^2 = -x^2+x+1 returned arcsin(x), whose derivative is 1/sqrt(1-x^2).

func fidqCurve(g *polynomial.PolyOverField) *AlgebraicExtension {
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(g.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// TestExactSquareRootInK pins the coefficient-field square root by SQUARING the result, and
// pins the rejections (a non-square, a negative, an odd multiplicity).
func TestExactSquareRootInK(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	a := polynomial.NewPolyVar("a")
	b := polynomial.NewPolyVar("b")
	four := polynomial.NewPolyConst(big.NewRat(4, 1))
	two := polynomial.NewPolyConst(big.NewRat(2, 1))
	rf := func(p *polynomial.PolyMV) *polynomial.RationalFunc {
		return polynomial.NewRationalFunc(p, one)
	}
	konst := func(n, d int64) *polynomial.RationalFunc {
		return polynomial.NewRationalConst(big.NewRat(n, d))
	}

	squares := []struct {
		name string
		in   *polynomial.RationalFunc
	}{
		{"1", konst(1, 1)},
		{"4", konst(4, 1)},
		{"1/4", konst(1, 4)},
		{"a^2", rf(a.Mul(a))},
		{"4*a^2", rf(four.Mul(a).Mul(a))},
		{"a^2*b^2", rf(a.Mul(a).Mul(b).Mul(b))},
		{"a^4", rf(a.Mul(a).Mul(a).Mul(a))},
		{"(a+1)^2", rf(a.Add(one).Mul(a.Add(one)))},
		{"(a+1)^2*(b-2)^2", rf(a.Add(one).Mul(a.Add(one)).Mul(b.Sub(two)).Mul(b.Sub(two)))},
		{"a^2/b^2", polynomial.NewRationalFunc(a.Mul(a), b.Mul(b))},
	}
	for _, tc := range squares {
		got, ok := exactSquareRootInK(tc.in)
		if !ok {
			t.Errorf("%s: expected a square in k, got ok=false", tc.name)
			continue
		}
		if !got.Mul(got).Simplify().Sub(tc.in).Simplify().IsZero() {
			t.Errorf("%s: sqrt = %v but sqrt^2 = %v, want %v", tc.name, got, got.Mul(got).Simplify(), tc.in)
		}
	}

	nonSquares := []struct {
		name string
		in   *polynomial.RationalFunc
	}{
		{"2", konst(2, 1)},
		{"-1", konst(-1, 1)},
		{"-a^2", rf(a.Mul(a)).Neg()},
		{"a", rf(a)},
		{"a^2*b", rf(a.Mul(a).Mul(b))},
		{"a+1", rf(a.Add(one))},
	}
	for _, tc := range nonSquares {
		if got, ok := exactSquareRootInK(tc.in); ok {
			t.Errorf("%s: expected NOT a square in k, got sqrt=%v", tc.name, got)
		}
	}
}

// TestRadicandQuadraticCoeffsInK pins that A, B, C are read in the BASE variable even when
// PolyMV's canonical ordering makes a parameter the main variable.
func TestRadicandQuadraticCoeffsInK(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))
	aP := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), den1))
	x2 := x.Mul(x)

	cases := []struct {
		name         string
		g            *polynomial.PolyOverField
		wantA, wantB string
		wantC        string
	}{
		{"1-x^2", one.Sub(x2), "-1", "0", "1"},
		{"a^2-x^2", aP.Mul(aP).Sub(x2), "-1", "0", "a^2"},
		{"x^2+a^2", x2.Add(aP.Mul(aP)), "1", "0", "a^2"},
		{"x^2-a^2", x2.Sub(aP.Mul(aP)), "1", "0", "-a^2"},
		{"-x^2+x+1", x.Add(one).Sub(x2), "-1", "1", "1"},
	}
	for _, tc := range cases {
		g := polynomial.NewRationalFunc(tc.g.ToPolyMV(), den1)
		A, B, C, ok := radicandQuadraticCoeffsInK(g, "x")
		if !ok {
			t.Errorf("%s: expected quadratic in x, got ok=false", tc.name)
			continue
		}
		if A.String() != tc.wantA || B.String() != tc.wantB || C.String() != tc.wantC {
			t.Errorf("%s: got A=%v B=%v C=%v, want A=%s B=%s C=%s",
				tc.name, A, B, C, tc.wantA, tc.wantB, tc.wantC)
		}
	}

	// A radicand that is not quadratic in the base variable must decline, not be read in the
	// parameter's degree.
	nonQuad := polynomial.NewRationalFunc(aP.Mul(aP).Sub(x).ToPolyMV(), den1) // a^2 - x
	if _, _, _, ok := radicandQuadraticCoeffsInK(nonQuad, "x"); ok {
		t.Errorf("a^2-x is linear in x: expected a decline")
	}
}

// TestInfinityResiduePolynomialMatchesSpecialization pins Schultz Eq. (4.11) on parametric
// curves against the numeric curve obtained by specializing the parameter. The residues at the
// places over x=infinity do not depend on the parameter here, so the polynomials must agree.
func TestInfinityResiduePolynomialMatchesSpecialization(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))
	aP := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), den1))
	x2 := x.Mul(x)

	cases := []struct {
		name        string
		parametric  *polynomial.PolyOverField
		specialized *polynomial.PolyOverField
		want        string
	}{
		{"a^2-x^2 vs 1-x^2", aP.Mul(aP).Sub(x2), one.Sub(x2), "z^2 + 1"},
		{"x^2-a^2 vs x^2-1", x2.Sub(aP.Mul(aP)), x2.Sub(one), "z^2 - 1"},
	}

	// h = -y/g is the Hermite remainder of sqrt(g)/x^2, i.e. the differential -dx/y.
	build := func(g *polynomial.PolyOverField) (*AlgebraicFunction, *IntegralBasis, error) {
		ext := fidqCurve(g)
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			return nil, nil, err
		}
		coeff := polynomial.NewRationalFunc(g.ToPolyMV(), den1).Inv().
			Mul(polynomial.NewRationalConst(big.NewRat(-1, 1)))
		return NewAlgebraicFunction(
			polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext), basis, nil
	}

	for _, tc := range cases {
		for _, variant := range []struct {
			label string
			g     *polynomial.PolyOverField
		}{{"specialized", tc.specialized}, {"parametric", tc.parametric}} {
			h, basis, err := build(variant.g)
			if err != nil {
				t.Fatalf("%s/%s: %v", tc.name, variant.label, err)
			}
			R, err := computeResiduePolynomialAtInfinity(h, basis, nil, nil)
			if err != nil {
				t.Fatalf("%s/%s: Eq. (4.11) failed: %v", tc.name, variant.label, err)
			}
			if R == nil || R.IsZero() {
				t.Fatalf("%s/%s: got NO residues at infinity, want %s", tc.name, variant.label, tc.want)
			}
			if R.String() != tc.want {
				t.Errorf("%s/%s: R_inf = %v, want %s", tc.name, variant.label, R, tc.want)
			}
		}
	}
}
