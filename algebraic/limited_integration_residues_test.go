package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Stage tests of the residue obstruction for limited integration over an algebraic function
// field (Ferratica-3x01z), on y^2 = x^2 + 1 with d/dx.
//
// Sources: Trager Ch.4 printed p.269 (a derivative has zero residue everywhere), Ch.5 formula (7)
// printed p.276 (the roots of R are nonzero multiples of the residues); Bronstein (5.13) p.158.

func y2EqualsX2Plus1(t *testing.T) (*polynomial.PolyOverField, *polynomial.DiffOperator, *polynomial.DifferentialField) {
	t.Helper()
	x := polynomial.NewPolyOverFieldVar("x")
	radicand := x.Mul(x).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(radicand.ToPolyMV().Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	return minPoly, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x")
}

// constInY builds a K(x) polynomial as a PolyOverField constant in y.
func constInY(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	return polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(p.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))))
}

// timesY multiplies a K(x) polynomial by y, as a PolyOverField in y.
func timesY(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(p.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)
}

func TestLimitedIntegrationResidueObstruction3x01z(t *testing.T) {
	minPoly, D, field := y2EqualsX2Plus1(t)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	x := polynomial.NewPolyOverFieldVar("x")
	xMinus1 := x.Sub(one)
	onePlusX2 := x.Mul(x).Add(one)

	cases := []struct {
		name       string
		aNum, aDen *polynomial.PolyOverField
		wNum, wDen *polynomial.PolyOverField
		obstructed bool
		whyHas     string
	}{
		{
			// a = 1/(x*y) has residues ±1 at the places over x = 0, where w = 1/(1+x^2) is regular:
			// the integrand arctan(x)/(x*sqrt(1+x^2)). The coordinate denominator of a is
			// x*(1+x^2), sharing the radicand with w, so the target must be the factor x.
			name: "nonzero residue over x=0, w regular there",
			aNum: one, aDen: timesY(x),
			wNum: one, wDen: constInY(onePlusX2),
			obstructed: true, whyHas: "nonzero root",
		},
		{
			// a = 1/((x-1)*y) has nonzero residues over x = 1 (y = ±sqrt 2), w = 1/x regular there.
			name: "nonzero residue over x=1, w = 1/x",
			aNum: one, aDen: timesY(xMinus1),
			wNum: one, wDen: constInY(x),
			obstructed: true, whyHas: "over its factor",
		},
		{
			// a = 1/(x^2*y) = D(-y/x): an exact derivative, so no obstruction (and no verdict).
			name: "exact derivative is never obstructed",
			aNum: one, aDen: timesY(x.Mul(x)),
			wNum: one, wDen: constInY(onePlusX2),
			obstructed: false, whyHas: "",
		},
		{
			// a = 1/(x*y) and w = 1/x share the places over x = 0, where the residues could cancel
			// for one c. The coordinate denominator of a also carries the radicand 1+x^2 (a has no
			// pole there), so the target is 1+x^2 and R(z) is a power of z: not decided either way.
			name: "shared support is not decided",
			aNum: one, aDen: timesY(x),
			wNum: one, wDen: constInY(x),
			obstructed: false, whyHas: "every finite residue of a vanishes",
		},
		{
			// a = 1/y: poles only at the ramified places over x = ±i, which w = 1/(1+x^2)
			// shares; the target is empty.
			name: "poles only on the shared radicand",
			aNum: one, aDen: timesY(one),
			wNum: one, wDen: constInY(onePlusX2),
			obstructed: false, whyHas: "",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			obstructed, why, err := limitedIntegrationResidueObstruction(tc.aNum, tc.aDen, tc.wNum, tc.wDen, minPoly, "x", "y", D, field)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if obstructed != tc.obstructed {
				t.Fatalf("obstructed = %v, want %v (why: %s)", obstructed, tc.obstructed, why)
			}
			if tc.whyHas != "" && !strings.Contains(why, tc.whyHas) {
				t.Fatalf("why = %q, want it to mention %q", why, tc.whyHas)
			}
			if obstructed && !strings.Contains(why, "formula (7)") {
				t.Fatalf("a proof must cite Trager's formula (7): %q", why)
			}
		})
	}
}

func TestResiduePolynomialNonzeroExponents3x01z(t *testing.T) {
	z := polynomial.NewPolyOverFieldVar("z")
	two := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1)))
	// 2 z^3: one nonzero exponent, no nonzero root.
	if got := residuePolynomialNonzeroExponents(z.Mul(z).Mul(z).Mul(two), nil); len(got) != 1 {
		t.Fatalf("2z^3: exponents %v, want one", got)
	}
	// z^2 - 2: two, so a nonzero root.
	if got := residuePolynomialNonzeroExponents(z.Mul(z).Sub(two), nil); len(got) != 2 {
		t.Fatalf("z^2-2: exponents %v, want two", got)
	}
	// 0 and nil.
	if got := residuePolynomialNonzeroExponents(polynomial.NewPolyOverFieldZero(), nil); len(got) != 0 {
		t.Fatalf("0: exponents %v, want none", got)
	}
	if got := residuePolynomialNonzeroExponents(nil, nil); got != nil {
		t.Fatalf("nil: exponents %v, want nil", got)
	}
}
