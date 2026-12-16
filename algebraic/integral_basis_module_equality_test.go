package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// afConst builds the element c(x) * y^power in ext, with c given as a rational function
// numerator/denominator in x supplied as PolyOverField-in-x.
func afMonomial(ext *AlgebraicExtension, numX, denX *polynomial.PolyOverField, power int) *AlgebraicFunction {
	coeff := polynomial.NewRationalFunc(numX.ToPolyMV(), denX.ToPolyMV())
	rep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, power)
	return NewAlgebraicFunction(rep, ext)
}

func xPoly(coeffs ...int64) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldZero()
	for i, v := range coeffs {
		if v == 0 {
			continue
		}
		p = p.Add(polynomial.NewPolyOverFieldMonomial("x",
			polynomial.NewRationalConst(big.NewRat(v, 1)), i))
	}
	return p
}

func one() *polynomial.PolyOverField { return xPoly(1) }

// TestSameIntegralBasisModule_Discriminates is the gate's own gate. A comparison that always
// answers "equal" would silently pass every future van Hoeij/Trager cross-check, so the negative
// cases here matter more than the positive ones.
func TestSameIntegralBasisModule_Discriminates(t *testing.T) {
	// Work in y^2 = x^3, the cusp, whose genuine integral basis is {1, y/x}.
	ext := hyperellipticExt(t, []int64{0, 0, 0, 1})

	unit := afMonomial(ext, one(), one(), 0)         // 1
	y := afMonomial(ext, one(), one(), 1)            // y
	yOverX := afMonomial(ext, one(), xPoly(0, 1), 1) // y/x
	twoY := afMonomial(ext, xPoly(2), one(), 1)      // 2y
	xY := afMonomial(ext, xPoly(0, 1), one(), 1)     // x*y
	yPlusX3 := NewAlgebraicFunction(                 // y + x^3
		polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1).
			Add(polynomial.NewPolyOverFieldConst(
				polynomial.NewRationalFunc(xPoly(0, 0, 0, 1).ToPolyMV(), one().ToPolyMV()))),
		ext)

	cases := []struct {
		name string
		a, b []*AlgebraicFunction
		want bool
		why  string
	}{
		{"identical {1,y}", []*AlgebraicFunction{unit, y}, []*AlgebraicFunction{unit, y}, true,
			"a basis equals itself"},
		{"unimodular shear {1,y} vs {1,y+x^3}", []*AlgebraicFunction{unit, y}, []*AlgebraicFunction{unit, yPlusX3}, true,
			"T = [[1,0],[x^3,1]] has determinant 1, so it is unimodular over K[x]"},
		{"unit scaling {1,y} vs {1,2y}", []*AlgebraicFunction{unit, y}, []*AlgebraicFunction{unit, twoY}, true,
			"2 is a unit of K[x], so the modules coincide"},
		{"strict containment {1,y} vs {1,y/x}", []*AlgebraicFunction{unit, y}, []*AlgebraicFunction{unit, yOverX}, false,
			"y = x*(y/x) so module{1,y} is strictly inside module{1,y/x}"},
		{"strict containment other way {1,y} vs {1,x*y}", []*AlgebraicFunction{unit, y}, []*AlgebraicFunction{unit, xY}, false,
			"x is not a unit of K[x]"},
		{"{1,y/x} vs {1,x*y}", []*AlgebraicFunction{unit, yOverX}, []*AlgebraicFunction{unit, xY}, false,
			"differ by x^2, not a unit"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, reason, err := sameIntegralBasisModule(tc.a, tc.b, 2)
			if err != nil {
				t.Fatalf("sameIntegralBasisModule: %v", err)
			}
			if got != tc.want {
				t.Fatalf("got %v, want %v (%s); reason given: %q", got, tc.want, tc.why, reason)
			}
			if !got && reason == "" {
				t.Fatal("a false answer must carry a reason, for failure messages")
			}
		})
	}
}

// TestSameIntegralBasisModule_AgreesWithTragerOnCusp runs the gate against real output rather
// than hand-built matrices: ComputeIntegralBasis on y^2 = x^3 must produce a basis generating
// the same module as {1, y/x}, since (y/x)^2 = x is integral.
func TestSameIntegralBasisModule_AgreesWithTragerOnCusp(t *testing.T) {
	ext := hyperellipticExt(t, []int64{0, 0, 0, 1})
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	if len(basis.Elements) != 2 {
		t.Fatalf("expected 2 basis elements, got %d", len(basis.Elements))
	}
	want := []*AlgebraicFunction{
		afMonomial(ext, one(), one(), 0),       // 1
		afMonomial(ext, one(), xPoly(0, 1), 1), // y/x
	}
	same, reason, err := sameIntegralBasisModule(basis.Elements, want, 2)
	if err != nil {
		t.Fatalf("sameIntegralBasisModule: %v", err)
	}
	if !same {
		t.Fatalf("Trager basis does not span the same module as {1, y/x}: %s\ngot: %s, %s",
			reason, basis.Elements[0].Rep.String(), basis.Elements[1].Rep.String())
	}
}
