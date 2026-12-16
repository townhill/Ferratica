package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestPuiseuxExpansion_ConstantRootsRespectsRequestedTerms(t *testing.T) {
	// F(x,y)=y^2-(x+1) has constant branches y=±1 at x=0.
	x := polynomial.NewPolyOverFieldVar("x")
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	F := y2.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())).ToPolyMV(),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)))

	branches, err := PuiseuxExpansion(F, "x", "y", 1)
	if err != nil {
		t.Fatalf("PuiseuxExpansion failed: %v", err)
	}
	if len(branches) != 2 {
		t.Fatalf("expected 2 constant branches, got %d", len(branches))
	}
	for i, br := range branches {
		if br == nil {
			t.Fatalf("branch %d is nil", i)
		}
		if br.NumTerms != 1 || len(br.Coefficients) != 1 {
			t.Fatalf("expected exactly one leading term when numTerms=1; branch[%d]=%+v", i, br)
		}
	}
}

func TestShiftRationalFuncByConstant_MultivariateCoefficient(t *testing.T) {
	// f(x,z) = z*x + 1, shift x -> x+1 => z*x + z + 1.
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	num := z.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	f := polynomial.NewRationalFunc(num, polynomial.NewPolyConst(big.NewRat(1, 1)))

	shifted, err := shiftRationalFuncByConstant(f, "x", big.NewRat(1, 1))
	if err != nil {
		t.Fatalf("shiftRationalFuncByConstant failed: %v", err)
	}

	expectedNum := z.Mul(x).Add(z).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	expected := polynomial.NewRationalFunc(expectedNum, polynomial.NewPolyConst(big.NewRat(1, 1)))
	if !shifted.Sub(expected).IsZero() {
		t.Fatalf("unexpected shifted result:\n got  %v\n want %v", shifted, expected)
	}
}

func TestPuiseuxResidue_UnramifiedSimplePole(t *testing.T) {
	// Extension y^2=x+1, place above x=0 is unramified. For f=1/x, residue is 1.
	x := polynomial.NewPolyOverFieldVar("x")
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly := y2.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())).ToPolyMV(),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	oneOverX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x"))
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(oneOverX), ext)

	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatalf("expected places above x=0")
	}

	D := polynomial.CreateBaseDiffOperator("x")
	for i, pl := range places.Places {
		res, err := pl.PuiseuxResidue(f, D)
		if err != nil {
			t.Fatalf("PuiseuxResidue failed on branch %d: %v", i, err)
		}
		if res == nil || !res.Sub(polynomial.NewRationalOne()).IsZero() {
			t.Fatalf("expected residue 1 on branch %d, got %v", i, res)
		}
	}
}

func TestPuiseuxResidue_RamifiedFiniteSimplePole(t *testing.T) {
	// Extension y^2=x has a ramified place above x=0 with x=t^2.
	// For f=1/(2x), we get f dx = dt/t so residue is 1.
	x := polynomial.NewPolyOverFieldVar("x")
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly := y2.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		x.ToPolyMV(),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	twoX := polynomial.NewPolyConst(big.NewRat(2, 1)).Mul(polynomial.NewPolyVar("x"))
	fCoeff := polynomial.NewRationalFunc(one, twoX) // 1/(2x)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(fCoeff), ext)

	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatalf("expected ramified place above x=0")
	}

	D := polynomial.CreateBaseDiffOperator("x")
	foundRamified := false
	for i, pl := range places.Places {
		if pl.Ramification <= 1 {
			continue
		}
		foundRamified = true
		res, err := pl.PuiseuxResidue(f, D)
		if err != nil {
			t.Fatalf("PuiseuxResidue failed on ramified branch %d: %v", i, err)
		}
		if res == nil || !res.Sub(polynomial.NewRationalOne()).IsZero() {
			t.Fatalf("expected ramified residue 1 on branch %d, got %v", i, res)
		}
	}
	if !foundRamified {
		t.Fatalf("expected at least one ramified place above x=0")
	}
}

func TestPuiseuxResidue_InfinityViaReciprocal(t *testing.T) {
	// On y^2=x, f=1/x has residue 2 at the finite ramified place x=0,
	// so total residue theorem gives residue -2 at infinity.
	x := polynomial.NewPolyOverFieldVar("x")
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly := y2.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		x.ToPolyMV(),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	oneOverX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x"))
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(oneOverX), ext)
	D := polynomial.CreateBaseDiffOperator("x")

	finitePlaces, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if finitePlaces == nil || len(finitePlaces.Places) == 0 {
		t.Fatalf("expected finite places above x=0")
	}
	sumFinite := big.NewRat(0, 1)
	for i, pl := range finitePlaces.Places {
		res, err := pl.PuiseuxResidue(f, D)
		if err != nil {
			t.Fatalf("finite PuiseuxResidue failed on branch %d: %v", i, err)
		}
		r, ok := ratFromConstRationalFunc(res)
		if !ok {
			t.Fatalf("finite residue branch %d is non-constant: %v", i, res)
		}
		sumFinite.Add(sumFinite, r)
	}

	infPlaces, err := ComputePuiseuxPlaceAtInfinity(ext)
	if err != nil {
		t.Fatalf("ComputePuiseuxPlaceAtInfinity failed: %v", err)
	}
	if infPlaces == nil || len(infPlaces.Places) == 0 {
		t.Fatalf("expected at least one infinity place")
	}
	sumInf := big.NewRat(0, 1)
	for i, pl := range infPlaces.Places {
		res, err := pl.PuiseuxResidue(f, D)
		if err != nil {
			t.Fatalf("infinity PuiseuxResidue failed on branch %d: %v", i, err)
		}
		r, ok := ratFromConstRationalFunc(res)
		if !ok {
			t.Fatalf("infinity residue branch %d is non-constant: %v", i, res)
		}
		sumInf.Add(sumInf, r)
	}

	total := new(big.Rat).Add(sumFinite, sumInf)
	if total.Sign() != 0 {
		t.Fatalf("expected finite+infinity residue sum to vanish, got finite=%v infinity=%v total=%v", sumFinite, sumInf, total)
	}
}
