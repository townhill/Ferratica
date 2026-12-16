package polynomial_test

import (
	"math/big"
	"testing"

	"ferratica/algebraic" // registers algebraic integrator for mixed towers
	"ferratica/polynomial"
)

func polyOverFieldZeroInField(p *polynomial.PolyOverField, field *polynomial.DifferentialField) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Const != nil && !polynomial.IsZeroInField(p.Const, field) {
		return false
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !polynomial.IsZeroInField(term.Coeff, field) {
			return false
		}
	}
	return true
}

func TestMixedAlgebraicConstantCubicRadical(t *testing.T) {
	baseVar := "x"
	constVar := "a"
	extVar := "y"

	field := polynomial.NewDifferentialField(baseVar)

	// Add algebraic constant a with a^2 - 2 = 0.
	aMinPoly := polynomial.NewPolyOverFieldMonomial(constVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(aMinPoly, constVar); err != nil {
		t.Fatalf("failed to add algebraic constant: %v", err)
	}

	// Add algebraic extension y^3 = x + a^2.
	y3 := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 3)
	xPoly := polynomial.NewPolyVar(baseVar)
	aPoly := polynomial.NewPolyVar(constVar)
	a2 := aPoly.Mul(aPoly)
	radicand := xPoly.Add(a2)
	radicandRF := polynomial.NewRationalFunc(radicand, polynomial.NewPolyConst(big.NewRat(1, 1)))
	yMinPoly := y3.Sub(polynomial.NewPolyOverFieldConst(radicandRF))
	if err := field.AddAlgebraicExtension(yMinPoly, extVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	// Integrand: f = y.
	fNum := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1)
	fDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	res, err := polynomial.Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected elementary result, got %+v", res)
	}
	if len(res.LogParts) != 0 || len(res.ExpLogParts) != 0 || len(res.RealLogParts) != 0 || len(res.ArctanParts) != 0 {
		t.Fatalf("expected no log/arctan parts, got Log=%d ExpLog=%d RealLog=%d Arctan=%d",
			len(res.LogParts), len(res.ExpLogParts), len(res.RealLogParts), len(res.ArctanParts))
	}
	if res.RationalPartNum == nil {
		t.Fatal("missing rational part numerator")
	}
	rDen := res.RationalPartDen
	if rDen == nil {
		rDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	// Expected: (3/4) * (x + a^2) * y
	coeff := radicandRF.Mul(polynomial.NewRationalConst(big.NewRat(3, 4)))
	expectedNum := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	expectedDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	diff := res.RationalPartNum.Mul(expectedDen).Sub(expectedNum.Mul(rDen))
	if !polyOverFieldZeroInField(diff, field) {
		t.Fatalf("unexpected result: got %s/%s, expected %s/%s",
			res.RationalPartNum, rDen, expectedNum, expectedDen)
	}
}

func TestMixedAlgebraicConstantNonRadicalCubic(t *testing.T) {
	baseVar := "x"
	constVar := "a"
	extVar := "y"

	field := polynomial.NewDifferentialField(baseVar)

	// Add algebraic constant a with a^2 - 2 = 0.
	aMinPoly := polynomial.NewPolyOverFieldMonomial(constVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(aMinPoly, constVar); err != nil {
		t.Fatalf("failed to add algebraic constant: %v", err)
	}

	// Non-radical cubic: y^3 + a*y + 1 = 0 (intermediate y term forces GeneralCoupledSystem).
	aRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(constVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	y3 := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 3)
	y1 := polynomial.NewPolyOverFieldMonomial(extVar, aRF, 1)
	yMinPoly := y3.Add(y1).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	if err := field.AddAlgebraicExtension(yMinPoly, extVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	// Integrand: f = y.
	fNum := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1)
	fDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	res, err := polynomial.Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected elementary result, got %+v", res)
	}
	if len(res.LogParts) != 0 || len(res.ExpLogParts) != 0 || len(res.RealLogParts) != 0 || len(res.ArctanParts) != 0 {
		t.Fatalf("expected no log/arctan parts, got Log=%d ExpLog=%d RealLog=%d Arctan=%d",
			len(res.LogParts), len(res.ExpLogParts), len(res.RealLogParts), len(res.ArctanParts))
	}
	if res.RationalPartNum == nil {
		t.Fatal("missing rational part numerator")
	}
	rDen := res.RationalPartDen
	if rDen == nil {
		rDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	// Expected: x * y (since D(y) = 0 for constant-coefficient minimal polynomial).
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(baseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	expectedNum := polynomial.NewPolyOverFieldMonomial(extVar, xRF, 1)
	expectedDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	gotRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(res.RationalPartNum)
	if err != nil {
		t.Fatalf("failed converting result numerator to rational function: %v", err)
	}
	gotDenRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(rDen)
	if err != nil {
		t.Fatalf("failed converting result denominator to rational function: %v", err)
	}
	got := gotRF.Div(gotDenRF).Simplify()

	wantRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(expectedNum)
	if err != nil {
		t.Fatalf("failed converting expected numerator to rational function: %v", err)
	}
	wantDenRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(expectedDen)
	if err != nil {
		t.Fatalf("failed converting expected denominator to rational function: %v", err)
	}
	want := wantRF.Div(wantDenRF).Simplify()

	if !polynomial.IsZeroInField(got.Sub(want).Simplify(), field) {
		t.Fatalf("unexpected result: got %s/%s, expected %s/%s",
			res.RationalPartNum, rDen, expectedNum, expectedDen)
	}
}

func TestMixedAlgebraicConstantNonRadicalCoupledPolynomial(t *testing.T) {
	baseVar := "x"
	constVar := "a"
	extVar := "y"

	field := polynomial.NewDifferentialField(baseVar)

	// Add algebraic constant a with a^2 - 2 = 0.
	aMinPoly := polynomial.NewPolyOverFieldMonomial(constVar, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(aMinPoly, constVar); err != nil {
		t.Fatalf("failed to add algebraic constant: %v", err)
	}

	// Non-radical cubic with x-dependence: y^3 + (x + a) y + 1 = 0.
	xPoly := polynomial.NewPolyVar(baseVar)
	aPoly := polynomial.NewPolyVar(constVar)
	xPlusA := xPoly.Add(aPoly)
	xPlusARF := polynomial.NewRationalFunc(xPlusA, polynomial.NewPolyConst(big.NewRat(1, 1)))
	y3 := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 3)
	y1 := polynomial.NewPolyOverFieldMonomial(extVar, xPlusARF, 1)
	yMinPoly := y3.Add(y1).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	if err := field.AddAlgebraicExtension(yMinPoly, extVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	// Build g = y^2 + (x + a) y, then f = D(g).
	ext := algebraic.NewAlgebraicExtension(yMinPoly, baseVar, extVar)
	gRep := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldMonomial(extVar, xPlusARF, 1))
	g := algebraic.NewAlgebraicFunction(gRep, ext)
	f, err := g.Deriv(field.DerivOp)
	if err != nil {
		t.Fatalf("failed to differentiate g: %v", err)
	}

	fNum := f.Rep
	fDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	res, err := polynomial.Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected elementary result, got %+v", res)
	}
	if len(res.LogParts) != 0 || len(res.ExpLogParts) != 0 || len(res.RealLogParts) != 0 || len(res.ArctanParts) != 0 {
		t.Fatalf("expected no log/arctan parts, got Log=%d ExpLog=%d RealLog=%d Arctan=%d",
			len(res.LogParts), len(res.ExpLogParts), len(res.RealLogParts), len(res.ArctanParts))
	}
	if res.RationalPartNum == nil {
		t.Fatal("missing rational part numerator")
	}
	rDen := res.RationalPartDen
	if rDen == nil {
		rDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	expectedNum := gRep
	expectedDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	diff := res.RationalPartNum.Mul(expectedDen).Sub(expectedNum.Mul(rDen))
	if !polyOverFieldZeroInField(diff, field) {
		t.Fatalf("unexpected result: got %s/%s, expected %s/%s",
			res.RationalPartNum, rDen, expectedNum, expectedDen)
	}
}
