package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// build minimal polynomial y^n - x.
func simplePowerExtension(n int) *AlgebraicExtension {
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// simpleRadicalExtension builds y^n = radicand(x).
func simpleRadicalExtension(n int, radicand *polynomial.PolyOverField) *AlgebraicExtension {
	minConst := polynomial.NewRationalFunc(radicand.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

func assertAntiderivative(t *testing.T, res, integrand *AlgebraicFunction, D *polynomial.DiffOperator) {
	t.Helper()
	deriv, err := res.Deriv(D)
	if err != nil {
		t.Fatalf("derivative failed: %v", err)
	}
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	diff := deriv.Add(integrand.Scale(negOne))
	if diff == nil || diff.Rep == nil || !diff.Rep.IsZero() {
		t.Fatalf("antiderivative check failed: derivative %v vs integrand %v", deriv, integrand)
	}
}

func TestIntegratePolynomialInExtensionGeneral_CubeRoot(t *testing.T) {
	ext := simplePowerExtension(3) // y^3 = x
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalOne(),
	}}
	// Integrand: y
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)

	res, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.Head == nil || res.RationalPart.Rep.Head.Exp != 1 {
		t.Fatalf("unexpected result structure: %v", res)
	}

	// Expected coeff: (3/4) * x
	expected := polynomial.NewRationalConst(big.NewRat(3, 4)).Mul(
		polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1))),
	)
	got := res.RationalPart.Rep.Head.Coeff
	if got == nil || expected.Sub(got).IsZero() == false {
		t.Fatalf("expected coeff %v, got %v", expected, got)
	}

	assertAntiderivative(t, res.RationalPart, f, D)
}

func TestIntegratePolynomialInExtensionGeneral_FourthRoot(t *testing.T) {
	ext := simplePowerExtension(4) // y^4 = x
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalOne(),
	}}
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)

	res, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.Head == nil || res.RationalPart.Rep.Head.Exp != 1 {
		t.Fatalf("unexpected result structure: %v", res)
	}

	// Expected coeff: (4/5) * x
	expected := polynomial.NewRationalConst(big.NewRat(4, 5)).Mul(
		polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1))),
	)
	got := res.RationalPart.Rep.Head.Coeff
	if got == nil || expected.Sub(got).IsZero() == false {
		t.Fatalf("expected coeff %v, got %v", expected, got)
	}

	assertAntiderivative(t, res.RationalPart, f, D)
}

func TestIntegratePolynomialInExtensionGeneral_Unimplemented(t *testing.T) {
	// y^3 = x^2 + 1
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	radicand := x2.Add(one) // x^2 + 1
	minConst := polynomial.NewRationalFunc(radicand.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalOne(),
	}}

	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	// Currently, higher-degree non-linear radicands are best-effort; ensure we don't panic.
	_, _ = integratePolynomialInExtensionGeneral(f, D)
}

func TestIntegratePolynomialInExtensionGeneral_CubicXPlusOne(t *testing.T) {
	// y^3 = x + 1
	x := polynomial.NewPolyOverFieldVar("x")
	radicand := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	ext := simpleRadicalExtension(3, radicand)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalOne(),
	}}
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	res, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.IsZero() {
		t.Fatalf("expected non-zero antiderivative")
	}
}

func TestIntegratePolynomialInExtensionGeneral_CubicXSquared(t *testing.T) {
	// y^3 = x^2
	x := polynomial.NewPolyOverFieldVar("x")
	radicand := x.Mul(x)
	ext := simpleRadicalExtension(3, radicand)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalOne(),
	}}
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	res, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.IsZero() {
		t.Fatalf("expected non-zero antiderivative")
	}
	assertAntiderivative(t, res.RationalPart, f, D)
}

func TestIntegratePolynomialInExtensionGeneral_QuarticXSquaredPlusOne(t *testing.T) {
	// y^4 = x^2 + 1
	x := polynomial.NewPolyOverFieldVar("x")
	radicand := x.Mul(x).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	ext := simpleRadicalExtension(4, radicand)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalOne(),
	}}
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	res, err := integratePolynomialInExtensionGeneral(f, D)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	// This genus-1 curve generally yields non-elementary integrals; ensure we
	// report "no polynomial antiderivative" cleanly.
	if res != nil && res.RationalPart.Rep != nil && !res.RationalPart.Rep.IsZero() {
		t.Fatalf("expected no polynomial antiderivative, got %v", res)
	}
}
