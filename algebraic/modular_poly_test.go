package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// build simple extension y^2 = x
func simpleQuadraticExtension() *AlgebraicExtension {
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

func TestAlgPolyModMulReduce(t *testing.T) {
	ext := simpleQuadraticExtension()
	yElem := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	modY := NewAlgPolyMod(yElem)

	squared := modY.Mul(modY) // y^2 = x

	xRat := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	expected := polynomial.NewRationalConst(big.NewRat(0, 1)).Add(xRat) // x

	if len(squared.Coeffs) == 0 || squared.Coeffs[0].Sub(expected).IsZero() == false {
		t.Fatalf("expected y^2 ≡ x mod m, got %v", squared.Coeffs[0])
	}
}

func TestAlgPolyModInv(t *testing.T) {
	ext := simpleQuadraticExtension()
	yElem := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	modY := NewAlgPolyMod(yElem)

	inv, err := modY.Inv()
	if err != nil {
		t.Fatalf("inverse failed: %v", err)
	}
	prod := modY.Mul(inv)
	if len(prod.Coeffs) == 0 || !prod.Coeffs[0].IsOne() {
		t.Fatalf("expected y * y^{-1} = 1, got %v", prod.Coeffs[0])
	}
}

func TestNormTraceGeneral(t *testing.T) {
	ext := simpleQuadraticExtension()
	yElem := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)

	norm, err := NormGeneral(yElem)
	if err != nil {
		t.Fatalf("NormGeneral error: %v", err)
	}
	negX := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1))).Neg()
	if !norm.Sub(negX).IsZero() {
		t.Fatalf("expected Norm(y) = -x, got %v", norm)
	}

	trace, err := TraceGeneral(yElem)
	if err != nil {
		t.Fatalf("TraceGeneral error: %v", err)
	}
	if !trace.IsZero() {
		t.Fatalf("expected Trace(y)=0, got %v", trace)
	}
}

func TestAlgPolyModCubicReduceAndNorm(t *testing.T) {
	// y^3 = x
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	yElem := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	modY := NewAlgPolyMod(yElem)

	y3 := modY.Pow(3)
	if len(y3.Coeffs) == 0 {
		t.Fatalf("y^3 reduction produced empty coefficients")
	}
	xRat := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	if !y3.Coeffs[0].Sub(xRat).IsZero() {
		t.Fatalf("expected y^3 ≡ x, got %v", y3.Coeffs[0])
	}

	norm, err := NormGeneral(yElem)
	if err != nil {
		t.Fatalf("NormGeneral cubic error: %v", err)
	}
	if !norm.Sub(xRat).IsZero() {
		t.Fatalf("expected Norm(y)=x, got %v", norm)
	}
}
