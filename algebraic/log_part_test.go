package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIntegrateLogPart_SimpleLog(t *testing.T) {
	// y^2 = x^3 (dummy extension)
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Test 1: Integrate 1/x
	// f = 1/x
	xRat := polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX := xRat.Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(invX), ext)

	logs, err := IntegrateLogPart(f, basis, nil, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}

	if len(logs) != 1 {
		t.Fatalf("Expected 1 log term, got %d", len(logs))
	}

	// Expect 1 * log(x)
	term := logs[0]
	if term.Coeff.Num.Const.Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("Expected coeff 1, got %v", term.Coeff)
	}

	// Argument should be x (or proportional)
	// v = x. x is in base field, so degree in y is 0.
	if term.Argument.Rep.Degree() != 0 {
		t.Errorf("Expected argument degree 0 (base field), got %d (poly: %v)", term.Argument.Rep.Degree(), term.Argument.Rep)
	}
}

func TestIntegrateLogPart_LogX2Minus1(t *testing.T) {
	// y^2 = x^3
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Test 2: Integrate 2x / (x^2 - 1)
	// f = 2x / (x^2 - 1)

	x2Minus1 := x.Mul(x).Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	twoX := x.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))

	numRat := polynomial.NewRationalFunc(twoX.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	denRat := polynomial.NewRationalFunc(x2Minus1.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))

	fRat := numRat.Div(denRat)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(fRat), ext)

	logs, err := IntegrateLogPart(f, basis, nil, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}

	if len(logs) != 1 {
		t.Fatalf("Expected 1 log term, got %d", len(logs))
	}

	// Expect 1 * log(x^2 - 1)
	term := logs[0]
	if term.Coeff.Num.Const.Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("Expected coeff 1, got %v", term.Coeff)
	}

	// Argument should be x^2 - 1. Base field, so degree in y is 0.
	if term.Argument.Rep.Degree() != 0 {
		t.Errorf("Expected argument degree 0 (base field), got %d (poly: %v)", term.Argument.Rep.Degree(), term.Argument.Rep)
	}
}

func TestIntegrateLogPart_DivisorPrincipal(t *testing.T) {
	// y^2 = x^3 (dummy extension)
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Integrate 1/(x-1) to check divisor-based log reconstruction.
	xMinus1 := x.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))))
	fRat := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xMinus1.ToPolyMV())
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(fRat), ext)

	logs, err := IntegrateLogPart(f, basis, nil, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}

	if len(logs) != 1 {
		t.Fatalf("Expected 1 log term, got %d", len(logs))
	}

	term := logs[0]
	if term.Coeff.Num.Const.Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("Expected coeff 1, got %v", term.Coeff)
	}

	if term.Argument.Rep.Degree() != 0 {
		t.Fatalf("Expected base-field argument, got degree %d", term.Argument.Rep.Degree())
	}

	if term.Argument.Rep.Const == nil {
		t.Fatalf("Expected constant log argument, got nil")
	}
	expectedArg := fRat.Inv().String()
	if term.Argument.Rep.Const.String() != expectedArg {
		t.Errorf("Expected log argument %s, got %s", expectedArg, term.Argument.Rep.Const.String())
	}
}
