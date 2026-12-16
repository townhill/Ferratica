package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// TestComputeResiduePolynomialAtInfinity_NoInfinityPoles verifies that
// integrands with no poles at infinity return nil (no contribution).
// Example: f = 1/(x-1)^2 with y² = x has no simple pole at infinity.
func TestComputeResiduePolynomialAtInfinity_NoInfinityPoles(t *testing.T) {
	// y² = x
	minPoly := polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalConst(big.NewRat(1, 1)), 2)
	minPoly.Const = polynomial.NewRationalConst(big.NewRat(-1, 1)).Mul(
		polynomial.NewRationalFunc(
			polynomial.NewPolyVar("x"),
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		),
	)
	// y² - x
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}

	// f = 1/(x-1)^2 (rational, no y-component)
	xMinus1Poly := polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(-1, 1)))
	xMinus1 := polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(1, 1)),
		xMinus1Poly.Mul(xMinus1Poly),
	)
	fRep := polynomial.NewPolyOverFieldConst(xMinus1)
	f := NewAlgebraicFunction(fRep, ext)

	result, err := computeResiduePolynomialAtInfinity(f, basis, nil, nil)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if result != nil && !result.IsZero() {
		t.Fatalf("expected no infinity residue polynomial for higher-order finite-pole case, got %v", result)
	}
}

// TestComputeResiduePolynomialAtInfinity_ArcsinhPattern verifies that the
// systematic infinity computation captures the arcsinh pattern.
// Example: f = 1/y with y² = x² + 1 → ∫ 1/√(x²+1) dx = arcsinh(x)
func TestComputeResiduePolynomialAtInfinity_ArcsinhPattern(t *testing.T) {
	// y² = x² + 1
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRat := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)

	// MinPoly: y² - (x² + 1) = y² - x² - 1
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	x2Plus1 := xRat.Mul(xRat).Add(one)
	minPoly.Const = one.Neg().Mul(x2Plus1)

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}

	// f = 1/y. In terms of y: f = y/(x²+1) (rationalize denominator).
	// As a PolyOverField in y: f = (1/(x²+1)) * y
	invX2Plus1 := polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(1, 1)),
		polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Add(
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		),
	)
	fRep := polynomial.NewPolyOverFieldMonomial("y", invX2Plus1, 1)
	f := NewAlgebraicFunction(fRep, ext)

	result, err := computeResiduePolynomialAtInfinity(f, basis, nil, nil)
	if err != nil {
		t.Fatalf("computeResiduePolynomialAtInfinity failed: %v", err)
	}
	if result == nil || result.IsZero() || result.Degree() == 0 {
		t.Fatalf("expected non-trivial infinity residue polynomial for arcsinh pattern, got %v", result)
	}

	// Non-zero constant term implies 0 is not the only root.
	if result.Const != nil && !result.Const.IsZero() {
		return
	}
	t.Fatalf("expected non-zero infinity residues (not only z=0 root), got %v", result)
}

// TestComputeResiduePolynomialAtInfinity_EvenPowerPattern verifies that
// the infinity residue equation works for y²=x⁴+1, f=x/y.
func TestComputeResiduePolynomialAtInfinity_EvenPowerPattern(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRat := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)

	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	x4Plus1 := xRat.Mul(xRat).Mul(xRat).Mul(xRat).Add(one)
	minPoly.Const = one.Neg().Mul(x4Plus1)

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}

	xOverX4Plus1 := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Mul(
			polynomial.NewPolyVar("x")).Mul(polynomial.NewPolyVar("x")).Add(
			polynomial.NewPolyConst(big.NewRat(1, 1))),
	)
	fRep := polynomial.NewPolyOverFieldMonomial("y", xOverX4Plus1, 1)
	f := NewAlgebraicFunction(fRep, ext)

	result, err := computeResiduePolynomialAtInfinity(f, basis, nil, nil)
	if err != nil {
		t.Fatalf("computeResiduePolynomialAtInfinity failed: %v", err)
	}
	if result == nil || result.IsZero() || result.Degree() == 0 {
		t.Fatalf("expected non-trivial infinity residue polynomial for even-power pattern, got %v", result)
	}
}

// TestIntegrateLogPart_ArcsinhBackwardCompat verifies that the existing arcsinh
// integration continues to work correctly with the new infinity norm computation.
func TestIntegrateLogPart_ArcsinhBackwardCompat(t *testing.T) {
	// y² = x² + 1
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRat := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)

	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	x2Plus1 := xRat.Mul(xRat).Add(one)
	minPoly.Const = one.Neg().Mul(x2Plus1)

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}

	// f = 1/y = y/(x²+1)
	invX2Plus1 := polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(1, 1)),
		polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Add(
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		),
	)
	fRep := polynomial.NewPolyOverFieldMonomial("y", invX2Plus1, 1)
	f := NewAlgebraicFunction(fRep, ext)

	logTerms, err := IntegrateLogPart(f, basis, nil, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}

	if len(logTerms) == 0 {
		t.Fatal("Expected at least one log term for arcsinh pattern, got none")
	}
	if logTerms[0].Argument == nil && logTerms[0].AlgArgument == nil {
		t.Fatalf("expected concrete log argument for arcsinh pattern, got %+v", logTerms[0])
	}

	t.Logf("Log part for 1/√(x²+1): %d terms", len(logTerms))
	for i, lt := range logTerms {
		t.Logf("  term %d: %s", i, lt.String())
	}
}

// TestIntegrateLogPart_EvenPowerBackwardCompat verifies that x/√(x⁴+1)
// integration continues to work.
func TestIntegrateLogPart_EvenPowerBackwardCompat(t *testing.T) {
	// y² = x⁴ + 1
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRat := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)

	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	x4Plus1 := xRat.Mul(xRat).Mul(xRat).Mul(xRat).Add(one)
	minPoly.Const = one.Neg().Mul(x4Plus1)

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis failed: %v", err)
	}

	// f = x/y = x·y/(x⁴+1)
	xOverX4Plus1 := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Mul(
			polynomial.NewPolyVar("x")).Mul(polynomial.NewPolyVar("x")).Add(
			polynomial.NewPolyConst(big.NewRat(1, 1))),
	)
	fRep := polynomial.NewPolyOverFieldMonomial("y", xOverX4Plus1, 1)
	f := NewAlgebraicFunction(fRep, ext)

	logTerms, err := IntegrateLogPart(f, basis, nil, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}

	if len(logTerms) == 0 {
		t.Fatal("Expected at least one log term for x/√(x⁴+1) pattern, got none")
	}
	if logTerms[0].Argument == nil && logTerms[0].AlgArgument == nil {
		t.Fatalf("expected concrete log argument for even-power pattern, got %+v", logTerms[0])
	}

	t.Logf("Log part for x/√(x⁴+1): %d terms", len(logTerms))
	for i, lt := range logTerms {
		t.Logf("  term %d: %s", i, lt.String())
	}
}
