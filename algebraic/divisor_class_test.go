package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIsPrincipal_Genus0(t *testing.T) {
	// y^2 = x (genus 0 curve)
	x := polynomial.NewPolyOverFieldVar("x")
	negX := x.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Check genus is 0
	g := Genus(basis)
	if g != 0 {
		t.Errorf("Expected genus 0, got %d", g)
	}

	// For genus 0, all degree-0 divisors should be principal
	d := NewDivisor(ext)
	xMinus1 := polynomial.NewPolyOverFieldVar("x").Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	p1 := Place{Kind: PlaceFinite, Prime: xMinus1, BranchIdx: 0}
	p2 := InfinitePlace(ext)
	d.AddPlace(p1, 1)
	d.AddPlace(p2, -1)

	isPrinc, err := IsPrincipal(d, basis)
	if err != nil {
		t.Fatalf("IsPrincipal failed: %v", err)
	}
	if !isPrinc {
		t.Error("Expected degree-0 divisor to be principal on genus 0 curve")
	}
}

func TestIsPrincipal_ZeroDivisor(t *testing.T) {
	// y^2 = x^3 (elliptic curve, genus 1)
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

	// Zero divisor should always be principal
	d := NewDivisor(ext)
	isPrinc, err := IsPrincipal(d, basis)
	if err != nil {
		t.Fatalf("IsPrincipal failed: %v", err)
	}
	if !isPrinc {
		t.Error("Expected zero divisor to be principal")
	}
}

func TestIsPrincipal_Genus1(t *testing.T) {
	// y^2 = x^3 + x (genus 1 elliptic curve)
	x := polynomial.NewPolyOverFieldVar("x")
	// f = x^3 + x = x(x^2 + 1)
	x3PlusX := x.Mul(x).Mul(x).Add(x)
	negF := x3PlusX.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negF.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Check genus is 1
	g := Genus(basis)
	if g != 1 {
		t.Errorf("Expected genus 1, got %d", g)
	}

	// A non-zero degree divisor should not be principal
	d := NewDivisor(ext)
	d.AddPlace(Place{Kind: PlaceFinite, Prime: x, BranchIdx: 0}, 1)
	isPrinc, err := IsPrincipal(d, basis)
	if err != nil {
		t.Fatalf("IsPrincipal failed: %v", err)
	}
	if isPrinc {
		t.Error("Expected non-zero degree divisor to not be principal")
	}
}

func TestDivisorClass_Add(t *testing.T) {
	// y^2 = x (genus 0)
	x := polynomial.NewPolyOverFieldVar("x")
	negX := x.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Create two divisors
	d1 := NewDivisor(ext)
	d1.AddPlace(Place{Kind: PlaceFinite, Prime: x, BranchIdx: 0}, 1)

	d2 := NewDivisor(ext)
	d2.AddPlace(Place{Kind: PlaceFinite, Prime: x, BranchIdx: 0}, -1)

	// Create divisor classes
	dc1 := NewDivisorClass(d1, basis)
	dc2 := NewDivisorClass(d2, basis)

	// Add them
	sum := dc1.Add(dc2, basis)
	if sum == nil {
		t.Fatal("Add returned nil")
	}

	// Sum should be zero class (both contributions cancel)
	isZero, err := sum.IsZero(basis)
	if err != nil {
		t.Fatalf("IsZero failed: %v", err)
	}
	if !isZero {
		t.Error("Expected [D1] + [D2] to be zero class when D1 = -D2")
	}
}

func TestFindGenerator_SimpleCase(t *testing.T) {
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

	// Zero divisor should have generator 1
	d := NewDivisor(ext)
	gen, ok, err := FindGenerator(d, basis)
	if err != nil {
		t.Fatalf("FindGenerator failed: %v", err)
	}
	if !ok {
		t.Error("Expected to find generator for zero divisor")
	}
	if gen == nil {
		t.Fatal("Generator is nil")
	}
	// Generator should be constant 1
	if gen.Rep == nil || gen.Rep.IsZero() {
		t.Error("Expected non-zero generator")
	}
}
