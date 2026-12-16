package polynomial

import (
	"math/big"
	"testing"
)

func TestFactorBivariateQ_ProductRecovery(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	f1 := x.Add(y)
	f2 := x.Add(y.Mul(NewPolyConst(big.NewRat(2, 1)))).Add(NewPolyConst(big.NewRat(1, 1)))
	f := f1.Mul(f2)

	factors, err := FactorBivariateQ(f)
	if err != nil {
		t.Fatalf("FactorBivariateQ failed: %v", err)
	}
	if len(factors) == 0 {
		t.Fatalf("expected at least one factor")
	}

	prod := NewPolyConst(big.NewRat(1, 1))
	for _, fac := range factors {
		prod = prod.Mul(fac)
	}
	if !densePolyEqualRat(polyMVToDense(prod), polyMVToDense(f)) {
		t.Fatalf("factor product mismatch: got %s want %s", prod.String(), f.String())
	}
}

func TestFactorBivariateQ_RationalScaleRecovery(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	f := x.Add(y).Mul(x.Sub(y)).Mul(NewPolyConst(big.NewRat(1, 2)))
	factors, err := FactorBivariateQ(f)
	if err != nil {
		t.Fatalf("FactorBivariateQ failed: %v", err)
	}
	if len(factors) == 0 {
		t.Fatalf("expected at least one factor")
	}

	prod := NewPolyConst(big.NewRat(1, 1))
	for _, fac := range factors {
		prod = prod.Mul(fac)
	}
	if !densePolyEqualRat(polyMVToDense(prod), polyMVToDense(f)) {
		t.Fatalf("rational-scale factor product mismatch: got %s want %s", prod.String(), f.String())
	}
}

func TestFactorBivariateQ_IrreducibleFallback(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	f := x.Mul(x).Add(y.Mul(y)).Add(NewPolyConst(big.NewRat(1, 1)))

	factors, err := FactorBivariateQ(f)
	if err != nil {
		t.Fatalf("FactorBivariateQ failed: %v", err)
	}
	if len(factors) == 0 {
		t.Fatalf("expected at least one factor")
	}

	prod := NewPolyConst(big.NewRat(1, 1))
	for _, fac := range factors {
		prod = prod.Mul(fac)
	}
	if !densePolyEqualRat(polyMVToDense(prod), polyMVToDense(f)) {
		t.Fatalf("irreducible fallback product mismatch: got %s want %s", prod.String(), f.String())
	}
}

func TestFactorBivariateQ_MCA1522_SquarefreeSpecializationLift(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	f := x.Add(y).
		Mul(x.Add(y.Mul(NewPolyConst(big.NewRat(2, 1)))).Add(NewPolyConst(big.NewRat(1, 1)))).
		Mul(x.Sub(NewPolyConst(big.NewRat(3, 1))))

	factors, err := FactorBivariateQ(f)
	if err != nil {
		t.Fatalf("FactorBivariateQ failed: %v", err)
	}
	if len(factors) < 3 {
		t.Fatalf("expected multiple nontrivial factors, got %d", len(factors))
	}

	prod := NewPolyConst(big.NewRat(1, 1))
	for _, fac := range factors {
		prod = prod.Mul(fac)
	}
	if !densePolyEqualRat(polyMVToDense(prod), polyMVToDense(f)) {
		t.Fatalf("MCA1522 product mismatch: got %s want %s", prod.String(), f.String())
	}
}

func TestFactorBivariateQ_MCA1524_RepeatedAndContent(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	f := NewPolyConst(big.NewRat(2, 1)).
		Mul(x.Add(one)).
		Mul(x.Add(one)).
		Mul(y.Add(two))

	factors, err := FactorBivariateQ(f)
	if err != nil {
		t.Fatalf("FactorBivariateQ failed: %v", err)
	}
	if len(factors) < 4 {
		t.Fatalf("expected repeated/content factors, got %d", len(factors))
	}

	targetDense := polyMVToDense(x.Add(one))
	repeatCount := 0
	prod := NewPolyConst(big.NewRat(1, 1))
	for _, fac := range factors {
		prod = prod.Mul(fac)
		if denseIsAssociate(polyMVToDense(fac), targetDense) {
			repeatCount++
		}
	}
	if repeatCount < 2 {
		t.Fatalf("expected multiplicity >= 2 for x+1, got %d", repeatCount)
	}
	if !densePolyEqualRat(polyMVToDense(prod), polyMVToDense(f)) {
		t.Fatalf("MCA1524 repeated/content product mismatch: got %s want %s", prod.String(), f.String())
	}
}
