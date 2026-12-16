package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestSolveLiouvillianTower_AlgebraicExpansionRiccati(t *testing.T) {
	baseVar := "x"
	field := polynomial.NewDifferentialField(baseVar)

	one := polynomial.NewRationalOne()
	xPoly := polynomial.NewPolyVar(baseVar)
	xRF := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))

	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(xRF.Neg()))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("AddAlgebraicExtension failed: %v", err)
	}

	yPoly := polynomial.NewPolyVar("y")
	yRF := polynomial.NewRationalFunc(yPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	y2MinusX := yRF.Mul(yRF).Sub(xRF).Simplify()

	aji := xRF.Mul(xRF).Sub(one).Add(y2MinusX).Simplify()

	A := [][]*polynomial.RationalFunc{
		{polynomial.NewRationalZero(), one},
		{aji, polynomial.NewRationalZero()},
	}
	B := []*polynomial.RationalFunc{
		polynomial.NewRationalZero(),
		polynomial.NewRationalZero(),
	}

	tracer := &recordingTracer{}
	sys := &CoupledODESystem{
		A:        A,
		B:        B,
		D:        field.DerivOp,
		FieldVar: baseVar,
		Field:    field,
		Tracer:   tracer,
	}

	sol, err := sys.SolveLiouvillianTower()
	if err != nil {
		t.Fatalf("SolveLiouvillianTower failed: %v", err)
	}
	if len(sol) != 2 {
		t.Fatalf("expected 2 solution components, got %d", len(sol))
	}
	if !tracer.hasTitle("Algebraic Expansion") {
		t.Fatalf("expected Algebraic Expansion trace step")
	}
}
