package polynomial

import (
	"math/big"
	"testing"
)

func TestSolveQuadraticCoupledRationalBaseField_ExpSqrtCases(t *testing.T) {
	baseVar := "x"
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}

	xRF := NewRationalFunc(NewPolyVar(baseVar), polyOne)
	Z := xRF
	two := NewRationalConst(big.NewRat(2, 1))
	DZ := D.DerivRationalFunc(Z)
	alpha := DZ.Div(Z.Mul(two)) // DZ/(2Z) = 1/(2x)

	f0 := rationalZero
	f1 := rationalOne.Div(two.Mul(xRF)) // 1/(2x)
	h := f0.Add(alpha)

	for _, tc := range []struct {
		name string
		g0   *RationalFunc
		g1   *RationalFunc
	}{
		{name: "g=1", g0: rationalOne, g1: rationalZero},
		{name: "g=x", g0: xRF, g1: rationalZero},
	} {
		t.Run(tc.name, func(t *testing.T) {
			u, v, ok, err := solveQuadraticCoupledRationalBaseField(f0, f1, tc.g0, tc.g1, Z, alpha, D, baseVar, nil)
			if err != nil {
				t.Fatalf("solveQuadraticCoupledRationalBaseField error: %v", err)
			}
			if !ok {
				t.Fatalf("expected ok=true")
			}
			if u == nil || v == nil {
				t.Fatalf("expected non-nil u,v")
			}

			// Verify the solution in the original coupled system:
			//   D(u) + f0*u + f1*Z*v = g0
			//   D(v) + (f0+alpha)*v + f1*u = g1
			res1 := D.DerivRationalFunc(u).Add(f0.Mul(u)).Add(f1.Mul(Z).Mul(v)).Sub(tc.g0)
			res2 := D.DerivRationalFunc(v).Add(h.Mul(v)).Add(f1.Mul(u)).Sub(tc.g1)
			if !(res1.IsZero() || IsZeroConstant(res1)) || !(res2.IsZero() || IsZeroConstant(res2)) {
				t.Fatalf("verification failed: res1=%v res2=%v", res1, res2)
			}
		})
	}
}

func TestSolveQuadraticCoupledConstantBaseField_AlgebraicConstant(t *testing.T) {
	baseVar := "x"
	field := NewDifferentialField(baseVar)

	aVar := "a"
	minPoly := NewPolyOverFieldMonomial(aVar, rationalOne, 2).
		Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	if err := field.AddAlgebraicExtension(minPoly, aVar); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	D := field.DerivOp
	aRF := NewRationalFunc(NewPolyVar(aVar), polyOne)

	f0 := rationalZero
	f1 := aRF
	g0 := aRF
	g1 := rationalZero
	Z := rationalOne
	alpha := rationalZero

	u, v, ok, err := solveQuadraticCoupledRationalBaseField(f0, f1, g0, g1, Z, alpha, D, baseVar, field)
	if err != nil {
		t.Fatalf("solveQuadraticCoupledRationalBaseField error: %v", err)
	}
	if !ok {
		t.Fatalf("expected ok=true for constant-field case")
	}
	if u == nil || v == nil {
		t.Fatalf("expected non-nil u,v")
	}

	h := f0.Add(alpha)
	res1 := D.DerivRationalFunc(u).Add(f0.Mul(u)).Add(f1.Mul(Z).Mul(v)).Sub(g0)
	res2 := D.DerivRationalFunc(v).Add(h.Mul(v)).Add(f1.Mul(u)).Sub(g1)
	if !IsZeroInField(res1, field) || !IsZeroInField(res2, field) {
		t.Fatalf("verification failed: res1=%v res2=%v", res1, res2)
	}

	uConst, vConst, okConst, err := solveQuadraticCoupledConstantBaseField(f0, f1, g0, g1, Z, alpha, D, baseVar, field)
	if err != nil {
		t.Fatalf("solveQuadraticCoupledConstantBaseField error: %v", err)
	}
	if !okConst {
		t.Fatalf("expected ok=true from constant-field solver")
	}
	if uConst == nil || vConst == nil {
		t.Fatalf("expected non-nil constant-field u,v")
	}

	if !IsZeroInField(u.Sub(uConst), field) || !IsZeroInField(v.Sub(vConst), field) {
		t.Fatalf("expected rational-path fallback and direct constant-field solver to agree: u=%v uConst=%v v=%v vConst=%v", u, uConst, v, vConst)
	}
}

func TestRischDEAlgebraic_Quadratic_ExpSqrtCases(t *testing.T) {
	// Quadratic extension: y^2 - x = 0 (i.e. y = sqrt(x))
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).Add(
		NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x").Neg(), polyOne)),
	)

	field := NewDifferentialField("x")
	field.AddAlgebraicExtension(minPoly, "y")
	D := field.DerivOp

	// f = 1/(2*y) in K(y); represent as polynomial via 1/y = y/x (mod y^2-x).
	fAlg := NewPolyOverFieldMonomial("y", NewRationalFunc(polyOne, NewPolyVar("x").Mul(NewPolyConst(big.NewRat(2, 1)))), 1)

	for _, tc := range []struct {
		name string
		g    *PolyOverField
	}{
		{name: "g=1", g: NewPolyOverFieldConst(rationalOne)},
		{name: "g=x", g: NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			res, err := RischDEAlgebraic(fAlg, tc.g, minPoly, "y", D, field)
			if err != nil {
				t.Fatalf("RischDEAlgebraic error: %v", err)
			}
			if res == nil || !res.HasSolution || res.Y == nil {
				t.Fatalf("expected solution, got %+v", res)
			}
		})
	}
}

func TestRischDEAlgebraic_QuadraticWithLinearTerm(t *testing.T) {
	// m(y)=y^2+y has a non-zero linear term; specialized y^2=Z logic is invalid.
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).
		Add(NewPolyOverFieldMonomial("y", rationalOne, 1))

	field := NewDifferentialField("x")
	D := field.DerivOp

	f := NewPolyOverFieldZero()
	g := NewPolyOverFieldMonomial("y", rationalOne, 1) // g = y

	res, err := RischDEAlgebraic(f, g, minPoly, "y", D, field)
	if err != nil {
		t.Fatalf("RischDEAlgebraic error: %v", err)
	}
	if res == nil || !res.HasSolution || res.Y == nil {
		t.Fatalf("expected solution for Dy = y over constant algebraic extension, got %+v", res)
	}
}
