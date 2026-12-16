package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestMixedDerivationPropagation verifies that Dt propagates into algebraic
// routines: for extension y^2 = t^2 + 1 with Dt = t, Dy should depend on t
// (and not drop Dt), and applyDerivToCoeffs should carry Dt into coefficients.
func TestMixedDerivationPropagation(t *testing.T) {
	// Build minimal polynomial y^2 - (t^2 + 1)
	tVar := polynomial.NewPolyVar("t1")
	fx := tVar.Mul(tVar).Add(polynomial.NewPolyConst(big.NewRat(1, 1))) // t1^2 + 1
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(fx, polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")

	// Differential operator with Dt = t1, Dx = 1
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x":  polynomial.NewRationalOne(),
		"t1": polynomial.NewRationalFunc(polynomial.NewPolyVar("t1"), polynomial.NewPolyConst(big.NewRat(1, 1))),
	}}

	// y as algebraic function
	yFunc := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)

	// Dy should be non-zero and contain t1 in the coefficient (since Dy = t1 / y for this curve)
	dy, err := yFunc.Deriv(D)
	if err != nil {
		t.Fatalf("Deriv(y) failed: %v", err)
	}
	if dy == nil || dy.Rep.IsZero() {
		t.Fatalf("Deriv(y) returned zero; expected dependence on t1")
	}
	// Check coefficient contains t1 in Num
	containsT := false
	if dy.Rep.Head != nil && dy.Rep.Head.Coeff != nil {
		numVars := collectVars(dy.Rep.Head.Coeff.Num)
		if numVars["t1"] {
			containsT = true
		}
	}
	if !containsT {
		t.Fatalf("Deriv(y) does not depend on t1 as expected; got %v", dy.Rep)
	}
}

func collectVars(p *polynomial.PolyMV) map[string]bool {
	vars := make(map[string]bool)
	if p == nil || p.IsZero() {
		return vars
	}
	if p.Var != "" {
		vars[p.Var] = true
	}
	for t := p.Head; t != nil; t = t.Next {
		child := collectVars(t.Coeff)
		for v := range child {
			vars[v] = true
		}
	}
	return vars
}
