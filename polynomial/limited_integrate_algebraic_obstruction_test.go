package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Guards of limitedIntegrateAlgebraicResidueObstruction (Ferratica-3x01z): the hook is
// consulted only in Trager's setting (D(x) = 1, data over K(x)(y) with K the constants), and its
// proof is passed through with the (5.13) framing.

func withStubObstruction(t *testing.T, stub AlgebraicLimitedIntegrationObstruction) *int {
	t.Helper()
	prev := getAlgebraicLimitedIntegrationObstruction()
	calls := 0
	RegisterAlgebraicLimitedIntegrationObstruction(func(aNum, aDen, wNum, wDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (bool, string, error) {
		calls++
		return stub(aNum, aDen, wNum, wDen, minimalPoly, baseVar, extVar, D, field)
	})
	t.Cleanup(func() { RegisterAlgebraicLimitedIntegrationObstruction(prev) })
	return &calls
}

func stubAlgebraicSetup() (a, Dt *RationalFunc, D *DiffOperator, field *DifferentialField, ext *Extension) {
	one := NewPolyConst(big.NewRat(1, 1))
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	onePlusX2 := x.Mul(x).Add(one)
	// y^2 = 1 + x^2, D(y) = x/y.
	minPoly := NewPolyOverFieldMonomial("y", NewRationalOne(), 2).Add(NewPolyOverFieldConst(NewRationalFunc(onePlusX2.Neg(), one)))
	ext = &Extension{Var: "y", Type: ExtensionAlgebraic, MinimalPoly: minPoly}
	D = &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": NewRationalFunc(one, one),
		"y": NewRationalFunc(x, y),
	}}
	field = &DifferentialField{BaseVar: "x"}
	a = NewRationalFunc(one, x.Mul(y))   // 1/(x*y)
	Dt = NewRationalFunc(one, onePlusX2) // D(arctan x)
	return a, Dt, D, field, ext
}

func TestAlgebraicResidueObstructionPassesTheProofThrough3x01z(t *testing.T) {
	calls := withStubObstruction(t, func(aNum, aDen, wNum, wDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (bool, string, error) {
		if baseVar != "x" || extVar != "y" {
			t.Fatalf("hook got baseVar %q extVar %q", baseVar, extVar)
		}
		if aDen.Degree() != 1 || wDen.Degree() != 0 {
			t.Fatalf("hook got deg_y aDen = %d, deg_y wDen = %d, want 1 and 0", aDen.Degree(), wDen.Degree())
		}
		return true, "stub proof", nil
	})
	a, Dt, D, field, ext := stubAlgebraicSetup()
	obstructed, reason := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, field, ext, "x")
	if !obstructed || *calls != 1 {
		t.Fatalf("obstructed = %v, calls = %d, want true and 1", obstructed, *calls)
	}
	for _, needle := range []string{"stub proof", "(5.13)", "K(x)(y)"} {
		if !strings.Contains(reason, needle) {
			t.Fatalf("reason %q lacks %q", reason, needle)
		}
	}
}

type sentinelErr3x01z struct{}

func (sentinelErr3x01z) Error() string { return "sentinel" }

func TestAlgebraicResidueObstructionNeverProvesWithoutTheHook3x01z(t *testing.T) {
	calls := withStubObstruction(t, func(aNum, aDen, wNum, wDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (bool, string, error) {
		return false, "not decided", nil
	})
	a, Dt, D, field, ext := stubAlgebraicSetup()
	if obstructed, reason := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, field, ext, "x"); obstructed || reason != "" {
		t.Fatalf("an undecided hook must not become a verdict: %v %q", obstructed, reason)
	}
	if *calls != 1 {
		t.Fatalf("calls = %d, want 1", *calls)
	}
	// An error inside the decision is "not decided" too.
	withStubObstruction(t, func(aNum, aDen, wNum, wDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (bool, string, error) {
		return true, "would be a proof", sentinelErr3x01z{}
	})
	if obstructed, _ := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, field, ext, "x"); obstructed {
		t.Fatalf("a hook error must not become a verdict")
	}
}

func TestAlgebraicResidueObstructionGuardsTragersSetting3x01z(t *testing.T) {
	calls := withStubObstruction(t, func(aNum, aDen, wNum, wDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField) (bool, string, error) {
		return true, "stub proof", nil
	})
	a, Dt, D, field, ext := stubAlgebraicSetup()
	one := NewPolyConst(big.NewRat(1, 1))
	x := NewPolyVar("x")

	// D(x) != 1: a monomial base (u = tan(x)), not d/dx.
	D2 := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": NewRationalFunc(x.Mul(x).Add(one), one),
		"y": D.VarDeriv["y"],
	}}
	if obstructed, _ := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D2, field, ext, "x"); obstructed || *calls != 0 {
		t.Fatalf("D(x) != 1 must not reach the hook (obstructed %v, calls %d)", obstructed, *calls)
	}

	// A lower non-constant generator t0 (a logarithm) in the data.
	D3 := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  NewRationalFunc(one, one),
		"y":  D.VarDeriv["y"],
		"t0": NewRationalFunc(one, x),
	}}
	aWithT0 := NewRationalFunc(NewPolyVar("t0"), x.Mul(NewPolyVar("y")))
	if obstructed, _ := limitedIntegrateAlgebraicResidueObstruction(aWithT0, Dt, D3, field, ext, "x"); obstructed || *calls != 0 {
		t.Fatalf("a lower non-constant generator must not reach the hook (obstructed %v, calls %d)", obstructed, *calls)
	}

	// A parameter (absent from D, so D(p) = 0) is a constant and is fine.
	aWithP := NewRationalFunc(NewPolyVar("p"), x.Mul(NewPolyVar("y")))
	if obstructed, _ := limitedIntegrateAlgebraicResidueObstruction(aWithP, Dt, D3, field, ext, "x"); !obstructed || *calls != 1 {
		t.Fatalf("a constant parameter must reach the hook (obstructed %v, calls %d)", obstructed, *calls)
	}

	// Not an algebraic extension, or no hook: nothing.
	logExt := &Extension{Var: "y", Type: ExtensionLog}
	if obstructed, _ := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, field, logExt, "x"); obstructed {
		t.Fatalf("a non-algebraic extension must not be decided")
	}
	RegisterAlgebraicLimitedIntegrationObstruction(nil)
	if obstructed, _ := limitedIntegrateAlgebraicResidueObstruction(a, Dt, D, field, ext, "x"); obstructed {
		t.Fatalf("no hook, no verdict")
	}
}
