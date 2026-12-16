package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// simpleQuadraticExtension is y^2 = x: f = x is squarefree of odd degree 1, so it is within
// hyperellipticRiemannRochExact's scope and the public API certifies it.
func TestRiemannRochBasisGeneralQuadratic(t *testing.T) {
	ext := simpleQuadraticExtension()
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed: %v", err)
	}
	D := NewDivisor(ext) // zero divisor
	rr, err := RiemannRochBasisGeneral(D, basis)
	if err != nil {
		t.Fatalf("RiemannRochBasisGeneral errored: %v", err)
	}
	if len(rr) != 1 {
		t.Fatalf("expected L(0) to have dimension 1, got %d", len(rr))
	}
}

// TestRiemannRochBasisGeneralCubicIsCertifiedByHess replaces the Ferratica-2qmq pin
// "RiemannRochBasisGeneral must refuse to certify a degree-3 extension". That refusal existed only
// because the internal degree-n route's "exact" bit was unsound (y^3 = x, D = Q0 - P1 reported
// exact=true with dimension 3 although a degree-0 divisor has l(D) <= 1) and no exact solver
// covered degree >= 3. Ferratica-2uww adds one (Hess, riemann_roch_hess.go), validated
// against an exact oracle on y^n = x; the public API now certifies degree >= 3 through it, so L(0)
// on y^3 = x is certified: the constants, dimension 1. The refusal is still pinned, for a shape
// Hess declines, in TestOldDegree3RouteNeverReportsExact and TestRiemannRochPublicAPI_UncertifiedCases.
func TestRiemannRochBasisGeneralCubicIsCertifiedByHess(t *testing.T) {
	// cubic minimal polynomial y^3 = x
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral cubic failed: %v", err)
	}
	D := NewDivisor(ext)
	rr, err := RiemannRochBasisGeneral(D, basis)
	if err != nil {
		t.Fatalf("RiemannRochBasisGeneral(y^3 = x, D = 0) errored: %v", err)
	}
	if len(rr) != 1 {
		t.Fatalf("L(0) on y^3 = x has dimension %d, want 1 (the constants)", len(rr))
	}
	one := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	if !hessSpansEqual(t, rr, []*AlgebraicFunction{one}) {
		t.Errorf("L(0) on y^3 = x is not spanned by the constants: %v", rr)
	}
}
