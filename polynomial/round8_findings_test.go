package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

func TestRound8_IntegrateXTimesRadical_DoesNotSilentlyReturnZero(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	x := NewPolyVar("x")
	f := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)).Sub(x.Mul(x)), polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: f,
	}

	integral, err := integrateXTimesRadical(rationalOne, f, D, ext, "x")
	if err == nil && (integral == nil || integral.IsZero()) {
		t.Fatalf("expected fail-closed error or non-zero antiderivative, got integral=%v err=%v", integral, err)
	}
}

func TestRound8_RdeBoundDegreePrim_NoCancellationWhenPolynomialPartMismatch(t *testing.T) {
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	xSq := xRF.Mul(xRF).Simplify()

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": xRF, // primitive monomial: Dt = x
		},
	}

	a := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))
	b := NewPolyOverFieldMonomial("t", xSq.Neg(), 1) // alpha = -lc(b)/lc(a) = x^2
	c := NewPolyOverFieldConst(rationalOne)

	// Dt = x = D(x^2/2) is a derivative in k = Q(x), so t is not a primitive monomial over k
	// (t - x^2/2 is a new constant), and alpha = x^2 = m*Dt + D(x^3/3 - m*x^2/2) for EVERY integer
	// m: the cancellation test of Bronstein p.198 has no unique answer and no finite bound is
	// proved. This test used to pin a finite bound; since Ferratica-0y53q.9 the exported
	// function declines with ErrRischDEUndecided rather than return an unproved bound.
	bound, err := RdeBoundDegreePrim(a, b, c, D, "t")
	if err == nil || !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("expected a decline wrapping ErrRischDEUndecided, got %+v err=%v", bound, err)
	}
}

func TestRound8_LimitedIntegrateAlgebraic_AllowsNonZeroC(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFunc(x, polyOne),
		},
	}

	// Algebraic extension: y^3 = x
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 3)
	minPoly.Const = NewRationalFunc(x, polyOne).Neg()
	ext := &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
	}
	field := NewDifferentialField("x")
	field.Extensions = []*Extension{ext}

	// a = Dt = 1/y has the exact solution b=0, c=1.
	Dt := NewRationalFunc(polyOne, y)
	a := Dt

	b, c, ok, err := limitedIntegrateAlgebraic(a, Dt, D, field, ext, "x")
	if err != nil {
		t.Fatalf("limitedIntegrateAlgebraic returned error: %v", err)
	}
	if !ok {
		t.Fatalf("expected solution for a=Dt in algebraic extension, got ok=false")
	}
	if c == nil || c.IsZero() {
		t.Fatalf("expected non-zero c, got c=%v (b=%v)", c, b)
	}
	if !IsConstantInField(c, field) {
		t.Fatalf("expected c to be constant in field, got c=%v", c)
	}

	residual := D.DerivRationalFunc(b).Add(c.Mul(Dt)).Sub(a).Simplify()
	if !IsZeroInField(residual, field) {
		t.Fatalf("solution does not verify: residual=%v, b=%v, c=%v", residual, b, c)
	}
}

func TestRound8_LimitedIntegrateAlgebraic_MixedTermRecoversC(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
		},
	}

	// Algebraic extension: y^2 = 1 - x^2
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2)
	minPoly.Const = NewRationalFunc(polyOne.Sub(x.Mul(x)), polyOne).Neg()
	ext := &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
	}
	field := NewDifferentialField("x")
	field.Extensions = []*Extension{ext}

	// Dt = 1/y and a = x/y + 1/y.
	Dt := NewRationalFunc(polyOne, y)
	a := NewRationalFunc(x.Add(polyOne), y)

	b, c, ok, err := limitedIntegrateAlgebraic(a, Dt, D, field, ext, "x")
	if err != nil {
		t.Fatalf("limitedIntegrateAlgebraic returned error: %v", err)
	}
	if !ok {
		t.Fatalf("expected solution for mixed a=x/y+1/y, got ok=false")
	}
	if c == nil || c.IsZero() {
		t.Fatalf("expected non-zero c for mixed decomposition, got c=%v b=%v", c, b)
	}
	if c.Simplify().String() != "1" {
		t.Fatalf("expected c=1 for a=x/y+1/y decomposition, got c=%v (b=%v)", c, b)
	}

	radExt := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: NewRationalFunc(polyOne.Sub(x.Mul(x)), polyOne),
	}
	residual := derivRational(b, D, radExt).Add(c.Mul(Dt)).Sub(a).Simplify()
	if !residual.IsZero() && !IsZeroConstant(residual) {
		t.Fatalf("solution does not verify in quadratic extension: residual=%v b=%v c=%v", residual, b, c)
	}
}
