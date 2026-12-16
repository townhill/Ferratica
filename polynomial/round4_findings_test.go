package polynomial

import (
	"math/big"
	"testing"
)

func TestRound4_PolyGCDInNumberField_UsesReducedCoefficientArithmetic(t *testing.T) {
	// In K = Q(t) / (t^2 + t + 1), t is a primitive cube root of unity,
	// so y - t divides y^3 - 1 in K[y].
	minPoly := NewPolyOverFieldMonomial("t", rationalOne, 2).
		Add(NewPolyOverFieldMonomial("t", rationalOne, 1)).
		Add(NewPolyOverFieldConst(rationalOne))

	f := NewPolyOverFieldMonomial("y", rationalOne, 3).
		Sub(NewPolyOverFieldConst(rationalOne))
	g := buildXMinusAlpha("y", "t")

	gcd, err := PolyGCDInNumberField(f, g, minPoly, "t", "y")
	if err != nil {
		t.Fatalf("PolyGCDInNumberField failed: %v", err)
	}
	if gcd == nil || gcd.Degree() != 1 {
		t.Fatalf("expected linear gcd, got %v", gcd)
	}
}

func TestRound4_RationalFuncDegreeIn_AccountsForDenominator(t *testing.T) {
	z3 := NewPolyVar("z").Mul(NewPolyVar("z")).Mul(NewPolyVar("z"))
	r := NewRationalFunc(polyOne, z3.Add(polyOne))
	if deg := rationalFuncDegreeIn(r, "z"); deg != 3 {
		t.Fatalf("expected degree 3 from denominator dependence, got %d", deg)
	}
}

func TestRound4_IntegratePrimitiveDE_NonConstantCoefficient(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(NewPolyVar("x"), polyOne), // Dt = x (primitive)
		},
	}

	c := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne))
	q, err := integratePrimitiveDE(c, D, "t")
	if err != nil {
		t.Fatalf("integratePrimitiveDE failed: %v", err)
	}

	qRF, err := polyOverFieldToRationalFuncMultivariate(q)
	if err != nil {
		t.Fatalf("failed to convert q: %v", err)
	}
	cRF, err := polyOverFieldToRationalFuncMultivariate(c)
	if err != nil {
		t.Fatalf("failed to convert c: %v", err)
	}

	if !D.DerivRationalFunc(qRF).Sub(cRF).Simplify().IsZero() {
		t.Fatalf("returned primitive integral does not satisfy D(q)=c: q=%v", q)
	}
}

func TestRound4_ConvertPairToArctan_RejectsRealOppositeShifts(t *testing.T) {
	// Real shifts ±1 are not complex conjugate-imaginary offsets and should not
	// be converted to arctan by the conjugate-pair fallback.
	xPlusOne := NewRationalFunc(NewPolyVar("x").Add(NewPolyConst(big.NewRat(1, 1))), polyOne)
	xMinusOne := NewRationalFunc(NewPolyVar("x").Sub(NewPolyConst(big.NewRat(1, 1))), polyOne)

	c1 := rationalOne
	c2 := c1.Neg()

	t1 := &RealLogTerm{Coeff: c1, Arg: xPlusOne}
	t2 := &RealLogTerm{Coeff: c2, Arg: xMinusOne}

	if areConjugatePair(t1, t2, "x") {
		t.Fatalf("real opposite shifts must not be treated as conjugate pair")
	}

	atanTerm := convertPairToArctan(t1, t2, "x")
	if atanTerm != nil {
		t.Fatalf("expected no arctan conversion, got %+v", atanTerm)
	}
}

func TestRound4_IntegrateHypertanDE_VerifiesExactSolution(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalFunc(NewPolyVar("t").Mul(NewPolyVar("t")).Add(polyOne), polyOne), // Dt = t^2 + 1
		},
	}

	c := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))
	q, err := integrateHypertanDE(c, D, "t")
	if err != nil {
		t.Fatalf("integrateHypertanDE failed on solvable case: %v", err)
	}
	if q == nil {
		t.Fatalf("integrateHypertanDE returned nil solution")
	}

	qRF, err := polyOverFieldToRationalFuncMultivariate(q)
	if err != nil {
		t.Fatalf("failed to convert q: %v", err)
	}
	cRF, err := polyOverFieldToRationalFuncMultivariate(c)
	if err != nil {
		t.Fatalf("failed to convert c: %v", err)
	}
	if !D.DerivRationalFunc(qRF).Sub(cRF).Simplify().IsZero() {
		t.Fatalf("returned hypertan integral does not satisfy D(q)=c: q=%v", q)
	}
}

func TestRound4_IntegrateHypertanDE_RejectsNoPolynomialSolution(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalFunc(NewPolyVar("t").Mul(NewPolyVar("t")).Add(polyOne), polyOne), // Dt = t^2 + 1
		},
	}

	// No polynomial q in k[t] satisfies D(q)=t when Dt=t^2+1 over constant k.
	c := NewPolyOverFieldMonomial("t", rationalOne, 1)
	q, err := integrateHypertanDE(c, D, "t")
	if err == nil {
		t.Fatalf("expected no-solution error, got q=%v", q)
	}
}
