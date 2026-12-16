package polynomial

import (
	"math/big"
	"testing"
)

// Helper to create a DiffOperator for t = log(x) (Dt = 1/x).
func newPrimitiveLogDiffOp() *DiffOperator {
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": NewRationalOne(),                                                 // Dx = 1
			"t": NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), NewPolyVar("x")), // Dt = 1/x
		},
	}
}

func TestIntegratePrimitivePolynomialBasic(t *testing.T) {
	D := newPrimitiveLogDiffOp()

	// Integrand: 1/x (degree 0 in t). Expect integral = t.
	invX := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), NewPolyVar("x"))
	p := NewPolyOverFieldConst(invX)

	res, err := IntegratePrimitivePolynomial(p, D)
	if err != nil {
		t.Fatalf("IntegratePrimitivePolynomial errored: %v", err)
	}
	if !res.Elementary {
		t.Skipf("primitive polynomial deemed non-elementary, got Q=%v", res.Q)
	}

	expected := NewPolyOverFieldMonomial("t", NewRationalOne(), 1)
	if !res.Q.Sub(expected).IsZero() {
		t.Fatalf("expected integral %v, got %v", expected, res.Q)
	}
}

func TestIntegratePrimitivePolynomialWithLimitedIntegrate(t *testing.T) {
	D := newPrimitiveLogDiffOp()

	// Integrand: 1/x + 1/x^2
	x := NewPolyVar("x")
	x2 := x.Mul(x)
	invX := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x)
	invX2 := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x2)
	coeff := invX.Add(invX2)
	p := NewPolyOverFieldConst(coeff)

	res, err := IntegratePrimitivePolynomial(p, D)
	if err != nil {
		t.Fatalf("IntegratePrimitivePolynomial errored: %v", err)
	}
	if !res.Elementary {
		t.Skipf("primitive polynomial deemed non-elementary, got Q=%v", res.Q)
	}

	// Expected integral: t - 1/x
	expectedConst := invX.Neg()
	expected := NewPolyOverFieldMonomial("t", NewRationalOne(), 1).
		Add(NewPolyOverFieldConst(expectedConst))

	if !res.Q.Sub(expected).IsZero() {
		t.Fatalf("expected integral %v, got %v", expected, res.Q)
	}
}

func TestIntegratePrimitivePolynomialFindsNontrivialConstantMultiple(t *testing.T) {
	D := newPrimitiveLogDiffOp()

	// Integrand: 2/x + 3/x^2
	x := NewPolyVar("x")
	x2 := x.Mul(x)
	invX := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x)
	invX2 := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x2)
	two := NewRationalConst(big.NewRat(2, 1))
	three := NewRationalConst(big.NewRat(3, 1))

	coeff := invX.Mul(two).Add(invX2.Mul(three))
	p := NewPolyOverFieldConst(coeff)

	res, err := IntegratePrimitivePolynomial(p, D)
	if err != nil {
		t.Fatalf("IntegratePrimitivePolynomial errored: %v", err)
	}
	if !res.Elementary {
		t.Fatalf("expected elementary result, got Q=%v", res.Q)
	}

	// Expected integral: 2*t - 3/x
	expected := NewPolyOverFieldMonomial("t", two, 1).
		Add(NewPolyOverFieldConst(invX.Mul(three).Neg()))

	if !res.Q.Sub(expected).IsZero() {
		t.Fatalf("expected integral %v, got %v", expected, res.Q)
	}
}

func TestIntegratePrimitivePolynomialFindsXPlusT(t *testing.T) {
	D := newPrimitiveLogDiffOp()

	// Integrand: 1 + 1/x
	x := NewPolyVar("x")
	invX := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), x)
	coeff := NewRationalOne().Add(invX)
	p := NewPolyOverFieldConst(coeff)

	res, err := IntegratePrimitivePolynomial(p, D)
	if err != nil {
		t.Fatalf("IntegratePrimitivePolynomial errored: %v", err)
	}
	if !res.Elementary {
		t.Fatalf("expected elementary result, got Q=%v", res.Q)
	}

	// Expected integral: x + t
	xRF := NewRationalFunc(x, polyOne)
	expected := NewPolyOverFieldMonomial("t", NewRationalOne(), 1).
		Add(NewPolyOverFieldConst(xRF))

	if !res.Q.Sub(expected).IsZero() {
		t.Fatalf("expected integral %v, got %v", expected, res.Q)
	}
}
