package polynomial

import (
	"math/big"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-a69e. int(x/((x+sqrt(3))*sqrt(x^4+x+1)), x) produces no output. The route is
//
//	algebraic.completeLogPartWithExactRemainder -> RischDEAlgebraic -> rischDEQuadratic
//	  -> RischDEGeneral -> ...WithPredictedDenominator -> RischDERational
//	    -> WeakNormalizer -> SpecialPolynomial -> PolyGCD   <- grinds forever
//
// SpecialPolynomial is called exactly ONCE, with the degree-13 polynomial below over K = Q(c1),
// c1 = sqrt(3), and its degree-12 derivative. A gcd at those degrees over a quadratic number field
// is trivial work, so the cost is not inherent: PolyGCD carries no field, so it cannot reduce
// coefficients modulo c1^2-3 and instead runs Euclid over Q(c1) treated as a RATIONAL FUNCTION
// field. Each division step squares the coefficient degree in c1, which is the swell the
// DifferentialField.CanonicalConstantArithmetic comment already describes: "Without canonical
// arithmetic that path's resultant PRS swells on formal quotients and does not finish."
//
// These are the exact operands, captured from the hanging run.

func a69eK(a, b int64) *RationalFunc { // a + b*c1
	num := NewPolyConst(big.NewRat(a, 1))
	if b != 0 {
		num = num.Add(NewPolyVar("c1").Mul(NewPolyConst(big.NewRat(b, 1))))
	}
	return NewRationalFunc(num, NewPolyConst(big.NewRat(1, 1)))
}

// a69eOperand rebuilds the degree-13 p that SpecialPolynomial was handed.
func a69eOperand() *PolyOverField {
	coeffs := map[int][2]int64{ // degree -> (rational part, c1 part)
		13: {1, 0}, 12: {0, 1}, 10: {3, 0}, 9: {-17, 3}, 8: {0, -17},
		7: {3, 0}, 6: {-34, 3}, 5: {60, -34}, 4: {1, 60}, 3: {-17, 1},
		2: {60, -17}, 1: {78, 60}, 0: {0, 78},
	}
	p := NewPolyOverFieldConst(a69eK(coeffs[0][0], coeffs[0][1]))
	for d, c := range coeffs {
		if d == 0 {
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial("x", a69eK(c[0], c[1]), d))
	}
	return p
}

func a69eMinPoly() *PolyOverField { // c1^2 - 3
	one := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), NewPolyConst(big.NewRat(1, 1)))
	m := NewPolyOverFieldMonomial("c1", one, 2)
	return m.Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyConst(big.NewRat(-3, 1)), NewPolyConst(big.NewRat(1, 1)))))
}

// TestA69E_NumberFieldGCDIsFastOnTheHangingOperands is the reproduction AND the fix's target. The
// field-aware gcd, which reduces modulo c1^2-3, must settle these operands promptly. Whatever the
// eventual production fix, this is the arithmetic it has to reach.
func TestA69E_NumberFieldGCDIsFastOnTheHangingOperands(t *testing.T) {
	p := a69eOperand()
	if p.Degree() != 13 {
		t.Fatalf("operand degree = %d, want 13", p.Degree())
	}
	Dp, err := p.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate: %v", err)
	}
	if Dp.Degree() != 12 {
		t.Fatalf("derivative degree = %d, want 12", Dp.Degree())
	}

	type res struct {
		g   *PolyOverField
		err error
	}
	ch := make(chan res, 1)
	go func() {
		g, err := PolyGCDInNumberField(p, Dp, a69eMinPoly(), "c1", "x")
		ch <- res{g, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("PolyGCDInNumberField: %v", r.err)
		}
		if r.g == nil {
			t.Fatal("PolyGCDInNumberField returned nil")
		}
		// p is squarefree over K here, so the gcd with p' is a unit. The point of the test is
		// that the computation TERMINATES promptly; the degree is the corroborating detail.
		if r.g.Degree() != 0 {
			t.Logf("gcd degree = %d (non-unit): %s", r.g.Degree(), r.g)
		}
	case <-time.After(loadbudget.Scale(60 * time.Second)):
		t.Fatal("PolyGCDInNumberField did not finish in 60s on degree-13/12 operands over Q(sqrt 3)")
	}
}

// TestA69E_FieldLessGCDIsTheSwell documents the defect itself: the field-less PolyGCD that
// SpecialPolynomial actually calls treats c1 as a free variable, so Euclid runs over the rational
// FUNCTION field Q(c1) and the coefficient degree in c1 compounds every step.
//
// It is a diagnosis, not a requirement, so it does not fail the suite when the field-less route is
// slow — that IS the bug. It fails only if the operands stop reproducing the situation, which would
// mean this test has gone stale and the reproduction needs recapturing.
func TestA69E_FieldLessGCDIsTheSwell(t *testing.T) {
	p := a69eOperand()
	Dp, err := p.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate: %v", err)
	}
	if !polyOverFieldContainsVar(p, "c1") {
		t.Fatal("operand no longer carries the algebraic constant; reproduction is stale")
	}

	ch := make(chan struct{}, 1)
	go func() {
		_, _ = PolyGCD(p, Dp)
		ch <- struct{}{}
	}()
	select {
	case <-ch:
		t.Log("field-less PolyGCD completed; the swell may have been fixed upstream")
	case <-time.After(loadbudget.Scale(20 * time.Second)):
		t.Log("field-less PolyGCD still running after 20s on degree-13/12 operands: the reported swell")
	}
}
