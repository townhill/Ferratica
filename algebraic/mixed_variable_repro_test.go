package algebraic_test

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// TestBugRepro_MixedVariableOrdering reproduces the issue where 1/(sqrt(x)*(x+1))
// had trace errors because the denominator was treated as polynomial in x with y coeffs,
// and not correctly lifted to the algebraic extension.
func TestBugRepro_MixedVariableOrdering(t *testing.T) {
	// 1. Setup field: Q(x)
	field := polynomial.NewDifferentialField("x")

	// 2. Setup MinPoly: y^2 - x
	x := polynomial.NewPolyVar("x")
	y := polynomial.NewPolyVar("y")

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	negX := polynomial.NewRationalFunc(x.Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(negX))

	// 3. Construct the mixed polynomial: Den = y*x + y
	// This is a polynomial in x, with coefficients y
	yRat := polynomial.NewRationalFunc(y, polynomial.NewPolyConst(big.NewRat(1, 1)))

	// fDen = y*x + y (as PolyOverField in x)
	// Term x^1 * y
	term1 := polynomial.NewPolyOverFieldMonomial("x", yRat, 1)
	// Term x^0 * y
	term0 := polynomial.NewPolyOverFieldConst(yRat)
	fDen := term1.Add(term0)

	// fNum = 1
	fNum := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	// Verify input structure
	if fDen.Var != "x" {
		t.Fatalf("Test setup failure: fDen should have Var='x', got '%s'", fDen.Var)
	}

	// 4. Define extension and call Integrate
	// D(y) = 1/(2y).

	// 1/(2y)
	dy := polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(1, 1)),
		polynomial.NewPolyVar("y").Mul(polynomial.NewPolyConst(big.NewRat(2, 1))),
	)

	ext := &polynomial.Extension{
		Type:        polynomial.ExtensionAlgebraic,
		Var:         "y",
		MinimalPoly: minPoly,
		Deriv:       dy,
	}
	field.Extensions = append(field.Extensions, ext)

	// Update derivation operator
	field.DerivOp.VarDeriv["y"] = dy

	// Call Integrate
	result, err := polynomial.Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}

	// Expectation: 2*sqrt(x)*log(0) + C is what user saw (bad).
	// Correct answer:
	// Int 1/(sqrt(x)*(x+1)) dx. u=sqrt(x), x=u^2, dx=2u du.
	// Int 1/(u*(u^2+1)) * 2u du = Int 2/(u^2+1) du = 2 arctan(u)
	// = 2 arctan(sqrt(x)).
	// Arctan(sqrt(x)) can be Log form: i * log((1-i*sqrt(x))/(1+i*sqrt(x)))?

	if !result.IsElementary {
		t.Errorf("Expected elementary result, got non-elementary")
	}

	if len(result.LogParts) == 0 && len(result.ArctanParts) == 0 && len(result.RealLogParts) == 0 {
		// Just rational part?
		if result.RationalPartNum != nil && !result.RationalPartNum.IsZero() {
			t.Logf("Result is rational: %v", result.RationalPartNum)
		} else {
			t.Errorf("Result is empty (0)")
		}
	} else {
		t.Logf("Success! Result contains %d log parts, %d arctan parts", len(result.LogParts), len(result.ArctanParts))
	}
}
