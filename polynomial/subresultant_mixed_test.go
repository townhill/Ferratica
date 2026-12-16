package polynomial

import (
	"math/big"
	"testing"
)

// TestSubresultantPRSMixedCoeff ensures subresultant PRS works when coefficients
// involve a transcendental tower variable (e.g., t = exp(x)) and the main
// variable is x. We construct a minimal polynomial y^2 - (t^2+1) and compute
// the resultant with its derivative to ensure no invariant violations occur.
func TestSubresultantPRSMixedCoeff(t *testing.T) {
	// Build t as a coefficient variable (treated as constant in x)
	tVar := NewPolyVar("t1")

	// Build f(x) = t1^2 + 1
	fx := tVar.Mul(tVar).Add(NewPolyConst(big.NewRat(1, 1)))

	// Minimal polynomial: y^2 - f(x) in variable y
	yPoly := NewPolyOverFieldMonomial("y", NewRationalOne(), 2)
	minPoly := yPoly.Sub(NewPolyOverFieldConst(NewRationalFunc(fx, polyOne)))

	// Derivative wrt y: 2y
	minPolyPrime, err := minPoly.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate failed: %v", err)
	}

	// Resultant should be well-defined and non-zero
	res, err := Resultant(minPoly, minPolyPrime)
	if err != nil {
		t.Fatalf("Resultant failed on mixed-coefficient minimal poly: %v", err)
	}
	if res == nil || res.IsZero() {
		t.Fatalf("Resultant unexpectedly zero for mixed-coefficient minimal poly")
	}
}
