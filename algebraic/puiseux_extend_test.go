package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// TestExtendPuiseux_SimpleRadical tests Puiseux extension for y² - x = 0.
// The solution is y = ±√x = ±x^(1/2).
func TestExtendPuiseux_SimpleRadical(t *testing.T) {
	// F(x,y) = y² - x
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	x := polynomial.NewPolyOverFieldVar("x")
	F := y2.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	// Initial series: y = 1*x^(1/2)
	series, err := NewPuiseuxSeries(2, big.NewRat(1, 2), big.NewRat(1, 1))
	if err != nil {
		t.Fatalf("NewPuiseuxSeries failed: %v", err)
	}

	t.Logf("Initial series: %s", series.String())

	// Extend by 2 terms - for y² = x, the series is exact (only one term)
	extended, err := ExtendPuiseux(F, series, "x", "y", 2)
	if err != nil {
		t.Fatalf("ExtendPuiseux failed: %v", err)
	}

	t.Logf("Extended series: %s", extended.String())
	t.Logf("NumTerms: %d", extended.NumTerms)
}

// TestExtendPuiseux_CubicRadical tests Puiseux extension for y³ - x = 0.
// The solution is y = x^(1/3).
func TestExtendPuiseux_CubicRadical(t *testing.T) {
	// F(x,y) = y³ - x
	y3 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	x := polynomial.NewPolyOverFieldVar("x")
	F := y3.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	// Initial series: y = 1*x^(1/3)
	series, err := NewPuiseuxSeries(3, big.NewRat(1, 3), big.NewRat(1, 1))
	if err != nil {
		t.Fatalf("NewPuiseuxSeries failed: %v", err)
	}

	t.Logf("Initial series: %s", series.String())

	// Extend
	extended, err := ExtendPuiseux(F, series, "x", "y", 2)
	if err != nil {
		t.Fatalf("ExtendPuiseux failed: %v", err)
	}

	t.Logf("Extended series: %s", extended.String())
	t.Logf("NumTerms: %d", extended.NumTerms)
}

// TestPuiseuxString tests the String() method for PuiseuxSeries.
func TestPuiseuxString(t *testing.T) {
	// y = 1*x^(1/2) + 2*x
	series := &PuiseuxSeries{
		Ramification: 2,
		InitialExp:   big.NewRat(1, 2),
		Coefficients: []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1)},
		NumTerms:     2,
	}

	str := series.String()
	t.Logf("Series: %s", str)

	if str == "" || str == "0" {
		t.Errorf("expected non-zero string, got %q", str)
	}
}

// TestPartialDerivativeY tests the partial derivative computation.
func TestPartialDerivativeY(t *testing.T) {
	// F = y² + 3y + 1
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	y := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(3, 1)), 1)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	F := y2.Add(y).Add(one)

	// ∂F/∂y = 2y + 3
	Fy := partialDerivativeY(F, "y")

	t.Logf("F = %v", F)
	t.Logf("∂F/∂y = %v", Fy)

	if Fy.IsZero() {
		t.Errorf("expected non-zero derivative")
	}
}
