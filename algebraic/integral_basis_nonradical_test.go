package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// TestIntegralBasis_NonRadicalQuadratic tests integral basis computation for
// a non-radical quadratic extension y² + xy + 1 = 0.
func TestIntegralBasis_NonRadicalQuadratic(t *testing.T) {
	// y² + xy + 1 = 0 has an x*y term, making it non-radical
	x := polynomial.NewPolyOverFieldVar("x")
	xy := polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)
	min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(xy).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	ext := NewAlgebraicExtension(min, "x", "y")

	// Verify this is detected as non-radical
	if !isNonRadicalAlgebraic(min, ext) {
		t.Fatalf("expected non-radical detection for y² + xy + 1")
	}

	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed for non-radical quadratic: %v", err)
	}

	if basis.Degree != 2 {
		t.Errorf("expected degree 2, got %d", basis.Degree)
	}

	if len(basis.Elements) != 2 {
		t.Errorf("expected 2 basis elements, got %d", len(basis.Elements))
	}

	t.Logf("Non-radical quadratic integral basis computed successfully")
	for i, elem := range basis.Elements {
		t.Logf("  w_%d = %v", i, elem.Rep)
	}
}

// TestIntegralBasis_NonRadicalCubic tests integral basis computation for
// a non-radical cubic extension y³ + xy + 1 = 0.
func TestIntegralBasis_NonRadicalCubic(t *testing.T) {
	// y³ + xy + 1 = 0 is a non-radical curve (has x*y term)
	x := polynomial.NewPolyOverFieldVar("x")
	xy := polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))), 1)
	y3 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	min := y3.Add(xy).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	ext := NewAlgebraicExtension(min, "x", "y")

	// Verify this is detected as non-radical
	if !isNonRadicalAlgebraic(min, ext) {
		t.Fatalf("expected non-radical detection for y³ + xy + 1")
	}

	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed for non-radical cubic: %v", err)
	}

	if basis.Degree != 3 {
		t.Errorf("expected degree 3, got %d", basis.Degree)
	}

	if len(basis.Elements) != 3 {
		t.Errorf("expected 3 basis elements, got %d", len(basis.Elements))
	}

	t.Logf("Non-radical cubic integral basis computed successfully")
	for i, elem := range basis.Elements {
		t.Logf("  w_%d = %v", i, elem.Rep)
	}
}

// Regression for Schultz Example 6.1 shape: the non-radical integral-basis loop
// must terminate (return basis or a justified error), not run indefinitely.
//
// Ferratica-2hdo: this used to race ComputeIntegralBasis against time.After in a
// goroutine that was neither cancelled nor joined, so on expiry the work carried on beside
// every later subtest. ComputeIntegralBasis takes no deadline, so process isolation is the
// only mechanism that bounds the test AND releases the CPU.
func init() {
	BLRegisterSubprocCase("integral-basis/nonradical-cubic-schultz-shape", func(t *testing.T) {
		x := polynomial.NewPolyOverFieldVar("x")
		x3 := x.Mul(x).Mul(x)

		min := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
			Add(polynomial.NewPolyOverFieldMonomial("y", rfFromPoly(x3), 1)).
			Add(polynomial.NewPolyOverFieldConst(rfFromPoly(x)))
		ext := NewAlgebraicExtension(min, "x", "y")

		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Logf("terminated with guarded error (acceptable for this regression): %v", err)
			return
		}
		if basis == nil || basis.Degree != 3 {
			t.Fatalf("expected degree-3 basis or guarded error, got basis=%v err=%v", basis, err)
		}
	})
}

func TestIntegralBasis_NonRadicalCubic_TerminatesOnSchultzShape(t *testing.T) {
	BLRunBounded(t, "integral-basis/nonradical-cubic-schultz-shape",
		loadbudget.Scale(25*time.Second))
}
