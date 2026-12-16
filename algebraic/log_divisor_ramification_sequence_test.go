package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"strings"
	"testing"
)

func containsLinearRootInRamificationClass(seq *ramificationDivisorSequence, r int, root *polynomial.RationalFunc) bool {
	if seq == nil || root == nil {
		return false
	}
	class := seq.byRamification[r]
	if len(class) == 0 {
		return false
	}
	for _, p := range class {
		roots, err := extractRootsOfFactor(p)
		if err != nil || len(roots) != 1 || roots[0] == nil {
			continue
		}
		if roots[0].Sub(root).IsZero() {
			return true
		}
	}
	return false
}

func TestComputeRamificationDivisorSequence_SplitsD1AndD2(t *testing.T) {
	// y^2 = x + 1
	// support prime x+2 should remain in D_1, while ramified prime x+1 must be in D_2.
	x := polynomial.NewPolyOverFieldVar("x")
	xPlus1 := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))))
	xPlus2 := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(xPlus1.ToPolyMV().Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	seq, err := computeRamificationDivisorSequence(ext, basis, xPlus2)
	if err != nil {
		t.Fatalf("computeRamificationDivisorSequence failed: %v", err)
	}

	if !containsLinearRootInRamificationClass(seq, 1, polynomial.NewRationalConst(big.NewRat(-2, 1))) {
		t.Fatalf("expected support prime x+2 in D_1")
	}
	if !containsLinearRootInRamificationClass(seq, 2, polynomial.NewRationalConst(big.NewRat(-1, 1))) {
		t.Fatalf("expected ramified prime x+1 in D_2")
	}
}

func TestResiduePrimeCandidatesForDivisor_UsesRamificationClasses(t *testing.T) {
	// y^2 = x(x-1), support only x.
	// Candidate generation should add x-1 through D_2 (ramification class), not just support.
	x := polynomial.NewPolyOverFieldVar("x")
	xMinus1 := x.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	radicand := x.Mul(xMinus1)

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(radicand.ToPolyMV().Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	support := polynomial.NewPolyOverFieldVar("x")
	cands, err := residuePrimeCandidatesForDivisor(ext, basis, support)
	if err != nil {
		t.Fatalf("residuePrimeCandidatesForDivisor failed: %v", err)
	}

	foundXMinus1 := false
	for _, c := range cands {
		if c.Prime == nil || c.Prime.Degree() != 1 {
			continue
		}
		roots, err := extractRootsOfFactor(c.Prime)
		if err != nil || len(roots) != 1 || roots[0] == nil {
			continue
		}
		if roots[0].Sub(polynomial.NewRationalConst(big.NewRat(1, 1))).IsZero() {
			foundXMinus1 = true
			if c.Ramification != 2 {
				t.Fatalf("expected x-1 candidate ramification=2, got %d", c.Ramification)
			}
			if !strings.Contains(c.Source, "D_2") {
				t.Fatalf("expected x-1 candidate source to reference D_2, got %q", c.Source)
			}
		}
	}
	if !foundXMinus1 {
		t.Fatalf("expected candidate for x-1 from ramification classes")
	}
}
