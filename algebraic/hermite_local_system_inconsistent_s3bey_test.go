package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-s3bey: Trager's local system (6) (Ch.4 printed p.267) is uniquely solvable in
// his setting K(z)(y) with d/dz and gcd(V, V') = 1 (conditions (4), printed p.266). Over a
// monomial base u with D(u) = h(u) the squarefree factors V of h are special (D V = V_u·h is
// divisible by V), so the system is identically zero modulo V and the right-hand side is not.
// solveSystemModV used to return an anonymous "inconsistent linear system mod V", which surfaced
// as a hard integration ERROR. It now wraps ErrHermiteLocalSystemInconsistent, and the integrator
// reports the integrand as undecided (an "unsupported algebraic Hermite reduction" result),
// never as non-elementary and never as an error.

// TestSolveSystemModVInconsistentRowIsTyped: 0·x = 1 modulo V has no solution, and the error is
// the typed sentinel. A consistent system and a singular-but-consistent one are not errors.
func TestSolveSystemModVInconsistentRowIsTyped(t *testing.T) {
	u := polynomial.NewPolyOverFieldVar("u")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	zero := polynomial.NewPolyOverFieldZero()
	V := u.Mul(u).Add(one) // 1 + u^2

	// 0 · x = 1: inconsistent.
	if _, err := solveSystemModV([][]*polynomial.PolyOverField{{zero}}, []*polynomial.PolyOverField{one}, V); !errors.Is(err, ErrHermiteLocalSystemInconsistent) {
		t.Fatalf("0·x = 1 mod V: want ErrHermiteLocalSystemInconsistent, got %v", err)
	}
	// Variation: the same singularity in a 2x2 system whose second row is a multiple of the first.
	two := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1)))
	M := [][]*polynomial.PolyOverField{{one, one}, {two, two}}
	if _, err := solveSystemModV(M, []*polynomial.PolyOverField{one, one}, V); !errors.Is(err, ErrHermiteLocalSystemInconsistent) {
		t.Fatalf("rank-1 inconsistent 2x2 system: want ErrHermiteLocalSystemInconsistent, got %v", err)
	}
	// Control: a consistent singular system (right-hand side in the column space) solves.
	if _, err := solveSystemModV(M, []*polynomial.PolyOverField{one, two}, V); err != nil {
		t.Fatalf("consistent singular system must solve, got %v", err)
	}
	// Control: an invertible system solves.
	if _, err := solveSystemModV([][]*polynomial.PolyOverField{{one}}, []*polynomial.PolyOverField{two}, V); err != nil {
		t.Fatalf("invertible system must solve, got %v", err)
	}
}

// specialFactorFixture builds y^2 = 2/(1+u^2) over K(u) with D(u) = h(u) given directly as the
// derivation, and the integrand y·u^j/(1+u^2)^k.
func specialFactorFixture(t *testing.T, h *polynomial.RationalFunc, j, k int) (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	u := polynomial.NewPolyOverFieldVar("u")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	onePlusU2 := u.Mul(u).Add(one)
	twoOver := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(2, 1)), onePlusU2.ToPolyMV())
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(twoOver))
	ext := NewAlgebraicExtension(minPoly, "u", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("u")
	if h != nil {
		D.VarDeriv["u"] = h
	}
	coeff := polynomial.NewRationalFunc(polynomial.PolyPow(u, j).ToPolyMV(), polynomial.PolyPow(onePlusU2, k).ToPolyMV())
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)
	return f, basis, D
}

// halfOnePlusU2 is D(u) = (1+u^2)/2, the derivation of u = tan(t/2).
func halfOnePlusU2() *polynomial.RationalFunc {
	u := polynomial.NewPolyOverFieldVar("u")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	return polynomial.NewRationalFunc(u.Mul(u).Add(one).ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))).
		Mul(polynomial.NewRationalConst(big.NewRat(1, 2)))
}

// TestHermiteSpecialFactorReturnsTypedInconsistency: over u with D(u) = (1+u^2)/2 the factor
// 1+u^2 of the denominator is special, and HermiteReduce reports the typed sentinel for the whole
// family y·u^j/(1+u^2)^k. The same integrands over d/du (D(u) = 1) reduce without error, so the
// sentinel marks the violated precondition and not the integrand.
func TestHermiteSpecialFactorReturnsTypedInconsistency(t *testing.T) {
	for k := 1; k <= 3; k++ {
		for j := 0; j <= 2; j++ {
			f, basis, D := specialFactorFixture(t, halfOnePlusU2(), j, k)
			if _, _, err := HermiteReduce(f, basis, D); !errors.Is(err, ErrHermiteLocalSystemInconsistent) {
				t.Errorf("D(u)=(1+u^2)/2, j=%d k=%d: want ErrHermiteLocalSystemInconsistent, got %v", j, k, err)
			}

			fStd, basisStd, DStd := specialFactorFixture(t, nil, j, k)
			if _, _, err := HermiteReduce(fStd, basisStd, DStd); err != nil {
				t.Errorf("standard derivation, j=%d k=%d: control must reduce, got %v", j, k, err)
			}
		}
	}
}

// TestIntegrateSpecialFactorIsUndecidedNotAnError: at the algebraic Integrate level the sentinel
// maps to the "unsupported algebraic Hermite reduction" result, the same shape as the stalled
// case: no error, not elementary, and NO certified non-elementary reason, so the polynomial layer
// classifies it as unsupported (certifiedNonElementaryReason is empty) rather than as a verdict.
func TestIntegrateSpecialFactorIsUndecidedNotAnError(t *testing.T) {
	for k := 1; k <= 3; k++ {
		f, basis, D := specialFactorFixture(t, halfOnePlusU2(), 1, k)
		res, err := Integrate(f, basis, D)
		if err != nil {
			t.Fatalf("k=%d: want a result, got error %v", k, err)
		}
		if res == nil || res.IsElementary {
			t.Fatalf("k=%d: want a non-elementary-shaped (undecided) result, got %+v", k, res)
		}
		if res.Certificate == nil ||
			!strings.HasPrefix(res.Certificate.Reason, "unsupported algebraic Hermite reduction: local system (6) is inconsistent modulo V") {
			t.Fatalf("k=%d: reason %+v", k, res.Certificate)
		}
		if got := certifiedNonElementaryReason(res); got != "" {
			t.Fatalf("k=%d: an undecided Hermite result must carry no certified reason, got %q", k, got)
		}
		if got := certifiedNonElementarySemantics(res); got != "" {
			t.Fatalf("k=%d: an undecided Hermite result must carry no certified semantics, got %q", k, got)
		}
	}
}
