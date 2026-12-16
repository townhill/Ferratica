package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Phase 1 (Ferratica-0n1p.2) affine singular detection: for y^2 = g(x), the plane curve
// is singular exactly at the double roots of g (disc_y(y^2-g) ∝ g). Detection records the
// singular support but does NOT decline — a y-separable model routes to integral closure.

func affSingXPow(n int) *polynomial.PolyMV {
	r := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	for i := 0; i < n; i++ {
		r = r.Mul(x)
	}
	return r
}

func affSingSqrtExt(g *polynomial.PolyMV) *AlgebraicExtension {
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	gRat := polynomial.NewRationalFunc(g, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return NewAlgebraicExtension(y2.Add(polynomial.NewPolyOverFieldConst(gRat.Neg())), "x", "y")
}

func TestDetectAffineSingularities(t *testing.T) {
	c := func(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }
	cases := []struct {
		name     string
		g        *polynomial.PolyMV
		singular bool
	}{
		{"x^3+1 (smooth elliptic)", affSingXPow(3).Add(c(1)), false},
		{"x^2+1 (smooth, genus 0)", affSingXPow(2).Add(c(1)), false},
		{"x^3+x^2 = x^2(x+1) (node at 0)", affSingXPow(3).Add(affSingXPow(2)), true},
		{"x^3 (cusp at 0)", affSingXPow(3), true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ext := affSingSqrtExt(tc.g)
			support, err := DetectAffineSingularities(ext)
			if err != nil {
				t.Fatalf("DetectAffineSingularities error: %v", err)
			}
			if got := len(support) > 0; got != tc.singular {
				t.Fatalf("singular=%v, want %v (support=%d)", got, tc.singular, len(support))
			}
			// A singular but y-separable model must validate (route to integral closure), not decline.
			if _, verr := ValidateFunctionFieldModel(ext); verr != nil {
				t.Fatalf("ValidateFunctionFieldModel declined a separable model: %v", verr)
			}
		})
	}
}

func TestClassifyAlgebraicResolutionError(t *testing.T) {
	singular := affSingSqrtExt(affSingXPow(3))                                              // y^2=x^3, singular (cusp)
	smooth := affSingSqrtExt(affSingXPow(3).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))) // y^2=x^3+1, smooth

	// Resolution failure on a singular model → typed singular decline.
	got := classifyAlgebraicResolutionError(errors.New("PolyModInverse: elements are not coprime"), singular)
	if !IsCurveModelDecline(got, CurveModelSingularRequiresNormalization) {
		t.Fatalf("expected singular decline, got %v", got)
	}
	// Budget failure → typed budget decline (regardless of singularity).
	got = classifyAlgebraicResolutionError(fmt.Errorf("integral basis model too large"), smooth)
	if !IsCurveModelDecline(got, CurveModelChangeBudgetExceeded) {
		t.Fatalf("expected budget decline, got %v", got)
	}
	// Resolution failure on a smooth model → unchanged (not reclassified as singular).
	got = classifyAlgebraicResolutionError(errors.New("not coprime"), smooth)
	if IsCurveModelDecline(got, CurveModelSingularRequiresNormalization) {
		t.Fatalf("smooth model should not be reclassified as singular: %v", got)
	}
	// Nil stays nil.
	if classifyAlgebraicResolutionError(nil, singular) != nil {
		t.Fatal("nil error should classify to nil")
	}
}
