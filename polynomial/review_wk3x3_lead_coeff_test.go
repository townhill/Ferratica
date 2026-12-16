package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-wk3x3: densePolyLeadCoeff returned the first entry of a map range, so it
// returned a different coefficient from call to call. Two associates were then normalized by
// different coefficients: polySquareRootUpToRational rejected 8*(x+2)^2 and denseIsAssociate
// denied that x+2y and 3x+6y are associates, each about one call in four.
//
// Go randomizes the start of every map range, so repeating a call in one process is enough to
// see the fault; no test here depends on which process it runs in.

const wk3x3Repeats = 300

func wk3x3Const(n int64) *PolyMV {
	return NewPolyConst(big.NewRat(n, 1))
}

func TestWk3x3DensePolyLeadCoeffIsDeterministic(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	for _, tc := range []struct {
		name string
		p    *PolyMV
	}{
		{"x^2+2x+3", x.Mul(x).Add(wk3x3Const(2).Mul(x)).Add(wk3x3Const(3))},
		{"x+2y", x.Add(wk3x3Const(2).Mul(y))},
		{"x^2*y+5x*y^2+7", x.Mul(x).Mul(y).Add(wk3x3Const(5).Mul(x).Mul(y).Mul(y)).Add(wk3x3Const(7))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			// Arrange
			first := densePolyLeadCoeff(polyMVToDense(tc.p))
			if first == nil || first.Sign() == 0 {
				t.Fatalf("lead coefficient of %s = %v, want a nonzero value", tc.name, first)
			}
			scale := big.NewRat(5, 3)
			wantScaled := new(big.Rat).Mul(first, scale)
			scaled := NewPolyConst(scale).Mul(tc.p)

			for i := 0; i < wk3x3Repeats; i++ {
				// Act
				got := densePolyLeadCoeff(polyMVToDense(tc.p))
				gotScaled := densePolyLeadCoeff(polyMVToDense(scaled))

				// Assert
				if got == nil || got.Cmp(first) != 0 {
					t.Fatalf("call %d: lead coefficient of %s = %v, first call gave %v", i, tc.name, got, first)
				}
				// p and c*p have the same support, so they must pick the same monomial.
				if gotScaled == nil || gotScaled.Cmp(wantScaled) != 0 {
					t.Fatalf("call %d: lead coefficient of (5/3)*(%s) = %v, want %v", i, tc.name, gotScaled, wantScaled)
				}
			}
		})
	}
}

func TestWk3x3DensePolyLeadCoeffOfZeroIsNil(t *testing.T) {
	if got := densePolyLeadCoeff(nil); got != nil {
		t.Fatalf("lead coefficient of the empty polynomial = %v, want nil", got)
	}
	if got := densePolyLeadCoeff(densePoly{"": new(big.Rat)}); got != nil {
		t.Fatalf("lead coefficient of an all-zero map = %v, want nil", got)
	}
}

func TestWk3x3SquareRootUpToRationalIsDeterministic(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	xPlus2 := x.Add(wk3x3Const(2))
	xPlus2y := x.Add(wk3x3Const(2).Mul(y))
	twoXPlus1 := wk3x3Const(2).Mul(x).Add(wk3x3Const(1))
	for _, tc := range []struct {
		name string
		p    *PolyMV
	}{
		{"8*(x+2)^2", wk3x3Const(8).Mul(xPlus2).Mul(xPlus2)},
		{"3*(x+2*y)^2", wk3x3Const(3).Mul(xPlus2y).Mul(xPlus2y)},
		// The square root 2x+1 is not monic, so the normalized root x+1/2 and its primitive
		// part differ by a factor 2: the returned pair must still multiply back to the input.
		{"8*(2*x+1)^2", wk3x3Const(8).Mul(twoXPlus1).Mul(twoXPlus1)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var firstScalar, firstRoot string
			for i := 0; i < wk3x3Repeats; i++ {
				// Act
				scalar, root, ok := polySquareRootUpToRational(tc.p)

				// Assert
				if !ok || scalar == nil || root == nil {
					t.Fatalf("call %d: %s was not recognized as a rational multiple of a square", i, tc.name)
				}
				if diff := NewPolyConst(scalar).Mul(root).Mul(root).Sub(tc.p); !diff.IsZero() {
					t.Fatalf("call %d: %s != (%s)*(%s)^2, difference %s", i, tc.name, scalar.RatString(), root, diff)
				}
				if i == 0 {
					firstScalar, firstRoot = scalar.RatString(), root.String()
					continue
				}
				if scalar.RatString() != firstScalar || root.String() != firstRoot {
					t.Fatalf("call %d: %s gave (%s, %s), first call gave (%s, %s)",
						i, tc.name, scalar.RatString(), root, firstScalar, firstRoot)
				}
			}
		})
	}
}

func TestWk3x3SquareRootUpToRationalRejectsNonSquare(t *testing.T) {
	x := NewPolyVar("x")
	p := x.Mul(x).Add(wk3x3Const(1))
	if scalar, root, ok := polySquareRootUpToRational(p); ok {
		t.Fatalf("x^2+1 was accepted as (%v)*(%v)^2", scalar, root)
	}
}

func TestWk3x3DenseIsAssociateIsDeterministic(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	xPlus2y := x.Add(wk3x3Const(2).Mul(y))
	threeXPlus6y := wk3x3Const(3).Mul(x).Add(wk3x3Const(6).Mul(y))
	xPlus3y := x.Add(wk3x3Const(3).Mul(y))
	for i := 0; i < wk3x3Repeats; i++ {
		if !denseIsAssociate(polyMVToDense(xPlus2y), polyMVToDense(threeXPlus6y)) {
			t.Fatalf("call %d: x+2y and 3x+6y were not recognized as associates", i)
		}
		if denseIsAssociate(polyMVToDense(xPlus2y), polyMVToDense(xPlus3y)) {
			t.Fatalf("call %d: x+2y and x+3y were reported as associates", i)
		}
	}
}
