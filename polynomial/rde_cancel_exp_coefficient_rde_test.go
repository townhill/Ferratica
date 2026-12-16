package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-abfi: the t^m coefficient in PolyRischDECancelExp solves a RISCH DE in k, not
// a division.
//
// Bronstein p.213 (Bronstein/Chapter 6/page_229.png) specifies
//
//	s <- RischDE(b + m*Dt/t, lc(c))     (* Ds + (b + m*Dt/t)s = lc(c) *)
//
// which is equation (6.24), Dy + (b + deg(q)*eta)y = lc(c). The implementation used
// s = lc(c)/(m*lambda + b) instead. Since D(s*t^m) = (Ds + m*lambda*s)*t^m, a division leaves the
// term Ds*t^m behind at the SAME degree m, and the loop's n <- m-1 then rejects it. Division is
// correct only when the solution is a D-constant.
//
// WITNESS: D(x*t^2) = t^2 + 2x*t^2 = (1+2x)t^2 with Dt = t. The division gives s = (1+2x)/2,
// leaving residual -t^2 at degree 2, so the solver reported "no solution". Solving the coefficient
// RDE gives s = x directly, because Dx + 2x = 1 + 2x.
func abfiExpOperator() *DiffOperator {
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(NewPolyVar("t"), polyOne), // Dt = t, hyperexponential
		},
	}
}

// TestCancelExpCoefficientRischDEWitness pins the exact reported case and its expected solution.
func TestCancelExpCoefficientRischDEWitness(t *testing.T) {
	x := NewPolyVar("x")
	D := abfiExpOperator()

	// c = (1 + 2x) t^2
	coeff := NewRationalFunc(polyOne.Add(NewPolyConst(big.NewRat(2, 1)).Mul(x)), polyOne).Simplify()
	c := NewPolyOverFieldMonomial("t", coeff, 2)

	q, err := integrateHyperexpDE(c, D, "t")
	if err != nil {
		t.Fatalf("integrateHyperexpDE must solve D(q) = (1+2x)t^2: %v", err)
	}
	if got := q.String(); got != "x*t^2" {
		t.Fatalf("q = %s, want x*t^2", got)
	}
}

// TestCancelExpCoefficientRischDEFamily is the family check required for a fix of this kind: for
// each (b, q) it builds c = D(q) + b*q with the package's own derivation, solves, and verifies the
// EQUATION rather than comparing against q -- solutions of a Risch DE differ by solutions of the
// homogeneous equation, so equality with the seed q is not the right assertion.
func TestCancelExpCoefficientRischDEFamily(t *testing.T) {
	x := NewPolyVar("x")
	D := abfiExpOperator()
	rf := func(p *PolyMV) *RationalFunc { return NewRationalFunc(p, polyOne).Simplify() }
	konst := func(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }

	cases := []struct {
		name string
		b    *PolyOverField
		q    *PolyOverField // seed solution
	}{
		// The witness itself: b = 0, q = x*t^2.
		{"b=0, q=x*t^2", NewPolyOverFieldZero(),
			NewPolyOverFieldMonomial("t", rf(x), 2)},

		// Higher power: D(x*t^3) = (1+3x)t^3.
		{"b=0, q=x*t^3", NewPolyOverFieldZero(),
			NewPolyOverFieldMonomial("t", rf(x), 3)},

		// Non-constant coefficient of a different shape: D(x^2*t^2) = (2x+2x^2)t^2.
		{"b=0, q=x^2*t^2", NewPolyOverFieldZero(),
			NewPolyOverFieldMonomial("t", rf(x.Mul(x)), 2)},

		// Nonzero b, so denom = m*lambda + b differs from m: b = 1, q = x*t^2.
		{"b=1, q=x*t^2", NewPolyOverFieldConst(rationalOne),
			NewPolyOverFieldMonomial("t", rf(x), 2)},

		// Several powers at once, exercising the degree-reduction loop across iterations.
		{"b=0, q=x*t^2 + x*t", NewPolyOverFieldZero(),
			NewPolyOverFieldMonomial("t", rf(x), 2).
				Add(NewPolyOverFieldMonomial("t", rf(x), 1))},

		// A D-constant coefficient, the case the old division already handled: D(t^2) = 2t^2.
		{"b=0, q=t^2", NewPolyOverFieldZero(),
			NewPolyOverFieldMonomial("t", rationalOne, 2)},

		// Rational (non-integer) coefficient.
		{"b=0, q=(x/3)*t^2", NewPolyOverFieldZero(),
			NewPolyOverFieldMonomial("t", NewRationalFunc(x, konst(3)).Simplify(), 2)},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// c = D(q) + b*q, built with the package's own derivation.
			Dq, err := D.DerivPolyOverField(tc.q)
			if err != nil {
				t.Fatalf("DerivPolyOverField: %v", err)
			}
			c := Dq.Add(tc.b.Mul(tc.q))
			if c.IsZero() {
				t.Fatalf("degenerate case: c = 0")
			}

			res, err := RischDEPoly(tc.b, c, D, "t")
			if err != nil {
				t.Fatalf("RischDEPoly(b=%v, c=%v): %v", tc.b, c, err)
			}
			if res == nil || !res.HasSolution || res.Y == nil {
				t.Fatalf("no solution reported for c = %v, but q = %v solves it", c, tc.q)
			}

			// Verify the equation itself: D(Y) + b*Y - c must be identically zero.
			DY, err := D.DerivPolyOverField(res.Y)
			if err != nil {
				t.Fatalf("DerivPolyOverField(Y): %v", err)
			}
			resid := DY.Add(tc.b.Mul(res.Y)).Sub(c)
			if !resid.IsZero() {
				t.Fatalf("Y = %v does not satisfy D(Y) + b*Y = c; residual %v", res.Y, resid)
			}
		})
	}
}
