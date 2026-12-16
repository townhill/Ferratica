package polynomial

import (
	"math/big"
	"testing"
)

// Bronstein's IntegratePrimitivePolynomial (printed p.158) takes lc(p) != 0 in k. Over an algebraic
// k the coefficients are not canonical, and y^2 - S can survive unreduced: the reduction of
// x^3*(a+b*arctan(c*x))/(d+e*x^2)^(3/2) produced lc = b*(2*y^2*x*d - 2*x*d^2 - 2*x^3*e*d)/(...),
// which is zero for y^2 = d+e*x^2. Limited integration of a = 0 returns b = c = 0 and the step used
// to end "not decided" (Ferratica-ocwh4). A zero leading term is now dropped: the
// polynomial is the same element of k[t] with a lower degree.
func TestPrimitivePolynomialDropsLeadingCoefficientZeroInField(t *testing.T) {
	field := no1e4EllipticLogField(t) // y^2 = x^3 + 1, t = log(x)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	zero := y.Mul(y).Sub(x.Mul(x).Mul(x)).Sub(rationalOne) // y^2 - x^3 - 1, zero in k
	if zero.IsZero() || !IsZeroInField(zero, field) {
		t.Fatalf("test setup: %v must be nonzero as written and zero in the field", zero)
	}
	solvable := NewRationalConst(big.NewRat(3, 2)).Mul(x).Mul(x).Div(y) // D(y)

	t.Run("degree drops to k", func(t *testing.T) {
		p := NewPolyOverFieldMonomial("t", zero, 1).Add(NewPolyOverFieldConst(y))
		r, err := IntegratePrimitivePolynomialWithField(p, field.DerivOp, field, "t")
		if err != nil || r == nil || !r.Elementary {
			t.Fatalf("expected the zero term to be dropped, got %+v, %v", r, err)
		}
		if r.Q != nil && !r.Q.IsZero() {
			t.Fatalf("Q = %v, want 0", r.Q)
		}
		if r.Residual == nil || r.Residual.Degree() != 0 || !IsZeroInField(r.Residual.Const.Sub(y), field) {
			t.Fatalf("Residual = %v, want y", r.Residual)
		}
	})

	t.Run("reduction continues below the zero term", func(t *testing.T) {
		p := NewPolyOverFieldMonomial("t", zero, 2).Add(NewPolyOverFieldMonomial("t", solvable, 1))
		r, err := IntegratePrimitivePolynomialWithField(p, field.DerivOp, field, "t")
		if err != nil || r == nil || !r.Elementary {
			t.Fatalf("expected a reduction, got %+v, %v", r, err)
		}
		// p - Dq must lie in k: every coefficient of positive degree in t is zero in the field.
		Dq, err := field.DerivOp.DerivPolyOverField(r.Q)
		if err != nil {
			t.Fatal(err)
		}
		rem := normalizePolyOverFieldInput(p.Sub(Dq))
		for deg := rem.Degree(); deg >= 1; deg-- {
			if c := coeffAtPolyOverField(rem, deg); c != nil && !IsZeroInField(c, field) {
				t.Fatalf("p - Dq = %v has the nonzero t^%d coefficient %v", rem, deg, c)
			}
		}
	})
}
