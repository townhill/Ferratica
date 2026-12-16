package polynomial

import (
	"math/big"
	"testing"
)

// Regression tests for Ferratica-uwzps: the legacy RdeBoundDegreeNonlinear took its
// lambda from LambdaT, which is Dt/(1 - t^2) = eta for a hyperbolic tangent (lc(Dt) = -eta) and
// nil for a general nonlinear monomial. The book's lambda is lc(Dt):
//
//	Bronstein, Symbolic Integration I, p.201, RdeBoundDegreeNonLinear(a, b, c, D):
//	  d_a <- deg(a), d_b <- deg(b), d_c <- deg(c), delta <- deg(Dt), lambda <- lc(Dt)
//	  n <- max(0, d_c - max(d_a + delta - 1, d_b))
//	  if d_b = d_a + delta - 1 then m <- -lc(b)/(lambda lc(a)); if m in Z then n <- max(0, m, d_c - d_b)
//
// Every positive row carries a witness q with a*Dq + b*q = c, checked by substitution, so the
// bound is compared with the degree of an actual solution and not only with a number.

func uwzpsPoly(coeffs ...*RationalFunc) *PolyOverField {
	p := NewPolyOverFieldZero()
	for exp, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if exp == 0 {
			p = p.Add(NewPolyOverFieldConst(c))
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial("t", c, exp))
	}
	return p
}

func TestReviewUwzpsNonlinearBoundUsesLeadingCoefficientOfDt(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	tv := NewPolyVar("t")
	one := rationalOne
	num := func(n int64) *RationalFunc { return NewRationalConst(big.NewRat(n, 1)) }
	zero := NewRationalZero()
	oneMinusT2 := NewRationalFunc(polyOne.Sub(tv.Mul(tv)), polyOne)
	onePlusT2 := NewRationalFunc(polyOne.Add(tv.Mul(tv)), polyOne)
	onePlusT3 := NewRationalFunc(polyOne.Add(tv.Mul(tv).Mul(tv)), polyOne)
	op := func(dt *RationalFunc) *DiffOperator {
		return &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": dt}}
	}

	rows := []struct {
		name    string
		D       *DiffOperator
		delta   int
		b, c    *PolyOverField
		witness *PolyOverField // nil: no solution is claimed, only the book's bound
		want    int            // the book's n
	}{
		// t = tanh(x): Dt = 1 - t^2, lc(Dt) = -1. D(t^2) + 2t*t^2 = 2t, so m = -2/(-1) = 2.
		// With LambdaT = +1 the index came out as -2 and the bound was 0.
		{"tanh, m = 2", op(oneMinusT2), 2,
			uwzpsPoly(zero, num(2)), uwzpsPoly(zero, num(2)), uwzpsPoly(zero, zero, one), 2},
		// The same with eta = x (t = tanh(x^2/2)) and m = 3: D(t^3) + 3x*t*t^3 = 3x*t^2. The old
		// bound was d_c - d_b = 1, below the degree of the solution.
		{"tanh with eta = x, m = 3", op(x.Mul(oneMinusT2)), 2,
			uwzpsPoly(zero, num(3).Mul(x)), uwzpsPoly(zero, zero, num(3).Mul(x)), uwzpsPoly(zero, zero, zero, one), 3},
		// tanh with the opposite sign of b: m = -2, not a cancellation, n = max(0, -2, 0) = 0.
		// The old sign read this as m = +2.
		{"tanh, m = -2", op(oneMinusT2), 2,
			uwzpsPoly(zero, num(-2)), uwzpsPoly(zero, num(1)), nil, 0},
		// Control, ordinary tangent: Dt = 1 + t^2, lc(Dt) = 1 = LambdaT. D(t^2) - 2t*t^2 = 2t.
		// The bound is 2 before and after the change.
		{"tan, m = 2", op(onePlusT2), 2,
			uwzpsPoly(zero, num(-2)), uwzpsPoly(zero, num(2)), uwzpsPoly(zero, zero, one), 2},
		// A nonlinear monomial that is neither tangent: Dt = 1 + t^3, delta = 3, for which
		// LambdaT has no value. D(t^2) - 2t^2*t^2 = 2t, m = 2; the old bound was 0.
		{"Dt = 1 + t^3, m = 2", op(onePlusT3), 3,
			uwzpsPoly(zero, zero, num(-2)), uwzpsPoly(zero, num(2)), uwzpsPoly(zero, zero, one), 2},
	}
	a := NewPolyOverFieldConst(rationalOne)
	for _, row := range rows {
		if row.witness != nil {
			dq, err := row.D.DerivPolyOverField(row.witness)
			if err != nil {
				t.Fatalf("%s: D(witness): %v", row.name, err)
			}
			if lhs := normalizePolyOverFieldInput(a.Mul(dq).Add(row.b.Mul(row.witness)).Sub(row.c)); !lhs.IsZero() {
				t.Fatalf("%s: bad test data, the witness %v leaves %v", row.name, row.witness, lhs)
			}
		}
		check := func(label string, res *RdeBoundDegreeResult, err error) {
			t.Helper()
			if err != nil {
				t.Errorf("%s: %s: %v", row.name, label, err)
				return
			}
			if res == nil || res.IsInfinite || res.NoSolution {
				t.Errorf("%s: %s: expected a finite bound, got %+v", row.name, label, res)
				return
			}
			if row.witness != nil && res.Bound < row.witness.Degree() {
				t.Errorf("%s: %s: bound %d is below the degree %d of the solution %v",
					row.name, label, res.Bound, row.witness.Degree(), row.witness)
			}
			if res.Bound != row.want {
				t.Errorf("%s: %s: bound %d, book bound (p.201) %d", row.name, label, res.Bound, row.want)
			}
		}
		res, err := RdeBoundDegreeNonlinear(a, row.b, row.c, row.D, "t", row.delta)
		check("RdeBoundDegreeNonlinear", res, err)
		// RdeBoundDegree classifies the monomial itself and dispatches to the same function.
		res, err = RdeBoundDegree(a, row.b, row.c, row.D, "t")
		check("RdeBoundDegree", res, err)
	}
}

// TestReviewUwzpsNonlinearBoundWithoutLambda: when Dt is missing, zero, or not a polynomial in t
// there is no lc(Dt). The cancellation adjustment is then skipped, without an error.
func TestReviewUwzpsNonlinearBoundWithoutLambda(t *testing.T) {
	tv := NewPolyVar("t")
	a := NewPolyOverFieldConst(rationalOne)
	b := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(2, 1)), 1)
	c := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(2, 1)), 1)
	for name, D := range map[string]*DiffOperator{
		"nil operator":      nil,
		"no D(t)":           {VarDeriv: map[string]*RationalFunc{"x": rationalOne}},
		"D(t) not in k[t]":  {VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": NewRationalFunc(polyOne, tv)}},
		"D(t) = 0":          {VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": NewRationalZero()}},
		"nil VarDeriv":      {},
		"D(t) nil in table": {VarDeriv: map[string]*RationalFunc{"t": nil}},
	} {
		res, err := RdeBoundDegreeNonlinear(a, b, c, D, "t", 2)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if res == nil || res.IsInfinite || res.NoSolution || res.Bound != 0 {
			t.Errorf("%s: expected the unadjusted bound max(0, d_c - d_b) = 0, got %+v", name, res)
		}
	}
}
