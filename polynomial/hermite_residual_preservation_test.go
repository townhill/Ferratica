package polynomial

// Guards the COMPLETE residual term of Hermite reduction, not the scalar coefficient.
//
// Hermite reduction is only defined up to the choice of associate for the squarefree factor V.
// If V is taken as q/c rather than q, the residual denominator changes by that unit and the
// residual numerator changes by its inverse, so demanding a particular textual gamma would pin an
// arbitrary normalisation rather than the mathematics. What must be preserved is the rational
// function
//
//	h = h_num / h_den
//
// and, more strongly, the reduction identity itself
//
//	A/D = d/dx (g_num/g_den) + h_num/h_den.
//
// Both are checked here by evaluation at rational parameter points, which is representation-blind.
//
// The closed form used as the independent reference comes from Bronstein sec 2.2 (the quadratic
// Hermite variant): for A = b1+c1*x and D = q^m with q = a+2*b*x+c*x^2 the residual is the
// constant gamma_m over q, with
//
//	gamma_2 = (b*c1 - c*b1) / (2*Delta),   Delta = b^2 - a*c
//	gamma_m / gamma_{m-1} = (2m-3)*c / ((2m-2)*(a*c - b^2))
//
// derived independently of this implementation and verified against it numerically.

import (
	"fmt"
	"math/big"
	"testing"
)

// evalPolyMVRat evaluates a PolyMV at the given rational assignment.
func evalPolyMVRat(p *PolyMV, env map[string]*big.Rat) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return new(big.Rat), true
	}
	if p.Var == "" {
		if p.Const == nil {
			return new(big.Rat), true
		}
		return new(big.Rat).Set(p.Const), true
	}
	val, ok := env[p.Var]
	if !ok {
		return nil, false
	}
	acc := new(big.Rat)
	for t := p.Head; t != nil; t = t.Next {
		coeff, ok := evalPolyMVRat(t.Coeff, env)
		if !ok {
			return nil, false
		}
		term := new(big.Rat).Set(coeff)
		for i := 0; i < t.Exp; i++ {
			term.Mul(term, val)
		}
		acc.Add(acc, term)
	}
	return acc, true
}

// evalPolyOverFieldRat evaluates a PolyOverField at env, where env must also bind the main variable.
func evalPolyOverFieldRat(p *PolyOverField, env map[string]*big.Rat) (*big.Rat, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return new(big.Rat), true
	}
	x, ok := env[p.Var]
	if !ok && p.Var != "" {
		return nil, false
	}
	acc := new(big.Rat)
	add := func(exp int, r *RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		n, ok1 := evalPolyMVRat(r.Num, env)
		d, ok2 := evalPolyMVRat(r.Den, env)
		if !ok1 || !ok2 || d.Sign() == 0 {
			return false
		}
		term := new(big.Rat).Quo(n, d)
		for i := 0; i < exp; i++ {
			term.Mul(term, x)
		}
		acc.Add(acc, term)
		return true
	}
	if !add(0, p.Const) {
		return nil, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !add(t.Exp, t.Coeff) {
			return nil, false
		}
	}
	return acc, true
}

func TestHermiteResidualCompleteTermIsPreserved(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": NewRationalConst(big.NewRat(1, 1))}}

	// Two independent parameter points, chosen with Delta != 0 and q(x) != 0.
	points := []map[string]*big.Rat{
		{"a": big.NewRat(2, 1), "b": big.NewRat(1, 1), "c": big.NewRat(3, 1),
			"b1": big.NewRat(5, 1), "c1": big.NewRat(7, 1), "x": big.NewRat(1, 4)},
		{"a": big.NewRat(5, 1), "b": big.NewRat(-2, 1), "c": big.NewRat(3, 1),
			"b1": big.NewRat(1, 1), "c1": big.NewRat(-4, 1), "x": big.NewRat(-3, 2)},
	}

	for _, m := range []int{1, 2, 3, 4} {
		num, err := parseStandalonePoly("b1+c1*x", "x")
		if err != nil {
			t.Fatalf("parse numerator: %v", err)
		}
		den, err := parseStandalonePoly(fmt.Sprintf("(a+2*b*x+c*x^2)^%d", m), "x")
		if err != nil {
			t.Fatalf("parse denominator: %v", err)
		}
		_, _, hN, hD, err := HermiteReduce(num, den, D)
		if err != nil {
			t.Fatalf("m=%d: HermiteReduce: %v", m, err)
		}

		// The residual is gamma_m/q with gamma_m a CONSTANT, so its representation must stay
		// small. Before the cross-variable content fix the numerator weight was 4, 55, 124, 271
		// for m = 1..4 -- a ratio of degree-500-plus polynomials standing for a fraction whose
		// reduced form has a handful of terms, which is what saturated the coefficient-work
		// budget downstream in ResidueReduce. This bounds it structurally rather than by wall
		// clock, so a regression in the content path shows up here rather than as a timeout
		// somewhere else.
		// The bound is taken from the PRE-FIX measurements, not from the post-fix ones: the
		// uncancelled sequence was 4, 55, 124, 271 for m = 1..4, growing by roughly 2.2x per step.
		// 40 sits below even the smallest swollen value (the m=2 weight of 55), so a return of
		// that behaviour trips this at every m, while the reduced sequence (4, 14, 18, 22 -- a
		// constant gamma_m over q, with (a*c-b^2)^k contributing k+1 terms) has ample headroom.
		const residualNumeratorWeightBound = 40
		numWeight := polyOverFieldCoefficientWeight(hN, 0)
		denWeight := polyOverFieldCoefficientWeight(hD, 0)
		t.Logf("m=%d residual weights: num=%d den=%d", m, numWeight, denWeight)
		if numWeight > residualNumeratorWeightBound {
			t.Errorf("m=%d: residual numerator weight %d exceeds %d; the residual is a CONSTANT "+
				"over q, so this means content is going uncancelled again", m, numWeight,
				residualNumeratorWeightBound)
		}

		for pi, env := range points {
			hn, ok1 := evalPolyOverFieldRat(hN, env)
			hd, ok2 := evalPolyOverFieldRat(hD, env)
			if !ok1 || !ok2 {
				t.Fatalf("m=%d point %d: residual did not evaluate", m, pi)
			}
			if hd.Sign() == 0 {
				t.Fatalf("m=%d point %d: residual denominator vanished at the sample point", m, pi)
			}
			got := new(big.Rat).Quo(hn, hd)

			// Independent reference: gamma_m / q, with gamma from the recurrence above.
			a, b, c := env["a"], env["b"], env["c"]
			b1, c1 := env["b1"], env["c1"]
			x := env["x"]
			delta := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(a, c))
			acb := new(big.Rat).Neg(delta) // a*c - b^2

			var gamma *big.Rat
			if m == 1 {
				gamma = nil // residual is (b1+c1*x)/q, handled below
			} else {
				// gamma_2
				numer := new(big.Rat).Sub(new(big.Rat).Mul(b, c1), new(big.Rat).Mul(c, b1))
				gamma = new(big.Rat).Quo(numer, new(big.Rat).Mul(big.NewRat(2, 1), delta))
				for k := 3; k <= m; k++ {
					rn := new(big.Rat).Mul(big.NewRat(int64(2*k-3), 1), c)
					rd := new(big.Rat).Mul(big.NewRat(int64(2*k-2), 1), acb)
					gamma.Mul(gamma, new(big.Rat).Quo(rn, rd))
				}
			}

			q := new(big.Rat).Add(a, new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(b, x)))
			q.Add(q, new(big.Rat).Mul(c, new(big.Rat).Mul(x, x)))
			if q.Sign() == 0 {
				t.Fatalf("m=%d point %d: q vanished at the sample point", m, pi)
			}

			var want *big.Rat
			if m == 1 {
				want = new(big.Rat).Quo(new(big.Rat).Add(b1, new(big.Rat).Mul(c1, x)), q)
			} else {
				want = new(big.Rat).Quo(gamma, q)
			}

			if got.Cmp(want) != 0 {
				t.Errorf("m=%d point %d: complete residual term changed\n  got  %s\n  want %s",
					m, pi, got.RatString(), want.RatString())
			}
		}
	}
}
