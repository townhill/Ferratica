package polynomial

import (
	"math/big"
	"testing"
)

func TestPolynomialReduce(t *testing.T) {
	// Helper to create a derivation D where D(f) = f'(t) * Dt
	// This assumes coefficients are constant with respect to D.
	makeDeriv := func(Dt *PolyOverField) CustomDerivFunc {
		return func(p *PolyOverField) (*PolyOverField, error) {
			dp, err := p.Differentiate()
			if err != nil {
				return nil, err
			}
			return dp.Mul(Dt), nil
		}
	}

	t.Run("p = t^2, D(t) = 1 + t^2", func(t *testing.T) {
		// Setup D(t) = 1 + t^2
		// t^2
		t2 := NewPolyOverFieldMonomial("t", rationalOne, 2)
		// 1
		one := NewPolyOverFieldConst(rationalOne)
		// Dt = t^2 + 1
		Dt := t2.Add(one)

		D := makeDeriv(Dt)

		// p = t^2
		p := t2

		// Expected: q = t, r = -1
		// Check: D(t) + (-1) = (1 + t^2) - 1 = t^2 = p

		q, r, err := PolynomialReduce(p, D)
		if err != nil {
			t.Fatalf("PolynomialReduce failed: %v", err)
		}

		// Verify p = Dq + r
		Dq, err := D(q)
		if err != nil {
			t.Fatalf("D(q) failed: %v", err)
		}
		reconstructed := Dq.Add(r)

		// To compare, we might need to convert to dense or string, or use arithmetic properties
		// Assuming standard forms are canonical enough or Sub gives zero.
		diff := p.Sub(reconstructed)
		if !diff.IsZero() {
			t.Errorf("Reconstruction failed: p != Dq + r")
			t.Logf("p: %v", p)
			t.Logf("q: %v", q)
			t.Logf("r: %v", r)
			t.Logf("Dq: %v", Dq)
			t.Logf("Dq+r: %v", reconstructed)
		}

		// Verify deg(r) < delta(t)
		// delta(t) = deg(Dt) = 2
		if r.Degree() >= Dt.Degree() {
			t.Errorf("Degree condition failed: deg(r)=%d >= deg(Dt)=%d", r.Degree(), Dt.Degree())
		}

		// Specific check for q=t, r=-1
		// q should be t
		if q.Degree() != 1 || !q.LeadingCoeff().IsOne() {
			t.Errorf("Expected q=t, got %v", q)
		}
		// r should be -1
		if r.Degree() != 0 {
			t.Errorf("Expected r constant, got degree %d", r.Degree())
		}
		// check value -1
		negOneRat := big.NewRat(-1, 1)
		if r.Const == nil || r.Const.Num.Const.Cmp(negOneRat) != 0 {
			// It might be simplified differently, but let's check via Sub
			rPlus1 := r.Add(NewPolyOverFieldConst(rationalOne))
			if !rPlus1.IsZero() {
				t.Errorf("Expected r=-1, got %v", r)
			}
		}
	})

	t.Run("NilDerivation", func(t *testing.T) {
		p := NewPolyOverFieldMonomial("t", rationalOne, 2)
		_, _, err := PolynomialReduce(p, nil)
		if err == nil {
			t.Fatalf("expected error for nil derivation")
		}
	})

	t.Run("LinearDerivationRejected", func(t *testing.T) {
		// D(t) = t (deg = 1), which violates the nonlinear monomial requirement.
		linearD := func(_ *PolyOverField) (*PolyOverField, error) {
			return NewPolyOverFieldVar("t"), nil
		}
		p := NewPolyOverFieldMonomial("t", rationalOne, 2)
		_, _, err := PolynomialReduce(p, linearD)
		if err == nil {
			t.Fatalf("expected error for deg(D(t)) < 2")
		}
	})

	t.Run("p = t^3, D(t) = t^2", func(t *testing.T) {
		// D(t) = t^2
		Dt := NewPolyOverFieldMonomial("t", rationalOne, 2)
		D := makeDeriv(Dt)

		// p = t^3
		p := NewPolyOverFieldMonomial("t", rationalOne, 3)

		// Expected:
		// delta(t) = 2
		// m = 3 - 2 + 1 = 2
		// c = 1 / (2 * 1) = 1/2
		// q = 1/2 t^2
		// D(q) = 1/2 * 2t * t^2 = t^3
		// r = 0

		q, r, err := PolynomialReduce(p, D)
		if err != nil {
			t.Fatalf("PolynomialReduce failed: %v", err)
		}

		// Verify p = Dq + r
		Dq, err := D(q)
		if err != nil {
			t.Fatalf("D(q) failed: %v", err)
		}
		reconstructed := Dq.Add(r)
		if !p.Sub(reconstructed).IsZero() {
			t.Errorf("Reconstruction failed")
		}

		if !r.IsZero() {
			t.Errorf("Expected r=0, got %v", r)
		}

		// Check q = 1/2 t^2
		halfRat := big.NewRat(1, 2)
		if q.Degree() != 2 {
			t.Errorf("Expected deg(q)=2, got %d", q.Degree())
		}
		lc := q.LeadingCoeff()
		if lc.Num.Const.Cmp(halfRat) != 0 {
			t.Errorf("Expected lc(q)=1/2, got %v", lc)
		}
	})
}
