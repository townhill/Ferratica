package polynomial

import (
	"math/big"
	"testing"
	"time"
)

func TestSplitFactor(t *testing.T) {
	// Helper to create D = d/dx
	// We assume coefficients are in Q(x).
	// But PolyOverField coefficients are RationalFunc.
	// We need to define D on the variables in RationalFunc.

	// D(x) = 1.
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": NewRationalOne(),
		},
	}

	t.Run("Normal (x-1)^2", func(t *testing.T) {
		// p = (x-1)^2. D=d/dx.
		// x is variable in coefficients.

		x := NewPolyVar("x")
		xMinus1 := x.Add(NewPolyConst(big.NewRat(-1, 1)))
		xMinus1Rat := NewRationalFunc(xMinus1, polyOne)

		// p = (x-1)^2
		pRat := xMinus1Rat.Mul(xMinus1Rat)
		p := NewPolyOverFieldConst(pRat)

		pn, ps, err := SplitFactor(p, D)
		if err != nil {
			t.Fatalf("SplitFactor failed: %v", err)
		}

		// Expect pn = p, ps = 1
		if !ps.IsOne() {
			t.Errorf("Expected ps=1, got %v", ps)
		}
		if !pn.Sub(p).IsZero() {
			t.Errorf("Expected pn=p, got %v", pn)
		}
	})

	t.Run("Primitive t (log(x))", func(t *testing.T) {
		// t = log(x). D(t) = 1/x.
		// p = t.
		// t is normal in primitive extension.

		D_log := &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"x": NewRationalOne(),
			},
		}

		x := NewPolyVar("x")
		// xRat := NewRationalFunc(x, polyOne) // unused
		invX := NewRationalFunc(polyOne, x) // 1/x

		tVar := "t"
		// Set D(t) = 1/x
		D_log.VarDeriv[tVar] = invX

		// p = t
		p := NewPolyOverFieldVar(tVar)

		pn, ps, err := SplitFactor(p, D_log)
		if err != nil {
			t.Fatalf("SplitFactor failed: %v", err)
		}

		// Expect pn=t, ps=1
		if !ps.IsOne() {
			t.Errorf("Expected ps=1, got %v", ps)
		}
		if !pn.Sub(p).IsZero() {
			t.Errorf("Expected pn=t, got %v", pn)
		}
	})

	t.Run("HighDegreeSparse_NoCoefficientExplosion", func(t *testing.T) {
		// Regression for high-degree sparse denominators that previously triggered
		// coefficient swell in gcd(s, D(s)) during split factorization.
		D_sparse := &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"x": NewRationalOne(),
			},
		}

		p := NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(1, 1)), 15).
			Add(NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(-4, 1)), 2)).
			Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(57, 1))))

		done := make(chan struct{})
		var pn, ps *PolyOverField
		var err error
		go func() {
			defer close(done)
			pn, ps, err = SplitFactor(p, D_sparse)
		}()

		select {
		case <-done:
		case <-time.After(parallelLoadTimeout(3 * time.Second)):
			t.Fatalf("SplitFactor timed out for high-degree sparse polynomial")
		}

		if err != nil {
			t.Fatalf("SplitFactor failed: %v", err)
		}
		if !pn.Mul(ps).Sub(p).IsZero() {
			t.Fatalf("SplitFactor factorization mismatch: pn*ps != p")
		}
	})

	t.Run("MixedNormalSpecial_t_times_tMinus1", func(t *testing.T) {
		// p = t(t-1), D(t)=t.
		// t is special, (t-1) is normal.
		D := &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"t": NewRationalFunc(NewPolyVar("t"), polyOne),
			},
		}

		p := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 2).
			Sub(NewPolyOverFieldVar("t"))

		pn, ps, err := SplitFactor(p, D)
		if err != nil {
			t.Fatalf("SplitFactor failed: %v", err)
		}
		if !pn.Mul(ps).Sub(p).IsZero() {
			t.Fatalf("SplitFactor factorization mismatch: pn*ps != p; pn=%v ps=%v", pn, ps)
		}

		normalizeMonic := func(q *PolyOverField) *PolyOverField {
			if q == nil || q.IsZero() || q.Degree() <= 0 {
				return q
			}
			nq, err := q.DivByCoeff(q.LeadingCoeff())
			if err != nil {
				t.Fatalf("normalize failed: %v", err)
			}
			return nq
		}

		expectedNormal := NewPolyOverFieldVar("t").Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
		expectedSpecial := NewPolyOverFieldVar("t")
		if !normalizeMonic(pn).Sub(expectedNormal).IsZero() {
			t.Fatalf("expected normal part t-1, got %v", pn)
		}
		if !normalizeMonic(ps).Sub(expectedSpecial).IsZero() {
			t.Fatalf("expected special part t, got %v", ps)
		}
	})
}

func TestCustomSplitFactor(t *testing.T) {
	t.Run("ZeroPolynomial", func(t *testing.T) {
		// Test with zero polynomial
		D := func(p *PolyOverField) (*PolyOverField, error) {
			return p.Differentiate()
		}

		p := NewPolyOverFieldZero()
		pn, ps, err := CustomSplitFactor(p, D)
		if err != nil {
			t.Fatalf("CustomSplitFactor failed: %v", err)
		}

		if !pn.IsZero() {
			t.Errorf("Expected pn=0, got %v", pn)
		}
		if !ps.IsOne() {
			t.Errorf("Expected ps=1, got %v", ps)
		}
	})

	t.Run("ConstantPolynomial", func(t *testing.T) {
		// Test with constant polynomial
		D := func(p *PolyOverField) (*PolyOverField, error) {
			return p.Differentiate()
		}

		// p = 5 (constant)
		p := NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1)))
		pn, ps, err := CustomSplitFactor(p, D)
		if err != nil {
			t.Fatalf("CustomSplitFactor failed: %v", err)
		}

		// Constant should be returned as normal part
		if !pn.Sub(p).IsZero() {
			t.Errorf("Expected pn=5, got %v", pn)
		}
		if !ps.IsOne() {
			t.Errorf("Expected ps=1, got %v", ps)
		}
	})

	t.Run("NormalPolynomial_t_squared", func(t *testing.T) {
		// p = t^2, D(t) = 1
		// D(p) = D(t^2) = 2*t*D(t) = 2*t
		// gcd(t^2, 2*t) = t
		// p' = 2*t
		// gcd(t^2, 2*t) = t
		// S = gcd(p, Dp) / gcd(p, p') = t / t = 1
		// So p is normal

		D := func(p *PolyOverField) (*PolyOverField, error) {
			return p.Differentiate()
		}

		// p = t^2
		p := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 2)

		pn, ps, err := CustomSplitFactor(p, D)
		if err != nil {
			t.Fatalf("CustomSplitFactor failed: %v", err)
		}

		// t^2 should be normal since gcd(t^2, D(t^2)) / gcd(t^2, (t^2)') = t / t = 1
		if !pn.Sub(p).IsZero() {
			t.Errorf("Expected pn=t^2, got %v", pn)
		}
		if !ps.IsOne() {
			t.Errorf("Expected ps=1, got %v", ps)
		}
	})

	t.Run("SpecialPolynomial_NonlinearMonomial", func(t *testing.T) {
		// Test with a nonlinear monomial extension
		// t is a monomial satisfying D(t) = t^2 (nonlinear)
		// p = t
		// D(p) = D(t) = t^2
		// gcd(t, t^2) = t
		// p' = 1
		// gcd(t, 1) = 1
		// S = gcd(p, Dp) / gcd(p, p') = t / 1 = t
		// So p = t is entirely special

		// Define derivation D where D(t) = t^2
		Dt := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 2)
		D := func(p *PolyOverField) (*PolyOverField, error) {
			// D(p) = p'(t) * D(t) where p' is formal derivative
			dp, err := p.Differentiate()
			if err != nil {
				return nil, err
			}
			return dp.Mul(Dt), nil
		}

		// p = t
		p := NewPolyOverFieldVar("t")

		pn, ps, err := CustomSplitFactor(p, D)
		if err != nil {
			t.Fatalf("CustomSplitFactor failed: %v", err)
		}

		// p = t should be special (ps = t, pn = 1)
		// Check that pn * ps = p
		product := pn.Mul(ps)
		if !product.Sub(p).IsZero() {
			t.Errorf("Expected pn*ps = p, got pn=%v, ps=%v, product=%v", pn, ps, product)
		}

		// pn should be constant (1 or similar)
		if pn.Degree() > 0 {
			t.Errorf("Expected pn to be constant, got degree %d: %v", pn.Degree(), pn)
		}

		// ps should contain t
		if ps.Degree() < 1 {
			t.Errorf("Expected ps to have degree >= 1, got %v", ps)
		}
	})

	t.Run("MixedNormalSpecial", func(t *testing.T) {
		// p = t * (t - 1) where D(t) = t (exponential-like)
		// For exponential: D(t) = t means t is special (t | D(t))
		// (t-1) is normal since D(t-1) = D(t) = t, and gcd(t-1, t) = 1

		Dt := NewPolyOverFieldVar("t") // D(t) = t
		D := func(p *PolyOverField) (*PolyOverField, error) {
			dp, err := p.Differentiate()
			if err != nil {
				return nil, err
			}
			return dp.Mul(Dt), nil
		}

		// p = t * (t - 1) = t^2 - t
		t2 := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 2)
		t1 := NewPolyOverFieldVar("t")
		p := t2.Sub(t1)

		pn, ps, err := CustomSplitFactor(p, D)
		if err != nil {
			t.Fatalf("CustomSplitFactor failed: %v", err)
		}

		// Verify factorization: pn * ps = p
		product := pn.Mul(ps)
		if !product.Sub(p).IsZero() {
			t.Errorf("Factorization incorrect: pn*ps != p\npn=%v\nps=%v\nproduct=%v\np=%v", pn, ps, product, p)
		}
	})

	t.Run("DerivationReturnsZero", func(t *testing.T) {
		// Test case where D(p) = 0
		// This happens when p only involves constants of D
		D := func(p *PolyOverField) (*PolyOverField, error) {
			// D returns zero for everything (trivial derivation)
			return NewPolyOverFieldZero(), nil
		}

		// p = t^2 + t + 1
		p := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 2).
			Add(NewPolyOverFieldVar("t")).
			Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

		pn, ps, err := CustomSplitFactor(p, D)
		if err != nil {
			t.Fatalf("CustomSplitFactor failed: %v", err)
		}

		// When D(p) = 0, p is constant under D, so it's treated as normal
		if !pn.Sub(p).IsZero() {
			t.Errorf("Expected pn=p when D(p)=0, got pn=%v", pn)
		}
		if !ps.IsOne() {
			t.Errorf("Expected ps=1 when D(p)=0, got ps=%v", ps)
		}
	})

	t.Run("VerifyFallbackPath", func(t *testing.T) {
		// This test creates a scenario that exercises the fallback path
		// by using a derivation where coefficient field operations might
		// cause g2 to not divide g1 exactly.
		//
		// We use a derivation on k(x)[t] where D(x) = 1, D(t) = x*t
		// p = t^2 - x*t (which factors as t*(t-x))

		x := NewPolyVar("x")
		xRat := NewRationalFunc(x, polyOne)

		// D(t) = x*t
		Dt := NewPolyOverFieldMonomial("t", xRat, 1)

		// D(x) = 1
		diffOp := &DiffOperator{
			VarDeriv: map[string]*RationalFunc{
				"x": NewRationalOne(),
			},
		}

		D := func(p *PolyOverField) (*PolyOverField, error) {
			// D(p) = kappa_D(p) + dp/dt * D(t)
			// where kappa_D differentiates coefficients
			kappaDp, err := diffOp.DerivPolyOverField(p)
			if err != nil {
				return nil, err
			}
			dpdt, err := p.Differentiate()
			if err != nil {
				return nil, err
			}
			chainTerm := dpdt.Mul(Dt)
			return kappaDp.Add(chainTerm), nil
		}

		// p = t^2 - x*t
		t2 := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 2)
		xt := NewPolyOverFieldMonomial("t", xRat, 1)
		p := t2.Sub(xt)

		pn, ps, err := CustomSplitFactor(p, D)
		if err != nil {
			t.Fatalf("CustomSplitFactor failed: %v", err)
		}

		// Verify factorization: pn * ps = p (up to units)
		product := pn.Mul(ps)
		diff := product.Sub(p)
		if !diff.IsZero() {
			// Check if they differ by a unit (constant)
			q, rem, _ := PolyDivide(product, p)
			if rem != nil && !rem.IsZero() {
				t.Errorf("Factorization incorrect: pn*ps != p\npn=%v\nps=%v\nproduct=%v\np=%v\ndiff=%v",
					pn, ps, product, p, diff)
			} else if q.Degree() > 0 {
				t.Errorf("Factorization incorrect: pn*ps != p (differs by non-constant)\npn=%v\nps=%v", pn, ps)
			}
		}
	})
}
