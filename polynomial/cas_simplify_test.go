package polynomial

import (
	"math/big"
	"testing"
)

func TestSimplifyCASRational_DefaultCancelsCommonFactors(t *testing.T) {
	x := NewPolyVar("x")
	r := NewRationalFunc(x.Mul(x).Sub(polyOne), x.Sub(polyOne))

	got := SimplifyCASRational(r, nil)
	want := NewRationalFunc(x.Add(polyOne), polyOne)
	if got == nil || !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected cancellation to x+1, got %v", got)
	}
}

func TestSimplifyCASRational_CancellationToggle(t *testing.T) {
	x := NewPolyVar("x")
	r := &RationalFunc{
		Num: x.Mul(x).Sub(polyOne),
		Den: x.Sub(polyOne),
	}

	opts := DefaultCASSimplifyOptions()
	opts.CancelCommonFactors = false

	got := SimplifyCASRational(r, &opts)
	if got == nil {
		t.Fatalf("expected non-nil result")
	}
	if got.Den == nil || got.Den.IsOne() {
		t.Fatalf("expected denominator to remain non-trivial when cancellation disabled, got %v", got.Den)
	}
}

func TestSimplifyCASRational_MonicAndSignNormalization(t *testing.T) {
	x := NewPolyVar("x")
	r := &RationalFunc{
		Num: x,
		Den: NewPolyConst(big.NewRat(-2, 1)).Mul(x.Add(polyOne)),
	}

	opts := DefaultCASSimplifyOptions()
	opts.CancelCommonFactors = false

	got := SimplifyCASRational(r, &opts)
	if got == nil || got.Den == nil {
		t.Fatalf("expected non-nil normalized rational")
	}
	lc := got.Den.LeadingCoeff()
	if lc == nil || !lc.IsConstant() || lc.Const == nil || lc.Const.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("expected monic denominator, got %v (lc=%v)", got.Den, lc)
	}
	if got.Den.Sign() < 0 {
		t.Fatalf("expected positive denominator sign, got %v", got.Den)
	}
}

func TestSimplifyCASRational_ContentNormalization(t *testing.T) {
	x := NewPolyVar("x")
	r := &RationalFunc{
		Num: NewPolyConst(big.NewRat(2, 1)).Mul(x),
		Den: NewPolyConst(big.NewRat(4, 1)).Mul(x.Mul(x).Add(polyOne)),
	}

	opts := DefaultCASSimplifyOptions()
	opts.CancelCommonFactors = false
	opts.NormalizeMonic = false

	got := SimplifyCASRational(r, &opts)
	want := &RationalFunc{
		Num: x,
		Den: NewPolyConst(big.NewRat(2, 1)).Mul(x.Mul(x).Add(polyOne)),
	}
	if got == nil || !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected content cancellation by 2, got %v", got)
	}
}

func TestSimplifyCASPolynomial_IdentityAndDeterminism(t *testing.T) {
	x := NewPolyVar("x")
	p := x.Mul(x).Mul(x).Add(NewPolyConst(big.NewRat(2, 1)).Mul(x.Mul(x))).Add(x)

	got1 := SimplifyCASPolynomial(p, nil)
	got2 := SimplifyCASPolynomial(p, nil)
	if got1 == nil || got2 == nil {
		t.Fatalf("expected non-nil simplified polynomials")
	}
	if got1.Sub(p).IsZero() == false {
		t.Fatalf("expected identity-preserving simplification, got %v for p=%v", got1, p)
	}
	if got1.Sub(got2).IsZero() == false {
		t.Fatalf("expected deterministic simplification, got %v then %v", got1, got2)
	}
}

func TestCanonicalizeSignAndContent_NegativeLeadingDeterministic(t *testing.T) {
	x := NewPolyVar("x")
	p := NewPolyConst(big.NewRat(-1, 1)).
		Mul(x.Mul(x).Mul(x).Add(NewPolyConst(big.NewRat(2, 1)).Mul(x.Mul(x))).Add(x))

	c1 := CanonicalizeSignAndContent(p)
	c2 := CanonicalizeSignAndContent(p)
	if c1 == nil || c2 == nil {
		t.Fatalf("expected non-nil canonicalization results")
	}
	if c1.Primitive == nil || c1.Content == nil {
		t.Fatalf("expected primitive/content components")
	}
	if c1.Primitive.Sign() < 0 {
		t.Fatalf("expected non-negative primitive sign, got primitive=%v content=%v", c1.Primitive, c1.Content)
	}
	if c1.Content.Mul(c1.Primitive).Sub(p).IsZero() == false {
		t.Fatalf("expected exact reconstruction content*primitive=p, got content=%v primitive=%v p=%v", c1.Content, c1.Primitive, p)
	}
	if c1.Content.Sub(c2.Content).IsZero() == false || c1.Primitive.Sub(c2.Primitive).IsZero() == false {
		t.Fatalf("expected deterministic canonicalization, got (%v,%v) then (%v,%v)", c1.Content, c1.Primitive, c2.Content, c2.Primitive)
	}
}

func TestCanonicalizeSignAndContent_MultiplicativeConstantFamily(t *testing.T) {
	x := NewPolyVar("x")
	base := x.Mul(x).Add(polyOne)

	scales := []*big.Rat{
		big.NewRat(-3, 1),
		big.NewRat(-1, 1),
		big.NewRat(2, 1),
		big.NewRat(5, 1),
	}
	for _, s := range scales {
		t.Run(s.RatString(), func(t *testing.T) {
			p := NewPolyConst(s).Mul(base)
			c := CanonicalizeSignAndContent(p)
			if c == nil || c.Content == nil || c.Primitive == nil || c.MonicPrimitive == nil {
				t.Fatalf("expected full canonicalization components")
			}
			if c.Primitive.Sign() < 0 {
				t.Fatalf("expected non-negative primitive sign for scale=%s, got %v", s.RatString(), c.Primitive)
			}
			if c.Content.Mul(c.Primitive).Sub(p).IsZero() == false {
				t.Fatalf("expected exact reconstruction for scale=%s", s.RatString())
			}
			lc := c.MonicPrimitive.LeadingCoeff()
			if lc == nil || !lc.IsConstant() || lc.Const == nil || lc.Const.Cmp(big.NewRat(1, 1)) != 0 {
				t.Fatalf("expected monic primitive for scale=%s, got monic=%v lc=%v", s.RatString(), c.MonicPrimitive, lc)
			}
		})
	}
}

func TestExtractRepeatedFactors_RegressionSignBug(t *testing.T) {
	x := NewPolyVar("x")
	p := x.Mul(x).Mul(x).Add(NewPolyConst(big.NewRat(2, 1)).Mul(x.Mul(x))).Add(x) // x*(x+1)^2

	dec, ok := ExtractRepeatedFactors(p)
	if !ok || dec == nil || dec.Repeated == nil || dec.Radical == nil {
		t.Fatalf("expected valid repeated-factor decomposition")
	}
	if dec.Repeated.Sign() < 0 {
		t.Fatalf("expected non-negative repeated sign, got repeated=%v", dec.Repeated)
	}
	if dec.Repeated.Mul(dec.Radical).Sub(p).IsZero() == false {
		t.Fatalf("expected exact reconstruction repeated*radical=p")
	}
}

func TestExtractRepeatedFactors_FamilyReconstruction(t *testing.T) {
	x := NewPolyVar("x")
	base := polyMVPow(x, 2).Mul(polyMVPow(x.Add(polyOne), 3))
	scales := []*big.Rat{
		big.NewRat(-3, 1),
		big.NewRat(-1, 1),
		big.NewRat(2, 1),
		big.NewRat(5, 1),
	}

	for _, s := range scales {
		t.Run(s.RatString(), func(t *testing.T) {
			p := NewPolyConst(s).Mul(base)
			dec, ok := ExtractRepeatedFactors(p)
			if !ok || dec == nil || dec.Repeated == nil || dec.Radical == nil {
				t.Fatalf("expected valid decomposition for scale=%s", s.RatString())
			}
			if dec.Repeated.Sign() < 0 {
				t.Fatalf("expected canonical repeated sign for scale=%s, got %v", s.RatString(), dec.Repeated)
			}
			if dec.Repeated.Mul(dec.Radical).Sub(p).IsZero() == false {
				t.Fatalf("expected exact reconstruction for scale=%s", s.RatString())
			}
		})
	}
}
