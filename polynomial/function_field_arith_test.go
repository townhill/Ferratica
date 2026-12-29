package polynomial

import "testing"

func functionFieldArithFixture(t *testing.T) (*FieldBuilder, *algebraicFieldArith) {
	t.Helper()
	fb := functionRelationField(t, functionRelationTowers[0]) // s^2 = x^2+1, t = log(x)
	arith, err := newAlgebraicFieldArith(fb.Field, map[string]bool{"s": true, "x": true}, "t")
	if err != nil {
		t.Fatal(err)
	}
	return fb, arith
}

func functionFieldPoly(t *testing.T, fb *FieldBuilder, src string) *PolyOverField {
	t.Helper()
	return convertPolyMVToPolyOverField(rjcsr3RF(t, fb, src).Num, "t")
}

// The canonical form is unique: different spellings of one element agree, and no denominator
// mentions the generator.
func TestAlgebraicFieldArithCanonicalForm(t *testing.T) {
	fb, k := functionFieldArithFixture(t)
	for _, pair := range [][2]string{
		{"x/s", "x*s/(x^2+1)"}, {"1/(s-x)", "s+x"}, {"s^3", "(x^2+1)*s"}, {"(s^2-1)/x", "x"},
		{"1/(s+x^3)", "(s-x^3)/(x^2+1-x^6)"}, {"s^2-x^2-1", "0"},
	} {
		a, errA := k.canon(rjcsr3RF(t, fb, pair[0]))
		b, errB := k.canon(rjcsr3RF(t, fb, pair[1]))
		if errA != nil || errB != nil {
			t.Fatalf("%v: %v, %v", pair, errA, errB)
		}
		if a.String() != b.String() || polyMVDependsOnVar(a.Den, "s") {
			t.Errorf("%s -> %v but %s -> %v", pair[0], a, pair[1], b)
		}
	}
	if _, err := k.canon(rjcsr3RF(t, fb, "1/(s^2-x^2-1)")); err == nil {
		t.Error("the inverse of zero was computed")
	}
}

func TestAlgebraicFieldArithGCDAndCongruence(t *testing.T) {
	fb, k := functionFieldArithFixture(t)
	p := func(src string) *PolyOverField { return functionFieldPoly(t, fb, src) }
	equal := func(a, b *PolyOverField) bool {
		d, err := k.canonPoly(a.Sub(b))
		return err == nil && d.IsZero()
	}
	for _, c := range [][3]string{
		{"t^2-x^2-1", "(t-s)*t", "t-s"}, {"t^2-x^2-1", "t^2+1", "1"},
		{"(t-s)^2*(t+x)", "(t^2-x^2-1)*(t+x)", "(t-s)*(t+x)"}, {"0", "2*s*t+s", "t+1/2"},
	} {
		g, err := k.gcd(p(c[0]), p(c[1]))
		want, err2 := k.monic(p(c[2]))
		if err != nil || err2 != nil || !equal(g, want) {
			t.Errorf("gcd(%s, %s) = %v (%v), want %s", c[0], c[1], g, err, c[2])
		}
	}
	a, c, m := p("t+s"), p("s*t+x"), p("(t-s)^2")
	y, err := k.solveCongruence(a, c, m)
	if err != nil {
		t.Fatal(err)
	}
	if _, r, err := k.divide(a.Mul(y).Sub(c), m); err != nil || !r.IsZero() {
		t.Errorf("(t+s)*y - (s*t+x) = %v mod (t-s)^2 (%v)", r, err)
	}
	if _, err := k.solveCongruence(p("t-s"), c, p("t^2-x^2-1")); err == nil {
		t.Error("t-s was inverted modulo t^2-x^2-1, which it divides")
	}
	num, den, err := k.lowestTerms(rjcsr3RF(t, fb, "(t+s)/(t^2-x^2-1)"), "t")
	if err != nil || num.Degree() != 0 || !equal(den, p("t-s")) {
		t.Errorf("(t+s)/(t^2-x^2-1) = (%v)/(%v), %v", num, den, err)
	}
}

// t^2 - x^2 - 1 = (t-s)(t+s) over t = exp(s'): the special part of a denominator is found over k.
func TestAlgebraicFieldArithSplitFactor(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[1]) // t = exp(x)
	k, err := newAlgebraicFieldArith(fb.Field, map[string]bool{"s": true, "x": true}, "t")
	if err != nil {
		t.Fatal(err)
	}
	n, s, err := k.splitFactor(functionFieldPoly(t, fb, "t^3*(t-s)^2"), fb.Field.DerivOp.DerivPolyOverField)
	if err != nil || n.Degree() != 2 || s.Degree() != 3 {
		t.Fatalf("SplitFactor = %v, %v, %v", n, s, err)
	}
}
