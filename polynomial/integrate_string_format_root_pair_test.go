package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-xxwqk: explicit rendering of the RootSum pairs emitted by the parametric
// genus-0 completion.

func rootPairRF(t *testing.T, s string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	r, err := NewFieldBuilder("x").BuildNormalized(parsed)
	if err != nil || r == nil {
		t.Fatalf("build %q: %v", s, err)
	}
	return r
}

func TestSquareRootOfRationalFuncPullsOutSquares(t *testing.T) {
	for _, tc := range []struct {
		s, inside string
	}{
		{"1/(8*e)", "2*e"},
		{"9*d^2*c^2*(e^2*a+d^2*c)/(4*e^8)", "e^2*a+d^2*c"},
		{"(2*a+1)^2", "1"},
		{"-2*k", "-2*k"},
		{"c/4", "c"},
	} {
		s := rootPairRF(t, tc.s)
		coef, inside, ok := squareRootOfRationalFunc(s)
		if !ok {
			t.Fatalf("%s: declined", tc.s)
		}
		if !coef.Mul(coef).Mul(NewRationalFunc(inside, polyOne)).Sub(s).IsZero() {
			t.Fatalf("%s: (%v)^2 * (%v) != s", tc.s, coef, inside)
		}
		want := rootPairRF(t, tc.inside)
		if !NewRationalFunc(inside, polyOne).Sub(want).IsZero() {
			t.Fatalf("%s: radicand %v, want %v", tc.s, inside, want)
		}
	}
}

func TestFormatExplicitQuadraticRootPairShapes(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	coeff := func(p2, p0 string) *PolyOverField {
		return z.Mul(z).Mul(NewPolyOverFieldConst(rootPairRF(t, p2))).Add(NewPolyOverFieldConst(rootPairRF(t, p0)))
	}
	// argument (2*a*x + b) + z*(4*a)*y over the extension variable y
	arg := NewPolyOverFieldConst(rootPairRF(t, "2*a*x+b")).
		Add(NewPolyOverFieldMonomial("y", rootPairRF(t, "z*4*a"), 1))

	pair := formatExplicitQuadraticRootPair(coeff("-4*a", "1"), arg, false, "x")
	if strings.Count(pair, "log(") != 2 || strings.Contains(pair, "Σ") {
		t.Fatalf("pair form: %q", pair)
	}
	single := formatExplicitQuadraticRootPair(coeff("-4*a", "1"), arg, true, "x")
	if strings.Count(single, "log(") != 1 || !strings.Contains(single, "sqrt(a)") {
		t.Fatalf("constant-norm form: %q", single)
	}
	// -p0/p2 = -k/4 is manifestly negative for k > 0: the real arctan form.
	real := formatExplicitQuadraticRootPair(coeff("4", "k"), arg, false, "x")
	if !strings.Contains(real, "arctan(") || strings.Contains(real, "log(") || !strings.Contains(real, "sqrt(k)") {
		t.Fatalf("arctan form: %q", real)
	}
	for _, out := range []string{pair, single, real} {
		if _, errs := parser.Parse(strings.ReplaceAll(out, "y", "sqrt(x)")); len(errs) > 0 {
			t.Fatalf("explicit form does not parse: %q: %v", out, errs)
		}
	}
	// Shapes that keep the Σ notation: a linear term, an argument quadratic in z.
	if s := formatExplicitQuadraticRootPair(coeff("1", "-2").Add(z), arg, false, "x"); s != "" {
		t.Fatalf("linear term rendered: %q", s)
	}
	argZ2 := arg.Add(NewPolyOverFieldConst(rootPairRF(t, "z^2")))
	if s := formatExplicitQuadraticRootPair(coeff("1", "-2"), argZ2, false, "x"); s != "" {
		t.Fatalf("argument quadratic in z rendered: %q", s)
	}
}

func TestDivideCommonConstantContentKeepsVariableFactors(t *testing.T) {
	A := NewPolyOverFieldConst(rootPairRF(t, "x*a^2"))
	B := NewPolyOverFieldMonomial("y", rootPairRF(t, "a^2"), 1)
	A2, B2 := divideCommonConstantContent(A, B, "x")
	if !A2.Const.Sub(rootPairRF(t, "x")).IsZero() || !B2.Head.Coeff.IsOne() {
		t.Fatalf("a^2 not removed: %v, %v", A2, B2)
	}
	// x is not a constant: x*a and x*y keep their common x.
	A = NewPolyOverFieldConst(rootPairRF(t, "x*a"))
	B = NewPolyOverFieldMonomial("y", rootPairRF(t, "x"), 1)
	A3, B3 := divideCommonConstantContent(A, B, "x")
	if !A3.Const.Sub(A.Const).IsZero() || !B3.Head.Coeff.Sub(B.Head.Coeff).IsZero() {
		t.Fatalf("a non-constant factor was divided out: %v, %v", A3, B3)
	}
}
