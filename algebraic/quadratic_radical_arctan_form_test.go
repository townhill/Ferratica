package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// Ferratica-zo56. For y^2 = A*x^2 + B*x + C with A = -s^2, the arcsin closed form
//
//	INT coeff*dx/y = (coeff/s)*arcsin(-(2*A*x+B)/sqrt(B^2-4*A*C))
//
// needs sqrt(B^2-4*A*C) in the coefficient field. When it is not there (3-x^2 has
// discriminant 12; a-x^2 has 4*a) the constructor used to decline, and the service fell back
// to an Euler substitution that returned answers like
//
//	INT dx/sqrt(a-x^2) = ((-2)*arctan(((sqrt(a-x^2)-sqrt(a))/x)/sqrt(1)))/sqrt(1).
//
// The equivalent ARCTAN form needs no discriminant root:
//
//	INT coeff*dx/y = (coeff/s)*arctan(s*(x + B/(2*A))/y),
//
// since with C* = C - B^2/(4*A) and w = s*u/y we have w' = s*C*/y^3 and 1+w^2 = C*/y^2.
// It is also the shape the soundness gate can check, because d/dx arctan(w) = w'/(1+w^2)
// keeps every factor inside K(x,y) -- unlike arcsin, whose derivative needs a square root
// that is not in the field and which is therefore exempt from the gate.

func arctanFormCurve(g *polynomial.PolyOverField) *AlgebraicExtension {
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(g.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// TestQuadraticRadicalClosedFormShapes pins which closed form each radicand gets: the arcsin
// when the coefficients are rational numbers and the discriminant root is in k, the arctan
// when it is not or when a symbol occurs in the coefficients, and the arcsinh logarithm when
// sqrt(A) is in k. A decline is only allowed when neither sqrt(A) nor sqrt(-A) is in k.
func TestQuadraticRadicalClosedFormShapes(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))
	num := func(n int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(n, 1)))
	}
	aP := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), den1))
	bP := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyVar("b"), den1))
	x2 := x.Mul(x)

	const (
		wantLog     = "log"
		wantArcsin  = "arcsin"
		wantArctan  = "arctan"
		wantDecline = "decline"
	)

	cases := []struct {
		name string
		g    *polynomial.PolyOverField
		want string
	}{
		{"x^2+1 (sqrt(A) in k)", x2.Add(num(1)), wantLog},
		{"4*x^2+1 (sqrt(A) in k)", num(4).Mul(x2).Add(num(1)), wantLog},
		{"a^2*x^2+1 (sqrt(A)=a)", aP.Mul(aP).Mul(x2).Add(num(1)), wantLog},
		{"1-x^2 (disc=4)", num(1).Sub(x2), wantArcsin},
		{"1-4*x^2 (disc=16)", num(1).Sub(num(4).Mul(x2)), wantArcsin},
		// A symbol in the coefficients decides no sign: arcsin(x/a) differentiates to
		// sign(a)/sqrt(a^2-x^2), so these take the arctan form even though the discriminant root
		// 2*a lies in k. This row used to be pinned wantArcsin.
		{"a^2-x^2 (disc=4a^2)", aP.Mul(aP).Sub(x2), wantArctan},
		{"4*a^2-x^2 (disc=16a^2)", num(4).Mul(aP).Mul(aP).Sub(x2), wantArctan},
		{"a^2-b^2*x^2 (disc=4a^2b^2)", aP.Mul(aP).Sub(bP.Mul(bP).Mul(x2)), wantArctan},
		{"3-x^2 (disc=12)", num(3).Sub(x2), wantArctan},
		{"a-x^2 (disc=4a)", aP.Sub(x2), wantArctan},
		{"-x^2+x+1 (disc=5)", num(1).Add(x).Sub(x2), wantArctan},
		{"-x^2+2*x+2 (disc=12)", num(2).Add(num(2).Mul(x)).Sub(x2), wantArctan},
		// Neither sqrt(A) nor sqrt(-A) is in k: an honest decline, handled elsewhere.
		{"2*x^2+1", num(2).Mul(x2).Add(num(1)), wantDecline},
		{"1-2*x^2", num(1).Sub(num(2).Mul(x2)), wantDecline},
		{"a*x^2+1", aP.Mul(x2).Add(num(1)), wantDecline},
	}

	for _, tc := range cases {
		ext := arctanFormCurve(tc.g)
		coeff := polynomial.NewRationalFunc(tc.g.ToPolyMV(), den1).Inv()
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)

		lt, err := tryConstructArcsinhLog(f, ext, nil)
		if err != nil {
			t.Errorf("%s: unexpected error %v", tc.name, err)
			continue
		}
		got := wantDecline
		switch {
		case lt == nil:
			got = wantDecline
		case lt.IsArcsin:
			got = wantArcsin
		case lt.IsArctan:
			got = wantArctan
		default:
			got = wantLog
		}
		if got != tc.want {
			t.Errorf("%s: got %s form, want %s", tc.name, got, tc.want)
		}
	}
}

// TestArctanLogTermIsCoveredByTheDerivativeGate proves the new shape is VERIFIED rather than
// exempted: the correct term is certified, and a term with a wrong coefficient is reported as
// a mismatch. arcsin terms cannot be checked this way, which is why a wrong arcsin once
// shipped as an exact answer.
func TestArctanLogTermIsCoveredByTheDerivativeGate(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))
	g := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(3, 1))).Sub(x.Mul(x))
	ext := arctanFormCurve(g)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}

	gRF := polynomial.NewRationalFunc(g.ToPolyMV(), den1)
	// h = 1/y, represented as (1/g)*y
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", gRF.Inv(), 1), ext)
	// w = x/y = (x/g)*y
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), den1)
	w := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", xRF.Div(gRF), 1), ext)

	good := LogTerm{Coeff: polynomial.NewRationalOne(), Argument: w, IsArctan: true}
	verified, mismatch, err := verifyLogPartDerivative(h, []LogTerm{good}, basis, D)
	if err != nil {
		t.Fatalf("gate on the correct term: %v", err)
	}
	if !verified || mismatch {
		t.Fatalf("correct arctan term: verified=%v mismatch=%v, want verified", verified, mismatch)
	}

	bad := LogTerm{
		Coeff:    polynomial.NewRationalConst(big.NewRat(2, 1)),
		Argument: w,
		IsArctan: true,
	}
	verified, mismatch, err = verifyLogPartDerivative(h, []LogTerm{bad}, basis, D)
	if err != nil {
		t.Fatalf("gate on the wrong term: %v", err)
	}
	if verified || !mismatch {
		t.Fatalf("wrong arctan term (coefficient 2 instead of 1): verified=%v mismatch=%v, want a mismatch", verified, mismatch)
	}
}

// TestSymbolicArcsinFamilyEmitsACertifiedArctanTerm: for y^2 = g with a symbol in the
// coefficients and A = -s^2, the constructor must emit the arctan term, and that term must be
// CERTIFIED by the exact derivative gate (the arcsin term it replaces is exempt from the gate,
// which is how a branch-wrong sign survived). The family sweeps a^2-b^2*x^2 and its scaled
// variants; for each, a tampered coefficient must be reported as a mismatch.
func TestSymbolicArcsinFamilyEmitsACertifiedArctanTerm(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	den1 := polynomial.NewPolyConst(big.NewRat(1, 1))
	param := func(name string) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(polynomial.NewPolyVar(name), den1))
	}
	num := func(n int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(n, 1)))
	}
	a, b := param("a"), param("b")
	x2 := x.Mul(x)

	cases := []struct {
		name string
		g    *polynomial.PolyOverField
	}{
		{"a^2-b^2*x^2", a.Mul(a).Sub(b.Mul(b).Mul(x2))},
		{"a^2-x^2", a.Mul(a).Sub(x2)},
		{"4*a^2-x^2", num(4).Mul(a).Mul(a).Sub(x2)},
		{"a^2-9*x^2", a.Mul(a).Sub(num(9).Mul(x2))},
		// A linear term: R^2 = 4*b^2 + 4*a^2 is not a perfect square in Q(a,b), so this one
		// never had the arcsin form; it pins that CASE 3 is unchanged for it.
		{"a^2+2*b*x-x^2", a.Mul(a).Add(num(2).Mul(b).Mul(x)).Sub(x2)},
	}
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalOne(),
	}}
	for _, tc := range cases {
		ext := arctanFormCurve(tc.g)
		gRF := polynomial.NewRationalFunc(tc.g.ToPolyMV(), den1)
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", gRF.Inv(), 1), ext)

		lt, err := tryConstructArcsinhLog(f, ext, nil)
		if err != nil || lt == nil {
			t.Errorf("%s: constructor returned %v, %v; want an arctan term", tc.name, lt, err)
			continue
		}
		if lt.IsArcsin || !lt.IsArctan {
			t.Errorf("%s: IsArcsin=%v IsArctan=%v; a symbolic coefficient must take the arctan form",
				tc.name, lt.IsArcsin, lt.IsArctan)
			continue
		}
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Errorf("%s: ComputeIntegralBasis: %v", tc.name, err)
			continue
		}
		verified, mismatch, err := verifyLogPartDerivative(f, []LogTerm{*lt}, basis, D)
		if err != nil || !verified || mismatch {
			t.Errorf("%s: gate on the emitted term: verified=%v mismatch=%v err=%v", tc.name, verified, mismatch, err)
			continue
		}
		bad := *lt
		bad.Coeff = lt.Coeff.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))
		verified, mismatch, err = verifyLogPartDerivative(f, []LogTerm{bad}, basis, D)
		if err != nil || verified || !mismatch {
			t.Errorf("%s: doubled coefficient must be a mismatch: verified=%v mismatch=%v err=%v", tc.name, verified, mismatch, err)
		}
	}
}
