package algebraic

// Tests for the relative fraction-free derivative trace (dlog_trace_fraction_free_relative.go).
//
// algebraicDLogTraceFractionFreeOverK computes Tr_{L/K}(c(z)·D(v)/v) over a quadratic constant
// field K with ring operations in K[x][z]/(P) only. It must be the SAME element of K(x)[y]/(F) that
// solveAlgebraicDLogTraceOverField produces, because the derivative gate compares it with h
// unchanged. So:
//
//   - a family of curves, residue polynomials over K (monic and not, quadratic to cubic and the
//     real quartic of the Welz row), log arguments with the constant in numerators and in
//     denominators, and coefficients c(z) is compared with the elimination, exactly, in the field;
//   - the decline tests pin the scope: a shape outside it comes back (nil, false, nil), never an
//     error and never a guess, and the counter proves WHICH route ran, not the clock;
//   - the production entry point algebraicLogTermDerivative is shown to take the route.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// rkTestField is Q(c1) with c1^2 = radicand, the field the pipeline builds for sqrt(radicand).
func rkTestField(t *testing.T, radicand int64) *polynomial.DifferentialField {
	t.Helper()
	c := polynomial.NewPolyVar("c1")
	field := polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(c.Mul(c).Sub(polynomial.NewPolyConst(big.NewRat(radicand, 1))), "c1", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	return field
}

// rkTestK is the constant a + b*c1 as a rational function.
func rkTestK(a, b *big.Rat) *polynomial.RationalFunc {
	p := polynomial.NewPolyConst(a).Add(polynomial.NewPolyConst(b).Mul(polynomial.NewPolyVar("c1")))
	return polynomial.NewRationalFunc(p, polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// rkTestPolyZ builds sum coeffs[i]*z^i with coefficients in K.
func rkTestPolyZ(coeffs ...*polynomial.RationalFunc) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial("z", c, i))
	}
	return out
}

// TestDLogTraceFractionFreeOverK_AgreesWithElimination is the differential test: every combination
// is evaluated by the relative fraction-free route and by the elimination it replaces, and the two
// traces must be equal in K(x)[y]/(F).
func TestDLogTraceFractionFreeOverK_AgreesWithElimination(t *testing.T) {
	rat := big.NewRat
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	c1 := polynomial.NewPolyVar("c1")
	k := func(n, d int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, d)) }
	one := k(1, 1)
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	frac := func(a, b *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(a, b) }
	kc := func(a, b int64) *polynomial.RationalFunc { return rkTestK(rat(a, 1), rat(b, 1)) }
	kq := func(an, ad, bn, bd int64) *polynomial.RationalFunc { return rkTestK(rat(an, ad), rat(bn, bd)) }

	x2 := x.Mul(x)
	x3 := x2.Mul(x)
	sqrtCubic := lbk5Extension(x3.Add(one), 2) // y^2 = x^3 + 1

	type pCase struct {
		name string
		p    *polynomial.PolyOverField
	}
	type vCase struct {
		name string
		v    *polynomial.PolyOverField
	}
	ps := []pCase{
		// The orbit polynomial the Welz row builds first: z^2 + (7/162)c1 - 2/27.
		{"z^2+(7/162)c1-2/27", rkTestPolyZ(kq(-2, 27, 7, 162), nil, kc(1, 0))},
		{"z^2-c1", rkTestPolyZ(kc(0, -1), nil, kc(1, 0))},
		{"3z^2+c1*z+2 (non-monic)", rkTestPolyZ(kc(2, 0), kc(0, 1), kc(3, 0))},
		{"z^3-c1*z+1", rkTestPolyZ(kc(1, 0), kc(0, -1), nil, kc(1, 0))},
		// The quartic the Welz row builds for its RootSum terms.
		{"z^4+(-7/81 c1-647/4374)z^2+(4543/708588)c1+849853/76527504",
			rkTestPolyZ(kq(849853, 76527504, 4543, 708588), nil, kq(-647, 4374, -7, 81), nil, kc(1, 0))},
	}
	vs := []vCase{
		{"y+z*x", ffTestYPoly(num(z.Mul(x)), num(one))},
		{"y+(27zx+27z)c1+45zx+45z", ffTestYPoly(
			num(z.Mul(x).Mul(k(27, 1)).Add(z.Mul(k(27, 1))).Mul(c1).Add(z.Mul(x).Mul(k(45, 1))).Add(z.Mul(k(45, 1)))),
			num(one))},
		{"(y+c1*z)/(x-c1)", ffTestYPoly(frac(c1.Mul(z), x.Sub(c1)), frac(one, x.Sub(c1)))},
		{"z*y+x^2+1", ffTestYPoly(num(x2.Add(one)), num(z))},
		{"(c1*y+z)/(x^2+c1)", ffTestYPoly(frac(z, x2.Add(c1)), frac(c1, x2.Add(c1)))},
	}
	zPoly := func(coeffs ...*big.Rat) *polynomial.PolyOverField { return ffTestPolyZ(coeffs...) }
	cs := []struct {
		name string
		c    *polynomial.PolyOverField
	}{
		{"c=z (nil)", nil},
		{"c=z^2+1", zPoly(rat(1, 1), rat(0, 1), rat(1, 1))},
		{"c=5", zPoly(rat(5, 1))},
		{"c=c1*z-1/2", rkTestPolyZ(kq(-1, 2, 0, 1), kc(0, 1))},
		{"c=z^3 (reduced modulo P)", zPoly(rat(0, 1), rat(0, 1), rat(0, 1), rat(1, 1))},
	}

	field := rkTestField(t, 3)
	compared, nonzero, total := 0, 0, 0
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	for _, pc := range ps {
		// The quartic and the cubic are costly on the elimination side; the full family of v and c
		// runs on the quadratics, the real quartic is compared on the v that production builds.
		vsFor, csFor := vs, cs
		if pc.p.Degree() > 2 {
			vsFor, csFor = vs[1:2], cs[:2]
		}
		for _, vc := range vsFor {
			for _, cc := range csFor {
				total++
				label := "P=" + pc.name + " | v=" + vc.name + " | " + cc.name
				v, dv := ffTestDLog(t, label, sqrtCubic, vc.v)
				slow, okS, errS := solveAlgebraicDLogTraceOverField(pc.p, v, dv, cc.c, field)
				if errS != nil {
					t.Fatalf("%s: the elimination errored: %v", label, errS)
				}
				if !okS {
					t.Logf("%s: the elimination itself declines; skipped", label)
					continue
				}
				usedBefore, _ := dlogFractionFreeRelSnapshot()
				ff, okF, errF := algebraicDLogTraceFractionFreeOverK(pc.p, v, dv, cc.c, field)
				if errF != nil {
					t.Fatalf("%s: the relative fraction-free route errored: %v", label, errF)
				}
				if !okF {
					t.Errorf("%s: the relative fraction-free route declined where the elimination answered", label)
					continue
				}
				if usedAfter, _ := dlogFractionFreeRelSnapshot(); usedAfter != usedBefore+1 {
					t.Errorf("%s: the use counter went %d -> %d, want +1", label, usedBefore, usedAfter)
				}
				if diff := ff.Add(slow.Scale(minusOne)); !algebraicFunctionIsZeroInField(diff, field) {
					t.Errorf("%s: the routes DISAGREE\n  fraction-free = %v\n  elimination   = %v", label, ff.Rep, slow.Rep)
				}
				compared++
				if !algebraicFunctionIsZeroInField(ff, field) {
					nonzero++
				}
			}
		}
	}
	if compared < 20 {
		t.Fatalf("only %d of %d combinations were compared, want at least 20", compared, total)
	}
	// A guard that compared nothing but zero traces would prove nothing.
	if nonzero < compared/2 {
		t.Fatalf("only %d of %d compared traces are nonzero; the agreement check is nearly vacuous", nonzero, compared)
	}
	t.Logf("exact agreement on %d of %d combinations (%d with a nonzero trace)", compared, total, nonzero)
}

// TestDLogTraceFractionFreeOverK_OtherQuadraticFields repeats the comparison over other quadratic
// constant fields: a second real radical, and the imaginary unit, whose relation c^2 + 1 has
// m1 = 0, m0 = 1 rather than m0 = -radicand.
func TestDLogTraceFractionFreeOverK_OtherQuadraticFields(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	ext := lbk5Extension(x.Mul(x).Mul(x).Add(one), 2)
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	for _, radicand := range []int64{5, -1, 2} {
		field := rkTestField(t, radicand)
		P := rkTestPolyZ(rkTestK(big.NewRat(1, 3), big.NewRat(2, 1)), rkTestK(big.NewRat(0, 1), big.NewRat(1, 1)), rkTestK(big.NewRat(1, 1), big.NewRat(0, 1)))
		vPoly := ffTestYPoly(num(z.Mul(x).Add(one)), num(one))
		v, dv := ffTestDLog(t, "field", ext, vPoly)
		slow, okS, errS := solveAlgebraicDLogTraceOverField(P, v, dv, nil, field)
		if errS != nil || !okS {
			t.Fatalf("c1^2=%d: the elimination answered ok=%v err=%v", radicand, okS, errS)
		}
		ff, okF, errF := algebraicDLogTraceFractionFreeOverK(P, v, dv, nil, field)
		if errF != nil || !okF {
			t.Fatalf("c1^2=%d: the relative route answered ok=%v err=%v", radicand, okF, errF)
		}
		if diff := ff.Add(slow.Scale(minusOne)); !algebraicFunctionIsZeroInField(diff, field) {
			t.Errorf("c1^2=%d: the routes DISAGREE\n  fraction-free = %v\n  elimination   = %v", radicand, ff.Rep, slow.Rep)
		}
		if algebraicFunctionIsZeroInField(ff, field) {
			t.Errorf("c1^2=%d: the compared trace is zero; the check is vacuous", radicand)
		}
	}
}

// TestDLogTraceFractionFreeOverK_DeclinesOutsideScope pins the scope. Each shape below is outside
// it and must come back as a decline, (nil, false, nil), with the decline counter advancing, so the
// caller falls back to the elimination. A reducible P (a zero-divisor Delta) is caught by the exact
// norm rather than guessed at.
func TestDLogTraceFractionFreeOverK_DeclinesOutsideScope(t *testing.T) {
	rat := big.NewRat
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	a := polynomial.NewPolyVar("a")
	one := polynomial.NewPolyConst(rat(1, 1))
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	kc := func(p, q int64) *polynomial.RationalFunc { return rkTestK(rat(p, 1), rat(q, 1)) }

	ext := lbk5Extension(x.Mul(x).Mul(x).Add(one), 2)
	quintic := lbk5Extension(x.Add(one), 5)
	field := rkTestField(t, 3)
	pQuad := rkTestPolyZ(kc(-1, 0), kc(0, 1), kc(1, 0)) // z^2 + c1*z - 1
	plain := ffTestYPoly(num(z.Mul(x).Add(one)), num(one))

	// A field with two algebraic constants, one whose constant has degree 3.
	two := rkTestField(t, 3)
	c2 := polynomial.NewPolyVar("c2")
	if err := two.AddAlgebraicConstant(c2.Mul(c2).Sub(polynomial.NewPolyConst(rat(5, 1))), "c2", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	cubicConst := polynomial.NewDifferentialField("x")
	c3 := polynomial.NewPolyVar("c1")
	if err := cubicConst.AddAlgebraicConstant(c3.Mul(c3).Mul(c3).Sub(polynomial.NewPolyConst(rat(2, 1))), "c1", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}

	// z^7 + c1: degree beyond rkMaxDimension.
	pTooBig := rkTestPolyZ(kc(0, 1), nil, nil, nil, nil, nil, nil, kc(1, 0))
	// z^2 - 3 is (z - c1)(z + c1) over Q(sqrt 3): reducible, and v = z - c1 is a zero divisor.
	pReducible := rkTestPolyZ(kc(-3, 0), nil, kc(1, 0))
	zeroDivisor := ffTestYPoly(num(z.Sub(polynomial.NewPolyVar("c1"))))
	// a coefficient that is a symbolic parameter.
	pSymbolic := rkTestPolyZ(num(a.Neg()), nil, kc(1, 0))

	cases := []struct {
		name  string
		ext   *AlgebraicExtension
		field *polynomial.DifferentialField
		p     *polynomial.PolyOverField
		v     *polynomial.PolyOverField
	}{
		{"no field", ext, nil, pQuad, plain},
		{"the field is Q (no algebraic constant)", ext, polynomial.NewDifferentialField("x"), pQuad, plain},
		{"two algebraic constants", ext, two, pQuad, plain},
		{"a constant of degree 3", ext, cubicConst, pQuad, plain},
		{"curve of degree 5", quintic, field, pQuad, ffTestYPoly(num(z), num(one))},
		{"degree of P beyond the supported range", ext, field, pTooBig, plain},
		{"P with a symbolic coefficient", ext, field, pSymbolic, plain},
		{"v with a symbolic parameter", ext, field, pQuad, ffTestYPoly(num(a.Mul(x)), num(one))},
		{"reducible P: v = z - c1 is a zero divisor", ext, field, pReducible, zeroDivisor},
	}
	for _, tc := range cases {
		v, dv := ffTestDLog(t, tc.name, tc.ext, tc.v)
		_, declinedBefore := dlogFractionFreeRelSnapshot()
		got, ok, err := algebraicDLogTraceFractionFreeOverK(tc.p, v, dv, nil, tc.field)
		if err != nil {
			t.Errorf("%s: a decline must not be an error, got %v", tc.name, err)
		}
		if ok || got != nil {
			t.Errorf("%s: want a decline, got ok=%v result=%v", tc.name, ok, got)
		}
		if _, declinedAfter := dlogFractionFreeRelSnapshot(); declinedAfter != declinedBefore+1 {
			t.Errorf("%s: the decline counter went %d -> %d, want +1", tc.name, declinedBefore, declinedAfter)
		}
	}
}

// TestDLogTraceFractionFreeOverK_TakenByTheLogTermDerivative proves the production entry point
// reaches the route for a relative residue polynomial, by the route's own counter. The result is
// compared with the elimination it replaced.
func TestDLogTraceFractionFreeOverK_TakenByTheLogTermDerivative(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	ext := lbk5Extension(x.Mul(x).Mul(x).Add(one), 2)
	field := rkTestField(t, 3)
	// The quartic of the Welz row: degree 4, so none of the degree-2 closed forms in
	// algebraicLogTermDerivative can intercept the call before the relative route.
	P := rkTestPolyZ(rkTestK(big.NewRat(849853, 76527504), big.NewRat(4543, 708588)), nil,
		rkTestK(big.NewRat(-647, 4374), big.NewRat(-7, 81)), nil, rkTestK(big.NewRat(1, 1), big.NewRat(0, 1)))
	vPoly := ffTestYPoly(num(z.Mul(x).Add(one)), num(one))
	basis := &IntegralBasis{Extension: ext}

	usedBefore, _ := dlogFractionFreeRelSnapshot()
	got, ok, err := algebraicLogTermDerivative(P, vPoly, nil, basis, polynomial.CreateBaseDiffOperator("x"), field)
	if err != nil || !ok {
		t.Fatalf("algebraicLogTermDerivative: ok=%v err=%v", ok, err)
	}
	if usedAfter, _ := dlogFractionFreeRelSnapshot(); usedAfter <= usedBefore {
		t.Fatalf("the relative fraction-free route did not run (use counter %d -> %d)", usedBefore, usedAfter)
	}

	v, dv := ffTestDLog(t, "entry point", ext, vPoly)
	slow, okS, errS := solveAlgebraicDLogTraceOverField(P, v, dv, nil, field)
	if errS != nil || !okS {
		t.Fatalf("the elimination answered ok=%v err=%v", okS, errS)
	}
	if diff := got.Add(slow.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))); !algebraicFunctionIsZeroInField(diff, field) {
		t.Fatalf("the entry point and the elimination DISAGREE\n  entry = %v\n  slow  = %v", got.Rep, slow.Rep)
	}
}

// TestDLogTraceFractionFreeOverK_CurveAndResidueDegrees covers the rest of the advertised scope:
// curves of degree 3 and 4 (so the multiplication matrix over R_K is 3x3 and 4x4 and its adjugate
// needs the 2x2 and 3x3 minors) and residue polynomials of degree 1 and up to rkMaxDimension, each
// compared with the elimination, exactly. A slip in one of these paths would otherwise surface only
// as a silent decline to the slow route.
func TestDLogTraceFractionFreeOverK_CurveAndResidueDegrees(t *testing.T) {
	rat := big.NewRat
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	one := polynomial.NewPolyConst(rat(1, 1))
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	kc := func(a, b int64) *polynomial.RationalFunc { return rkTestK(rat(a, 1), rat(b, 1)) }
	field := rkTestField(t, 3)
	minusOne := polynomial.NewRationalConst(rat(-1, 1))

	x3 := x.Mul(x).Mul(x)
	cubicCurve := lbk5Extension(x3.Add(polynomial.NewPolyConst(rat(2, 1))), 3) // y^3 = x^3 + 2
	quarticCurve := lbk5Extension(x.Add(one), 4)                               // y^4 = x + 1
	quadCurve := lbk5Extension(x3.Add(one), 2)                                 // y^2 = x^3 + 1

	cases := []struct {
		name string
		ext  *AlgebraicExtension
		p    *polynomial.PolyOverField
		v    *polynomial.PolyOverField
		c    *polynomial.PolyOverField
	}{
		{"y^3=x^3+2, P=z^2-c1", cubicCurve, rkTestPolyZ(kc(0, -1), nil, kc(1, 0)),
			ffTestYPoly(num(z.Mul(x)), nil, num(one)), nil},
		{"y^3=x^3+2, P=z^2-c1, c=z^2+1", cubicCurve, rkTestPolyZ(kc(0, -1), nil, kc(1, 0)),
			ffTestYPoly(num(z.Mul(x).Add(one)), num(z), num(one)), ffTestPolyZ(rat(1, 1), rat(0, 1), rat(1, 1))},
		{"y^4=x+1, P=z^2+c1*z+2", quarticCurve, rkTestPolyZ(kc(2, 0), kc(0, 1), kc(1, 0)),
			ffTestYPoly(num(x), num(z), nil, num(one)), nil},
		{"y^2=x^3+1, P=z-c1 (degree 1)", quadCurve, rkTestPolyZ(kc(0, -1), kc(1, 0)),
			ffTestYPoly(num(z.Mul(x).Add(one)), num(one)), nil},
		{"y^2=x^3+1, P=z^5-c1*z+1 (degree 5)", quadCurve, rkTestPolyZ(kc(1, 0), kc(0, -1), nil, nil, nil, kc(1, 0)),
			ffTestYPoly(num(z.Mul(x).Add(one)), num(one)), nil},
		{"y^2=x^3+1, P=z^6+c1*z^3+2 (degree 6 = rkMaxDimension)", quadCurve, rkTestPolyZ(kc(2, 0), nil, nil, kc(0, 1), nil, nil, kc(1, 0)),
			ffTestYPoly(num(z.Add(x)), num(one)), nil},
	}
	for _, tc := range cases {
		v, dv := ffTestDLog(t, tc.name, tc.ext, tc.v)
		slow, okS, errS := solveAlgebraicDLogTraceOverField(tc.p, v, dv, tc.c, field)
		if errS != nil {
			t.Fatalf("%s: the elimination errored: %v", tc.name, errS)
		}
		if !okS {
			t.Fatalf("%s: the elimination declines (dimension beyond maxDirectCompositumDLogDimension?), so nothing is compared", tc.name)
		}
		ff, okF, errF := algebraicDLogTraceFractionFreeOverK(tc.p, v, dv, tc.c, field)
		if errF != nil || !okF {
			t.Fatalf("%s: the relative route answered ok=%v err=%v", tc.name, okF, errF)
		}
		if diff := ff.Add(slow.Scale(minusOne)); !algebraicFunctionIsZeroInField(diff, field) {
			t.Errorf("%s: the routes DISAGREE\n  fraction-free = %v\n  elimination   = %v", tc.name, ff.Rep, slow.Rep)
		}
		if algebraicFunctionIsZeroInField(ff, field) {
			t.Errorf("%s: the compared trace is zero; the check is vacuous", tc.name)
		}
	}
}
