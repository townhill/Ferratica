package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Phase 1 of implementation_plan_relative_residue_field_emission_and_verification.md:
// an INDEPENDENT certificate for the g1ModelSqrtCubic model and its Miller pullback (gap G7).
//
// Until now the only thing standing behind that pullback was the final exact derivative gate on
// the full emitted sum. That couples two risks: a wrong coordinate map and a wrong relative
// trace produce the same symptom. These tests certify the pullback ALONE, on curves whose
// torsion is known in closed form, so a coordinate error is caught locally.
//
// The certificate is stated on the LOGARITHMIC DERIVATIVE rather than on the function itself:
// a Miller generator is only defined up to a nonzero constant of K, and dlog is exactly the
// quantity the integrator consumes. For a generator g = prod f_i^{e_i} with div(g) = n(P) - n(O),
//
//	sum_i e_i * dlog(pullback(f_i))  ==  dlog(g_expected)
//
// holds exactly in the function field iff the pullback is the correct birational map.

// sqrtCubicSetup builds K = Q as a dimension-1 split field, the curve y^2 = x^3 + c, and its
// certified Weierstrass model.
func sqrtCubicSetup(t *testing.T, c int64) (*polynomial.SplitField, *AlgebraicExtension, *genus1WeierstrassModel) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	oneMV := polynomial.NewPolyConst(big.NewRat(1, 1))

	// A split field of z^2-1: both roots are rational, so [K:Q] = 1 and K = Q.
	zf := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	sf, ok, err := polynomial.BuildSplitField(zf, "z", 16)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitField(z^2-1): ok=%v err=%v", ok, err)
	}
	if sf.Dim != 1 {
		t.Fatalf("[K:Q] = %d, want 1 (z^2-1 splits over Q)", sf.Dim)
	}

	// M = x^3 + c, and the extension y^2 = M.
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(c, 1)))
	mRF := polynomial.NewRationalFunc(M, oneMV)
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	radicand, okR := extensionRadicand(ext)
	if !okR || radicand == nil {
		t.Fatalf("extensionRadicand failed for y^2 = x^3 + %d", c)
	}
	model, okM := buildGenus1WeierstrassModelForDegree(radicand, "x", 2)
	if !okM || model == nil {
		t.Fatalf("no Weierstrass model for y^2 = x^3 + %d", c)
	}
	if model.kind != g1ModelSqrtCubic {
		t.Fatalf("model kind = %d, want g1ModelSqrtCubic (%d)", model.kind, g1ModelSqrtCubic)
	}
	// y^2 = x^3 + c is already depressed, so the shift vanishes and the curve constant is c.
	if model.shift == nil || model.shift.Sign() != 0 {
		t.Fatalf("shift = %v, want 0 for a depressed cubic", model.shift)
	}
	if model.curveB == nil || model.curveB.Cmp(big.NewRat(c, 1)) != 0 {
		t.Fatalf("curveB = %v, want %d", model.curveB, c)
	}
	return sf, ext, model
}

// pulledBackDlog returns sum_i Exp_i * dlog(pullback(factor_i)) for a Miller generator.
func pulledBackDlog(
	t *testing.T,
	gen *ecGeneratorK,
	model *genus1WeierstrassModel,
	ext *AlgebraicExtension,
	sf *polynomial.SplitField,
	D *polynomial.DiffOperator,
) *AlgebraicFunction {
	t.Helper()
	toPoly := func(u []*big.Rat) (*polynomial.PolyMV, bool) {
		r, ok := rationalCommonFieldValue(u)
		if !ok {
			return nil, false
		}
		return polynomial.NewPolyConst(r), true
	}
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for i, factor := range gen.Factors {
		if factor.Exp == 0 {
			continue
		}
		rep, ok := ecFactorToModelArgument(factor, model, ext, toPoly)
		if !ok {
			t.Fatalf("factor %d: ecFactorToModelArgument declined (vertical=%v)", i, factor.Vertical)
		}
		v := NewAlgebraicFunction(rep, ext)
		dv, err := v.Deriv(D)
		if err != nil {
			t.Fatalf("factor %d: Deriv: %v", i, err)
		}
		vInv, err := v.Inv()
		if err != nil {
			t.Fatalf("factor %d: Inv (pullback may be identically zero): %v", i, err)
		}
		term := dv.Mul(vInv).Scale(polynomial.NewRationalConst(big.NewRat(int64(factor.Exp), 1)))
		sum = sum.Add(term)
	}
	return sum
}

// dlogOf returns dlog(g) for an explicit function of the curve.
func dlogOf(t *testing.T, g *AlgebraicFunction, D *polynomial.DiffOperator) *AlgebraicFunction {
	t.Helper()
	dg, err := g.Deriv(D)
	if err != nil {
		t.Fatalf("Deriv: %v", err)
	}
	gInv, err := g.Inv()
	if err != nil {
		t.Fatalf("Inv: %v", err)
	}
	return dg.Mul(gInv)
}

// TestSqrtCubicPullbackTorsionControlsOnXCubedPlus1 certifies the pullback on y^2 = x^3 + 1 at
// two torsion points whose principal generators are known exactly.
//
// The group law gives the orders directly: the tangent at (0,1) has slope 0, so
// 2(0,1) = (0,-1) = -(0,1) and (0,1) has order 3; (-1,0) has y = 0 so it is its own inverse and
// has order 2. The corresponding principal functions are pinned by their divisors:
//
//	div(y - 1) = 3(0,1) - 3(O)     [ y=1 forces x^3 = 0, a triple zero; y has a triple pole at O ]
//	div(x + 1) = 2(-1,0) - 2(O)    [ x=-1 forces y^2 = 0, a double zero; x has a double pole at O ]
//
// So the Miller generator for n(P) - n(O) must have the same dlog as these, exactly.
func TestSqrtCubicPullbackTorsionControlsOnXCubedPlus1(t *testing.T) {
	sf, ext, model := sqrtCubicSetup(t, 1)
	D := polynomial.CreateBaseDiffOperator("x")
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	oneMV := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")

	cases := []struct {
		name  string
		px    int64
		py    int64
		order int64
		want  *AlgebraicFunction // the exact principal generator
	}{
		{
			name: "order-3 point (0,1) generates y-1", px: 0, py: 1, order: 3,
			want: NewAlgebraicFunction(
				polynomial.NewPolyOverFieldMonomial("y", one, 1).
					Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))),
				ext),
		},
		{
			name: "order-2 point (-1,0) generates x+1", px: -1, py: 0, order: 2,
			want: NewAlgebraicFunction(
				polynomial.NewPolyOverFieldConst(
					polynomial.NewRationalFunc(x.Add(polynomial.NewPolyConst(big.NewRat(1, 1))), oneMV)),
				ext),
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			P := ecPointK{X: kConst(sf, big.NewRat(tc.px, 1)), Y: kConst(sf, big.NewRat(tc.py, 1))}
			gen, ok := MillerGeneratorOverK(sf, []ecPointK{P}, []*big.Int{big.NewInt(tc.order)})
			if !ok || gen == nil {
				t.Fatalf("MillerGeneratorOverK declined for %d*(%d,%d); either the point is not "+
					"torsion of that order on this model, or the model is wrong",
					tc.order, tc.px, tc.py)
			}
			got := pulledBackDlog(t, gen, model, ext, sf, D)
			want := dlogOf(t, tc.want, D)
			diff := got.Add(want.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
			if !algebraicFunctionIsZero(diff) {
				t.Fatalf("pulled-back dlog != expected dlog\n got: %v\nwant: %v", got.Rep, want.Rep)
			}
		})
	}
}

// TestSqrtCubicPullbackTorsionControlOnXCubedMinus1 repeats the certificate on the OTHER curve in
// the Welz family, y^2 = x^3 - 1 (Welz 175-176). Controls are curve-specific and must never be
// reused across x^3+1 and x^3-1: here (1,0) is the order-2 point, with
//
//	div(x - 1) = 2(1,0) - 2(O).
func TestSqrtCubicPullbackTorsionControlOnXCubedMinus1(t *testing.T) {
	sf, ext, model := sqrtCubicSetup(t, -1)
	D := polynomial.CreateBaseDiffOperator("x")
	oneMV := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")

	P := ecPointK{X: kConst(sf, big.NewRat(1, 1)), Y: kConst(sf, big.NewRat(0, 1))}
	gen, ok := MillerGeneratorOverK(sf, []ecPointK{P}, []*big.Int{big.NewInt(2)})
	if !ok || gen == nil {
		t.Fatalf("MillerGeneratorOverK declined for 2*(1,0) on y^2 = x^3 - 1")
	}
	want := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1))), oneMV)),
		ext)

	got := pulledBackDlog(t, gen, model, ext, sf, D)
	diff := got.Add(dlogOf(t, want, D).Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !algebraicFunctionIsZero(diff) {
		t.Fatalf("pulled-back dlog != dlog(x-1)\n got: %v", got.Rep)
	}
}

// TestSqrtCubicPullbackRejectsSwappedCoordinates is the adversary required by the Phase 1
// acceptance criterion: a deliberately swapped (X,Y) map must FAIL locally.
//
// g1ModelDirect uses the swapped convention X = y, Y = x + shift, which is correct for a CUBIC
// RADICAL and wrong for y^2 = cubic. Pulling the same Miller factors back through it must not
// reproduce the certified dlog — otherwise the certificate above is vacuous and would pass for
// either coordinate convention.
func TestSqrtCubicPullbackRejectsSwappedCoordinates(t *testing.T) {
	sf, ext, model := sqrtCubicSetup(t, 1)
	D := polynomial.CreateBaseDiffOperator("x")
	one := polynomial.NewRationalConst(big.NewRat(1, 1))

	P := ecPointK{X: kConst(sf, big.NewRat(0, 1)), Y: kConst(sf, big.NewRat(1, 1))}
	gen, ok := MillerGeneratorOverK(sf, []ecPointK{P}, []*big.Int{big.NewInt(3)})
	if !ok || gen == nil {
		t.Fatal("MillerGeneratorOverK declined for 3*(0,1)")
	}

	swapped := &genus1WeierstrassModel{
		kind:   g1ModelDirect, // X = y, Y = x + shift — the wrong orientation for this curve
		curveB: model.curveB,
		shift:  model.shift,
	}
	toPoly := func(u []*big.Rat) (*polynomial.PolyMV, bool) {
		r, ok := rationalCommonFieldValue(u)
		if !ok {
			return nil, false
		}
		return polynomial.NewPolyConst(r), true
	}
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for _, factor := range gen.Factors {
		if factor.Exp == 0 {
			continue
		}
		rep, okArg := ecFactorToModelArgument(factor, swapped, ext, toPoly)
		if !okArg {
			return // declining outright is an acceptable local rejection
		}
		v := NewAlgebraicFunction(rep, ext)
		dv, err := v.Deriv(D)
		if err != nil {
			return
		}
		vInv, err := v.Inv()
		if err != nil {
			return // a degenerate pullback is also a rejection
		}
		sum = sum.Add(dv.Mul(vInv).Scale(polynomial.NewRationalConst(big.NewRat(int64(factor.Exp), 1))))
	}

	want := dlogOf(t, NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", one, 1).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))),
		ext), D)
	diff := sum.Add(want.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if algebraicFunctionIsZero(diff) {
		t.Fatal("the swapped-coordinate pullback reproduced the certified dlog, so the " +
			"sqrt-cubic certificate does not actually discriminate between coordinate conventions")
	}
}

// TestSqrtCubicPointModPMatchesCharacteristicZeroMap certifies gap G11: the good-reduction point
// map for g1ModelSqrtCubic.
//
// Trager's torsion procedure (Ch. 6, Thm 6.4) reduces the curve and its divisors modulo good
// primes and compares orders there. That is only meaningful if the reduced map is the reduction
// of the characteristic-zero map, so this checks the defining property directly: an affine place
// (x0, y0) on y^2 = x^3 + b must reduce to a point satisfying Y^2 = X^3 + b over F_p.
//
// Before this case existed the switch fell through to `false`, so the model could not
// participate in torsion determination at all.
//
// The swapped-orientation control matters: for (2,3) on y^2 = x^3 + 1 the correct image (2,3)
// satisfies 9 = 9, while the swapped image (3,2) would require 4 = 28. A test that passed for
// both orientations would certify nothing.
func TestSqrtCubicPointModPMatchesCharacteristicZeroMap(t *testing.T) {
	_, _, model := sqrtCubicSetup(t, 1)

	// (2,3), (0,1) and (-1,0) all lie on y^2 = x^3 + 1.
	places := []struct{ x, y int64 }{{2, 3}, {0, 1}, {-1, 0}}
	primes := []int64{7, 11, 13, 31, 101}

	for _, p := range primes {
		for _, pl := range places {
			pt, ok := model.pointModP(modFp(pl.x, p), modFp(pl.y, p), p)
			if !ok {
				t.Fatalf("p=%d place (%d,%d): pointModP declined for g1ModelSqrtCubic", p, pl.x, pl.y)
			}
			if pt.inf {
				t.Fatalf("p=%d place (%d,%d): reduced to infinity", p, pl.x, pl.y)
			}
			// Y^2 == X^3 + 1 (mod p)
			lhs := modFp(pt.y*pt.y, p)
			rhs := modFp(modFp(modFp(pt.x*pt.x, p)*pt.x, p)+1, p)
			if lhs != rhs {
				t.Fatalf("p=%d place (%d,%d): reduced point (%d,%d) is NOT on Y^2=X^3+1: %d != %d",
					p, pl.x, pl.y, pt.x, pt.y, lhs, rhs)
			}
			// The map must be the identity here (shift = 0), not the swapped orientation.
			if pt.x != modFp(pl.x, p) || pt.y != modFp(pl.y, p) {
				t.Fatalf("p=%d place (%d,%d): reduced to (%d,%d); expected the unswapped image",
					p, pl.x, pl.y, pt.x, pt.y)
			}
		}
	}

	// Control: the swapped orientation would put (2,3) off the curve, so the check above is
	// discriminating rather than vacuous.
	const p = 101
	swappedX, swappedY := modFp(3, p), modFp(2, p)
	if modFp(swappedY*swappedY, p) == modFp(modFp(modFp(swappedX*swappedX, p)*swappedX, p)+1, p) {
		t.Fatal("swapped image (3,2) unexpectedly satisfies the curve equation; the G11 control is vacuous")
	}
}

// TestSqrtCubicExactTorsionOrders completes the Phase 1 control set by determining torsion
// orders EXACTLY rather than assuming them.
//
// MillerGeneratorOverK returns ok=false unless the target divisor is principal, i.e. unless
// n*P = O in the group, and on success it self-verifies div(g) = n(P) - n(O) via
// ecDivisorsEqual. So "smallest n for which the construction succeeds" IS the order of P, and no
// separate order oracle is needed.
//
// On y^2 = x^3 + 1 the group law gives orders 3, 2 and 6 at (0,1), (-1,0) and (2,3): doubling
// (2,3) with slope (3x^2)/(2y) = 2 lands on (0,1), which has order 3, so (2,3) has order 6.
// Orders are curve-specific: on y^2 = x^3 - 1 the analogous rational control is (1,0), of order 2.
func TestSqrtCubicExactTorsionOrders(t *testing.T) {
	type control struct {
		curveC    int64
		px, py    int64
		wantOrder int64
	}
	controls := []control{
		{curveC: 1, px: 0, py: 1, wantOrder: 3},
		{curveC: 1, px: -1, py: 0, wantOrder: 2},
		{curveC: 1, px: 2, py: 3, wantOrder: 6},
		{curveC: -1, px: 1, py: 0, wantOrder: 2},
	}

	for _, c := range controls {
		sf, _, _ := sqrtCubicSetup(t, c.curveC)
		P := ecPointK{X: kConst(sf, big.NewRat(c.px, 1)), Y: kConst(sf, big.NewRat(c.py, 1))}

		// Every proper divisor multiple below the order must be non-principal.
		for n := int64(1); n < c.wantOrder; n++ {
			if _, ok := MillerGeneratorOverK(sf, []ecPointK{P}, []*big.Int{big.NewInt(n)}); ok {
				t.Fatalf("y^2=x^3+%d: %d*(%d,%d) reported principal, so the order is not %d",
					c.curveC, n, c.px, c.py, c.wantOrder)
			}
		}
		// And the order itself must be principal, with a self-verified divisor.
		gen, ok := MillerGeneratorOverK(sf, []ecPointK{P}, []*big.Int{big.NewInt(c.wantOrder)})
		if !ok || gen == nil {
			t.Fatalf("y^2=x^3+%d: %d*(%d,%d) is not principal, contradicting order %d",
				c.curveC, c.wantOrder, c.px, c.py, c.wantOrder)
		}
		if len(gen.Factors) == 0 {
			t.Fatalf("y^2=x^3+%d: order-%d generator has no factors", c.curveC, c.wantOrder)
		}
	}
}
