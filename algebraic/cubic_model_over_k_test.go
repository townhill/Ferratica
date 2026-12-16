package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Tests for the cubic Weierstrass model over a number field (cubicModelOverK, nonelementary_cert.go;
// Ferratica-y7kl). The model sends y^3 = M(x) = a3 x'(x'^2 + B x' + C), x' = x − r, to
//
//	X = kappa y/x',  Y = (eta0 + eta1 x')/x',  Y^2 = X^3 + 16 a3^4 C^2 (B^2 − 4C),
//
// for a root r in a number field E, with no cube root of a3 taken.

func y7klNeg(P ecPointK) ecPointK {
	return ecPointK{X: P.X, Y: kVecScale(big.NewRat(-1, 1), P.Y), inf: P.inf}
}

func y7klRadicandPoly(t *testing.T, p *polynomial.PolyMV) *polynomial.PolyOverField {
	t.Helper()
	out, err := polynomial.PolyMVToPolyOverFieldByVar(p, "x")
	if err != nil {
		t.Fatalf("PolyMVToPolyOverFieldByVar: %v", err)
	}
	return out
}

// TestCubicModelOverK_PlacesLandOnTheCurveAndPrincipalDivisorsSumToO exercises the model on
// 1/((1+x^3)(2+x^3)^(2/3)), whose radicand 2 + x^3 has no rational root. Every place over the roots of
// 1 + x^3 must map to a point of Y^2 = X^3 + b with the E-valued b, and the divisor of the function
// (x - x1)/(x - x2) (the three unramified places over x1 minus the three over x2; both have a triple
// pole at infinity) is principal, so by Silverman Cor III.3.5 (p.63) its points must sum to O. That
// is an INDEPENDENT test of the map being a homomorphism on divisor classes, not just of landing on
// the curve.
func TestCubicModelOverK_PlacesLandOnTheCurveAndPrincipalDivisorsSumToO(t *testing.T) {
	fx := c557Family(t, 2, 1, 1, 1)
	bundle := fx.lattice(t)
	lifted, model, sameLattice, why := liftResidueBundleToCubicModelField(bundle, fx.basis, fx.Rz)
	if lifted == nil || model == nil {
		t.Fatalf("no number-field model: %s", why)
	}
	if model.kind != g1ModelCubicOverK || model.cubicK == nil || model.curveB != nil {
		t.Fatalf("model kind %d, want the number-field cubic model with no rational constants", model.kind)
	}
	sf := lifted.Field.SF
	if sf.Dim != 6 || bundle.Field.SF.Dim != 2 {
		t.Fatalf("E has dimension %d over K_c of dimension %d, want 6 over 2", sf.Dim, bundle.Field.SF.Dim)
	}
	if !sameLattice {
		t.Errorf("the lattice over E must be the lattice over K_c")
	}
	curveB := model.curveBVec(sf)

	xRoots, reason := multiPlaceDenominatorRoots(sf, fx.den, fx.basis.Extension)
	if len(xRoots) != 3 {
		t.Fatalf("roots of the pole denominator in E: %d (%s), want 3", len(xRoots), reason)
	}
	// The cube roots of unity: 1 and the two roots of x^2 + x + 1 (found per irreducible factor over Q,
	// as multiPlaceDenominatorRoots does).
	finder := &multiPlaceRootFinder{sf: sf, xVar: "x", ext: fx.basis.Extension}
	quad := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 2).
		Add(polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(1, 1)), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))))
	nonTrivial, ok := finder.roots(quad)
	if !ok || len(nonTrivial) != 2 {
		t.Fatalf("the primitive cube roots of unity are not in E")
	}
	cubeRootsOfUnity := append([][]*big.Rat{sf.One()}, nonTrivial...)
	M, _ := extensionRadicand(fx.basis.Extension)
	mPoly := y7klRadicandPoly(t, M)
	var sums [3]ecPointK
	for i, x0 := range xRoots {
		// M(x0) = 2 + x0^3 = 1 at every root of 1 + x^3, so the fibre is y^3 = 1.
		m0, okm := sf.EvalRationalPolyAtRoot(mPoly, x0)
		if !okm || !sf.IsZeroVec(kVecSub(m0, sf.One())) {
			t.Fatalf("M(x0) != 1 at root %d", i)
		}
		s := ecPointK{inf: true}
		for _, y0 := range cubeRootsOfUnity {
			pt, okp := weierstrassPointOverK(sf, model, x0, y0)
			if !okp || pt.inf || !ecOnCurveK(sf, curveB, pt) {
				t.Fatalf("the place (x0_%d, y0) does not map onto Y^2 = X^3 + b", i)
			}
			var oka bool
			if s, oka = ecAddK(sf, s, pt); !oka {
				t.Fatalf("group law failed")
			}
		}
		sums[i] = s
	}
	for _, j := range []int{1, 2} {
		diff, oka := ecAddK(sf, sums[0], y7klNeg(sums[j]))
		if !oka || !diff.inf {
			t.Errorf("the principal divisor div((x-x0)/(x-x%d)) maps to a point other than O", j)
		}
	}
	// Not vacuous: a single place minus a single place is not principal.
	p0, _ := weierstrassPointOverK(sf, model, xRoots[0], cubeRootsOfUnity[0])
	p1, _ := weierstrassPointOverK(sf, model, xRoots[1], cubeRootsOfUnity[0])
	if d, _ := ecAddK(sf, p0, y7klNeg(p1)); d.inf {
		t.Errorf("two distinct places gave the same point: the map is not injective on these places")
	}
}

// TestCubicModelOverK_ReducesToTheRationalCubicModel: for a monic radicand with a rational root the
// number-field model must be the existing rational model, point for point.
func TestCubicModelOverK_ReducesToTheRationalCubicModel(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	qModel, okQ := buildGenus1WeierstrassModel(M, "x")
	if !okQ || qModel.kind != g1ModelCubic {
		t.Fatalf("no rational cubic model of 1 + x^3")
	}
	sf, ok, err := polynomial.BuildSplitField(y7klZ(1, 1, 1), "z", 24)
	if err != nil || !ok || sf == nil {
		t.Fatalf("Q(w): ok=%v err=%v", ok, err)
	}
	kModel, okK := buildCubicModelOverK(sf, M, "x", kConst(sf, big.NewRat(-1, 1)))
	if !okK {
		t.Fatalf("no number-field model at the rational root -1")
	}
	if !sf.IsZeroVec(kVecSub(kModel.cubicK.curveB, kConst(sf, qModel.curveB))) {
		t.Errorf("curve constants differ: %v vs %v", kModel.cubicK.curveB, qModel.curveB)
	}
	// The places (0, y0) with y0^3 = 1: y0 in {1, w, w^2}, w a root of z^2 + z + 1.
	ys := [][]*big.Rat{sf.One(), sf.Roots[0], sf.Roots[1]}
	for i, y0 := range ys {
		a, oka := weierstrassPointOverK(sf, qModel, sf.Scalar(new(big.Rat)), y0)
		b, okb := weierstrassPointOverK(sf, kModel, sf.Scalar(new(big.Rat)), y0)
		if !oka || !okb || ecPointKey(a) != ecPointKey(b) {
			t.Errorf("place %d: rational model %v, number-field model %v", i, a, b)
		}
	}
}

// TestCubicModelOverK_WeierstrassEquationHoldsInTheFunctionField checks Y^2 = X^3 + b as an identity
// in K(x)[y]/(y^3 - M), for radicands whose leading coefficient is NOT a cube, where the rational model
// does not exist. This tests the derivation of the map exactly: Y^2 - X^3 - b must vanish identically.
func TestCubicModelOverK_WeierstrassEquationHoldsInTheFunctionField(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	rat := func(v int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(v, 1)) }
	x2 := x.Mul(x)
	x3 := x2.Mul(x)
	for _, tc := range []struct {
		name string
		M    *polynomial.PolyMV
		root int64
	}{
		{"2x^3 - 2", x3.Mul(rat(2)).Sub(rat(2)), 1},
		{"3x^3 + 3x^2 + x - 7", x3.Mul(rat(3)).Add(x2.Mul(rat(3))).Add(x).Sub(rat(7)), 1},
		{"x^3 + x^2 - 2", x3.Add(x2).Sub(rat(2)), 1},
		{"-5x^3 + 2x + 3", x3.Mul(rat(-5)).Add(x.Mul(rat(2))).Add(rat(3)), 1},
	} {
		sf, ok, err := polynomial.BuildSplitField(y7klZ(1, 1, 1), "z", 24)
		if err != nil || !ok {
			t.Fatalf("Q(w): %v", err)
		}
		model, okM := buildCubicModelOverK(sf, tc.M, "x", kConst(sf, big.NewRat(tc.root, 1)))
		if !okM {
			t.Errorf("%s: no model", tc.name)
			continue
		}
		cm := model.cubicK
		toPoly := func(u []*big.Rat) (*polynomial.PolyMV, bool) {
			for i := 1; i < len(u); i++ {
				if u[i] != nil && u[i].Sign() != 0 {
					return nil, false
				}
			}
			return polynomial.NewPolyConst(u[0]), true
		}
		kP, ok1 := toPoly(cm.kappa)
		e0P, ok2 := toPoly(cm.eta0)
		e1P, ok3 := toPoly(cm.eta1)
		bP, ok4 := toPoly(cm.curveB)
		rP, ok5 := toPoly(cm.r)
		if !(ok1 && ok2 && ok3 && ok4 && ok5) {
			t.Fatalf("%s: a constant of a rational model is not rational", tc.name)
		}
		xp := x.Sub(rP)
		one := polynomial.NewPolyConst(big.NewRat(1, 1))
		mRF := polynomial.NewRationalFunc(tc.M, one)
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(1, 1)), 3).
			Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
		ext := NewAlgebraicExtension(minPoly, "x", "y")
		xi := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(kP, xp), 1), ext)
		eta := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(e0P.Add(e1P.Mul(xp)), xp)), ext)
		b := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(bP, one)), ext)
		diff := eta.Mul(eta).Add(xi.Mul(xi).Mul(xi).Add(b).Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
		if !algebraicFunctionIsZeroInField(diff) {
			t.Errorf("%s: Y^2 - X^3 - b is not zero in the function field: %s", tc.name, diff.Rep.String())
		}
	}
}

// TestCubicModelOverK_DeclinesWhatItCannotModel: a repeated root, a non-root, a non-cubic radicand and
// a vector of the wrong length are declines, never a model.
func TestCubicModelOverK_DeclinesWhatItCannotModel(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	rat := func(v int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(v, 1)) }
	sf, ok, err := polynomial.BuildSplitField(y7klZ(1, 1, 1), "z", 24)
	if err != nil || !ok {
		t.Fatalf("Q(w): %v", err)
	}
	double := x.Sub(rat(1)).Mul(x.Sub(rat(1))).Mul(x.Add(rat(2))) // (x-1)^2 (x+2)
	if _, okM := buildCubicModelOverK(sf, double, "x", kConst(sf, big.NewRat(1, 1))); okM {
		t.Errorf("a repeated root has C = 0 and must not give a model")
	}
	M := x.Mul(x).Mul(x).Add(rat(1))
	if _, okM := buildCubicModelOverK(sf, M, "x", kConst(sf, big.NewRat(2, 1))); okM {
		t.Errorf("2 is not a root of 1 + x^3")
	}
	if _, okM := buildCubicModelOverK(sf, x.Mul(x).Add(rat(1)), "x", kConst(sf, big.NewRat(1, 1))); okM {
		t.Errorf("a quadratic radicand must not give a cubic model")
	}
	if _, okM := buildCubicModelOverK(sf, M, "x", []*big.Rat{big.NewRat(-1, 1)}); okM {
		t.Errorf("a root vector of the wrong length must be refused")
	}
}
