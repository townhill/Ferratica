package polynomial

import (
	"strings"
	"testing"
)

func baseCoeffFieldForNormalize(t *testing.T) *rdeCoeffField {
	t.Helper()
	field := tanTowerNesgr(t, "x")
	k, _, err := newRDECoeffField(field.DerivOp, field, "t", 0)
	if err != nil || !k.base {
		t.Fatalf("coefficient field: %v base=%v", err, k != nil && k.base)
	}
	return k
}

// The system of sin(a+b/(c+d*x)^3)/(e+f*x)^2 and its family: before the normal form one SPDE step
// over Q(b,c,d,e,f) did not finish in 54 minutes. Each system must be DECIDED, through a
// translation and a compression, and never by a bare decline.
func TestCoupledNormalFormDecidesParametricPoleFamily(t *testing.T) {
	k := baseCoeffFieldForNormalize(t)
	q := ksArith{a: NewRationalFuncFromInt(-1), t: k.top}
	cases := []struct{ name, f2, g1 string }{
		{"cube pole, double pole", "-3*b/(d^3*(x+c/d)^4)", "2/(f^2*(x+e/f)^2)"},
		{"cube pole, triple pole", "-3*b/(d^3*(x+c/d)^4)", "2/(f^3*(x+e/f)^3)"},
		{"quartic pole, double pole", "-4*b/(d^4*(x+c/d)^5)", "2/(f^2*(x+e/f)^2)"},
		{"square pole, double pole", "-2*b/(d^2*(x+c/d)^3)", "2/(f^2*(x+e/f)^2)"},
		{"cube pole, two poles", "-3*b/(d^3*(x+c/d)^4)", "2/(f^2*(x+e/f)^2*(x+g/h))"},
		{"quintic pole, quartic pole", "-5*b/(d^5*(x+c/d)^6)", "2/(f^4*(x+e/f)^4)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f1, f2, g1, g2 := rationalZero, rfX(t, tc.f2), rfX(t, tc.g1), rationalZero
			nf, changed := q.coupledNormalize(k.D, f1, f2, g1, g2)
			if !changed || nf.shift == nil || nf.values == nil {
				t.Fatalf("normal form not reached: changed=%v shift=%v values=%v", changed, nf.shift, nf.values)
			}
			res := coupledSystemOverField(k, NewRationalFuncFromInt(-1), f1, f2, g1, g2)
			if res.Decision != rdeDecidedNoSolution {
				t.Fatalf("decision %v (%s), want a certified no-solution", res.Decision, res.Reason)
			}
			c := res.Certificate
			if c == nil || c.Inner == nil || !strings.Contains(c.Statement, "normal form") {
				t.Fatalf("certificate %+v does not record the normal form and its inner test", c)
			}
		})
	}
}

// Planted solutions with parametric poles are found through the normal form (translation and
// compression both applied) and satisfy the ORIGINAL system. The homogeneous equation has no
// rational solution when f has a pole of order >= 2, so the planted pair is THE solution. The
// right-hand sides are chosen so that the coefficient values stay algebraically independent; a
// g whose numerator mixes products of the values is left uncompressed (TestCoupledNormalFormScope).
func TestCoupledNormalFormRecoversPlantedSolutions(t *testing.T) {
	k := baseCoeffFieldForNormalize(t)
	D := k.D
	q := ksArith{a: NewRationalFuncFromInt(-1), t: k.top}
	cases := []struct{ f1, f2, y1, y2 string }{
		{"0", "b/(d^3*(x+c/d)^4)", "1/(x+e/f)", "0"},
		{"0", "b/(d^3*(x+c/d)^4)", "1/(x+e/f)^2", "0"},
		{"0", "b/(d^3*(x+c/d)^4)", "1", "0"},
		{"0", "-3*b/(d^3*(x+c/d)^4)", "x+c/d", "0"},
		{"0", "b/(d^4*(x+c/d)^5)", "1/(x+e/f)^3", "0"},
	}
	for i, tc := range cases {
		f1, f2 := rfX(t, tc.f1), rfX(t, tc.f2)
		y1, y2 := rfX(t, tc.y1), rfX(t, tc.y2)
		g1 := D.DerivRationalFunc(y1).Add(f1.Mul(y1)).Sub(f2.Mul(y2)).Simplify()
		g2 := D.DerivRationalFunc(y2).Add(f2.Mul(y1)).Add(f1.Mul(y2)).Simplify()
		nf, changed := q.coupledNormalize(D, f1, f2, g1, g2)
		if !changed || nf.shift == nil || nf.values == nil {
			t.Errorf("case %d: normal form not reached (shift=%v values=%v)", i, nf.shift, nf.values)
			continue
		}
		res := coupledSystemOverField(k, NewRationalFuncFromInt(-1), f1, f2, g1, g2)
		if res.Decision != rdeSolved {
			t.Errorf("case %d: decision %v (%s %v) for the planted (%v, %v)", i, res.Decision, res.Reason, res.Certificate, y1, y2)
			continue
		}
		if !res.Y1.Sub(y1).Simplify().IsZero() || !res.Y2.Sub(y2).Simplify().IsZero() {
			t.Errorf("case %d: got (%v, %v), planted (%v, %v)", i, res.Y1, res.Y2, y1, y2)
		}
	}
}

// The translation applies only to a parametric centroid, and the compression only when the
// values are PROVED algebraically independent and some value is not already a bare parameter.
func TestCoupledNormalFormScope(t *testing.T) {
	k := baseCoeffFieldForNormalize(t)
	q := ksArith{a: NewRationalFuncFromInt(-1), t: k.top}
	cases := []struct {
		name, f1, f2, g1, g2 string
		shift, compressed    bool
	}{
		{"numeric pole", "0", "1/(x-1)^4", "1/(x+2)^2", "0", false, false},
		{"no pole in f", "x", "1", "1/(x+a)", "0", false, false},
		{"bare parameters", "0", "b/x^4", "a/x^2", "0", false, false},
		// c and c^2+1 are algebraically dependent: the Jacobian has rank 1 < 2.
		{"dependent values", "0", "1/x^4", "(c*x+c^2+1)/x^2", "0", false, false},
		{"dependent after translation", "0", "1/(x+c)^4", "(c*x+2)/(x+1)^2", "0", true, false},
		{"independent", "0", "b/(d^3*(x+c/d)^4)", "1/(x+e/f)^2", "0", true, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			nf, changed := q.coupledNormalize(k.D, rfX(t, tc.f1), rfX(t, tc.f2), rfX(t, tc.g1), rfX(t, tc.g2))
			if (nf.shift != nil) != tc.shift || (nf.values != nil) != tc.compressed || changed != (tc.shift || tc.compressed) {
				t.Fatalf("shift=%v values=%v changed=%v, want shift=%v compressed=%v", nf.shift, nf.values, changed, tc.shift, tc.compressed)
			}
		})
	}
}

// The compression reconstructs each rational function exactly: phi applied to the compressed
// form gives the input back, for denominators with layers of different multiplicities, a
// non-monic denominator and a squarefree layer with two poles.
func TestCoupledCompressRationalRoundTrip(t *testing.T) {
	k := baseCoeffFieldForNormalize(t)
	q := ksArith{a: NewRationalFuncFromInt(-1), t: k.top}
	for _, expr := range []string{
		"b/((x+c/d)^2*(x+e/f)^3)",
		"(a*x+b)/(d*(x+c)^3*(x+e/f))",
		"1/((x+a)*(x+b/c))",
		"(x^2+a)/(c*x+d)^4",
		"b/x^4",
		"a*x+b/c",
	} {
		h := rfX(t, expr)
		cc := newConstantCompressor(nil, map[string]bool{"x": true, "a": true, "b": true, "c": true, "d": true, "e": true, "f": true})
		c, ok := q.coupledCompressRational(cc, k.D, h)
		if !ok {
			t.Errorf("%s: not compressed", expr)
			continue
		}
		values := map[string]*RationalFunc{}
		for _, kc := range cc.consts {
			values[kc.name] = kc.value
		}
		image, err := substituteInRational(c, values)
		if err != nil || !image.Sub(h).Simplify().IsZero() {
			t.Errorf("%s: phi(%v) = %v (err %v), want the input", expr, c, image, err)
		}
	}
	// Yun: the layers of (x+a)^2*(x+b)^3*(x+c) multiply back with their multiplicities.
	den := convertPolyMVToPolyOverField(rfX(t, "(x+a)^2*(x+b)^3*(x+c)").Num, "x")
	layers, ok := q.coupledSquarefreeLayers(k.D, den)
	if !ok || len(layers) != 3 || layers[0].Degree() != 1 || layers[1].Degree() != 1 || layers[2].Degree() != 1 {
		t.Fatalf("layers %v ok=%v, want three linear layers", layers, ok)
	}
	prod := NewPolyOverFieldConst(rationalOne)
	for i, l := range layers {
		for j := 0; j <= i; j++ {
			prod = prod.Mul(l)
		}
	}
	if !simplifyPolyOverFieldCoeffs(prod.Sub(den)).IsZero() {
		t.Fatalf("product of layers %v differs from %v", prod, den)
	}
}

// End to end: the RUBI 4.1.12 rows that stalled, and variations, return from the exact core as a
// decline (never a verdict of non-elementarity in the public classification) that carries the
// coupled system's certificate. No time bound is asserted here (wall-clock guards flake under
// shard load); TestCoupledNormalFormDecidesParametricPoleFamily pins the mechanism.
func TestReciprocalPowerSineOverLinearPowerReturns(t *testing.T) {
	for _, expr := range []string{
		"sin(a+b/(c+d*x)^3)/(e+f*x)^2",
		"sin(b/(c+d*x)^3)/(e+f*x)^2",
		"cos(a+b/(c+d*x)^3)/(e+f*x)^2",
		"sin(a+b/(c+d*x)^4)/(e+f*x)^2",
		"sin(a+b/(c+d*x)^3)/(e+f*x)^3",
	} {
		core, err := integrateExprExactCore(expr, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true}, nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("%s: core: %v", expr, err)
		}
		r := core.Result
		if r.IsElementary {
			t.Fatalf("%s: core claims an elementary integral", expr)
		}
		if r.NonElementaryReason != "" {
			t.Fatalf("%s: public classification changed (NonElementaryReason %q)", expr, r.NonElementaryReason)
		}
		if r.NonElementaryCertificate == nil {
			t.Fatalf("%s: no certificate from the coupled system", expr)
		}
	}
}
