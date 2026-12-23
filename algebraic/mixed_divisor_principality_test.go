package algebraic

import (
	"errors"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// Mixed-case divisor principality (mixed_divisor_*.go): K = k(t, y), k = Q(x), t transcendental.

func mxtRF(t *testing.T, src string) *polynomial.RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs[0])
	}
	num, den, err := polynomial.NewFieldBuilder("t").BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	n, err := polynomial.PolyOverFieldToRationalFuncMultivariate(num)
	if err != nil {
		t.Fatalf("convert %q: %v", src, err)
	}
	d, err := polynomial.PolyOverFieldToRationalFuncMultivariate(den)
	if err != nil {
		t.Fatalf("convert %q: %v", src, err)
	}
	return n.Div(d)
}

// mxtY builds Σ coeffs[i]·y^i from expression strings (in t and x).
func mxtY(t *testing.T, coeffs ...string) *polynomial.PolyOverField {
	t.Helper()
	out := polynomial.NewPolyOverFieldZero()
	for i, s := range coeffs {
		if s == "" || s == "0" {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial("y", mxtRF(t, s), i))
	}
	return out
}

func mxtCurve(t *testing.T, n int, g string) *MixedRadicalCurve {
	t.Helper()
	c, err := NewMixedRadicalCurve(n, mxtRF(t, g), "t", "y")
	if err != nil {
		t.Fatalf("curve y^%d = %s: %v", n, g, err)
	}
	return c
}

// mxtElem is Σ coeffs[i]·y^i as an element of the curve's function field.
func mxtElem(t *testing.T, c *MixedRadicalCurve, coeffs ...string) *AlgebraicFunction {
	t.Helper()
	return NewAlgebraicFunction(mxtY(t, coeffs...), c.Extension())
}

func mxtFinite(t *testing.T, prime string, factor *polynomial.PolyOverField, coeff int) MixedPlaceGroup {
	t.Helper()
	return MixedPlaceGroup{Prime: mxtRF(t, prime), Factor: factor, Coeff: coeff}
}

func mxtInfinity(factor *polynomial.PolyOverField, coeff int) MixedPlaceGroup {
	return MixedPlaceGroup{AtInfinity: true, Factor: factor, Coeff: coeff}
}

func mxtScale(D []MixedPlaceGroup, k int) []MixedPlaceGroup {
	out := make([]MixedPlaceGroup, len(D))
	for i, g := range D {
		g.Coeff *= k
		out[i] = g
	}
	return out
}

// mxtAssertProportional checks that u = λ·want for some λ ∈ k^*, exactly.
func mxtAssertProportional(t *testing.T, c *MixedRadicalCurve, u, want *AlgebraicFunction) {
	t.Helper()
	inv, err := c.elemInverse(mustMxElem(t, c, want))
	if err != nil {
		t.Fatalf("inverting the expected generator: %v", err)
	}
	ratio, err := c.elemFromAlgebraic(u.Mul(c.elemToAlgebraic(inv)))
	if err != nil {
		t.Fatalf("ratio: %v", err)
	}
	if mxDeg(ratio.den) != 0 || mxDeg(ratio.A[0]) > 0 {
		t.Fatalf("generator %v is not a constant multiple of %v", u, want)
	}
	for i := 1; i < len(ratio.A); i++ {
		if !mxIsZero(ratio.A[i]) {
			t.Fatalf("generator %v is not a constant multiple of %v", u, want)
		}
	}
	if mxIsZero(ratio.A[0]) {
		t.Fatalf("generator is zero")
	}
}

func mustMxElem(t *testing.T, c *MixedRadicalCurve, u *AlgebraicFunction) *mxElem {
	t.Helper()
	e, err := c.elemFromAlgebraic(u)
	if err != nil {
		t.Fatalf("element %v: %v", u, err)
	}
	return e
}

func mxtExpectPrincipal(t *testing.T, c *MixedRadicalCurve, D []MixedPlaceGroup, want *AlgebraicFunction) *AlgebraicFunction {
	t.Helper()
	res, err := c.DecidePrincipal(D)
	if err != nil {
		t.Fatalf("DecidePrincipal: %v", err)
	}
	if res.Status != MixedPrincipal || res.Generator == nil {
		t.Fatalf("status %v (%s), want principal", res.Status, res.Reason)
	}
	ok, why, err := c.VerifyPrincipalGenerator(D, res.Generator)
	if err != nil || !ok {
		t.Fatalf("returned generator %v fails verification: %s %v", res.Generator, why, err)
	}
	if want != nil {
		ok, why, err := c.VerifyPrincipalGenerator(D, want)
		if err != nil || !ok {
			t.Fatalf("oracle generator %v fails verification: %s %v", want, why, err)
		}
		mxtAssertProportional(t, c, res.Generator, want)
	}
	return res.Generator
}

func mxtExpectRefuted(t *testing.T, c *MixedRadicalCurve, D []MixedPlaceGroup, u *AlgebraicFunction) {
	t.Helper()
	ok, why, err := c.VerifyPrincipalGenerator(D, u)
	if err != nil {
		t.Fatalf("VerifyPrincipalGenerator(%v): %v", u, err)
	}
	if ok {
		t.Fatalf("tampered generator %v accepted", u)
	}
	if why == "" {
		t.Fatalf("refutation of %v carries no reason", u)
	}
}

// Bronstein 1990, p.147-148: y^2 − θ − x = 0 over k = Q(x). Over θ − x^2 + x there are two
// unramified places, p1 (y = x) and p2 (y = −x); over θ + x one ramified place p0; one ramified
// place p∞ at infinity. The paper's D1 = p2 − p∞ is div(x + y).
func TestMixedPrincipalityBronsteinP147Oracle(t *testing.T) {
	c := mxtCurve(t, 2, "t+x")
	if c.Genus() != 0 {
		t.Fatalf("genus %d, want 0", c.Genus())
	}
	if ok, _ := c.ConstantFieldCertified(); !ok {
		t.Fatalf("constant field not certified for n = 2")
	}
	p2 := mxtFinite(t, "t-x^2+x", mxtY(t, "x", "1"), 1)
	D1 := []MixedPlaceGroup{p2, mxtInfinity(nil, -1)}
	mxtExpectPrincipal(t, c, D1, mxtElem(t, c, "x", "1"))

	t.Run("p1 - pinf = div(x - y)", func(t *testing.T) {
		D := []MixedPlaceGroup{mxtFinite(t, "t-x^2+x", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "x", "-1"))
	})
	t.Run("p2 - p1 = div((x+y)/(x-y))", func(t *testing.T) {
		D := []MixedPlaceGroup{p2, mxtFinite(t, "t-x^2+x", mxtY(t, "-x", "1"), -1)}
		u := mxtElem(t, c, "x", "1").Mul(mxtInv(t, mxtElem(t, c, "x", "-1")))
		mxtExpectPrincipal(t, c, D, u)
	})
	t.Run("p0 - pinf = div(y)", func(t *testing.T) {
		D := []MixedPlaceGroup{mxtFinite(t, "t+x", nil, 1), mxtInfinity(nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "0", "1"))
	})
	t.Run("2 p0 - 2 pinf = div(t + x)", func(t *testing.T) {
		D := []MixedPlaceGroup{mxtFinite(t, "t+x", nil, 2), mxtInfinity(nil, -2)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "t+x"))
	})
	t.Run("pole at a finite fiber", func(t *testing.T) {
		// div((x+y)/(t-1)) = p2 + p∞ − (fiber over t − 1).
		D := []MixedPlaceGroup{p2, mxtInfinity(nil, 1), mxtFinite(t, "t-1", nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "x/(t-1)", "1/(t-1)"))
	})
}

func mxtInv(t *testing.T, u *AlgebraicFunction) *AlgebraicFunction {
	t.Helper()
	inv, err := u.Inv()
	if err != nil {
		t.Fatalf("inverse of %v: %v", u, err)
	}
	return inv
}

// y^2 = θ + x^2 is a rational curve over k (K = k(y)). Over θ = 0 the places are y = ±x.
func TestMixedPrincipalityRationalCurve(t *testing.T) {
	c := mxtCurve(t, 2, "t+x^2")
	if c.Genus() != 0 {
		t.Fatalf("genus %d, want 0", c.Genus())
	}
	pPlus := mxtFinite(t, "t", mxtY(t, "-x", "1"), 1)
	pMinus := mxtFinite(t, "t", mxtY(t, "x", "1"), -1)
	want := mxtElem(t, c, "-x", "1").Mul(mxtInv(t, mxtElem(t, c, "x", "1")))
	D := []MixedPlaceGroup{pPlus, pMinus}
	gen := mxtExpectPrincipal(t, c, D, want)

	t.Run("tampered generators are refuted", func(t *testing.T) {
		mxtExpectRefuted(t, c, D, mxtInv(t, want))                         // the inverse: −D
		mxtExpectRefuted(t, c, D, want.Mul(mxtElem(t, c, "t-5")))          // extra zeros over t = 5
		mxtExpectRefuted(t, c, D, want.Mul(want))                          // 2D
		mxtExpectRefuted(t, c, D, mxtElem(t, c, "-x", "1"))                // p+ − ∞
		mxtExpectRefuted(t, c, D, gen.Add(mxtElem(t, c, "1")))             // shifted by a constant
		mxtExpectRefuted(t, c, D, want.Mul(mxtInv(t, mxtElem(t, c, "t")))) // poles over t = 0
	})
	t.Run("one place against infinity", func(t *testing.T) {
		D := []MixedPlaceGroup{pPlus, mxtInfinity(nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "-x", "1"))
	})
	t.Run("whole fibers", func(t *testing.T) {
		D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtFinite(t, "t-1", nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "t/(t-1)"))
	})
	t.Run("torsion order one", func(t *testing.T) {
		res, err := c.DecideTorsion(D)
		if err != nil || res.Status != MixedTorsionFinite || res.Order != 1 {
			t.Fatalf("DecideTorsion = %+v, %v; want order 1", res, err)
		}
	})
}

// A place of degree 2: on y^2 = θ + x^2, P = θ^2 − θ − x^2 is irreducible over Q(x)
// (discriminant 1 + 4x^2 is not a square), and θ + x^2 ≡ θ^2 mod P, so the places over P are
// p± where y = ±θ, each of degree 2. N(y − θ) = θ^2 − (θ + x^2) = P.
func TestMixedPrincipalityDegreeTwoPlace(t *testing.T) {
	c := mxtCurve(t, 2, "t+x^2")
	const P = "t^2-t-x^2"
	pPlus := mxtFinite(t, P, mxtY(t, "-t", "1"), 1)
	pMinus := mxtFinite(t, P, mxtY(t, "t", "1"), -1)
	t.Run("p+ - p-", func(t *testing.T) {
		want := mxtElem(t, c, "-t", "1").Mul(mxtInv(t, mxtElem(t, c, "t", "1")))
		mxtExpectPrincipal(t, c, []MixedPlaceGroup{pPlus, pMinus}, want)
	})
	t.Run("p+ - 2 pinf", func(t *testing.T) {
		D := []MixedPlaceGroup{pPlus, mxtInfinity(nil, -2)}
		if deg, err := c.DivisorDegree(D); err != nil || deg != 0 {
			t.Fatalf("degree %d, %v", deg, err)
		}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "-t", "1"))
	})
	t.Run("2 p+ - 2 p-", func(t *testing.T) {
		want := mxtElem(t, c, "-t", "1").Mul(mxtInv(t, mxtElem(t, c, "t", "1")))
		mxtExpectPrincipal(t, c, mxtScale([]MixedPlaceGroup{pPlus, pMinus}, 2), want.Mul(want))
	})
}

// n = 3: y^3 = θ + x (genus 0). Over θ + x − 1, y^3 = 1 splits as (y − 1)(y^2 + y + 1); the
// complement group must get coefficient 0.
func TestMixedPrincipalityCubicRadical(t *testing.T) {
	c := mxtCurve(t, 3, "t+x")
	if c.Genus() != 0 {
		t.Fatalf("genus %d, want 0", c.Genus())
	}
	t.Run("ramified place", func(t *testing.T) {
		D := []MixedPlaceGroup{mxtFinite(t, "t+x", nil, 1), mxtInfinity(nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "0", "1"))
	})
	t.Run("unramified place with a complement", func(t *testing.T) {
		D := []MixedPlaceGroup{mxtFinite(t, "t+x-1", mxtY(t, "-1", "1"), 1), mxtInfinity(nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "-1", "1"))
		mxtExpectRefuted(t, c, D, mxtElem(t, c, "-1", "1").Mul(mxtElem(t, c, "1", "1", "1")))
	})
	t.Run("degree-two place in the complement", func(t *testing.T) {
		// div(y^2 + y + 1) = q − 2 p∞ with q the degree-2 place y^2 + y + 1 = 0 over θ + x − 1.
		D := []MixedPlaceGroup{mxtFinite(t, "t+x-1", mxtY(t, "1", "1", "1"), 1), mxtInfinity(nil, -2)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "1", "1", "1"))
	})
}

// δ = 2, n = 2: two unramified places at infinity, Y = y/θ = ±1. N(y + θ) = θ^2 − y^2 = −x, so
// div(y + θ) = [∞, Y + 1] − [∞, Y − 1].
func TestMixedPrincipalityUnramifiedInfinity(t *testing.T) {
	c := mxtCurve(t, 2, "t^2+x")
	if c.Genus() != 0 {
		t.Fatalf("genus %d, want 0", c.Genus())
	}
	D := []MixedPlaceGroup{mxtInfinity(mxtY(t, "1", "1"), 1), mxtInfinity(mxtY(t, "-1", "1"), -1)}
	mxtExpectPrincipal(t, c, D, mxtElem(t, c, "t", "1"))
	mxtExpectRefuted(t, c, D, mxtElem(t, c, "-t", "1"))
	t.Run("fiber against infinity", func(t *testing.T) {
		D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtInfinity(nil, -1)}
		mxtExpectPrincipal(t, c, D, mxtElem(t, c, "t"))
	})
	t.Run("one place at infinity with a finite pole", func(t *testing.T) {
		// div((y + θ)^2) = 2[Y=−1] − 2[Y=1]; dividing by θ adds the fiber at 0 as a pole and one
		// zero at each place at infinity.
		u := mxtElem(t, c, "t", "1").Mul(mxtElem(t, c, "t", "1")).Mul(mxtInv(t, mxtElem(t, c, "t")))
		D := []MixedPlaceGroup{mxtInfinity(mxtY(t, "1", "1"), 3), mxtInfinity(mxtY(t, "-1", "1"), -1),
			mxtFinite(t, "t", nil, -1)}
		mxtExpectPrincipal(t, c, D, u)
	})
}

func TestMixedPrincipalityRejectsNonzeroDegree(t *testing.T) {
	c := mxtCurve(t, 2, "t+x^2")
	for name, D := range map[string][]MixedPlaceGroup{
		"one place":     {mxtFinite(t, "t", mxtY(t, "-x", "1"), 1)},
		"unbalanced":    {mxtFinite(t, "t", mxtY(t, "-x", "1"), 2), mxtInfinity(nil, -1)},
		"whole fiber":   {mxtFinite(t, "t", nil, 1), mxtInfinity(nil, -1)},
		"degree 2 vs 1": {mxtFinite(t, "t^2-t-x^2", mxtY(t, "-t", "1"), 1), mxtInfinity(nil, -1)},
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := c.DecidePrincipal(D); !errors.Is(err, ErrMixedDivisorNonzeroDegree) {
				t.Fatalf("DecidePrincipal error %v, want ErrMixedDivisorNonzeroDegree", err)
			}
			if _, err := c.DecideTorsion(D); !errors.Is(err, ErrMixedDivisorNonzeroDegree) {
				t.Fatalf("DecideTorsion error %v, want ErrMixedDivisorNonzeroDegree", err)
			}
		})
	}
}

func TestMixedPrincipalityRejectsInvalidAndUnsupportedInput(t *testing.T) {
	c := mxtCurve(t, 2, "t+x^2")
	invalid := map[string][]MixedPlaceGroup{
		"factor does not divide":     {mxtFinite(t, "t", mxtY(t, "-2*x", "1"), 1), mxtInfinity(nil, -1)},
		"factor not monic":           {mxtFinite(t, "t", mxtY(t, "-x", "2"), 1), mxtInfinity(nil, -1)},
		"prime not squarefree":       {mxtFinite(t, "t^2", nil, 1), mxtInfinity(nil, -4)},
		"overlapping primes":         {mxtFinite(t, "t", nil, 1), mxtFinite(t, "t*(t-1)", nil, -1)},
		"factor over ramified prime": {mxtFinite(t, "t+x^2", mxtY(t, "0", "1"), 1), mxtInfinity(nil, -1)},
		"fiber and factor overlap":   {mxtFinite(t, "t", nil, 1), mxtFinite(t, "t", mxtY(t, "-x", "1"), -2)},
	}
	for name, D := range invalid {
		t.Run(name, func(t *testing.T) {
			if _, err := c.DecidePrincipal(D); !errors.Is(err, ErrMixedDivisorInvalid) {
				t.Fatalf("error %v, want ErrMixedDivisorInvalid", err)
			}
		})
	}
	t.Run("nonreduced radicand", func(t *testing.T) {
		// W=y/t has W²=t+x². Thus W−x has divisor P₊−∞.
		c := mxtCurve(t, 2, "t^2*(t+x^2)")
		D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
		mxtExpectOrder(t, c, D, 1, mxtElem(t, c, "-x", "1/t"))
	})
	t.Run("jointly coprime branch orders", func(t *testing.T) {
		// No individual order is coprime to six. The orders 2 and 3
		// together certify the field. The pullback of t has divisor
		// 3 times the fibre at zero minus 3 times that at infinity.
		c := mxtCurve(t, 6, "t^2*(t+1)^3*(t+2)^3")
		D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 3), mxtInfinity(nil, -3)}
		mxtExpectOrder(t, c, D, 1, mxtElem(t, c, "t"))
	})
	t.Run("irreducibility not certified", func(t *testing.T) {
		// y^4 = (θ^2 + x)^2·... has every multiplicity and deg g even: Capelli not certified.
		if _, err := NewMixedRadicalCurve(4, mxtRF(t, "(t^2+x)^2*(t^2+1)^2"), "t", "y"); !errors.Is(err, ErrMixedDivisorUnsupported) {
			t.Fatalf("error %v, want ErrMixedDivisorUnsupported", err)
		}
	})
	t.Run("partially ramified support with nonzero degree", func(t *testing.T) {
		c := mxtCurve(t, 4, "t^2*(t+x)")
		D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtInfinity(nil, -1)}
		if _, err := c.DecidePrincipal(D); !errors.Is(err, ErrMixedDivisorNonzeroDegree) {
			t.Fatalf("incorrect residue degree: %v", err)
		}
	})
}

func TestMixedPartiallyRamifiedConditions(t *testing.T) {
	// W=y²/t has residues ±x. W−x cuts out twice the positive
	// place over t=0, and has a double pole at infinity.
	c := mxtCurve(t, 4, "t^2*(t+x^2)")
	D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 2), mxtInfinity(nil, -2)}
	mxtExpectPrincipal(t, c, D, mxtElem(t, c, "-x", "0", "1/t"))
	mxtExpectPrincipal(t, c, []MixedPlaceGroup{mxtFinite(t, "t", nil, 2), mxtInfinity(nil, -4)}, mxtElem(t, c, "t"))
	c = mxtCurve(t, 4, "t^2+x")
	D = []MixedPlaceGroup{mxtInfinity(mxtY(t, "-1", "1"), 2), mxtInfinity(mxtY(t, "1", "1"), -2)}
	mxtExpectPrincipal(t, c, D, mxtElem(t, c, "-t", "0", "1"))
	mxtExpectPrincipal(t, c, []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtInfinity(nil, -2)}, mxtElem(t, c, "t"))
}

// No rational branch point is needed for the geometric certificate.
func TestMixedPrincipalityGeometricConstantField(t *testing.T) {
	c := mxtCurve(t, 3, "t^3+x")
	if ok, _ := c.ConstantFieldCertified(); !ok {
		t.Fatalf("constant field not certified")
	}
	if c.Genus() != 1 {
		t.Fatalf("genus %d, want 1", c.Genus())
	}
	D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtFinite(t, "t-1", nil, -1)}
	mxtExpectPrincipal(t, c, D, mxtElem(t, c, "t/(t-1)"))
}

func TestMixedCurveGenus(t *testing.T) {
	for _, tc := range []struct {
		n     int
		g     string
		genus int
	}{
		{2, "t+x", 0}, {2, "t^2+x", 0}, {2, "t^3+x^2", 1}, {2, "t^3-t+x^2", 1}, {2, "t^4+x", 1},
		{2, "t^5+x*t+1", 2}, {3, "t+x", 0}, {3, "t^2+x", 1}, {3, "t^3+x", 1}, {4, "t^2*(t+x)", 1},
	} {
		c := mxtCurve(t, tc.n, tc.g)
		if c.Genus() != tc.genus {
			t.Errorf("y^%d = %s: genus %d, want %d", tc.n, tc.g, c.Genus(), tc.genus)
		}
	}
}
