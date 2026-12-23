package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func mxtExpectNotPrincipal(t *testing.T, c *MixedRadicalCurve, D []MixedPlaceGroup) {
	t.Helper()
	res, err := c.DecidePrincipal(D)
	if err != nil {
		t.Fatalf("DecidePrincipal: %v", err)
	}
	if res.Status != MixedNotPrincipal {
		t.Fatalf("status %v (%s), want not principal", res.Status, res.Reason)
	}
}

func mxtExpectOrder(t *testing.T, c *MixedRadicalCurve, D []MixedPlaceGroup, order int, want *AlgebraicFunction) *MixedTorsionResult {
	t.Helper()
	res, err := c.DecideTorsion(D)
	if err != nil {
		t.Fatalf("DecideTorsion: %v", err)
	}
	if res.Status != MixedTorsionFinite || res.Order != order || res.Generator == nil {
		t.Fatalf("DecideTorsion = %v order %d (%s), want order %d", res.Status, res.Order, res.Reason, order)
	}
	nD := mxtScale(D, order)
	if ok, why, err := c.VerifyPrincipalGenerator(nD, res.Generator); err != nil || !ok {
		t.Fatalf("generator of %d·D fails verification: %s %v", order, why, err)
	}
	if want != nil {
		if ok, why, err := c.VerifyPrincipalGenerator(nD, want); err != nil || !ok {
			t.Fatalf("oracle generator of %d·D fails verification: %s %v", order, why, err)
		}
		mxtAssertProportional(t, c, res.Generator, want)
	}
	return res
}

// y^2 = θ^3 + h(θ)^2 with h linear: the line y = h(θ) meets the curve only at θ = 0 (θ^3 = 0),
// so (0, h(0)) is a flex, of order 3, and div(y − h) = 3·(0, h(0)) − 3·∞.
func TestMixedTorsionEllipticOrderThree(t *testing.T) {
	for _, tc := range []struct{ g, h0, h1 string }{
		{"t^3+x^2", "x", "0"},
		{"t^3+(2*t+x)^2", "x", "2"},
		{"t^3+(t-3*x)^2", "-3*x", "1"},
	} {
		t.Run(tc.g, func(t *testing.T) {
			c := mxtCurve(t, 2, tc.g)
			if c.Genus() != 1 {
				t.Fatalf("genus %d, want 1", c.Genus())
			}
			// The place (0, h0): factor y − h0 over θ.
			D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-("+tc.h0+")", "1"), 1), mxtInfinity(nil, -1)}
			mxtExpectNotPrincipal(t, c, D)
			mxtExpectNotPrincipal(t, c, mxtScale(D, 2))
			line := mxtElem(t, c, "-("+tc.h0+")-("+tc.h1+")*t", "1")
			res := mxtExpectOrder(t, c, D, 3, line)
			if res.Primes[0] < 5 || res.Primes[1] <= res.Primes[0] || res.ReducedOrders[0] == 0 {
				t.Fatalf("missing two-prime certificate: %+v", res)
			}
			// The tangent line is not a generator of D itself.
			mxtExpectRefuted(t, c, D, line)
			// 2·D has order 3 as well, with generator line^2.
			mxtExpectOrder(t, c, mxtScale(D, 2), 3, line.Mul(line))
		})
	}
}

// (0, 0) on y^2 = θ^3 + xθ is a 2-torsion point (a ramified place): div(θ) = 2·(0,0) − 2·∞.
func TestMixedTorsionEllipticTwoTorsionRamifiedPlace(t *testing.T) {
	c := mxtCurve(t, 2, "t^3+x*t")
	D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtInfinity(nil, -1)}
	mxtExpectNotPrincipal(t, c, D)
	mxtExpectOrder(t, c, D, 2, mxtElem(t, c, "t"))
}

// Points of infinite order: (0, x) on y^2 = θ^3 − θ + x^2 (at x = 1, 2P = (1/4, −7/8) is not
// integral, so P is not torsion by Nagell-Lutz) and (0, 1) on y^2 = θ^3 + xθ + 1 (at x = 2,
// 4P has X = −7/16).
func TestMixedTorsionEllipticInfiniteOrder(t *testing.T) {
	for _, tc := range []struct{ g, y0 string }{
		{"t^3-t+x^2", "x"},
		{"t^3+x*t+1", "1"},
		{"t^3-t+x^2", "-x"},
	} {
		t.Run(tc.g+" at y="+tc.y0, func(t *testing.T) {
			c := mxtCurve(t, 2, tc.g)
			D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-("+tc.y0+")", "1"), 1), mxtInfinity(nil, -1)}
			mxtExpectNotPrincipal(t, c, D)
			res, err := c.DecideTorsion(D)
			if err != nil {
				t.Fatalf("DecideTorsion: %v", err)
			}
			if res.Status != MixedTorsionInfinite {
				t.Fatalf("DecideTorsion = %v (%s), want infinite order", res.Status, res.Reason)
			}
			if len(res.Specialization) == 0 || res.Primes[0] == 0 {
				t.Fatalf("infinite-order verdict without its certificate: %+v", res)
			}
			t.Logf("certificate: specialization %v, orders %v modulo %v: %s",
				res.Specialization, res.ReducedOrders, res.Primes, res.Reason)
		})
	}
}

// A degree-2 place on y^2 = θ^3 + x^2: the line y = θ + x meets the curve at (0, x) and at the
// place p over θ^2 − θ − 2x where y = θ + x. So p − 2∞ ~ −((0, x) − ∞), of order 3. The
// elliptic route declines (p has degree 2 and is not a whole fiber); good reduction bounds the order.
func TestMixedTorsionDegreeTwoPlace(t *testing.T) {
	c := mxtCurve(t, 2, "t^3+x^2")
	D := []MixedPlaceGroup{mxtFinite(t, "t^2-t-2*x", mxtY(t, "-t-x", "1"), 1), mxtInfinity(nil, -2)}
	mxtExpectNotPrincipal(t, c, D)
	line := mxtElem(t, c, "-t-x", "1")
	want := line.Mul(line).Mul(line).Mul(mxtInv(t, mxtElem(t, c, "-x", "1")))
	mxtExpectOrder(t, c, D, 3, want)
}

// Genus 2: div(y − x) = 5·(0, x) − 5·∞ on y^2 = θ^5 + x^2, and no smaller multiple is principal.
func TestMixedTorsionGenusTwo(t *testing.T) {
	c := mxtCurve(t, 2, "t^5+x^2")
	if c.Genus() != 2 {
		t.Fatalf("genus %d, want 2", c.Genus())
	}
	D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
	mxtExpectOrder(t, c, D, 5, mxtElem(t, c, "-x", "1"))

	resolved, err := c.resolveDivisor(D)
	if err != nil {
		t.Fatalf("resolve: %v", err)
	}
	for k := 2; k < 5; k++ {
		res, err := c.decidePrincipalResolved(resolved.scaled(k))
		if err != nil || res.Status != MixedNotPrincipal {
			t.Fatalf("unexpected multiple %d: %+v (%v)", k, res, err)
		}
	}
}

// Whole fibers on y^2 = θ^3 + x: over θ = 0 and θ = 1 the fibers are single places of degree 2
// (x and 1 + x are not squares in Q(x)), and their difference is div(θ/(θ − 1)).
func TestMixedTorsionGenusOneWholeFibers(t *testing.T) {
	c := mxtCurve(t, 2, "t^3+x")
	D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtFinite(t, "t-1", nil, -1)}
	mxtExpectOrder(t, c, D, 1, mxtElem(t, c, "t/(t-1)"))
}

func TestMixedTorsionTwoPrimeCandidate(t *testing.T) {
	for _, tc := range []struct {
		oP, p, oQ, q int64
		N            int64
		ok           bool
	}{
		{3, 5, 3, 7, 3, true},
		{1, 5, 5, 7, 5, true},   // an order-5 point reduces to O modulo 5
		{6, 5, 13, 7, 0, false}, // Silverman Example VII.3.3.2's group orders, read as point orders
		{24, 11, 39, 13, 0, false},
		{2, 5, 10, 7, 10, true},
		{10, 5, 2, 7, 0, false}, // the p-part may only grow modulo p
		{4, 5, 4, 5, 0, false},  // the same prime twice is no certificate
	} {
		N, ok := mxTwoPrimeCandidate(tc.oP, tc.p, tc.oQ, tc.q)
		if ok != tc.ok || (ok && N != tc.N) {
			t.Errorf("mxTwoPrimeCandidate(%d, %d, %d, %d) = %d, %v; want %d, %v",
				tc.oP, tc.p, tc.oQ, tc.q, N, ok, tc.N, tc.ok)
		}
	}
}

// The fraction-free inverse must satisfy u·(1/u) = 1 and agree with the independent inverse of
// AlgebraicFunction.Inv (extension.go).
func TestMixedElementInverseAgreesWithExtensionInverse(t *testing.T) {
	for _, tc := range []struct {
		n      int
		g      string
		coeffs []string
	}{
		{2, "t+x^2", []string{"-t", "1"}},
		{2, "t^3+x^2", []string{"(t-1)/(t+x)", "1/t"}},
		{3, "t+x", []string{"1", "t", "x/(t-2)"}},
		{3, "t^2+x", []string{"t^2-x", "0", "1"}},
		{4, "t^3+x", []string{"x", "0", "t", "1"}},
	} {
		t.Run(tc.g, func(t *testing.T) {
			c := mxtCurve(t, tc.n, tc.g)
			u := mxtElem(t, c, tc.coeffs...)
			e := mustMxElem(t, c, u)
			if _, ok := c.F.fractionFreeSolve(c.inverseSystem(e), c.n); !ok {
				t.Fatalf("the fraction-free elimination did not complete")
			}
			w, err := c.elemInverse(e)
			if err != nil {
				t.Fatalf("elemInverse: %v", err)
			}
			if !c.elemIsOne(c.elemMul(e, w)) {
				t.Fatalf("u·(1/u) != 1")
			}
			other := mustMxElem(t, c, mxtInv(t, u))
			for i := 0; i < c.n; i++ {
				lhs := mxMul(mxYAt(mxYPoly(w.A), i), other.den)
				rhs := mxMul(mxYAt(mxYPoly(other.A), i), w.den)
				if !mxEqual(lhs, rhs) {
					t.Fatalf("inverses disagree in the coefficient of y^%d", i)
				}
			}
		})
	}
}

func TestMixedTorsionPartialFibreDegree(t *testing.T) {
	c := mxtCurve(t, 4, "t^2*(t+x)")
	D := []MixedPlaceGroup{mxtFinite(t, "t", nil, 1), mxtInfinity(nil, -1)}
	if _, err := c.DecideTorsion(D); !errors.Is(err, ErrMixedDivisorNonzeroDegree) {
		t.Fatalf("error %v, want ErrMixedDivisorNonzeroDegree", err)
	}
}

func TestMixedJacobianBound(t *testing.T) {
	// Both residue characteristics can contribute powers missing from the gcd.
	for _, tc := range []struct{ hp, hq, want int64 }{{50, 54, 1350}, {220, 3036, 660}, {624, 17576, 104}, {6562, 390626, 34}} {
		a, b := big.NewInt(tc.hp), big.NewInt(tc.hq)
		for _, got := range []*big.Int{mixedJacobianBound(a, b, 3, 5), mixedJacobianBound(b, a, 5, 3)} {
			if got.Cmp(big.NewInt(tc.want)) != 0 {
				t.Errorf("orders %d and %d: got %v, want %d", tc.hp, tc.hq, got, tc.want)
			}
		}
	}
}

func TestMixedTorsionJacobianOrder(t *testing.T) {
	D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
	for _, n := range []int{13, 17} {
		c := mxtCurve(t, 2, fmt.Sprintf("t^%d+x^2", n))
		res := mxtExpectOrder(t, c, D, n, mxtElem(t, c, "-x", "1"))
		if res.Primes[0] == res.Primes[1] {
			t.Fatal("missing distinct primes")
		}
		o := mlcIntegrate(t, fmt.Sprintf("(1/log(x)-2/%d)/sqrt(x^2+log(x)^%d)", n, n))
		if o.Semantics != polynomial.IntegrationSemanticProvedElementary || o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField {
			t.Fatalf("order %d: %v, %s", n, o.Semantics, o.Formatted)
		}
	}
	c := mxtCurve(t, 2, "t^5-t+x^2")
	res, err := c.DecideTorsion(D)
	if err != nil || res.Status != MixedTorsionInfinite || res.Primes[0] == res.Primes[1] {
		t.Fatalf("non-torsion: %+v %v", res, err)
	}
}

func TestMixedTorsionHigherRadicals(t *testing.T) {
	// At the origin y−x cuts out d times one point and its only pole
	// is the totally ramified infinity. Here d is prime.
	for _, tc := range []struct{ n, d int }{{3, 5}, {4, 3}, {5, 3}} {
		c := mxtCurve(t, tc.n, fmt.Sprintf("t^%d+x^%d", tc.d, tc.n))
		D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
		res := mxtExpectOrder(t, c, D, tc.d, mxtElem(t, c, "-x", "1"))
		if res.Primes[0] == res.Primes[1] {
			t.Fatalf("expected two good reductions for n=%d", tc.n)
		}
	}
}

func TestMixedJacobianSplitInfinity(t *testing.T) {
	// Smooth plane cubics. Count infinity independently by enumerating
	// [1:y:0], including the nonsplit leading coefficient case.
	for _, lc := range []int64{1, 2, 3} {
		c := mxtCurve(t, 3, fmt.Sprintf("%d*t^3+1", lc))
		th := polynomial.NewPolyVar("t")
		rad := th.Mul(th).Mul(th).Mul(polynomial.NewPolyConst(big.NewRat(lc, 1))).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
		for _, p := range []int64{5, 7, 13} {
			got, ok := c.jacobianOrderModP(rad, p)
			want := countDthRootsModP(lc, 3, p)
			for x := int64(0); x < p; x++ {
				want += countDthRootsModP(lc*x*x*x+1, 3, p)
			}
			if !ok || got.Cmp(big.NewInt(want)) != 0 {
				t.Errorf("lc=%d p=%d: got %v want %d", lc, p, got, want)
			}
		}
	}
}

func TestMixedTorsionFibreAnnihilator(t *testing.T) {
	// These genera exceed the point counter's range at the second prime.
	for _, tc := range []struct{ n, d int }{{2, 23}, {3, 13}} {
		c := mxtCurve(t, tc.n, fmt.Sprintf("t^%d+x^%d", tc.d, tc.n))
		D := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
		res := mxtExpectOrder(t, c, D, tc.d, mxtElem(t, c, "-x", "1"))
		if !strings.Contains(res.Reason, "y−b") {
			t.Fatalf("unexpected route %s", res.Reason)
		}
	}
	c := mxtCurve(t, 2, "(t-1)^9+x^2")
	D := []MixedPlaceGroup{mxtFinite(t, "t-1", mxtY(t, "-x", "1"), 3), mxtInfinity(nil, -3)}
	div, err := c.resolveDivisor(D)
	if err != nil {
		t.Fatal(err)
	}
	res, ok, err := c.fibreTorsion(div)
	if err != nil || !ok || res.Order != 3 {
		t.Fatalf("translated support with order a proper divisor: %+v %v", res, err)
	}
}

func TestMixedNormalizedTorsion(t *testing.T) {
	// Repeated factors give singular plane models. The affine point
	// count alone would miss the two normalized branches over t=0.
	c := mxtCurve(t, 4, "t^2*(t+x^2)")
	group := []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
	d, err := c.resolveDivisor(group)
	if err != nil {
		t.Fatal(err)
	}
	got, err := c.normalizedTorsion(d)
	if err != nil || got.Status != MixedTorsionFinite || got.Order != 2 || got.Generator == nil {
		t.Fatalf("repeated branch: %+v %v", got, err)
	}
	mxtExpectOrder(t, c, group, 2, mxtElem(t, c, "-x", "0", "1/t"))
	// A degree-zero class of infinite order on a singular plane model.
	c = mxtCurve(t, 3, "(t+1)^2*(t^2+t+x^3)")
	group = []MixedPlaceGroup{mxtFinite(t, "t", mxtY(t, "-x", "1"), 1), mxtInfinity(nil, -1)}
	got, err = c.DecideTorsion(group)
	if err != nil || got.Status != MixedTorsionInfinite || got.Primes[0] == got.Primes[1] {
		t.Fatalf("genus two: %+v %v", got, err)
	}
	// A collision at x=1 cannot be used for a two-prime certificate.
	c = mxtCurve(t, 3, "(t+1)^2*(t+x)")
	if model := c.goodModel(); model == nil || model.point["x"].Cmp(big.NewRat(1, 1)) == 0 {
		t.Fatal("used singular specialization")
	}
}

func TestMixedClosedPointCounts(t *testing.T) {
	for _, tc := range []struct {
		n int
		g string
	}{{2, "t^5-t+1"}, {3, "t^3+t+1"}, {3, "t^4-t+2"}, {4, "t^3+t+1"}} {
		c := mxtCurve(t, tc.n, tc.g)
		model := c.goodModel()
		if model == nil {
			t.Fatal(tc.g)
		}
		checked := 0
		for _, p := range []int64{5, 7, 11} {
			image, ok := model.reduction(p)
			if !ok {
				continue
			}
			got, ok := c.normalizedOrder(image)
			reference, valid := c.jacobianOrderModP(mxToRF(c.g, "t").Num, p)
			if !ok || !valid || got.Cmp(reference) != 0 {
				t.Fatalf("n=%d p=%d %s: got %v, reference %v", tc.n, p, tc.g, got, reference)
			}
			checked++
		}
		if checked == 0 {
			t.Fatal("no good reduction")
		}
	}
}
