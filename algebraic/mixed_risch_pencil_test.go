package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// mrPencilTestPoly reads a polynomial in θ over Q(x) as a coefficient list.
func mrPencilTestPoly(t *testing.T, r *polynomial.RationalFunc) mxPoly {
	t.Helper()
	p, err := mxPolyFromRF(r, "theta")
	if err != nil {
		t.Fatalf("not a polynomial in theta: %v", err)
	}
	return p
}

// mrThetaGCD must return the monic gcd whichever path answers: the coprime specialization, the
// modular gcd or the Euclidean chain. The planted factor h is the gcd because u and v are coprime.
func TestMRThetaGCDReturnsThePlantedFactor(t *testing.T) {
	x, th, one := mrVar("x"), mrVar("theta"), mrRat(1, 1)
	u := th.Mul(th).Add(x)
	v := th.Mul(th).Mul(th).Sub(th.Mul(x)).Add(one)
	for _, tc := range []struct {
		name string
		h    *polynomial.RationalFunc
	}{
		{"coprime", one},
		{"linear", th.Sub(x)},
		{"denominator in x", th.Mul(th).Add(th.Div(x)).Add(x.Div(x.Add(one)))},
		{"repeated", th.Add(x).Mul(th.Add(x))},
	} {
		a, b := mrPencilTestPoly(t, u.Mul(tc.h)), mrPencilTestPoly(t, v.Mul(tc.h).Mul(x))
		want := mxMonic(mrPencilTestPoly(t, tc.h))
		for name, got := range map[string]mxPoly{"mrThetaGCD": mrThetaGCD(a, b, "x"), "mxGCD": mxGCD(a, b)} {
			if !mxIsZero(mxSub(got, want)) {
				t.Errorf("%s: %s = %v, want %v", tc.name, name, got, want)
			}
		}
	}
	a := mrPencilTestPoly(t, x.Mul(th).Add(one))
	if got := mrThetaGCD(nil, a, "x"); !mxIsZero(mxSub(got, mxMonic(a))) {
		t.Errorf("gcd(0, a) = %v, want the monic multiple of a", got)
	}
}

// The pencil a(θ, z) = (θ−x)(z−2) + (θ+x)·θ·(z−3)·c vanishes at θ = −x for z = 2 only and at θ = x
// for z = 3 only; at θ = x+1 its root in z moves with x. The specialized resultant may add
// candidates, but the support must be exactly these two roots.
func TestMRPencilRootsKeepsExactlyTheConstantRoots(t *testing.T) {
	x, th, one := mrVar("x"), mrVar("theta"), mrRat(1, 1)
	l, r := th.Sub(x), th.Add(x).Mul(th)
	// a = z·(l+r) − (2l + 3r)
	a := []mxPoly{
		mrPencilTestPoly(t, l.Mul(mrRat(-2, 1)).Sub(r.Mul(mrRat(3, 1)))),
		mrPencilTestPoly(t, l.Add(r)),
	}
	T := mrAsPolynomial(mrPencilTestPoly(t, th.Sub(x).Mul(th.Add(x)).Mul(th.Sub(x).Sub(one))), "theta")
	support, ok := mrPencilRoots(a, T, "theta", "x")
	if !ok {
		t.Fatal("declined")
	}
	want := map[string]*polynomial.RationalFunc{"2": th.Add(x), "3": th.Sub(x)}
	if len(support) != len(want) {
		t.Fatalf("support %v, want the roots 2 and 3", support)
	}
	for root, piece := range support {
		w := want[root.RatString()]
		if w == nil || !mxIsZero(mxSub(mxMonic(piece), mrPencilTestPoly(t, w))) {
			t.Errorf("root %s has support %v, want %v", root.RatString(), piece, w)
		}
	}
}

// A sample point at which a coefficient has a pole, or a θ-degree drops, must be skipped: there
// the specialized resultant is not the value of R. Here only the last sample point is good.
func TestMRPencilRootCandidatesSkipsBadSamplePoints(t *testing.T) {
	x, th, z := mrVar("x"), mrVar("theta"), mrVar(mixedResultantZVar)
	bad := mrRat(1, 1)
	last := len(mrPencilRootSamples) - 1
	for _, x0 := range mrPencilRootSamples[:last] {
		bad = bad.Mul(x.Sub(polynomial.NewRationalConst(x0)))
	}
	T, ok := rationalFuncAsPolyInVar(th.Sub(x), "theta")
	if !ok {
		t.Fatal("setup")
	}
	// At θ = x both norms are a nonzero multiple of z − 4.
	for name, scale := range map[string]*polynomial.RationalFunc{"degree drop": bad, "pole": mrRat(1, 1).Div(bad)} {
		norm, ok := rationalFuncAsPolyInVar(th.Mul(z.Sub(mrRat(4, 1))).Mul(scale), "theta")
		if !ok {
			t.Fatal("setup")
		}
		R, ok := mrPencilRootCandidates(norm, T, "x")
		if !ok {
			t.Fatalf("%s: declined with one good sample point", name)
		}
		roots, complete := rationalRootsCertified(R, "x", false)
		if !complete || len(roots) != 1 || roots[0].Cmp(big.NewRat(4, 1)) != 0 {
			t.Errorf("%s: candidates %v (complete %v), want 4", name, roots, complete)
		}
	}
	// T = (B·θ − 1)(θ − x) loses θ-degree wherever B vanishes, while a = (B·θ − 1) + (z − 4)θ² keeps
	// its own. At z = 4 the common factor is B·θ − 1, whose root is at infinity at those points, so
	// their resultant −1 + (z − 4)x₀² is nonzero but does not have the root 4.
	h := bad.Mul(th).Sub(mrRat(1, 1))
	dropT, okT := rationalFuncAsPolyInVar(h.Mul(th.Sub(x)), "theta")
	pencil, okA := rationalFuncAsPolyInVar(h.Add(z.Sub(mrRat(4, 1)).Mul(th).Mul(th)), "theta")
	if !okT || !okA {
		t.Fatal("setup")
	}
	R, ok := mrPencilRootCandidates(pencil, dropT, "x")
	if !ok {
		t.Fatal("degree drop in T: declined with one good sample point")
	}
	roots, _ := rationalRootsCertified(R, "x", false)
	has4 := false
	for _, r := range roots {
		has4 = has4 || r.Cmp(big.NewRat(4, 1)) == 0
	}
	if !has4 {
		t.Errorf("degree drop in T: the constant root 4 is not among the candidates %v", roots)
	}
	// With every sample point bad the answer is a decline.
	allBad := bad.Mul(x.Sub(polynomial.NewRationalConst(mrPencilRootSamples[last])))
	norm, _ := rationalFuncAsPolyInVar(th.Mul(z.Sub(mrRat(4, 1))).Mul(allBad), "theta")
	if R, ok := mrPencilRootCandidates(norm, T, "x"); ok {
		t.Errorf("every sample point is bad, got candidates %v", R)
	}
}

// normalPoleOrders over Q(x)(s)(θ), s a second monomial: p_m = q_0 - m*dt with q_0 = 3*dt + (θ-x)*w. At
// θ = x it vanishes for m = 3 only. At θ = -s, m = 3 - (x+s)*w/dt is not constant. The same with 5/2, -2 and
// two poles; a non-integer or negative value is no pole order.
func TestNormalPoleOrdersFindsEveryConstantOrder(t *testing.T) {
	field := polynomial.NewDifferentialField("x")
	if err := field.AddLogExtension(mrVar("x"), "s"); err != nil {
		t.Fatal(err)
	}
	cv := &mrCurve{x: "x", theta: "theta", baseField: field}
	x, s, th := mrVar("x"), mrVar("s"), mrVar("theta")
	first, second := th.Sub(x), th.Add(s)
	dt := th.Add(x.Mul(s)).Add(mrRat(7, 1))
	poly := func(r *polynomial.RationalFunc) mxPoly { return mrPencilTestPoly(t, r) }
	for _, tc := range []struct {
		name string
		q0   *polynomial.RationalFunc
		want []int64
	}{
		{"one order", dt.Mul(mrRat(3, 1)).Add(first), []int64{3}},
		{"an order at each pole", dt.Mul(mrRat(3, 1)).Mul(second).Add(dt.Mul(mrRat(5, 1)).Mul(first)), nil},
		{"the same order twice", dt.Mul(mrRat(4, 1)).Add(first.Mul(second)), []int64{4}},
		{"5/2", dt.Mul(mrRat(5, 2)).Add(first), nil},
		{"negative", dt.Mul(mrRat(-2, 1)).Add(first), nil},
		{"none", x.Mul(s), nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := cv.normalPoleOrders([]mxPoly{poly(tc.q0), mxOne()}, poly(dt), poly(first.Mul(second)))
			if !ok {
				t.Fatal("declined")
			}
			for _, m := range tc.want {
				found := false
				for _, g := range got {
					found = found || g == m
				}
				if !found {
					t.Errorf("orders %v, want %v among them", got, tc.want)
				}
			}
			if len(got) != len(tc.want) {
				t.Errorf("orders %v, want %v", got, tc.want)
			}
		})
	}
}

// Coefficients with poles: points at which one of them is undefined, or lc(T) vanishes, are skipped.
func TestNormalPoleOrdersSkipsBadPoints(t *testing.T) {
	cv := &mrCurve{x: "x", theta: "theta", baseField: polynomial.NewDifferentialField("x")}
	x, th, one := mrVar("x"), mrVar("theta"), mrRat(1, 1)
	bad := one
	for n := int64(2); n < 12; n++ {
		bad = bad.Mul(x.Sub(mrRat(n, 1)))
	}
	dt := one.Div(bad)
	q0 := dt.Mul(mrRat(6, 1)).Add(th.Sub(x))
	got, ok := cv.normalPoleOrders([]mxPoly{mrPencilTestPoly(t, q0), mxOne()}, mrPencilTestPoly(t, dt), mrPencilTestPoly(t, bad.Mul(th.Sub(x))))
	if !ok || len(got) != 1 || got[0] != 6 {
		t.Errorf("orders %v (ok %v), want 6", got, ok)
	}
}
