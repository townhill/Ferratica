package algebraic

import (
	"math/big"
	"testing"
	"time"
)

// Ferratica-p04f: findRationalConicPoint used to decide existence of a rational point on
// y^2 = a*x^2+b*x+c by a BOUNDED height search (x0 = p/q, q <= 24, |p| <= 48), a documented
// override (CLAUDE.md §7). These tests exercise the exact replacement: Legendre's theorem
// (Cremona-Rusin Lemma 2.1) decides existence, and their Algorithm I (Section 2.3) constructs a
// point whenever one exists -- both implemented in conic_legendre.go with exact big.Int
// arithmetic, no search, no height bound.

// verifyLegendreSolution checks x^2 - a*z^2 = b*y^2 exactly, with (x,y,z) nontrivial.
func verifyLegendreSolution(t *testing.T, a, b, x, y, z *big.Int) {
	t.Helper()
	if x.Sign() == 0 && y.Sign() == 0 && z.Sign() == 0 {
		t.Fatalf("trivial solution (0,0,0)")
	}
	lhs := new(big.Int).Sub(new(big.Int).Mul(x, x), new(big.Int).Mul(a, new(big.Int).Mul(z, z)))
	rhs := new(big.Int).Mul(b, new(big.Int).Mul(y, y))
	if lhs.Cmp(rhs) != 0 {
		t.Fatalf("a=%v b=%v: x^2-a*z^2 = %v != b*y^2 = %v (x=%v y=%v z=%v)", a, b, lhs, rhs, x, y, z)
	}
}

// verifyConicPoint checks y0^2 = a*x0^2+b*x0+c exactly.
func verifyConicPoint(t *testing.T, a, b, c, x0, y0 *big.Rat) {
	t.Helper()
	qx := new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Mul(a, new(big.Rat).Mul(x0, x0)), new(big.Rat).Mul(b, x0)), c)
	if qx.Cmp(new(big.Rat).Mul(y0, y0)) != 0 {
		t.Fatalf("a=%v b=%v c=%v: (%v,%v) is not on the conic (Q(x0)=%v, y0^2=%v)", a, b, c, x0, y0, qx, new(big.Rat).Mul(y0, y0))
	}
}

// Test 1: Cremona-Rusin's own worked example, Section 2.3.1: X^2 - a*Z^2 = b*Y^2 with
// a = -113922743, b = 29*10694706299664611221 = 310146482690273725409. Their solution is
// (x:y:z) = (320832774821087 : 21372 : -18438099853); ours need not match exactly (the
// projective point is unique up to scaling and sign, but the descent path need not reproduce
// their intermediate choices bit for bit), only be a verified nontrivial solution.
func TestSolveLegendreNormFormCremonaRusinWorkedExample(t *testing.T) {
	a := big.NewInt(-113922743)
	b, ok := new(big.Int).SetString("310146482690273725409", 10)
	if !ok {
		t.Fatalf("failed to parse b")
	}
	x, y, z, solved, err := solveLegendreNormForm(a, b)
	if err != nil {
		t.Fatalf("solveLegendreNormForm: %v", err)
	}
	if !solved {
		t.Fatalf("solveLegendreNormForm: reported unsolvable, but Cremona-Rusin's example is solvable")
	}
	t.Logf("(x:y:z) = (%v:%v:%v)", x, y, z)
	verifyLegendreSolution(t, a, b, x, y, z)
}

// Test 2: property test over all squarefree nonzero a, b in [-40,40]. legendreNormFormSolvable
// must agree with whether the descent finds a verified solution; when it reports unsolvable, a
// brute-force search over |x|,|y|,|z| <= 25 must find nothing (a hit would prove the decision
// wrong). The real check is the legendreNormFormSolvable/descent agreement plus verification;
// the brute force is only a sanity net on the "unsolvable" side.
func TestLegendreDecisionAgreesWithDescentOverSmallSquarefreePairs(t *testing.T) {
	isSquarefree := func(n *big.Int) bool {
		k, _, err := squarefreeKernelInt(n)
		return err == nil && k.CmpAbs(n) == 0
	}
	checked := 0
	for a := int64(-40); a <= 40; a++ {
		if a == 0 {
			continue
		}
		aBig := big.NewInt(a)
		if !isSquarefree(aBig) {
			continue
		}
		for b := int64(-40); b <= 40; b++ {
			if b == 0 {
				continue
			}
			bBig := big.NewInt(b)
			if !isSquarefree(bBig) {
				continue
			}
			checked++
			solvable, err := legendreNormFormSolvable(aBig, bBig)
			if err != nil {
				t.Fatalf("a=%d b=%d: legendreNormFormSolvable: %v", a, b, err)
			}
			x, y, z, ok, err := solveLegendreNormForm(aBig, bBig)
			if err != nil {
				t.Fatalf("a=%d b=%d: solveLegendreNormForm: %v", a, b, err)
			}
			if solvable != ok {
				t.Fatalf("a=%d b=%d: legendreNormFormSolvable=%v but descent ok=%v", a, b, solvable, ok)
			}
			if ok {
				verifyLegendreSolution(t, aBig, bBig, x, y, z)
				continue
			}
			// Sanity net: brute force must find nothing either, over the stated bound.
			for xx := int64(-25); xx <= 25; xx++ {
				for yy := int64(-25); yy <= 25; yy++ {
					for zz := int64(-25); zz <= 25; zz++ {
						if xx == 0 && yy == 0 && zz == 0 {
							continue
						}
						if xx*xx-a*zz*zz == b*yy*yy {
							t.Fatalf("a=%d b=%d: legendreNormFormSolvable/descent say unsolvable, but brute force found (x,y,z)=(%d,%d,%d)", a, b, xx, yy, zz)
						}
					}
				}
			}
		}
	}
	if checked == 0 {
		t.Fatalf("no squarefree (a,b) pairs were checked -- test is vacuous")
	}
	t.Logf("checked %d squarefree (a,b) pairs in [-40,40]^2", checked)
}

// Test 3: large-height points beyond the OLD bounded search (q <= 24, |p| <= 48). The examples
// below have minimal points with denominator or numerator past that bound (e.g. x = 51/4 -- q=4
// is within the old bound but the old search still needed the general descent to find it since
// none of the cheap shortcuts apply; 4841/79 and 459/64 have height well past q<=24).
func TestFindRationalConicPointBeyondOldSearchBound(t *testing.T) {
	cases := []struct {
		name    string
		a, b, c int64
	}{
		{"y^2=17x^2-2601", 17, 0, -2601}, // smallest point x = 51/4
		{"y^2=5x^2-2809", 5, 0, -2809},
		{"y^2=2x^2-2953", 2, 0, -2953}, // a point is x = 4841/79
		{"y^2=13x^2-2903", 13, 0, -2903},
		{"y^2=129x^2+11x-2576", 129, 11, -2576}, // a point is x = 459/64
		{"y^2=170x^2+9x-2074", 170, 9, -2074},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			a, b, c := big.NewRat(tc.a, 1), big.NewRat(tc.b, 1), big.NewRat(tc.c, 1)
			x0, y0, status := findRationalConicPoint(a, b, c)
			if status != conicPointFound {
				t.Fatalf("status=%v, want conicPointFound", status)
			}
			verifyConicPoint(t, a, b, c, x0, y0)

			e, _, _ := conicFixture(t, tc.c, tc.b, tc.a)
			p := parameterizeConicThroughPoint(e.ext, a, b, x0, y0)
			if !conicParameterizationIsBirational(p, a, b, c) {
				t.Fatalf("parameterization through (%v,%v) is not birational", x0, y0)
			}
		})
	}

	// For the first three, also run the full pullback end to end for two integrands built the
	// same way as the existing genus-0 completion tests.
	fullPullbackCases := []struct {
		name    string
		a, b, c int64
	}{
		{"y^2=17x^2-2601", 17, 0, -2601},
		{"y^2=5x^2-2809", 5, 0, -2809},
		{"y^2=2x^2-2953", 2, 0, -2953},
	}
	for _, tc := range fullPullbackCases {
		t.Run(tc.name+"/pullback", func(t *testing.T) {
			e, basis, D := conicFixture(t, tc.c, tc.b, tc.a)
			integrands := []struct {
				name  string
				build func(e conicElems) *AlgebraicFunction
			}{
				{"1/(y+x+1)", func(e conicElems) *AlgebraicFunction {
					return mustInv(t, e.y.Add(e.x).Add(e.cst(1)))
				}},
				{"y/(x+1)^2", func(e conicElems) *AlgebraicFunction {
					d := e.lin(1, 1)
					return e.y.Mul(mustInv(t, d.Mul(d)))
				}},
			}
			for _, ic := range integrands {
				t.Run(ic.name, func(t *testing.T) {
					f := ic.build(e)
					start := time.Now()
					res, ok := tryRationalConicPullback(f, basis, D, nil)
					elapsed := time.Since(start)
					if elapsed > 60*time.Second {
						t.Logf("WARNING: pullback for %s / %s took %v (>60s)", tc.name, ic.name, elapsed)
					}
					if !ok {
						t.Fatalf("tryRationalConicPullback failed after %v", elapsed)
					}
					if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
						t.Fatalf("verifyIntegrationResultExactly rejected the pullback result")
					}
				})
			}
		})
	}
}

// Test 4: the three point-free conics from TestGenusZeroConicWithoutRationalPointNeverClaimsNon
// Elementary return conicPointNone (Legendre proves no point), and a conic with a square leading
// coefficient and no other applicable shortcut returns Found via the step-4 point-at-infinity
// construction. TestFindRationalConicPointAndParameterization (existing) still passes -- checked
// separately by the general test run, not duplicated here.
func TestFindRationalConicPointDecidesPointFreeAndSquareLeadingCases(t *testing.T) {
	for _, q := range [][3]int64{{3, 0, -1}, {2, 0, -3}, {5, -1, -1}} {
		c, b, a := big.NewRat(q[0], 1), big.NewRat(q[1], 1), big.NewRat(q[2], 1)
		if _, _, status := findRationalConicPoint(a, b, c); status != conicPointNone {
			t.Fatalf("y^2 = %v+%vx+%vx^2: status=%v, want conicPointNone", c, b, a, status)
		}
	}

	// y^2 = 4x^2+x+3: a=4=2^2 is a rational square; disc = 1-48 = -47 is not a square, c=3 is
	// not a square, so this must be resolved by the step-4 point-at-infinity shortcut, not by
	// Legendre/descent.
	a, b, c := big.NewRat(4, 1), big.NewRat(1, 1), big.NewRat(3, 1)
	x0, y0, status := findRationalConicPoint(a, b, c)
	if status != conicPointFound {
		t.Fatalf("y^2=4x^2+x+3: status=%v, want conicPointFound", status)
	}
	verifyConicPoint(t, a, b, c, x0, y0)
}

// Test 5: decision cross-check against small brute force. For integer a in [-6,6]\{0}, b in
// [-3,3], c in [-12,12] with Q = a*x^2+b*x+c: if findRationalConicPoint reports conicPointNone, a
// brute-force search over x0 = p/q (|p| <= 60, 1 <= q <= 30) must find no square Q(x0); if it
// reports conicPointFound, the point must verify. conicPointUndecided anywhere in this small
// range would itself be a failure (factorization of small integers must never fail).
func TestFindRationalConicPointDecisionMatchesBruteForceOverSmallRange(t *testing.T) {
	checked := 0
	for a := int64(-6); a <= 6; a++ {
		if a == 0 {
			continue
		}
		for b := int64(-3); b <= 3; b++ {
			for c := int64(-12); c <= 12; c++ {
				aR, bR, cR := big.NewRat(a, 1), big.NewRat(b, 1), big.NewRat(c, 1)
				checked++
				x0, y0, status := findRationalConicPoint(aR, bR, cR)
				switch status {
				case conicPointFound:
					verifyConicPoint(t, aR, bR, cR, x0, y0)
				case conicPointNone:
					for p := int64(-60); p <= 60; p++ {
						for qq := int64(1); qq <= 30; qq++ {
							x := big.NewRat(p, qq)
							qx := new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Mul(aR, new(big.Rat).Mul(x, x)), new(big.Rat).Mul(bR, x)), cR)
							if s, sq := ratSquareRoot(qx); sq {
								t.Fatalf("a=%d b=%d c=%d: findRationalConicPoint says None but x=%v y=%v is a point", a, b, c, x, s)
							}
						}
					}
				case conicPointUndecided:
					t.Fatalf("a=%d b=%d c=%d: conicPointUndecided (factorization of small integers must not fail)", a, b, c)
				}
			}
		}
	}
	t.Logf("checked %d conics", checked)
}
