package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sync"
	"testing"
)

// Regression tests for Ferratica-qb3t: SplitField.RootsOfPolynomialInField reported
// polynomials as NOT splitting when they do.
//
// ROOT CAUSE. factorOverTowerWithShift factors f(x - s*theta) for s = 0, 1, ... until the tower
// norm is squarefree, with theta the plain SUM of the level generators. Over the splitting field
// of z^3 - m, presented as the tower a^3 = m, b^2 + a*b + a^2 = 0 (Q(zeta_3, cbrt(m)), dim 6), the
// sum a + b is not a primitive element: b = w*a or w^2*a, so a + b = -w^2*a or -w*a and the six
// embeddings take only three values. For f in Q[x] the norm prod_sigma f(x - s*sigma(theta)) then
// repeats every factor, for EVERY s, so no shift can ever make it squarefree; and scaling theta by
// s cannot change primitivity. The fix (primitiveShiftCoeffs, tower_gcd.go) certifies a primitive
// theta = a_1 + k*a_2 + k^2*a_3 + ... by the squarefreeness of its characteristic polynomial
// (Lang, Algebra, V Thm 4.6, pp.243-244, and VI Prop 5.6, p.288).
//
// THE ORACLE. The certificate is a tower-norm computation, so it is checked against something
// that shares no code with it: the towers used here have closed-form embeddings, so
// "theta is primitive" is decided independently by counting the distinct values of sigma(theta)
// over all embeddings sigma, numerically.

// primShiftRF is the rational function consisting of the single variable v.
func primShiftRF(v string) *RationalFunc {
	return NewRationalFunc(NewPolyVar(v), NewPolyConst(big.NewRat(1, 1)))
}

// primShiftField wraps an already-built tower as a SplitField, the way buildSplitFieldInto does.
func primShiftField(ext *NestedAlgebraicExtension) *SplitField {
	vars := make([]string, len(ext.Levels))
	degs := make([]int, len(ext.Levels))
	for i, lv := range ext.Levels {
		vars[i] = lv.Var
		degs[i] = lv.Degree
	}
	monos := enumerateTowerMonomials(degs)
	return &SplitField{Vars: vars, Degs: degs, Dim: len(monos), Monos: monos, ext: ext}
}

// primShiftCubicExt is the tower a^3 = m, b^2 + a*b + a^2 = 0 (the shape the builder produces for
// z^3 - m: it is Q(zeta_3, cbrt(m)) with b = w*a).
func primShiftCubicExt(m *big.Rat) *NestedAlgebraicExtension {
	ext := NewNestedAlgebraicExtension()
	ext.AllowShiftedFactorization = true
	one := NewRationalOne()
	ext.AddLevel("a", NewPolyOverFieldMonomial("a", one, 3).
		Add(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Neg(m)))))
	a := primShiftRF("a")
	ext.AddLevel("b", NewPolyOverFieldMonomial("b", one, 2).
		Add(NewPolyOverFieldMonomial("b", a, 1)).
		Add(NewPolyOverFieldConst(a.Mul(a))))
	return ext
}

// primShiftQuarticExt is the tower a^4 = 2, b^2 + a^2 = 0: Q(2^(1/4), i) with b = i*a, dimension 8.
func primShiftQuarticExt() *NestedAlgebraicExtension {
	ext := NewNestedAlgebraicExtension()
	ext.AllowShiftedFactorization = true
	one := NewRationalOne()
	ext.AddLevel("a", NewPolyOverFieldMonomial("a", one, 4).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))))
	a := primShiftRF("a")
	ext.AddLevel("b", NewPolyOverFieldMonomial("b", one, 2).
		Add(NewPolyOverFieldConst(a.Mul(a))))
	return ext
}

// primShiftBiquadraticExt is the tower a^2 = 2, b^2 = 3: Q(sqrt2, sqrt3), dimension 4.
func primShiftBiquadraticExt() *NestedAlgebraicExtension {
	ext := NewNestedAlgebraicExtension()
	ext.AllowShiftedFactorization = true
	one := NewRationalOne()
	ext.AddLevel("a", NewPolyOverFieldMonomial("a", one, 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))))
	ext.AddLevel("b", NewPolyOverFieldMonomial("b", one, 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1)))))
	return ext
}

// primShiftCubicThetas are the values of a + k*b at the 6 embeddings of a^3 = m,
// b^2 + a*b + a^2 = 0: a -> cbrt(m)*w^j, b -> a*w^(+-1), w = exp(2*pi*i/3).
func primShiftCubicThetas(m float64, k float64) []complex128 {
	w := cmplx.Exp(complex(0, 2*math.Pi/3))
	var out []complex128
	aj := complex(math.Cbrt(m), 0)
	for j := 0; j < 3; j++ {
		for _, bw := range []complex128{w, w * w} {
			out = append(out, aj+complex(k, 0)*aj*bw)
		}
		aj *= w
	}
	return out
}

// primShiftQuarticThetas are the values of a + k*b at the 8 embeddings of a^4 = 2, b^2 = -a^2:
// a -> 2^(1/4)*i^j, b -> +-i*a.
func primShiftQuarticThetas(k float64) []complex128 {
	var out []complex128
	aj := complex(math.Pow(2, 0.25), 0)
	for j := 0; j < 4; j++ {
		for _, bi := range []complex128{1i, -1i} {
			out = append(out, aj+complex(k, 0)*aj*bi)
		}
		aj *= 1i
	}
	return out
}

// primShiftBiquadraticThetas are the values of a + k*b at the 4 embeddings a -> +-sqrt2, b -> +-sqrt3.
func primShiftBiquadraticThetas(k float64) []complex128 {
	var out []complex128
	for _, sa := range []float64{1, -1} {
		for _, sb := range []float64{1, -1} {
			out = append(out, complex(sa*math.Sqrt2+k*sb*math.Sqrt(3), 0))
		}
	}
	return out
}

// primShiftDistinct counts the distinct values in vals (greedy, tolerance 1e-9).
func primShiftDistinct(vals []complex128) int {
	var reps []complex128
	for _, v := range vals {
		seen := false
		for _, r := range reps {
			if cmplx.Abs(v-r) < 1e-9 {
				seen = true
				break
			}
		}
		if !seen {
			reps = append(reps, v)
		}
	}
	return len(reps)
}

// primShiftTowers are the towers whose shift theta the tests certify, each with its numeric oracle.
var primShiftTowers = []struct {
	name   string
	build  func() *NestedAlgebraicExtension
	thetas func(k float64) []complex128
	dim    int
}{
	{"cubic a^3=2", func() *NestedAlgebraicExtension { return primShiftCubicExt(big.NewRat(2, 1)) },
		func(k float64) []complex128 { return primShiftCubicThetas(2, k) }, 6},
	{"cubic a^3=3", func() *NestedAlgebraicExtension { return primShiftCubicExt(big.NewRat(3, 1)) },
		func(k float64) []complex128 { return primShiftCubicThetas(3, k) }, 6},
	{"cubic a^3=5/7", func() *NestedAlgebraicExtension { return primShiftCubicExt(big.NewRat(5, 7)) },
		func(k float64) []complex128 { return primShiftCubicThetas(5.0/7.0, k) }, 6},
	{"cubic a^3=2/27", func() *NestedAlgebraicExtension { return primShiftCubicExt(big.NewRat(2, 27)) },
		func(k float64) []complex128 { return primShiftCubicThetas(2.0/27.0, k) }, 6},
	{"quartic a^4=2,b^2=-a^2", primShiftQuarticExt, primShiftQuarticThetas, 8},
	{"biquadratic sqrt2,sqrt3", primShiftBiquadraticExt, primShiftBiquadraticThetas, 4},
}

// TestPrimitiveShiftCertificateMatchesEmbeddings is the direct unit test of the certification: for
// every tower and every k = 1..6, "the characteristic polynomial of a + k*b + ... is squarefree of
// full degree" must agree with the independent count "the embeddings give N distinct values of theta".
// It checks both directions (certified => primitive: soundness; rejected => not primitive: the
// search does not skip a good k), and that the k the search chose is the first primitive one.
func TestPrimitiveShiftCertificateMatchesEmbeddings(t *testing.T) {
	for _, tc := range primShiftTowers {
		t.Run(tc.name, func(t *testing.T) {
			ext := tc.build()
			n := len(ext.Levels)
			if ext.TotalDegree() != tc.dim {
				t.Fatalf("tower dimension %d, want %d", ext.TotalDegree(), tc.dim)
			}
			firstNumeric := 0
			for k := 1; k <= 6; k++ {
				certified, chi, err := ext.isCertifiedPrimitive(towerPrimitiveCoeffsForK(n, k))
				if err != nil || chi == nil {
					t.Fatalf("k=%d: characteristic polynomial failed: %v", k, err)
				}
				if chi.Degree() != tc.dim {
					t.Fatalf("k=%d: characteristic polynomial has degree %d, want %d", k, chi.Degree(), tc.dim)
				}
				numeric := primShiftDistinct(tc.thetas(float64(k))) == tc.dim
				if certified != numeric {
					t.Errorf("k=%d: certificate says primitive=%v but the embeddings give %d distinct values of %d",
						k, certified, primShiftDistinct(tc.thetas(float64(k))), tc.dim)
				}
				if numeric && firstNumeric == 0 {
					firstNumeric = k
				}
			}
			if firstNumeric == 0 {
				t.Fatal("no k in 1..6 is primitive by the numeric oracle; tower table is wrong")
			}
			_, k := ext.primitiveShiftCoeffs()
			if k != firstNumeric {
				t.Errorf("search chose k=%d, but the first primitive k by the numeric oracle is %d", k, firstNumeric)
			}
			t.Logf("%s: chosen k=%d (plain sum k=1 primitive: %v)", tc.name, k, firstNumeric == 1)
		})
	}
}

// TestPrimitiveShiftPlainSumRejectedOnBeadTower pins the defect itself on the bead's tower, built
// by the real builder: k = 1 (the old plain sum a + b) is NOT primitive, the characteristic
// polynomial is a perfect square, and the search moves on to k > 1.
func TestPrimitiveShiftPlainSumRejectedOnBeadTower(t *testing.T) {
	f, err := parseStandalonePoly("z^3-2/27", "z")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, err := BuildSplitFieldComplete(f, "z", 4096)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitFieldComplete: ok=%v err=%v", ok, err)
	}
	// The presentation the bead describes: a^3 = 2/27, b^2 + a*b + a^2 = 0.
	if len(sf.Vars) != 2 || sf.Degs[0] != 3 || sf.Degs[1] != 2 || sf.Dim != 6 {
		t.Fatalf("unexpected tower shape vars=%v degs=%v dim=%d", sf.Vars, sf.Degs, sf.Dim)
	}
	want := primShiftCubicExt(big.NewRat(2, 27))
	for i := range want.Levels {
		diff := sf.ext.Levels[i].MinPoly.Sub(want.Levels[i].MinPoly)
		if !IsZeroOverTower(diff, sf.ext) {
			t.Fatalf("level %d minimal polynomial is %s, want %s", i,
				sf.ext.Levels[i].MinPoly.String(), want.Levels[i].MinPoly.String())
		}
	}

	ext := sf.ext
	certified, chi, cerr := ext.isCertifiedPrimitive([]*big.Int{big.NewInt(1), big.NewInt(1)})
	if cerr != nil || chi == nil {
		t.Fatalf("characteristic polynomial of a+b: %v", cerr)
	}
	if certified {
		t.Fatalf("a+b must NOT be certified primitive on this tower; chi = %s", chi.String())
	}
	if chi.Degree() != 6 || isSquarefreeOverQ(chi) {
		t.Fatalf("chi(a+b) should have degree 6 and repeated factors, got degree %d squarefree=%v",
			chi.Degree(), isSquarefreeOverQ(chi))
	}
	// And exactly a perfect square, by hand: (a+b)^3 = -m for m = 2/27, and each of the three
	// values of a+b is taken by two of the six embeddings, so chi(T) = (T^3 + 2/27)^2.
	cube := NewPolyOverFieldMonomial(chi.Var, NewRationalOne(), 3).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 27))))
	if diff := chi.Sub(cube.Mul(cube)); !diff.IsZero() {
		t.Fatalf("chi(a+b) = %s, want (T^3 + 2/27)^2", chi.String())
	}
	coeffs, k := ext.primitiveShiftCoeffs()
	if k <= 1 {
		t.Fatalf("the search must move past k=1, got k=%d", k)
	}
	if ok2, _, _ := ext.isCertifiedPrimitive(coeffs); !ok2 {
		t.Fatalf("the chosen coefficients %v are not certified", coeffs)
	}
}

// primShiftCheckRoots asserts that f splits in sf: every one of its deg(f) roots is returned, all
// distinct, and each is re-verified here by exact substitution independently of the function.
func primShiftCheckRoots(t *testing.T, sf *SplitField, src string) {
	t.Helper()
	f, err := parseStandalonePoly(src, "x")
	if err != nil {
		t.Fatalf("parse %q: %v", src, err)
	}
	roots, ok, err := sf.RootsOfPolynomialInField(f, "x")
	if err != nil {
		t.Fatalf("%s: RootsOfPolynomialInField error: %v", src, err)
	}
	if !ok {
		t.Fatalf("%s must split in this field (all %d roots lie in it), but RootsOfPolynomialInField reported it does not",
			src, f.Degree())
	}
	if len(roots) != f.Degree() {
		t.Fatalf("%s: got %d roots, want %d", src, len(roots), f.Degree())
	}
	seen := map[string]bool{}
	for i, r := range roots {
		v, vok := sf.EvalRationalPolyAtRoot(f, r)
		if !vok || !sf.IsZeroVec(v) {
			t.Errorf("%s: root %d fails exact substitution", src, i)
		}
		key := coordKey(r)
		if seen[key] {
			t.Errorf("%s: root %d is a duplicate", src, i)
		}
		seen[key] = true
	}
}

// primShiftCheckNoSplit asserts the soundness half: a polynomial with a root outside the field
// must come back ok=false with no error (a decline, never an invented root).
func primShiftCheckNoSplit(t *testing.T, sf *SplitField, src string) {
	t.Helper()
	f, err := parseStandalonePoly(src, "x")
	if err != nil {
		t.Fatalf("parse %q: %v", src, err)
	}
	roots, ok, err := sf.RootsOfPolynomialInField(f, "x")
	if err != nil {
		t.Fatalf("%s: unexpected error: %v", src, err)
	}
	if ok || len(roots) != 0 {
		t.Fatalf("%s does NOT split in this field, but RootsOfPolynomialInField returned ok=%v with %d roots",
			src, ok, len(roots))
	}
}

// TestRootsOfPolynomialInFieldBeadCase is the bug as reported: over the splitting field of
// z^3 - 2/27, x^2 - x + 1 (roots -w, -w^2) and 2x^3 + 1 (roots -w^i/cbrt(2)) both split.
func TestRootsOfPolynomialInFieldBeadCase(t *testing.T) {
	f, err := parseStandalonePoly("z^3-2/27", "z")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, err := BuildSplitFieldComplete(f, "z", 4096)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitFieldComplete: ok=%v err=%v", ok, err)
	}
	primShiftCheckRoots(t, sf, "x^2-x+1")
	primShiftCheckRoots(t, sf, "2*x^3+1")
	// Neighbours of the bead's polynomials, same field.
	primShiftCheckRoots(t, sf, "x^2+x+1")
	primShiftCheckRoots(t, sf, "27*x^3-2")
	primShiftCheckRoots(t, sf, "x^6-1")
	primShiftCheckRoots(t, sf, "x^3-2") // cbrt(2) = 3a lies in this field
	primShiftCheckNoSplit(t, sf, "x^2-2")
	primShiftCheckNoSplit(t, sf, "x^3-3") // cbrt(3) does not
}

// TestRootsOfPolynomialInFieldCubicTowerFamily is the family the bead belongs to: the tower
// a^3 = m, b^2 + a*b + a^2 = 0 for several m. Here b/a = w, so x^2 -+ x + 1 and x^6 - 1 split, and
// m*x^3 + 1 splits with roots -w^i/a; x^3 - m has roots a*w^i.
func TestRootsOfPolynomialInFieldCubicTowerFamily(t *testing.T) {
	for _, m := range []*big.Rat{big.NewRat(2, 1), big.NewRat(3, 1), big.NewRat(5, 7), big.NewRat(2, 27)} {
		t.Run("m="+m.RatString(), func(t *testing.T) {
			sf := primShiftField(primShiftCubicExt(m))
			p, q := m.Num().Int64(), m.Denom().Int64()
			for _, src := range []string{
				"x^2-x+1",
				"x^2+x+1",
				"x^6-1",
				fmt.Sprintf("%d*x^3+%d", p, q), // m*x^3 + 1: roots -w^i/a
				fmt.Sprintf("%d*x^3-%d", q, p), // x^3 - m: roots a*w^i
			} {
				primShiftCheckRoots(t, sf, src)
			}
			// The only quadratic subfield of Q(zeta_3, cbrt(m)) is Q(sqrt(-3)), so these have
			// roots outside it; they must decline, not invent roots.
			primShiftCheckNoSplit(t, sf, "x^2-2")
			primShiftCheckNoSplit(t, sf, "x^2-5")
		})
	}
}

// TestRootsOfPolynomialInFieldQuarticTower: a^4 = 2, b^2 + a^2 = 0, so b = i*a and the plain sum
// a + b = (1+i)*a has (a+b)^4 = -8: four values for eight embeddings.
func TestRootsOfPolynomialInFieldQuarticTower(t *testing.T) {
	sf := primShiftField(primShiftQuarticExt())
	for _, src := range []string{
		"x^2+1",  // roots +-b/a = +-i
		"x^4-2",  // roots +-a, +-b
		"x^2-2",  // roots +-a^2
		"x^2+2",  // roots +-i*a^2
		"x^4+4",  // roots +-1 +-i
		"x^4+2",  // roots 2^(1/4)*zeta_8^odd, and zeta_8 = (1+i)/sqrt2 lies in Q(2^(1/4), i)
		"x^8-16", // (x^4-4)(x^4+4)
		"x^4-4",  // roots +-sqrt2, +-i*sqrt2
	} {
		primShiftCheckRoots(t, sf, src)
	}
	primShiftCheckNoSplit(t, sf, "x^2-3")
	primShiftCheckNoSplit(t, sf, "x^3-2")
}

// TestRootsOfPolynomialInFieldBiquadraticTower is the control: Q(sqrt2, sqrt3) is a tower where the
// plain sum IS primitive, so the certified k must be 1 and every answer is what it always was.
func TestRootsOfPolynomialInFieldBiquadraticTower(t *testing.T) {
	f, err := parseStandalonePoly("(x^2-2)*(x^2-3)", "x")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, err := BuildSplitFieldComplete(f, "x", 4096)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitFieldComplete: ok=%v err=%v", ok, err)
	}
	if sf.Dim != 4 || len(sf.Vars) != 2 {
		t.Fatalf("unexpected tower vars=%v dim=%d", sf.Vars, sf.Dim)
	}
	coeffs, k := sf.ext.primitiveShiftCoeffs()
	if k != 1 || coeffs[0].Cmp(big.NewInt(1)) != 0 || coeffs[1].Cmp(big.NewInt(1)) != 0 {
		t.Fatalf("the plain sum is primitive here, want k=1 and coefficients (1,1), got k=%d %v", k, coeffs)
	}
	for _, src := range []string{"x^2-2", "x^2-3", "(x^2-2)*(x^2-3)", "x^4-10*x^2+1", "x^2-6"} {
		primShiftCheckRoots(t, sf, src)
	}
	primShiftCheckNoSplit(t, sf, "x^2-5")
}

// TestTowerShiftArgumentPlainSumUnchanged: where the plain sum is certified (k = 1), the shift
// is term for term the one this code always built, x - s*(a+b), for every s and both signs.
func TestTowerShiftArgumentPlainSumUnchanged(t *testing.T) {
	ext := primShiftBiquadraticExt()
	coeffs, k := ext.primitiveShiftCoeffs()
	if k != 1 {
		t.Fatalf("want k=1 on Q(sqrt2,sqrt3), got %d", k)
	}
	for s := 0; s <= 6; s++ {
		for _, sign := range []int{-1, +1} {
			got := towerShiftArgument(ext, "x", s, sign, coeffs)
			gotNil := towerShiftArgument(ext, "x", s, sign, nil)
			ref := NewPolyOverFieldVar("x")
			if s > 0 {
				theta := NewPolyVar("a").Add(NewPolyVar("b"))
				shift := NewRationalFunc(theta.Mul(NewPolyConst(bigRatFromInt(sign*s))), NewPolyConst(bigRatFromInt(1)))
				ref = ref.Add(NewPolyOverFieldConst(shift))
			}
			if got.String() != ref.String() || gotNil.String() != ref.String() {
				t.Errorf("s=%d sign=%d: shift %q (nil coeffs %q), want %q", s, sign, got.String(), gotNil.String(), ref.String())
			}
		}
	}
}

// TestTowerShiftArgumentRoundTrip: the shift and its undo are built from the same theta, so
// composing them returns the original polynomial, including on a tower where theta is a + 2b.
func TestTowerShiftArgumentRoundTrip(t *testing.T) {
	for _, tc := range primShiftTowers {
		t.Run(tc.name, func(t *testing.T) {
			ext := tc.build()
			coeffs, _ := ext.primitiveShiftCoeffs()
			f, err := parseStandalonePoly("x^4-3*x^2+x+7", "x")
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			for s := 1; s <= 3; s++ {
				down := ReduceCoeffsModTower(ComposePolyOverField(f, towerShiftArgument(ext, "x", s, -1, coeffs), "x"), ext)
				back := ReduceCoeffsModTower(ComposePolyOverField(down, towerShiftArgument(ext, "x", s, +1, coeffs), "x"), ext)
				if !IsZeroOverTower(back.Sub(f), ext) {
					t.Errorf("s=%d: undo(shift(f)) = %s, want %s", s, back.String(), f.String())
				}
			}
		})
	}
}

// TestPrimitiveShiftCacheTracksTowerGrowth: buildSplitFieldInto grows ONE extension level by
// level, so a result cached for a shorter tower must not be served for the taller one, and a
// different top level of the same height must not be served either.
func TestPrimitiveShiftCacheTracksTowerGrowth(t *testing.T) {
	ext := NewNestedAlgebraicExtension()
	one := NewRationalOne()
	ext.AddLevel("a", NewPolyOverFieldMonomial("a", one, 3).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))))

	// One level: theta = a for any scaling, no norm needed and nothing billed.
	coeffs, k := ext.primitiveShiftCoeffs()
	if k != 1 || len(coeffs) != 1 || ext.WorkSpent() != 0 {
		t.Fatalf("single level: want k=1, one coefficient, no work; got k=%d %v work=%d", k, coeffs, ext.WorkSpent())
	}

	// Grow to the bead tower: the cached k=1 (height 1) must not be reused; a + b is not primitive.
	a := primShiftRF("a")
	ext.AddLevel("b", NewPolyOverFieldMonomial("b", one, 2).
		Add(NewPolyOverFieldMonomial("b", a, 1)).
		Add(NewPolyOverFieldConst(a.Mul(a))))
	coeffs, k = ext.primitiveShiftCoeffs()
	if k != 2 || len(coeffs) != 2 {
		t.Fatalf("after growth: want k=2 with two coefficients, got k=%d %v", k, coeffs)
	}
	spent := ext.WorkSpent()
	if spent == 0 {
		t.Fatal("the search on a two-level tower must bill its norms to the work accounting")
	}
	// A second call is a cache hit: same answer, no further work.
	if _, k2 := ext.primitiveShiftCoeffs(); k2 != 2 || ext.WorkSpent() != spent {
		t.Fatalf("cache hit expected: k=%d, work %d -> %d", k2, spent, ext.WorkSpent())
	}

	// Replace the top level by b^2 = 3 (same height, different level object): the tower is now
	// Q(cbrt2, sqrt3), where the plain sum is primitive, so the stale k=2 must be dropped.
	ext.Levels[1] = &AlgebraicExtensionLevel{
		Var:     "b",
		MinPoly: NewPolyOverFieldMonomial("b", one, 2).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1)))),
		Degree:  2,
	}
	if _, k3 := ext.primitiveShiftCoeffs(); k3 != 1 {
		t.Fatalf("a rebuilt top level must invalidate the cache: want k=1 on Q(cbrt2,sqrt3), got k=%d", k3)
	}
}

// TestPrimitiveShiftInterruptedSearchIsNotCached: a search cut short by the work budget proves
// nothing about the tower, so it must fall back to the plain sum WITHOUT caching, and the next
// call, once the budget is released, must certify normally.
func TestPrimitiveShiftInterruptedSearchIsNotCached(t *testing.T) {
	ext := primShiftCubicExt(big.NewRat(2, 1))
	ext.WorkBudget = 1 // any norm exhausts this
	coeffs, k := ext.primitiveShiftCoeffs()
	if k != 0 {
		t.Fatalf("an interrupted search must report no certified k, got %d", k)
	}
	if len(coeffs) != 2 || coeffs[0].Cmp(big.NewInt(1)) != 0 || coeffs[1].Cmp(big.NewInt(1)) != 0 {
		t.Fatalf("an interrupted search must fall back to the plain sum, got %v", coeffs)
	}
	if !ext.workExhausted() {
		t.Fatal("precondition: the budget should be spent")
	}
	ext.WorkBudget = 0 // what buildSplitFieldInto does when the build ends
	if _, k2 := ext.primitiveShiftCoeffs(); k2 != 2 {
		t.Fatalf("after the budget is released the search must certify k=2, got %d (a cached interruption?)", k2)
	}
}

// TestPrimitiveShiftConcurrentUse: the cache is guarded, so concurrent callers on one extension
// all see the same certified answer (run under -race to check the guard itself).
func TestPrimitiveShiftConcurrentUse(t *testing.T) {
	ext := primShiftCubicExt(big.NewRat(3, 1))
	var wg sync.WaitGroup
	ks := make([]int, 8)
	for i := range ks {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			_, ks[i] = ext.primitiveShiftCoeffs()
		}(i)
	}
	wg.Wait()
	for i, k := range ks {
		if k != 2 {
			t.Errorf("goroutine %d: k=%d, want 2", i, k)
		}
	}
}

// The tests below pin the second half of qb3t: RootsOfPolynomialInField must split a polynomial
// that splits even when the field's extension was built WITHOUT AllowShiftedFactorization, as
// every field made by BuildSplitField / BuildSplittingFieldViaTower is. Without the shift the norm
// of f in Q[x] is f^[L:Q], never squarefree, so the unshifted factorization reports every f that
// splits as unsplit. The shift is forced for the call only; the extension is never modified.

// primShiftIsUnshifted fails the test unless ext is a plain, flag-off extension.
func primShiftIsUnshifted(t *testing.T, ext *NestedAlgebraicExtension) {
	t.Helper()
	if ext.AllowShiftedFactorization {
		t.Fatal("precondition: this field must have been built without AllowShiftedFactorization")
	}
}

// TestRootsOfPolynomialInFieldWithoutShiftFlag is the bead's case on a field built by the plain
// BuildSplitField (flag off): x^2 - x + 1 has 2 roots and 2x^3 + 1 has 3, and the call leaves the
// extension's flag untouched. The exported FactorOverNestedExtension, which does not force the
// shift, still reports x^2 - x + 1 unsplit on the same extension: that is the failure the forced
// shift removes, and it shows the default path is unchanged.
func TestRootsOfPolynomialInFieldWithoutShiftFlag(t *testing.T) {
	f, err := parseStandalonePoly("z^3-2/27", "z")
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	sf, ok, err := BuildSplitField(f, "z", 4096)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitField: ok=%v err=%v", ok, err)
	}
	primShiftIsUnshifted(t, sf.ext)
	if len(sf.Vars) != 2 || sf.Degs[0] != 3 || sf.Degs[1] != 2 {
		t.Fatalf("unexpected tower shape vars=%v degs=%v", sf.Vars, sf.Degs)
	}

	quad, _ := parseStandalonePoly("x^2-x+1", "x")
	plain, ferr := FactorOverNestedExtension(quad, sf.ext, "x")
	if ferr != nil || len(plain) != 1 || plain[0].Degree() != 2 {
		t.Fatalf("the unforced factorization is expected to leave x^2-x+1 whole on a flag-off field "+
			"(that is what forcing the shift repairs), got %d factors, err=%v", len(plain), ferr)
	}

	primShiftCheckRoots(t, sf, "x^2-x+1")
	primShiftCheckRoots(t, sf, "2*x^3+1")
	primShiftCheckRoots(t, sf, "x^2+x+1")
	primShiftCheckRoots(t, sf, "27*x^3-2")
	primShiftCheckNoSplit(t, sf, "x^2-2")
	primShiftCheckNoSplit(t, sf, "x^3-3")

	if sf.ext.AllowShiftedFactorization {
		t.Fatal("RootsOfPolynomialInField must not modify the extension's AllowShiftedFactorization")
	}
}

// TestRootsOfPolynomialInFieldWithoutShiftFlagFamily is the family: the cubic towers for several
// m and the quartic tower, each with the flag explicitly off.
func TestRootsOfPolynomialInFieldWithoutShiftFlagFamily(t *testing.T) {
	for _, m := range []*big.Rat{big.NewRat(2, 1), big.NewRat(3, 1), big.NewRat(5, 7)} {
		t.Run("cubic m="+m.RatString(), func(t *testing.T) {
			ext := primShiftCubicExt(m)
			ext.AllowShiftedFactorization = false
			sf := primShiftField(ext)
			p, q := m.Num().Int64(), m.Denom().Int64()
			for _, src := range []string{"x^2-x+1", "x^2+x+1", "x^6-1",
				fmt.Sprintf("%d*x^3+%d", p, q), fmt.Sprintf("%d*x^3-%d", q, p)} {
				primShiftCheckRoots(t, sf, src)
			}
			primShiftCheckNoSplit(t, sf, "x^2-2")
			primShiftIsUnshifted(t, ext)
		})
	}
	t.Run("quartic", func(t *testing.T) {
		ext := primShiftQuarticExt()
		ext.AllowShiftedFactorization = false
		sf := primShiftField(ext)
		for _, src := range []string{"x^2+1", "x^4-2", "x^4+4"} {
			primShiftCheckRoots(t, sf, src)
		}
		primShiftCheckNoSplit(t, sf, "x^2-3")
		primShiftIsUnshifted(t, ext)
	})
}

// TestRootsOfPolynomialInFieldForcedShiftIsBilled: the forced shift charges the extension's own
// work accounting, and a spent budget declines (ok=false, no error) instead of guessing.
func TestRootsOfPolynomialInFieldForcedShiftIsBilled(t *testing.T) {
	ext := primShiftCubicExt(big.NewRat(2, 27))
	ext.AllowShiftedFactorization = false
	sf := primShiftField(ext)

	before := ext.WorkSpent()
	primShiftCheckRoots(t, sf, "x^2-x+1")
	if ext.WorkSpent() <= before {
		t.Fatalf("the forced shift must bill its norms to the extension's work accounting (%d -> %d)",
			before, ext.WorkSpent())
	}

	spent := primShiftCubicExt(big.NewRat(2, 27))
	spent.AllowShiftedFactorization = false
	spent.WorkBudget = 1
	spent.chargeWork(1 << 20) // exhaust the budget
	if !spent.workExhausted() {
		t.Fatal("precondition: the budget should be spent")
	}
	primShiftCheckNoSplit(t, primShiftField(spent), "x^2-x+1")
}
