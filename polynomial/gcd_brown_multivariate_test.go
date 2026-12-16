package polynomial

// Tests for gcd_brown_multivariate.go (Ferratica-vibh): Brown's Algorithms M and P
// (J. ACM 18 (1971), Sec 4.3-4.7). Every gcd is checked against a known product, the cofactors
// are checked exactly, and Algorithm P is also driven over a SMALL prime so unlucky
// evaluations (Sec 4.6) and an exhausted Z_p really occur.

import (
	"testing"
	"time"

	"ferratica/parser"
)

func brownTestPoly(t *testing.T, expr string, params []string) *PolyOverField {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	rf, err := NewFieldBuilderWithParams("x", params).BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", expr, err)
	}
	if !rf.Den.IsConstant() {
		t.Fatalf("%q is not a polynomial", expr)
	}
	p, err := PolyMVToPolyOverFieldSafe(rf.Num, "x")
	if err != nil {
		t.Fatalf("convert %q: %v", expr, err)
	}
	return scalePolyOverField(p, NewRationalFunc(polyOne, rf.Den))
}

// requireSameUpToUnit checks got = u*want for some u in K = Q(params).
func requireSameUpToUnit(t *testing.T, got, want *PolyOverField) {
	t.Helper()
	gn, err1 := normalizeGCDForExactDivision(got)
	wn, err2 := normalizeGCDForExactDivision(want)
	if err1 != nil || err2 != nil {
		t.Fatalf("normalize: %v %v", err1, err2)
	}
	if d := normalizePolyOverFieldInput(gn.Sub(wn)); !d.IsZero() {
		t.Fatalf("gcd mismatch:\n got  %s\n want %s", gn.String(), wn.String())
	}
}

func requireBrownIdentity(t *testing.T, a, g, h *PolyOverField) {
	t.Helper()
	if d := normalizePolyOverFieldInput(a.Sub(g.Mul(h))); !d.IsZero() {
		t.Fatalf("cofactor identity fails: a - g*h = %s", d.String())
	}
}

func TestBrownGCD_KnownProducts(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	cases := []struct {
		name       string
		g, h1, h2  string
		wantDegree int
	}{
		{"as7d Hermite denominator factor", "a+b*x^2", "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)", "2*b*x*(c+d*x^2)*(e+f*x^2)+(a+b*x^2)*(2*d*x*(e+f*x^2)+2*f*x*(c+d*x^2))", 2},
		{"coprime", "1", "x^2+a*x+b", "x^2+c*x+d", 0},
		{"parametric linear common factor", "a*x+b", "x^3+c", "x^2+d*x+e", 1},
		{"repeated factor", "(x+a)^2", "(x+b)", "(x+c)^3", 2},
		{"integer content", "6*(x+a)", "(x+1)", "4*(x+2)", 1},
		{"lc vanishes at 0", "a*x^2+b*x+1", "c*x+1", "d*x^2+e", 2},
		{"common factor free of x", "a+b", "x+c", "x+d", 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			G := brownTestPoly(t, tc.g, params)
			A := G.Mul(brownTestPoly(t, tc.h1, params))
			B := G.Mul(brownTestPoly(t, tc.h2, params))
			type out struct {
				g, ha, hb *PolyOverField
				ok        bool
			}
			r := sqrtCompositumWithTimeout(t, 30*time.Second, func() out {
				g, ha, hb, ok := brownGCDPolyOverField(A, B)
				return out{g, ha, hb, ok}
			})
			if !r.ok {
				t.Fatalf("brownGCDPolyOverField declined")
			}
			requireBrownIdentity(t, A, r.g, r.ha)
			requireBrownIdentity(t, B, r.g, r.hb)
			if r.g.Degree() != tc.wantDegree {
				t.Fatalf("gcd degree %d, want %d (g = %s)", r.g.Degree(), tc.wantDegree, r.g.String())
			}
			if tc.wantDegree > 0 {
				requireSameUpToUnit(t, r.g, G)
			}
		})
	}
}

// TestBrownGCD_SquarefreeOfAs7dDenominator: Yun's algorithm on the Hermite denominator of the
// descended as7d integrand, which used to fail on the PRS work budget.
func TestBrownGCD_SquarefreeOfAs7dDenominator(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	D := brownTestPoly(t, "(a+b*x^2)^2*(c+d*x^2)*(e+f*x^2)", params)
	Dp, err := D.Differentiate()
	if err != nil {
		t.Fatal(err)
	}
	g, hd, hdp, ok := brownGCDPolyOverField(D, Dp)
	if !ok {
		t.Fatalf("declined")
	}
	requireBrownIdentity(t, D, g, hd)
	requireBrownIdentity(t, Dp, g, hdp)
	requireSameUpToUnit(t, g, brownTestPoly(t, "a+b*x^2", params))
}

// TestBrownAlgorithmP_SmallPrime drives Algorithm P over Z_p with p = 7 on a bivariate problem
// where several b-values are unlucky: F1 = (x+y)(x+y^2+1), F2 = (x+y)(x+2y+1) over Z_7. At
// y = b the cofactors x+b^2+1 and x+2b+1 coincide when b^2 = 2b, i.e. b in {0, 2}: those
// images have a gcd of degree 2 > 1 and must be rejected (Sec 4.6).
func TestBrownAlgorithmP_SmallPrime(t *testing.T) {
	const p = 7
	mk := func(terms map[[2]uint16]uint64) brownPPoly {
		out := make(brownPPoly)
		for e, c := range terms {
			var m brownMono
			m[0], m[1] = e[0], e[1]
			out[m] = c % p
		}
		return out
	}
	// x+y
	G := mk(map[[2]uint16]uint64{{1, 0}: 1, {0, 1}: 1})
	H1 := mk(map[[2]uint16]uint64{{1, 0}: 1, {0, 2}: 1, {0, 0}: 1})
	H2 := mk(map[[2]uint16]uint64{{1, 0}: 1, {0, 1}: 2, {0, 0}: 1})
	F1 := brownPMul(G, H1, 2, p)
	F2 := brownPMul(G, H2, 2, p)
	ctx := &brownPCtx{p: p}
	g, h1, h2, ok := ctx.gcd(F1, F2, 2)
	if !ok {
		t.Fatalf("Algorithm P declined over Z_7")
	}
	if !brownPEqual(g, G) {
		t.Fatalf("gcd over Z_7 = %v, want x+y", g)
	}
	if !brownPEqual(brownPMul(g, h1, 2, p), F1) || !brownPEqual(brownPMul(g, h2, 2, p), F2) {
		t.Fatalf("cofactors wrong over Z_7")
	}

	// Z_3 is too small for F = (x+y^3)*(x+1), (x+y^3)*(x+2): the interpolation in y needs
	// nubar+1 = 4 points and Z_3 has 3, so Algorithm P must DECLINE (Step 6), not guess.
	const q = 3
	Gs := mkq(map[[2]uint16]uint64{{1, 0}: 1, {0, 3}: 1}, q)
	A := brownPMul(Gs, mkq(map[[2]uint16]uint64{{1, 0}: 1, {0, 0}: 1}, q), 2, q)
	B := brownPMul(Gs, mkq(map[[2]uint16]uint64{{1, 0}: 1, {0, 0}: 2}, q), 2, q)
	small := &brownPCtx{p: q}
	if _, _, _, ok := small.gcd(A, B, 2); ok {
		t.Fatalf("Algorithm P over Z_3 must decline when the field has too few evaluation points")
	}
}

func mkq(terms map[[2]uint16]uint64, p uint64) brownPPoly {
	out := make(brownPPoly)
	for e, c := range terms {
		var m brownMono
		m[0], m[1] = e[0], e[1]
		if c%p != 0 {
			out[m] = c % p
		}
	}
	return out
}
