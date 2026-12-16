// algebraic/class_group_bounds_reduction_test.go
//
// Regression coverage for Ferratica-bgvg: weilBoundEstimate combined per-prime Weil
// UPPER bounds by gcd as if they were exact group orders, which is mathematically
// meaningless -- for y^2 = x^5-x (genus 2) it returned ClassGroupBound = 1 even though the
// curve has rational 2-torsion (Z/2)^3 (Weierstrass points over the rational roots 0, 1, -1).
//
// This file pins:
//   - hyperellipticJacobianOrderModP against exact reference values computed independently
//     in Python (genus-2 identity #J = (N1^2+N2)/2 - p, and a separate L-polynomial
//     implementation), for both odd- and even-degree radicands, monic and non-monic;
//   - ClassGroupBound's exact values on those same curves, via Trager's two-prime rule
//     (Ch.6 §6.2 Thm 6.4/Cor 6.5) combined with exact class numbers (Stichtenoth Thm
//     5.1.15/Cor 5.1.16-5.1.17);
//   - that a curve with no proven bound (non-quadratic model) returns an error rather than a
//     fabricated number, and that OrderWithBound propagates that error.
package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// buildHyperellipticBasis constructs the IntegralBasis for y^2 = f(x) (minPoly = y^2 - f(x)),
// matching the style of TestClassGroupBound_Genus1 / genus_superelliptic_test.go.
func buildHyperellipticBasis(t *testing.T, f *polynomial.PolyMV) *IntegralBasis {
	t.Helper()
	fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed for y^2 = %s: %v", f.String(), err)
	}
	return basis
}

// ---------------------------------------------------------------------------------------
// (a) hyperellipticJacobianOrderModP: exact h_p against independently-computed references.
// ---------------------------------------------------------------------------------------

func polyFromCoeffs(coeffs map[int]int64) *polynomial.PolyMV {
	res := polynomial.NewPolyZero()
	for exp, c := range coeffs {
		if c == 0 {
			continue
		}
		term := polynomial.NewPolyMVTerm("x", exp).Mul(polynomial.NewPolyConst(big.NewRat(c, 1)))
		res = res.Add(term)
	}
	return res
}

func TestHyperellipticJacobianOrderModP(t *testing.T) {
	cases := []struct {
		name    string
		f       *polynomial.PolyMV
		genus   int
		good    map[int64]int64 // p -> exact h
		badOnly []int64         // primes expected to decline (ok=false)
	}{
		{
			name:  "x^5-x",
			f:     polyFromCoeffs(map[int]int64{5: 1, 1: -1}),
			genus: 2,
			good: map[int64]int64{
				3: 8, 5: 16, 7: 64, 11: 136, 13: 144, 17: 576, 19: 328, 23: 576,
			},
		},
		{
			name:  "x^5+1",
			f:     polyFromCoeffs(map[int]int64{5: 1, 0: 1}),
			genus: 2,
			good: map[int64]int64{
				3: 10, 7: 50, 11: 80, 13: 170,
			},
			badOnly: []int64{5},
		},
		{
			name:  "x^6+1",
			f:     polyFromCoeffs(map[int]int64{6: 1, 0: 1}),
			genus: 2,
			good: map[int64]int64{
				5: 36, 7: 144, 11: 144, 13: 144, 17: 324,
			},
			badOnly: []int64{3},
		},
		{
			name:  "2x^6-3x+1",
			f:     polyFromCoeffs(map[int]int64{6: 2, 1: -3, 0: 1}),
			genus: 2,
			good: map[int64]int64{
				5: 26, 7: 83, 11: 123, 13: 164,
			},
			badOnly: []int64{3},
		},
		{
			name:  "x^7-x",
			f:     polyFromCoeffs(map[int]int64{7: 1, 1: -1}),
			genus: 3,
			good: map[int64]int64{
				5: 160, 7: 512, 11: 1728, 13: 3200,
			},
			badOnly: []int64{3},
		},
		{
			name:  "x^7+1",
			f:     polyFromCoeffs(map[int]int64{7: 1, 0: 1}),
			genus: 3,
			good: map[int64]int64{
				3: 28, 5: 126, 11: 1288, 13: 2744,
			},
			badOnly: []int64{7},
		},
		{
			name:  "x^8+3x+1",
			f:     polyFromCoeffs(map[int]int64{8: 1, 1: 3, 0: 1}),
			genus: 3,
			good: map[int64]int64{
				3: 48, 5: 284, 7: 288, 11: 2240,
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for p, want := range tc.good {
				h, ok := hyperellipticJacobianOrderModP(tc.f, "x", tc.genus, p)
				if !ok {
					t.Errorf("p=%d: expected ok=true (h=%d), got ok=false", p, want)
					continue
				}
				if h.Cmp(big.NewInt(want)) != 0 {
					t.Errorf("p=%d: h = %s, want %d", p, h.String(), want)
				}
			}
			for _, p := range tc.badOnly {
				if h, ok := hyperellipticJacobianOrderModP(tc.f, "x", tc.genus, p); ok {
					t.Errorf("p=%d: expected ok=false (bad reduction), got h=%s", p, h.String())
				}
			}
		})
	}

	// Every curve at p=2: always declined (odd-prime requirement).
	for _, tc := range cases {
		if h, ok := hyperellipticJacobianOrderModP(tc.f, "x", tc.genus, 2); ok {
			t.Errorf("%s: p=2 expected ok=false, got h=%s", tc.name, h.String())
		}
	}
}

// TestHyperellipticJacobianOrderModP_GenusOneConsistency cross-checks the new general
// genus-g function against the existing genus1JacobianOrderModP (superelliptic D-th power
// point counting) on a genus-1 curve, where both must agree since for genus 1,
// Pic^0(C) ≅ C so #J(F_p) = #C(F_p).
func TestHyperellipticJacobianOrderModP_GenusOneConsistency(t *testing.T) {
	f := polyFromCoeffs(map[int]int64{3: 1, 1: 1}) // x^3 + x
	for _, p := range []int64{3, 5, 7, 11, 13} {
		got, ok := hyperellipticJacobianOrderModP(f, "x", 1, p)
		if !ok {
			t.Fatalf("p=%d: hyperellipticJacobianOrderModP declined", p)
		}
		want, wantOk := genus1JacobianOrderModP(f, "x", 2, p)
		if !wantOk {
			t.Fatalf("p=%d: genus1JacobianOrderModP declined", p)
		}
		if got.Cmp(big.NewInt(want)) != 0 {
			t.Errorf("p=%d: hyperellipticJacobianOrderModP=%s, genus1JacobianOrderModP=%d", p, got.String(), want)
		}
	}
}

// ---------------------------------------------------------------------------------------
// (b) ClassGroupBound: exact torsion multiples via Trager's two-prime rule.
// ---------------------------------------------------------------------------------------

func TestClassGroupBoundTwoPrimeReduction(t *testing.T) {
	cases := []struct {
		name  string
		f     *polynomial.PolyMV
		genus int
		want  int
		note  string
	}{
		{
			name:  "x^5-x",
			f:     polyFromCoeffs(map[int]int64{5: 1, 1: -1}),
			genus: 2,
			want:  8,
			note:  "bgvg regression: HEAD's weilBoundEstimate returned 1 for this curve; the rational (Z/2)^3 from Weierstrass points over x=0,1,-1 means 8 | #Pic^0(Q)_tors, so the correct bound must be a multiple of 8",
		},
		{
			name:  "x^5+1",
			f:     polyFromCoeffs(map[int]int64{5: 1, 0: 1}),
			genus: 2,
			want:  10,
			note:  "Z/10: (0,1)-inf has order 5 (div(y-1) = 5(0,1)-5inf); (-1,0)-inf has order 2",
		},
		{
			name:  "x^6+1",
			f:     polyFromCoeffs(map[int]int64{6: 1, 0: 1}),
			genus: 2,
			want:  36,
		},
		{
			name:  "2x^6-3x+1",
			f:     polyFromCoeffs(map[int]int64{6: 2, 1: -3, 0: 1}),
			genus: 2,
			want:  1,
			note:  "trivial rational torsion, proven by the reductions",
		},
		{
			name:  "x^7-x",
			f:     polyFromCoeffs(map[int]int64{7: 1, 1: -1}),
			genus: 3,
			want:  32,
		},
		{
			name:  "x^7+1",
			f:     polyFromCoeffs(map[int]int64{7: 1, 0: 1}),
			genus: 3,
			want:  14,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			basis := buildHyperellipticBasis(t, tc.f)
			if g := Genus(basis); g != tc.genus {
				t.Fatalf("Genus = %d, want %d", g, tc.genus)
			}
			bound, err := ClassGroupBound(basis)
			if err != nil {
				t.Fatalf("ClassGroupBound failed: %v", err)
			}
			if bound != tc.want {
				t.Errorf("ClassGroupBound = %d, want %d (%s)", bound, tc.want, tc.note)
			}
		})
	}
}

// ---------------------------------------------------------------------------------------
// (c) No proven bound -> error, not a fabricated number.
// ---------------------------------------------------------------------------------------

func TestClassGroupBoundNoProvenBoundReturnsError(t *testing.T) {
	// y^3 = x^4 + 1: a genus >= 2 curve whose model is NOT quadratic, so
	// torsionOrderMultipleFromReductions has no exact-order machinery to call (it is
	// specific to y^2 = f(x)).
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	M := polynomial.NewPolyMVTerm("x", 4).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed for y^3 = x^4+1: %v", err)
	}

	if g := Genus(basis); g < 2 {
		t.Fatalf("expected genus >= 2 for y^3 = x^4+1, got %d", g)
	}

	if bound, err := ClassGroupBound(basis); err == nil {
		t.Fatalf("expected ClassGroupBound to return an error for a non-quadratic model, got bound=%d", bound)
	}

	// OrderWithBound must propagate the error rather than silently defaulting to some bound.
	xPrime := polynomial.NewPolyOverFieldMonomial("x", one, 1)
	d := NewDivisor(ext)
	d.AddPlace(Place{Kind: PlaceFinite, Prime: xPrime, BranchIdx: 0}, 1)
	dc := NewDivisorClass(d, basis)

	if order, err := OrderWithBound(dc, basis); err == nil {
		t.Fatalf("expected OrderWithBound to propagate ClassGroupBound's error, got order=%d", order)
	}
}
