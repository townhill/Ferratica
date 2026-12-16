package algebraic

// Places over x = ∞ for extensions of degree > 2.
//
// Before this, InfinitePlaces reported ONE place for every non-quadratic extension
// ("conservatively return 1 place"), which is wrong whenever infinity splits. The
// fundamental identity Σ_P e_P·f_P = n is the invariant every case below pins down, plus
// the specific (e, f) shape, since a wrong split with the right total would still corrupt
// the pole accounting.

import (
	"math/big"
	"sort"
	"strconv"
	"testing"

	"ferratica/polynomial"
)

// radicalExtension builds y^n = M(x) as the extension y^n − M(x) = 0.
func radicalExtension(t *testing.T, n int, m *polynomial.PolyMV) *AlgebraicExtension {
	t.Helper()
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(m, one).Neg()))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// xPow returns c·x^k.
func xPow(c *big.Rat, k int) *polynomial.PolyMV {
	p := polynomial.NewPolyConst(c)
	x := polynomial.NewPolyVar("x")
	for i := 0; i < k; i++ {
		p = p.Mul(x)
	}
	return p
}

// efShape renders the decomposition as a sorted list of "e:f" pairs.
func efShape(infos []infinitePlaceInfo) []string {
	out := make([]string, 0, len(infos))
	for _, info := range infos {
		out = append(out, strconv.Itoa(info.Ramification)+":"+strconv.Itoa(info.ResidueDegree))
	}
	sort.Strings(out)
	return out
}

func TestInfinitePlacesAtInfinity_Shapes(t *testing.T) {
	one := big.NewRat(1, 1)
	negOne := big.NewRat(-1, 1)
	two := big.NewRat(2, 1)

	cases := []struct {
		name string
		n    int
		// radicand M in y^n = M
		m    *polynomial.PolyMV
		want []string // sorted "e:f"
	}{
		{
			// The motivating curve. y³ + x³ = 1 meets Z = 0 at (1:−1:0), (1:−ω:0), (1:−ω²:0):
			// three geometric branches, two places over ℚ (degrees 1 and 2).
			name: "y^3 = 1 - x^3",
			n:    3,
			m:    polynomial.NewPolyConst(one).Add(xPow(negOne, 3)),
			want: []string{"1:1", "1:2"},
		},
		{
			// c³ − 1 = (c−1)(c²+c+1): same split as above.
			name: "y^3 = x^3 + 1",
			n:    3,
			m:    xPow(one, 3).Add(polynomial.NewPolyConst(one)),
			want: []string{"1:1", "1:2"},
		},
		{
			// c³ − 2 is irreducible over ℚ: infinity is inert, ONE place of residue degree 3.
			name: "y^3 = 2*x^3 + 1",
			n:    3,
			m:    xPow(two, 3).Add(polynomial.NewPolyConst(one)),
			want: []string{"1:3"},
		},
		{
			// deg M = 1 with n = 3: totally ramified, one place with e = 3 (y³ = x is rational).
			name: "y^3 = x",
			n:    3,
			m:    xPow(one, 1),
			want: []string{"3:1"},
		},
		{
			// gcd(deg M, n) = 1 again, but with a longer polygon edge.
			name: "y^3 = x^2 + 1",
			n:    3,
			m:    xPow(one, 2).Add(polynomial.NewPolyConst(one)),
			want: []string{"3:1"},
		},
		{
			// c⁴ − 1 = (c−1)(c+1)(c²+1): three places over ℚ.
			name: "y^4 = x^4 + 1",
			n:    4,
			m:    xPow(one, 4).Add(polynomial.NewPolyConst(one)),
			want: []string{"1:1", "1:1", "1:2"},
		},
		{
			// deg M = 2, n = 4: gcd 2, so two ramified places with e = 2 when c² − 1 splits.
			name: "y^4 = x^2 + 1",
			n:    4,
			m:    xPow(one, 2).Add(polynomial.NewPolyConst(one)),
			want: []string{"2:1", "2:1"},
		},
		{
			// deg M = 6, n = 3: c³ − 1 again but with m = 2 (y ~ x²).
			name: "y^3 = x^6 + 1",
			n:    3,
			m:    xPow(one, 6).Add(polynomial.NewPolyConst(one)),
			want: []string{"1:1", "1:2"},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := radicalExtension(t, tc.n, tc.m)
			infos, ok := infinitePlacesAtInfinity(ext)
			if !ok {
				t.Fatalf("%s: decomposition declined", tc.name)
			}
			got := efShape(infos)
			if len(got) != len(tc.want) {
				t.Fatalf("%s: got %d places %v, want %d %v", tc.name, len(got), got, len(tc.want), tc.want)
			}
			for i := range got {
				if got[i] != tc.want[i] {
					t.Fatalf("%s: got %v, want %v", tc.name, got, tc.want)
				}
			}
			// Σ e_P·f_P = n is the fundamental identity.
			total := 0
			for _, info := range infos {
				total += info.Ramification * info.ResidueDegree
			}
			if total != tc.n {
				t.Fatalf("%s: Σ e·f = %d, want n = %d", tc.name, total, tc.n)
			}
		})
	}
}

// TestInfinitePlaces_DegreeThreeSplit is the end-to-end check on the exported entry point:
// y³ = 1 − x³ must report two places, not the old blanket single place.
func TestInfinitePlaces_DegreeThreeSplit(t *testing.T) {
	ext := radicalExtension(t, 3,
		polynomial.NewPolyConst(big.NewRat(1, 1)).Add(xPow(big.NewRat(-1, 1), 3)))
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	places := InfinitePlaces(ext, basis)
	if len(places) != 2 {
		t.Fatalf("got %d infinite places, want 2", len(places))
	}
	seen := map[int]bool{}
	for _, p := range places {
		if !p.IsInfinite() {
			t.Fatalf("place %v is not infinite", p)
		}
		if seen[p.BranchIdx] {
			t.Fatalf("duplicate BranchIdx %d: places must be distinct map keys", p.BranchIdx)
		}
		seen[p.BranchIdx] = true
	}
}

// TestValuationAtInfinity_DegreeThreeSplit pins the pole accounting that the old
// divide-by-count rule got wrong. On y³ = 1 − x³ every infinite place is unramified, so x and
// y each have a SIMPLE pole there — not the aggregate −3 the norm reports.
func TestValuationAtInfinity_DegreeThreeSplit(t *testing.T) {
	ext := radicalExtension(t, 3,
		polynomial.NewPolyConst(big.NewRat(1, 1)).Add(xPow(big.NewRat(-1, 1), 3)))
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	places := InfinitePlaces(ext, basis)
	if len(places) == 0 {
		t.Fatal("no infinite places")
	}

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xFunc := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), one)), ext)
	yFunc := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	x2Func := xFunc.Mul(xFunc)

	for _, tc := range []struct {
		name string
		f    *AlgebraicFunction
		want int
	}{
		{"x", xFunc, -1},
		{"y", yFunc, -1},
		{"x^2", x2Func, -2},
	} {
		for _, p := range places {
			got, err := valuationAtInfinitePlace(tc.f, p, basis)
			if err != nil {
				t.Fatalf("%s at %v: %v", tc.name, p, err)
			}
			if got != tc.want {
				t.Errorf("v_%v(%s) = %d, want %d", p, tc.name, got, tc.want)
			}
		}
	}
}

// TestInfinitePlaces_QuadraticUnchanged guards the well-exercised degree-2 path: the fix is
// scoped to degree > 2 and must not move hyperelliptic behaviour.
func TestInfinitePlaces_QuadraticUnchanged(t *testing.T) {
	for _, tc := range []struct {
		name   string
		degF   int
		expect int
	}{
		{"y^2 = x^3 + x (odd, ramified)", 3, 1},
		{"y^2 = x^4 + x (even, split)", 4, 2},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext := constructTestExtension(tc.degF)
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			if got := len(InfinitePlaces(ext, basis)); got != tc.expect {
				t.Errorf("got %d infinite places, want %d", got, tc.expect)
			}
		})
	}
}
