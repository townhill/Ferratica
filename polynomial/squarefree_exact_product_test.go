package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// Ferratica-ol8n: Squarefree's documented identity A = c * A_1 * A_2^2 * ... * A_m^m must
// hold EXACTLY, with element 0 the unit that makes it so.
//
// Squarefree ran Yun's algorithm on S = A / content(A) with field-normalized (monic) gcds, so each
// layer was right only up to a unit and the leftover unit piled up in the last layer while element
// 0 stayed the gcd content. Captured by running this very case table on the unchanged
// squarefree.go (the "pre" column below):
//
//	Squarefree((2x+1)^2 (3x+1)^2)         = [1, 1, 36x^2+30x+6]            c*prod =  36 A
//	Squarefree((2x+1)^3)                  = [1, 1, 1, 8x+4]                c*prod =  64 A
//	Squarefree((2x+1)(3x+1)(x-18)^2)      = [1, x^2+(5/6)x+1/6, 6x-108]    c*prod =   6 A
//	Squarefree(-(x-1)^2 (x-2))            = [1, x-2, -x+1]                 c*prod =  -A
//	Squarefree((a x+1)^2)                 = [1, 1, a^2 x+a]                c*prod = a^2 A
//
// The fix changes ONLY element 0, to c' = lc(A) / prod lc(A_i)^i (Bronstein, Symbolic Integration
// I, Sec 1.7: Definition 1.7.2, p.28, allows any distribution of units among the A_i; Musser's
// Squarefree, p.29, folds the leftover unit into the constant). Every layer A_1..A_m stays
// byte-identical, which this test pins (layer strings captured BEFORE the change), and when the
// input was already exact element 0 is the same constant as before (the "pre" column equals the
// "want" column).

// sqeCase is one input of the family. layers are the strings of A_1..A_m, captured from the
// unchanged Squarefree; preUnit is element 0 as the unchanged Squarefree returned it; wantUnit is
// c'.
type sqeCase struct {
	src      string
	layers   []string
	preUnit  string
	wantUnit string
}

func sqeFamily() []sqeCase {
	return []sqeCase{
		// The rows of the table above.
		{"(2*x+1)^2*(3*x+1)^2", []string{"1", "36*x^2 + 30*x + 6"}, "1", "1/36"},
		{"(2*x+1)^3", []string{"1", "1", "8*x + 4"}, "1", "1/64"},
		{"(2*x+1)*(3*x+1)*(x-18)^2", []string{"x^2 + (5/6)*x + 1/6", "6*x - 108"}, "1", "1/6"},
		{"-(x-1)^2*(x-2)", []string{"x - 2", "-x + 1"}, "1", "-1"},
		{"(a*x+1)^2", []string{"1", "a^2*x + a"}, "1", "1 / a^2"},
		{"((a^2+1)*x^2-2*a)^2*(x-1)", []string{"x - 1", "(a^4 + 2*a^2 + 1)*x^2 - 2*a^3 - 2*a"}, "1", "1 / (a^4 + 2*a^2 + 1)"},
		// More non-monic multiplicity layers.
		{"(2*x+1)^2*(3*x+1)^3*(x-5)", []string{"x - 5", "x + 1/2", "108*x + 36"}, "1", "1/11664"},
		{"-(2*x+1)^2", []string{"1", "-4*x - 2"}, "1", "-1/4"},
		// Already exact: element 0 must stay the very constant it was (1/2 is the gcd content).
		{"(1/2)*(x-1)^2", []string{"1", "x - 1"}, "1/2", "1/2"},
		// Monic controls and squarefree input: unchanged.
		{"x^8+6*x^6+12*x^4+8*x^2", []string{"1", "x", "x^2 + 2"}, "1", "1"},
		{"(x-1)^3*(x+2)", []string{"x + 2", "1", "x - 1"}, "1", "1"},
		{"6*x^2+5*x+1", []string{"6*x^2 + 5*x + 1"}, "1", "1"},
		// Negative leading coefficient with odd multiplicity: lc(A) = lc(A_3)^3 = -1, unit 1.
		{"-(x-1)^3", []string{"1", "1", "-x + 1"}, "1", "1"},
		// Rational coefficients.
		{"(x+1/2)^2*(x-1/3)", []string{"x - 1/3", "x + 1/2"}, "1", "1"},
		// A parametric negative case.
		{"-(a*x-1)^2*(x+a)", []string{"x + a", "-a^2*x + a"}, "1", "-1 / a^2"},
	}
}

// sqeProduct is c * A_1 * A_2^2 * ... * A_m^m.
func sqeProduct(factors []*PolyOverField) *PolyOverField {
	prod := factors[0]
	for i := 1; i < len(factors); i++ {
		prod = prod.Mul(PolyPow(factors[i], i))
	}
	return prod
}

// sqeCheckExact asserts the three properties of a correct decomposition: the exact product
// identity, pairwise coprime layers, and that the layers are exactly the claimed multiplicities.
func sqeCheckExact(t *testing.T, name string, a *PolyOverField, factors []*PolyOverField) {
	t.Helper()
	if len(factors) == 0 {
		t.Fatalf("%s: empty result", name)
	}
	if factors[0].Degree() > 0 {
		t.Errorf("%s: element 0 = %v is not a constant", name, factors[0])
	}
	// (1) EXACT identity: c * prod A_i^i - A == 0 (polynomial subtraction, not proportionality).
	if diff := sqeProduct(factors).Sub(a); !diff.IsZero() {
		t.Errorf("%s: c * prod A_i^i != A: difference %v (layers %v)", name, diff, sqeStrings(factors))
	}
	// (2) pairwise coprime layers.
	for i := 1; i < len(factors); i++ {
		for j := i + 1; j < len(factors); j++ {
			if factors[i].Degree() < 1 || factors[j].Degree() < 1 {
				continue
			}
			g, err := polyGCDSubresultantFirst(factors[i], factors[j], "squarefree exact product test")
			if err != nil {
				t.Errorf("%s: gcd(A_%d, A_%d): %v", name, i, j, err)
				continue
			}
			if g.Degree() != 0 {
				t.Errorf("%s: gcd(A_%d, A_%d) = %v is not constant", name, i, j, g)
			}
		}
	}
	// (3) each layer is squarefree: gcd(A_i, A_i') is constant.
	for i := 1; i < len(factors); i++ {
		if factors[i].Degree() < 1 {
			continue
		}
		d, err := factors[i].Differentiate()
		if err != nil {
			t.Errorf("%s: differentiate A_%d: %v", name, i, err)
			continue
		}
		g, err := polyGCDSubresultantFirst(factors[i], d, "squarefree exact product test")
		if err != nil {
			t.Errorf("%s: gcd(A_%d, A_%d'): %v", name, i, i, err)
			continue
		}
		if g.Degree() != 0 {
			t.Errorf("%s: layer A_%d = %v is not squarefree (gcd with derivative %v)", name, i, factors[i], g)
		}
	}
}

func sqeStrings(fs []*PolyOverField) []string {
	out := make([]string, len(fs))
	for i, f := range fs {
		out[i] = f.String()
	}
	return out
}

// The pinned table: the layers are byte-identical to what the unchanged Squarefree returned, only
// element 0 differs, and the product identity is exact for every row.
func TestSquarefreeExactProductFamily(t *testing.T) {
	for _, c := range sqeFamily() {
		c := c
		t.Run(c.src, func(t *testing.T) {
			a, err := parseStandalonePoly(c.src, "x")
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			factors, err := Squarefree(a)
			if err != nil {
				t.Fatalf("Squarefree: %v", err)
			}
			sqeCheckExact(t, c.src, a, factors)
			if got, want := strings.Join(sqeStrings(factors[1:]), " | "), strings.Join(c.layers, " | "); got != want {
				t.Errorf("layers changed: got %s, want (pre-fix, byte-identical) %s", got, want)
			}
			if got := factors[0].String(); got != c.wantUnit {
				t.Errorf("element 0 = %s, want %s (pre-fix it was %s)", got, c.wantUnit, c.preUnit)
			}
			if c.preUnit == c.wantUnit {
				// Already-exact input: the constant is byte for byte what it was.
				if got := factors[0].String(); got != c.preUnit {
					t.Errorf("an already-exact input changed its constant: %s -> %s", c.preUnit, got)
				}
			}
		})
	}
}

// Generated family: lc * prod_k (a_k x + b_k)^{m_k} for several distinct linear forms, several
// multiplicity patterns and several leading scalars, including negative and fractional ones. The
// identity must be exact and the layers must have the claimed degrees (the number of linear
// factors of that multiplicity).
func TestSquarefreeExactProductGeneratedFamily(t *testing.T) {
	lins := [][2]int64{{2, 1}, {3, -1}, {1, 5}, {5, 2}, {1, 0}, {7, -3}}
	patterns := [][]int{{1, 1}, {2, 1}, {2, 2}, {3, 2}, {1, 2, 3}, {4, 1, 1}, {3, 3}, {2, 3, 1, 2}}
	scalars := []*big.Rat{big.NewRat(1, 1), big.NewRat(-1, 1), big.NewRat(3, 1), big.NewRat(-2, 5), big.NewRat(1, 2)}
	for _, pat := range patterns {
		for _, sc := range scalars {
			a := NewPolyOverFieldConst(NewRationalConst(sc))
			wantDeg := map[int]int{}
			name := fmt.Sprintf("lc=%s", sc.RatString())
			for k, m := range pat {
				l := lins[k]
				a = a.Mul(PolyPow(cfPoly("x", map[int]int64{1: l[0], 0: l[1]}), m))
				wantDeg[m]++
				name += fmt.Sprintf(" (%dx%+d)^%d", l[0], l[1], m)
			}
			t.Run(name, func(t *testing.T) {
				factors, err := Squarefree(a)
				if err != nil {
					t.Fatalf("Squarefree: %v", err)
				}
				sqeCheckExact(t, name, a, factors)
				for i := 1; i < len(factors); i++ {
					if factors[i].Degree() != wantDeg[i] {
						t.Errorf("layer A_%d has degree %d, want %d", i, factors[i].Degree(), wantDeg[i])
					}
				}
			})
		}
	}
}

// A symbolic parameter: the unit is a rational function of the parameter and the identity is still
// exact (polynomial subtraction over Q(a)).
func TestSquarefreeExactProductParametricFamily(t *testing.T) {
	for _, src := range []string{
		"(a*x+1)^2",
		"(a*x+1)^3",
		"-(a*x+1)^2",
		"(a*x+1)^2*(x-1)",
		"(a*x+b)^2*(x+1)^3",
		"(2*a*x+1)^2*(3*x+a)",
		"(a^2*x^2+1)^2*(a*x+1)",
	} {
		src := src
		t.Run(src, func(t *testing.T) {
			a, err := parseStandalonePoly(src, "x")
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			factors, err := Squarefree(a)
			if err != nil {
				t.Fatalf("Squarefree: %v", err)
			}
			sqeCheckExact(t, src, a, factors)
		})
	}
}

// Constant layers (a layer equal to 1, or a nonconstant-free layer) contribute their own value as
// their leading coefficient, and the unit is refused (an error, never a wrong list) when the
// layers violate Yun's degree identity sum_i i*deg(A_i) = deg(A).
func TestSquarefreeExactUnitHelper(t *testing.T) {
	x := cfPoly("x", map[int]int64{1: 1})
	four := NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1)))
	// A = 7 * 1^1 * 4^2 * x^3 : lc(A) = 7*16 = 112 and layers [1, 4, x] give c' = 112 / (1 * 16 * 1) = 7.
	a := NewPolyOverFieldConst(NewRationalConst(big.NewRat(7, 1))).Mul(four).Mul(four).Mul(PolyPow(x, 3))
	layers := []*PolyOverField{NewPolyOverFieldConst(NewRationalOne()), four, x}
	unit, err := squarefreeExactUnit(a, layers)
	if err != nil {
		t.Fatalf("squarefreeExactUnit: %v", err)
	}
	if v, ok := rationalFuncAsRat(unit); !ok || v.Cmp(big.NewRat(7, 1)) != 0 {
		t.Errorf("constant layer: unit = %v, want 7", unit)
	}
	if prod := NewPolyOverFieldConst(unit).Mul(layers[0]).Mul(PolyPow(layers[1], 2)).Mul(PolyPow(layers[2], 3)); !prod.Sub(a).IsZero() {
		t.Errorf("c' * prod A_i^i != A: %v", prod.Sub(a))
	}

	// Degree identity violated: A = x^2 but the layers claim x^1 only.
	if _, err := squarefreeExactUnit(PolyPow(x, 2), []*PolyOverField{x}); err == nil {
		t.Errorf("a degree-inconsistent layer list must be an error")
	}
}

// FactorUnivariateQ's constant factor kappa = f / prod(non-constant factors) (Ferratica-4r0j)
// now equals Squarefree's element 0 in value for general-path inputs, because Squarefree's identity
// is exact: before the fix kappa had to absorb the leftover unit by itself (1/36 against
// Squarefree's 1 for the squared layer below, 1/64 against 1 for (2x+1)^3).
func TestFactorUnivariateQConstantMatchesSquarefreeUnit(t *testing.T) {
	cases := []string{
		"(2*x+1)^2*(3*x+1)^2",
		"(2*x+1)^3",
		"(2*x+1)*(3*x+1)*(x-18)^2",
		"-(x-1)^2*(x-2)",
		"(2*x+1)^2*(3*x+1)^3*(x-5)",
		"(x+1/2)^2*(x-1/3)",
		"x^8+6*x^6+12*x^4+8*x^2",
		"(x-1)^3*(x+2)",
		"-(x-1)^3",
	}
	for _, src := range cases {
		a, err := parseStandalonePoly(src, "x")
		if err != nil {
			t.Fatalf("%s: parse: %v", src, err)
		}
		sq, err := Squarefree(a)
		if err != nil {
			t.Fatalf("%s: Squarefree: %v", src, err)
		}
		fs, err := FactorUnivariateQ(a)
		if err != nil {
			t.Fatalf("%s: FactorUnivariateQ: %v", src, err)
		}
		kappa := NewRationalOne()
		if len(fs) > 0 && fs[0].Degree() == 0 {
			kappa = fs[0].Const
		}
		if !rationalFuncEqual(kappa, sq[0].Const) {
			t.Errorf("%s: FactorUnivariateQ constant %v != Squarefree element 0 %v", src, kappa, sq[0])
		}
	}

	// Nonmonic trace-tier case h of factorization_nonmonic_trace_test.go: the squared layer of
	// ((2x+1)(3x+1) prod_{i=1}^{17}(x-i))^2 has lc 36, the list's constant is 1/36 and so is
	// Squarefree's element 0.
	base := nmLin(2, 1).Mul(nmLin(3, 1)).Mul(nmRootsProduct(1, 17))
	f := base.Mul(base)
	sq, err := Squarefree(f)
	if err != nil {
		t.Fatal(err)
	}
	fs, err := FactorUnivariateQ(f)
	if err != nil {
		t.Fatal(err)
	}
	if v, ok := rationalFuncAsRat(sq[0].Const); !ok || v.Cmp(big.NewRat(1, 36)) != 0 {
		t.Errorf("case h: Squarefree element 0 = %v, want 1/36", sq[0])
	}
	if len(fs) == 0 || fs[0].Degree() != 0 || !rationalFuncEqual(fs[0].Const, sq[0].Const) {
		t.Errorf("case h: FactorUnivariateQ constant %v != Squarefree element 0 %v", fs[0], sq[0])
	}
}
