package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

// Every verdict of IsIrreducibleBivariate must carry a certificate. The
// reducible rows all had a squarefree (often constant) discriminant or a
// linear-in-y shape, which the old discriminant test read as "irreducible".
func TestIsIrreducibleBivariate_CertifiedVerdicts(t *testing.T) {
	cases := []struct {
		expr, mainVar string
		want          bool
	}{
		// Reducible by a content factor in Q[x].
		{"x*y+x", "y", false},
		{"x^2*y^2-x^2", "y", false},
		{"x*y^3+x*y+x", "y", false},
		// Reducible with squarefree discriminant: (y-x)(y-x-1) has Δ_y = 1.
		{"y^2-(2*x+1)*y+x^2+x", "y", false},
		{"y^2-x^2", "y", false},
		{"x^2-y^2", "x", false},
		// Independent of x: decided by certified univariate factorization.
		{"y^2-1", "y", false},
		{"y^2-2", "y", true},
		// Irreducible.
		{"x*y+1", "y", true},
		{"y^2-x", "y", true},
		{"y^2-x^3-x", "y", true},
		{"y^2-2*x^2-2", "y", true},
		{"y^4-2*x^2", "y", true},
		{"x^4-2*y^2", "x", true},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			F := mustBuildPolyOverFieldForTest(t, tc.expr, tc.mainVar)
			got, err := IsIrreducibleBivariate(F, "x", "y")
			if err != nil {
				t.Fatalf("IsIrreducibleBivariate(%s) error: %v", tc.expr, err)
			}
			if got != tc.want {
				t.Fatalf("IsIrreducibleBivariate(%s) = %v, want %v", tc.expr, got, tc.want)
			}
		})
	}
}

func TestIsIrreducibleBivariate_RejectsNonPolynomialInput(t *testing.T) {
	F := mustBuildPolyOverFieldForTest(t, "y^2-1/x", "y")
	if got, err := IsIrreducibleBivariate(F, "x", "y"); err == nil {
		t.Fatalf("IsIrreducibleBivariate(y^2-1/x) = %v with no error; y^2-1/x is not in Q[x,y]", got)
	}
}

func TestIsAbsolutelyIrreducibleBivariate_CertifiedVerdicts(t *testing.T) {
	cases := []struct {
		expr, mainVar string
		want          bool
	}{
		// A smooth conic. The old lift returned false because y^2-4 = F(1, y)
		// splits over Q(√2) = Q[w]/(F(0, w)); that specialization is exceptional,
		// and F(2, y) = y^2-10 stays irreducible over Q(√2).
		{"y^2-2*x^2-2", "y", true},
		{"y^2-3*x^2-3", "y", true},
		// deg f1 = 1 at the seed x0 = 0.
		{"y^2-x^2-1", "y", true},
		// Degree-gcd path.
		{"y^3-x^2", "y", true},
		{"y^2-x^3-x", "y", true},
		// Reducible over Q already.
		{"x*y+x", "y", false},
		{"y^2-x^2", "y", false},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			F := mustBuildPolyOverFieldForTest(t, tc.expr, tc.mainVar)
			got, err := IsAbsolutelyIrreducibleBivariate(F, "x", "y")
			if err != nil {
				t.Fatalf("IsAbsolutelyIrreducibleBivariate(%s) error: %v", tc.expr, err)
			}
			if got != tc.want {
				t.Fatalf("IsAbsolutelyIrreducibleBivariate(%s) = %v, want %v", tc.expr, got, tc.want)
			}
		})
	}
}

func TestIsAbsolutelyIrreducibleInK_UnivariateIsDegreeOne(t *testing.T) {
	minPoly := mustBuildPolyOverFieldForTest(t, "a^2-2", "a")
	cases := []struct {
		expr string
		want bool
	}{
		{"x^2-2", false}, // = (x-a)(x+a) over K = Q(a)
		{"x^2+1", false},
		{"x^3-a", false},
		{"x-a", true},
		{"2*x+1", true},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			f := mustBuildPolyOverFieldForTest(t, tc.expr, "x")
			got, err := IsAbsolutelyIrreducibleInK(f, minPoly, "a")
			if err != nil {
				t.Fatalf("IsAbsolutelyIrreducibleInK(%s) error: %v", tc.expr, err)
			}
			if got != tc.want {
				t.Fatalf("IsAbsolutelyIrreducibleInK(%s) = %v, want %v", tc.expr, got, tc.want)
			}
		})
	}
}

// Capelli (Trager Thm 3.6, p.261) with negative radicands: a negative number is
// a p-th power only for odd p.
func TestIsBinomialIrreducible_NegativeRadicands(t *testing.T) {
	cases := []struct {
		name string
		n    int
		a    *big.Rat
		want bool
	}{
		{"x^2+1", 2, big.NewRat(-1, 1), true},
		{"x^2+4", 2, big.NewRat(-4, 1), true},
		{"x^2+1/4", 2, big.NewRat(-1, 4), true},
		{"x^4+1", 4, big.NewRat(-1, 1), true},
		{"x^4+4", 4, big.NewRat(-4, 1), false},   // -4·1^4: Sophie Germain
		{"x^4+64", 4, big.NewRat(-64, 1), false}, // -4·2^4
		{"x^3+8", 3, big.NewRat(-8, 1), false},   // -8 = (-2)^3
		{"x^3+2", 3, big.NewRat(-2, 1), true},
		{"x^6+1", 6, big.NewRat(-1, 1), false}, // -1 = (-1)^3
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := IsBinomialIrreducible(tc.n, tc.a); got != tc.want {
				t.Fatalf("IsBinomialIrreducible(%d, %s) = %v, want %v", tc.n, tc.a.RatString(), got, tc.want)
			}
		})
	}
}

func TestBinomialIrreducibleOverQx_NegativeRadicands(t *testing.T) {
	cases := []struct {
		f    string
		n    int
		want bool
	}{
		{"-1+0*x", 2, true}, // y^2 + 1
		{"-x^2", 2, true},   // y^2 + x^2
		{"-x^2-1", 2, true}, // y^2 + x^2 + 1
		{"-x^4", 4, true},   // y^4 + x^4
		{"x^2", 2, false},
		{"-4*x^4", 4, false}, // y^4 + 4x^4 = (y^2+2xy+2x^2)(y^2-2xy+2x^2)
		{"-x^3", 3, false},   // -x^3 = (-x)^3
	}
	for _, tc := range cases {
		t.Run(tc.f, func(t *testing.T) {
			f := mustBuildPolyOverFieldForTest(t, tc.f, "x")
			irreducible, decided := BinomialIrreducibleOverQx(tc.n, f)
			if !decided {
				t.Fatalf("BinomialIrreducibleOverQx(%d, %s) undecided", tc.n, tc.f)
			}
			if irreducible != tc.want {
				t.Fatalf("BinomialIrreducibleOverQx(%d, %s) = %v, want %v", tc.n, tc.f, irreducible, tc.want)
			}
		})
	}
}

func TestIsAbsolutelyIrreducibleBivariate_UndecidedIsAnError(t *testing.T) {
	// y^4 - 2x^2 = (y^2 - √2 x)(y^2 + √2 x) splits over Q(√2), so every
	// specialization splits over the seed field Q(w) and the lift finds no
	// certificate. Until a reducibility certificate over Q(w) exists, the
	// honest answer is "undecided", never a bare verdict.
	F := mustBuildPolyOverFieldForTest(t, "y^4-2*x^2", "y")
	got, err := IsAbsolutelyIrreducibleBivariate(F, "x", "y")
	if !errors.Is(err, ErrIrreducibilityUndecided) {
		t.Fatalf("IsAbsolutelyIrreducibleBivariate(y^4-2x^2) = (%v, %v), want ErrIrreducibilityUndecided", got, err)
	}
}
