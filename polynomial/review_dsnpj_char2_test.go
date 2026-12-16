package polynomial

import (
	"math/big"
	"math/rand"
	"sort"
	"strings"
	"testing"
	"time"
)

// Ferratica-dsnpj: equalDegreeFactorization used the exponent (p^d - 1)/2 of MCA
// Algorithm 14.8, which is valid only for odd p. Over F_2 with d = 1 the exponent was 0, every
// draw gave gcd(b - 1, f) = f, and the loop never ended: FindRootsModP on x^2+x hung. The
// characteristic-2 branch now uses the trace map of MCA Exercise 14.16 (iii).
//
// Every call below runs under dsnpjWithin, so a regression fails this test instead of hanging
// the package.

type dsnpjOutcome[T any] struct {
	value T
	err   error
}

// dsnpjWithin runs f in a goroutine and fails the test when f returns an error or has not
// returned within the load-scaled bound. (A runaway goroutine is left behind on a timeout; the
// test binary exits anyway.)
func dsnpjWithin[T any](t *testing.T, what string, f func() (T, error)) T {
	t.Helper()
	done := make(chan dsnpjOutcome[T], 1)
	go func() {
		value, err := f()
		done <- dsnpjOutcome[T]{value: value, err: err}
	}()
	bound := parallelLoadTimeout(20 * time.Second)
	select {
	case got := <-done:
		if got.err != nil {
			t.Fatalf("%s: %v", what, got.err)
		}
		return got.value
	case <-time.After(bound):
		t.Fatalf("%s did not return within %v", what, bound)
	}
	var zero T
	return zero
}

// dsnpjPoly builds a polynomial over F_p from int64 coefficients, low degree first.
func dsnpjPoly(p int64, coeffs ...int64) *PolyModP {
	out := make([]*big.Int, len(coeffs))
	for i, c := range coeffs {
		out[i] = big.NewInt(c)
	}
	return NewPolyModP(out, big.NewInt(p))
}

func dsnpjKey(f *PolyModP) string {
	parts := make([]string, len(f.Coeffs))
	for i, c := range f.Coeffs {
		parts[i] = c.String()
	}
	return strings.Join(parts, ",")
}

func dsnpjSortedKeys(factors []*PolyModP) []string {
	keys := make([]string, len(factors))
	for i, f := range factors {
		keys[i] = dsnpjKey(f.Monic())
	}
	sort.Strings(keys)
	return keys
}

// dsnpjRequireFactorization checks the factors by multiplying them back, and checks that they
// are the expected irreducibles in some order. It does not pin the order.
func dsnpjRequireFactorization(t *testing.T, input *PolyModP, got, want []*PolyModP) {
	t.Helper()
	product := NewPolyModP([]*big.Int{big.NewInt(1)}, input.P)
	for _, factor := range got {
		var err error
		product, err = product.Mul(factor.Monic())
		if err != nil {
			t.Fatalf("multiplying the factors back: %v", err)
		}
	}
	if dsnpjKey(product) != dsnpjKey(input.Monic()) {
		t.Fatalf("product of the factors = [%s], input = [%s]", dsnpjKey(product), dsnpjKey(input.Monic()))
	}
	gotKeys, wantKeys := dsnpjSortedKeys(got), dsnpjSortedKeys(want)
	if strings.Join(gotKeys, " | ") != strings.Join(wantKeys, " | ") {
		t.Fatalf("factors = %v, want %v", gotKeys, wantKeys)
	}
}

func dsnpjRequireRoots(t *testing.T, got []*big.Int, want ...int64) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("roots = %v, want %v", got, want)
	}
	for i, w := range want {
		if got[i].Cmp(big.NewInt(w)) != 0 {
			t.Fatalf("roots = %v, want %v", got, want)
		}
	}
}

func TestDsnpjFindRootsModTwo(t *testing.T) {
	// x^2 + x = x*(x+1) over F_2: equal-degree splitting with d = 1, the reported hang.
	f := dsnpjPoly(2, 0, 1, 1)
	roots := dsnpjWithin(t, "FindRootsModP(x^2+x mod 2)", func() ([]*big.Int, error) {
		return FindRootsModP(f)
	})
	dsnpjRequireRoots(t, roots, 0, 1)
}

func TestDsnpjFactorModTwo(t *testing.T) {
	for _, tc := range []struct {
		name  string
		input *PolyModP
		want  []*PolyModP
	}{
		{
			// x*(x+1)*(x^2+x+1) = x^4 + x: two linear factors (d = 1) and one quadratic.
			name:  "x*(x+1)*(x^2+x+1)",
			input: dsnpjPoly(2, 0, 1, 0, 0, 1),
			want:  []*PolyModP{dsnpjPoly(2, 0, 1), dsnpjPoly(2, 1, 1), dsnpjPoly(2, 1, 1, 1)},
		},
		{
			// (x^3+x+1)*(x^3+x^2+1) = x^6+x^5+x^4+x^3+x^2+x+1: equal degree d = 3, r = 2.
			name:  "(x^3+x+1)*(x^3+x^2+1)",
			input: dsnpjPoly(2, 1, 1, 1, 1, 1, 1, 1),
			want:  []*PolyModP{dsnpjPoly(2, 1, 1, 0, 1), dsnpjPoly(2, 1, 0, 1, 1)},
		},
		{
			// The three irreducible quartics over F_2, whose product is x^12+x^9+x^6+x^3+1:
			// equal degree d = 4, r = 3.
			name:  "(x^4+x+1)*(x^4+x^3+1)*(x^4+x^3+x^2+x+1)",
			input: dsnpjPoly(2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1),
			want:  []*PolyModP{dsnpjPoly(2, 1, 1, 0, 0, 1), dsnpjPoly(2, 1, 0, 0, 1, 1), dsnpjPoly(2, 1, 1, 1, 1, 1)},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			factors := dsnpjWithin(t, "FactorModPWithMethod("+tc.name+" mod 2)", func() ([]*PolyModP, error) {
				return FactorModPWithMethod(tc.input, FactorModPMethodCantorZassenhaus)
			})
			dsnpjRequireFactorization(t, tc.input, factors, tc.want)
		})
	}
}

func TestDsnpjOddPrimeControl(t *testing.T) {
	// x^2 - 1 over F_7: the odd-prime branch of Algorithm 14.8 is unchanged.
	f := dsnpjPoly(7, -1, 0, 1)
	roots := dsnpjWithin(t, "FindRootsModP(x^2-1 mod 7)", func() ([]*big.Int, error) {
		return FindRootsModP(f)
	})
	dsnpjRequireRoots(t, roots, 1, 6)
}

// randomPoly drew every coefficient with rng.Int63n(p.Int64()), which panics when the low 64
// bits of p are not a positive int64. For the Mersenne prime 2^127 - 1 they are -1.
func TestDsnpjModulusBeyondInt64(t *testing.T) {
	p := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))

	t.Run("randomPoly", func(t *testing.T) {
		a := randomPoly(8, p, rand.New(rand.NewSource(1)))
		if a.Degree() >= 8 {
			t.Fatalf("degree = %d, want < 8", a.Degree())
		}
		sawBeyondInt64 := false
		for i, c := range a.Coeffs {
			if c.Sign() < 0 || c.Cmp(p) >= 0 {
				t.Fatalf("coefficient %d = %s is outside [0, p)", i, c)
			}
			if !c.IsInt64() {
				sawBeyondInt64 = true
			}
		}
		if !sawBeyondInt64 {
			t.Fatalf("no coefficient of %v exceeds int64: the draw is not over all of F_p", a.Coeffs)
		}
	})

	t.Run("FindRootsModP", func(t *testing.T) {
		// (x-1)*(x-2) = x^2 - 3x + 2.
		f := NewPolyModP([]*big.Int{big.NewInt(2), big.NewInt(-3), big.NewInt(1)}, p)
		roots := dsnpjWithin(t, "FindRootsModP(x^2-3x+2 mod 2^127-1)", func() ([]*big.Int, error) {
			return FindRootsModP(f)
		})
		dsnpjRequireRoots(t, roots, 1, 2)
	})
}
