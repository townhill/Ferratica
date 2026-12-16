package polynomial

import (
	"math/big"
	"testing"
)

// Regression tests for Ferratica-15kw1: isSquarefreeOverQ decided squarefreeness with a
// classical Euclidean gcd over Q, which took 62 s on one tower norm of
// TestTowerFieldCertificate_ConstructorsRefuseProductsOfFields. The verdict is now read off
// modular images (Brown 1971, Algorithm M, pp.490-491), and both answers are proofs: a degree-0
// image proves coprimality, and a common divisor certified by exact division proves a repeated
// factor.

// bigCoeffPoly is a deterministic dense polynomial of the given degree whose coefficients have
// about `bits` bits, the size at which the rational Euclidean gcd is no longer affordable.
func bigCoeffPoly(varName string, degree, bits int, seed int64) *PolyOverField {
	coeffs := make([]*big.Int, degree+1)
	for i := range coeffs {
		c := new(big.Int).Exp(big.NewInt(seed+int64(2*i)+3), big.NewInt(int64(bits/8+i)), nil)
		c.Add(c, big.NewInt(int64(i)+1))
		if i%3 == 1 {
			c.Neg(c)
		}
		coeffs[i] = c
	}
	return intPolyToRational(&PolyInt{Coeffs: coeffs}, varName)
}

func exactSquarefreeForTest(t *testing.T, p *PolyOverField) bool {
	t.Helper()
	dp, err := formalDerivativePolyOverFieldInVar(p, p.Var)
	if err != nil {
		t.Fatalf("derivative: %v", err)
	}
	g, err := PolyGCD(p, dp)
	if err != nil {
		t.Fatalf("exact gcd: %v", err)
	}
	return g.Degree() == 0
}

// TestSquarefreeOverQByModularImages_AgreesWithExactGCD: on inputs small enough for the exact
// gcd, the modular route decides, and decides the same way. The rows cover primes that are
// unlucky for the input (every small prime divides the discriminant of the fifth row), a repeated
// factor that is not monic over Z (so the gcd has non-integer monic coefficients), and rational
// coefficients.
func TestSquarefreeOverQByModularImages_AgreesWithExactGCD(t *testing.T) {
	cases := []string{
		"x+1",
		"x^2-3",
		"x^4-10*x^2+1",
		"x^6+x^3+1",
		"x^2-3*5*7*11*13*17*19*23",
		"(x^2-2)*(x^2-3)*(x^2-5)*(x^2-7)*(x^2-210)",
		"(x-1)^3",
		"(x^2+1)^2*(x-5)",
		"(2*x+1)^2*(x-3)",
		"(6*x^3-5*x+7)^2*(x^2+x+1)",
		"(3*x^2+2)^3*(5*x-7)^2*(x^4+1)",
		"x^2/3-1/7",
		"(x/2-1/3)^2*(x+5/11)",
		"(343*x^6+49*x^3+2)*(x^2+3)",
		"(343*x^6+49*x^3+2)^2",
	}
	for _, in := range cases {
		t.Run(in, func(t *testing.T) {
			p := mustSplitPoly(t, in, "x")
			dp, err := formalDerivativePolyOverFieldInVar(p, p.Var)
			if err != nil {
				t.Fatalf("derivative: %v", err)
			}
			want := exactSquarefreeForTest(t, p)
			got, decided := squarefreeOverQByModularImages(p, dp)
			if !decided {
				t.Fatalf("modular route did not decide (exact verdict: squarefree = %v)", want)
			}
			if got != want {
				t.Fatalf("modular verdict squarefree = %v, exact gcd says %v", got, want)
			}
			if is := isSquarefreeOverQ(p); is != want {
				t.Fatalf("isSquarefreeOverQ = %v, exact gcd says %v", is, want)
			}
		})
	}
}

// TestSquarefreeOverQByModularImages_DecidesLargeCoefficients: the sizes that made the rational
// gcd take a minute are decided by the modular route, in both directions. No wall-clock bound is
// asserted (fixed timeouts flake under shard load); `decided` is the regression signal, because
// an undecided input is what falls back to the rational gcd.
func TestSquarefreeOverQByModularImages_DecidesLargeCoefficients(t *testing.T) {
	const x = "x"
	g := bigCoeffPoly(x, 12, 1500, 5)
	h := bigCoeffPoly(x, 20, 2500, 11)
	cases := []struct {
		name       string
		p          *PolyOverField
		squarefree bool
	}{
		{"degree 60, 4000-bit coefficients", bigCoeffPoly(x, 60, 4000, 7), true},
		{"degree 72, 19000-bit coefficients", bigCoeffPoly(x, 72, 19000, 13), true},
		{"g^2*h with a non-monic g of degree 12", g.Mul(g).Mul(h), false},
		{"g^3 with a non-monic g of degree 12", g.Mul(g).Mul(g), false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dp, err := formalDerivativePolyOverFieldInVar(tc.p, tc.p.Var)
			if err != nil {
				t.Fatalf("derivative: %v", err)
			}
			got, decided := squarefreeOverQByModularImages(tc.p, dp)
			if !decided {
				t.Fatal("modular route did not decide; isSquarefreeOverQ would fall back to the rational gcd")
			}
			if got != tc.squarefree {
				t.Fatalf("squarefree = %v, want %v", got, tc.squarefree)
			}
		})
	}
}

// TestPolyGCDModularReconstruct_NonIntegralMonicGCD: the reconstruction carries the leading
// coefficient gcd(lc(a), lc(b)) (Brown 1971, Algorithm M steps (3) and (7)), so a gcd whose monic
// form has non-integer coefficients is found rather than declined.
func TestPolyGCDModularReconstruct_NonIntegralMonicGCD(t *testing.T) {
	cases := []struct{ g, a, b string }{
		{"2*x+1", "x-3", "x+5"},
		{"6*x^3-5*x+7", "x^2+x+1", "4*x^3-9"},
		{"15*x^4+x-2", "3*x^2-7", "5*x^5+x+1"},
		{"x^3-2", "2*x+1", "3*x-4"}, // an integral monic gcd under non-monic inputs
	}
	for _, tc := range cases {
		t.Run(tc.g, func(t *testing.T) {
			g := mustSplitPoly(t, tc.g, "x")
			a := g.Mul(mustSplitPoly(t, tc.a, "x"))
			b := g.Mul(mustSplitPoly(t, tc.b, "x"))
			got, ok, err := polyGCDModularReconstruct(a, b)
			if err != nil || !ok || got == nil {
				t.Fatalf("polyGCDModularReconstruct: ok=%v err=%v", ok, err)
			}
			want := monicNormalizedForTest(g)
			if !monicNormalizedForTest(got).Sub(want).IsZero() {
				t.Fatalf("gcd = %s, want %s", got, want)
			}
			if !got.LeadingCoeff().Sub(rationalOne).IsZero() {
				t.Fatalf("gcd %s is not monic", got)
			}
		})
	}
}
