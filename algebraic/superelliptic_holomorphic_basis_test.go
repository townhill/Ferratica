package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-mi36: holomorphic differentials on superelliptic curves y^n = f(x).
//
// The construction is derived from the local valuations, not tabulated:
//
//	finite branch place: v(y) = 1, v(dx) = n-1  =>  v(x^i y^-j dx) = n-1-j >= 0 for all j <= n-1
//	infinity (gcd(n,d)=1, one totally ramified place): v(x) = -n, v(y) = -d, v(dx) = -n-1
//	    =>  v(x^i y^-j dx) = -i*n + j*d - n - 1 >= 0  <=>  i <= floor((j*d - n - 1)/n)
//
// so the basis is x^i dx / y^j for 1 <= j <= n-1, 0 <= i <= floor((j*d-n-1)/n).

func mi36SuperCurve(t *testing.T, n int, f *polynomial.PolyOverField) *IntegralBasis {
	t.Helper()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(f.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	b, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis for y^%d = %v: %v", n, f, err)
	}
	return b
}

// mi36ExpectedCount is the closed-form basis size from the derivation, used here as an
// INDEPENDENT oracle against both the construction and the genus.
func mi36ExpectedCount(n, d int) int {
	total := 0
	for j := 1; j <= n-1; j++ {
		num := j*d - n - 1
		q := num / n
		if num%n != 0 && (num < 0) != (n < 0) {
			q--
		}
		if q >= 0 {
			total += q + 1
		}
	}
	return total
}

// TestSuperellipticHolomorphicBasisMatchesGenus is the central check. The basis size is computed
// three independent ways -- the construction, the closed-form count, and Riemann-Hurwitz
// (n-1)(d-1)/2 for gcd(n,d)=1 -- and Genus(basis) comes from the integral basis, a fourth route.
func TestSuperellipticHolomorphicBasisMatchesGenus(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	two := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1)))

	cases := []struct {
		name string
		n, d int
		f    *polynomial.PolyOverField
	}{
		// The model the previous hard-coded branch handled; the derivation must reproduce it.
		{"y^3=x^2+2", 3, 2, x.Mul(x).Add(two)},
		{"y^3=x^4+1", 3, 4, polynomial.PolyPow(x, 4).Add(one)},
		{"y^3=x^5+1", 3, 5, polynomial.PolyPow(x, 5).Add(one)},
		{"y^4=x^3+1", 4, 3, polynomial.PolyPow(x, 3).Add(one)},
		{"y^4=x^5+1", 4, 5, polynomial.PolyPow(x, 5).Add(one)},
		{"y^5=x^3+1", 5, 3, polynomial.PolyPow(x, 3).Add(one)},
		{"y^5=x^4+1", 5, 4, polynomial.PolyPow(x, 4).Add(one)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			b := mi36SuperCurve(t, tc.n, tc.f)
			g := Genus(b)

			// Riemann-Hurwitz for gcd(n,d) = 1.
			wantG := (tc.n - 1) * (tc.d - 1) / 2
			if g != wantG {
				t.Fatalf("Genus(basis) = %d but Riemann-Hurwitz gives (n-1)(d-1)/2 = %d", g, wantG)
			}
			if c := mi36ExpectedCount(tc.n, tc.d); c != wantG {
				t.Fatalf("the derived count %d disagrees with the genus %d; the valuation bound "+
					"i <= floor((j*d-n-1)/n) is wrong", c, wantG)
			}

			out, ok := knownHolomorphicBasis(b)
			if !ok {
				t.Fatalf("no holomorphic basis produced for a superelliptic curve with gcd(n,d)=1")
			}
			if len(out) != g {
				t.Fatalf("basis has %d elements, want the genus %d", len(out), g)
			}
			for i, w := range out {
				if w == nil || w.Rep == nil || w.Rep.IsZero() {
					t.Fatalf("basis element %d is zero", i)
				}
			}
		})
	}
}

// TestSuperellipticBasisReproducesTheOldCubicCase pins that the derivation gives exactly the
// element the previous hard-coded branch used: on y^3 = M_2(x), Omega_1 = span{dx/y^2}, whose
// coefficient of dx is y/M.
func TestSuperellipticBasisReproducesTheOldCubicCase(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	two := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1)))
	b := mi36SuperCurve(t, 3, x.Mul(x).Add(two))

	out, ok := knownHolomorphicBasis(b)
	if !ok || len(out) != 1 {
		t.Fatalf("y^3 = x^2+2 must give a 1-element basis, got ok=%v len=%d", ok, len(out))
	}
	if got := out[0].Rep.String(); got != "(1 / (x^2 + 2))*y" {
		t.Fatalf("basis element = %s, want the coefficient y/M of dx/y^2", got)
	}
}

// TestSuperellipticBasisDeclinesOutsideItsHypotheses: the derivation assumes f SQUAREFREE (simple
// zeros at the finite branch places) and gcd(n,d) = 1 (a single place at infinity). Outside those
// it must decline rather than emit a basis derived under assumptions that do not hold.
func TestSuperellipticBasisDeclinesOutsideItsHypotheses(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())

	// gcd(3, 3) = 3: three places at infinity, so the v(x) = -n analysis does not apply.
	sq := x.Mul(x).Mul(x).Add(one)
	if out, ok := superellipticHolomorphicBasis(
		mi36SuperCurve(t, 3, sq).Extension, sq.ToPolyMV(), 3, Genus(mi36SuperCurve(t, 3, sq))); ok {
		t.Fatalf("gcd(n,d) > 1 must be declined, got a %d-element basis", len(out))
	}

	// f = (x^2+1)^2 is not squarefree, so the finite branch places are not simple zeros.
	notSq := x.Mul(x).Add(one)
	notSq = notSq.Mul(notSq)
	ext := mi36SuperCurve(t, 3, notSq).Extension
	if _, ok := superellipticHolomorphicBasis(ext, notSq.ToPolyMV(), 3, 1); ok {
		t.Fatalf("a non-squarefree radicand must be declined")
	}
}

// TestFloorDivIntIsATrueFloor guards the bound's arithmetic. Go's / truncates toward zero, but the
// superelliptic bound needs a true floor: for small j the numerator j*d-n-1 is NEGATIVE, and
// truncation would round it up to 0 and admit a differential with a pole at infinity.
func TestFloorDivIntIsATrueFloor(t *testing.T) {
	cases := []struct{ a, b, want int }{
		{-2, 3, -1}, {-1, 3, -1}, {-3, 3, -1}, {-4, 3, -2},
		{0, 3, 0}, {1, 3, 0}, {4, 3, 1}, {6, 3, 2},
	}
	for _, tc := range cases {
		if got := floorDivInt(tc.a, tc.b); got != tc.want {
			t.Fatalf("floorDivInt(%d,%d) = %d, want %d", tc.a, tc.b, got, tc.want)
		}
	}
}
