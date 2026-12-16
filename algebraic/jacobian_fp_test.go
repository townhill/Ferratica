package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// mordellOrderModP independently counts #E(F_p) for the Mordell curve Y^2 = X^3 - 1
// (the genus-1 model of y^3 = x^2 + 1): affine points + the one point at infinity.
func mordellOrderModP(p int64) int64 {
	count := int64(1) // point at infinity O
	for x := int64(0); x < p; x++ {
		rhs := (((x*x%p)*x%p-1)%p + p) % p
		for y := int64(0); y < p; y++ {
			if y*y%p == rhs {
				count++
			}
		}
	}
	return count
}

func xSquaredPlusOne() *polynomial.PolyMV {
	x := polynomial.NewPolyVar("x")
	return x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// TestGenus1JacobianOrderMatchesMordell pins the point counter against the independent
// Weierstrass count for y^3 = x^2 + 1 ≅ Y^2 = X^3 - 1 across all good primes p in [5, 97].
// (p = 2, 3 are the bad primes of the Mordell curve, disc = -432 = -2^4·3^3.)
func TestGenus1JacobianOrderMatchesMordell(t *testing.T) {
	M := xSquaredPlusOne()
	primes := []int64{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
	checked := 0
	for _, p := range primes {
		got, ok := genus1JacobianOrderModP(M, "x", 3, p)
		if !ok {
			t.Fatalf("p=%d: order computation declined unexpectedly (good prime)", p)
		}
		want := mordellOrderModP(p)
		if got != want {
			t.Fatalf("p=%d: #J(F_p) = %d, independent Mordell count = %d", p, got, want)
		}
		// Hasse bound sanity: |#J - (p+1)| <= 2*sqrt(p).
		dev := got - (p + 1)
		if dev < 0 {
			dev = -dev
		}
		if dev*dev > 4*p {
			t.Fatalf("p=%d: #J(F_p)=%d violates the Hasse bound", p, got)
		}
		checked++
	}
	if checked != len(primes) {
		t.Fatalf("checked %d primes, want %d", checked, len(primes))
	}
}

// TestGenus1JacobianOrderSpecificValues pins concrete hand-verified orders.
func TestGenus1JacobianOrderSpecificValues(t *testing.T) {
	M := xSquaredPlusOne()
	cases := map[int64]int64{5: 6, 7: 4, 11: 12} // hand/Mordell-verified
	for p, want := range cases {
		got, ok := genus1JacobianOrderModP(M, "x", 3, p)
		if !ok || got != want {
			t.Fatalf("p=%d: got (%d, ok=%v), want %d", p, got, ok, want)
		}
	}
}

// TestGenus1JacobianOrderDeclinesGcdGtOne pins that a curve whose infinity structure is NOT
// yet supported (gcd(D, deg M) > 1) DECLINES rather than returning a wrong count — e.g.
// y^2 = x^4 + 1 (gcd(2, 4) = 2, two places at infinity).
func TestGenus1JacobianOrderDeclinesGcdGtOne(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1))) // x^4 + 1
	if _, ok := genus1JacobianOrderModP(M, "x", 2, 7); ok {
		t.Fatalf("expected decline for gcd(D, deg M) = 2, got a count")
	}
}

// TestGenus1JacobianOrderDeclinesBadPrime pins decline on a degree-dropping reduction.
func TestGenus1JacobianOrderDeclinesBadPrime(t *testing.T) {
	// M = 7x^2 + 1: leading coefficient vanishes mod 7, so the degree drops -> decline.
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Mul(polynomial.NewPolyConst(big.NewRat(7, 1))).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	if _, ok := genus1JacobianOrderModP(M, "x", 3, 7); ok {
		t.Fatalf("expected decline when the leading coefficient vanishes mod p")
	}
	if _, ok := genus1JacobianOrderModP(M, "x", 3, 5); !ok {
		t.Fatalf("expected success at p=5 where the degree is preserved")
	}
}
