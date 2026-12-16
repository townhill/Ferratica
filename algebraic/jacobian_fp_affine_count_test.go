package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// The int64 point count of hyperellipticAffineCountFpk against the big.Int enumeration it replaced
// (Horner in PolyModP, then legendreSymbolInGF), kept here as the reference oracle. The class
// numbers below were produced by the big.Int implementation before the switch.

// evalPolyModPInField evaluates f = sum coeffs[i] x^i (coeffs over F_p, indexed by exponent) at the
// field element a of F_p[t]/(m), by Horner's rule with a reduction mod m after every multiplication.
func evalPolyModPInField(coeffs []int64, a, m *polynomial.PolyModP, pBig *big.Int) (*polynomial.PolyModP, bool) {
	value := polynomial.NewPolyModP(nil, pBig) // zero element
	for i := len(coeffs) - 1; i >= 0; i-- {
		prod, err := value.Mul(a)
		if err != nil {
			return nil, false
		}
		_, rem, err := prod.Div(m)
		if err != nil {
			return nil, false
		}
		value = rem

		constTerm := polynomial.NewPolyModP([]*big.Int{big.NewInt(coeffs[i])}, pBig)
		sum, err := value.Add(constTerm)
		if err != nil {
			return nil, false
		}
		value = sum
	}
	return value, true
}

// referenceAffineCountFpk is the big.Int enumeration hyperellipticJacobianOrderModP used before
// hyperellipticAffineCountFpk.
func referenceAffineCountFpk(t *testing.T, coeffs []int64, mPoly *polynomial.PolyModP, p int64) int64 {
	t.Helper()
	pBig := big.NewInt(p)
	k := len(mPoly.Coeffs) - 1
	pk := new(big.Int).Exp(pBig, big.NewInt(int64(k)), nil)
	exponent := new(big.Int).Sub(pk, big.NewInt(1))
	exponent.Div(exponent, big.NewInt(2))
	total := pk.Int64()
	var affine int64
	for idx := int64(0); idx < total; idx++ {
		n := idx
		coeffVec := make([]*big.Int, k)
		for i := 0; i < k; i++ {
			coeffVec[i] = big.NewInt(n % p)
			n /= p
		}
		a := polynomial.NewPolyModP(coeffVec, pBig)
		fa, ok := evalPolyModPInField(coeffs, a, mPoly, pBig)
		if !ok {
			t.Fatalf("reference evaluation failed")
		}
		chi, ok := legendreSymbolInGF(fa, mPoly, exponent)
		if !ok {
			t.Fatalf("reference character failed")
		}
		affine += int64(1 + chi)
	}
	return affine
}

func TestHyperellipticAffineCountFpk_AgreesWithBigIntEnumeration(t *testing.T) {
	radicands := [][]int64{
		{1, 0, 0, 0, 0, 0, 1},       // x^6 + 1
		{1, 0, 0, 0, 0, 1},          // x^5 + 1
		{3, -1, 0, 2, 0, 0, 5},      // 5x^6 + 2x^3 - x + 3 (non-monic, even degree)
		{1, 1, 0, 0, 0, 0, 0, 0, 1}, // x^8 + x + 1
		{-2, 0, 1, 0, 1},            // x^4 + x^2 - 2
	}
	checked := 0
	for _, f := range radicands {
		for _, p := range []int64{3, 5, 7, 11, 13} {
			coeffs := make([]int64, len(f))
			for i, c := range f {
				coeffs[i] = modFp(c, p)
			}
			for k := 1; k <= 3 || (k == 4 && p <= 5); k++ {
				mPoly, ok := irreducibleModPForPointCount(p, k)
				if !ok {
					t.Fatalf("no irreducible of degree %d mod %d", k, p)
				}
				got, ok := hyperellipticAffineCountFpk(coeffs, mPoly, p)
				if !ok {
					t.Fatalf("f = %v mod %d over F_%d^%d: declined", f, p, p, k)
				}
				if want := referenceAffineCountFpk(t, coeffs, mPoly, p); got != want {
					t.Fatalf("f = %v mod %d over F_%d^%d: %d affine points, reference %d", f, p, p, k, got, want)
				}
				checked++
			}
		}
	}
	if checked < 80 {
		t.Fatalf("only %d counts checked", checked)
	}
}

// TestIrreducibleModPForPointCount: the int64 search returns a monic polynomial of degree k with no
// root in F_p, which for k <= 3 is irreducible, at every odd prime including p = 3 (where the
// Tschirnhaus argument does not apply).
func TestIrreducibleModPForPointCount(t *testing.T) {
	for _, p := range []int64{3, 5, 7, 11, 13, 41, 97, 101} {
		for k := 1; k <= 3; k++ {
			mPoly, ok := irreducibleModPForPointCount(p, k)
			if !ok || len(mPoly.Coeffs) != k+1 || mPoly.Coeffs[k].Int64() != 1 {
				t.Fatalf("degree %d mod %d: %v (ok=%v)", k, p, mPoly, ok)
			}
			if k == 1 {
				continue
			}
			c := make([]int64, k+1)
			for i, v := range mPoly.Coeffs {
				c[i] = v.Int64()
			}
			for x := int64(0); x < p; x++ {
				if evalCoeffsModP(c, x, p) == 0 {
					t.Fatalf("degree %d mod %d: %v has the root %d", k, p, c, x)
				}
			}
		}
	}
}

// TestHyperellipticJacobianOrderModP_ClassNumbersUnchanged pins class numbers the big.Int
// implementation returned, including the genus-2 orders of the finite-place target
// 1/((x-1)*sqrt(x^6+1)) (h = 144 mod 7, 324 mod 17).
func TestHyperellipticJacobianOrderModP_ClassNumbersUnchanged(t *testing.T) {
	x6 := qtbPoly(1, 0, 0, 0, 0, 0, 1)
	x8 := qtbPoly(1, 0, 0, 0, 0, 0, 0, 0, 1)
	for _, tc := range []struct {
		M     *polynomial.PolyMV
		genus int
		p     int64
		h     int64
	}{
		{x6, 2, 7, 144},
		{x6, 2, 17, 324},
		{x6, 2, 101, 10404},
		{x8, 3, 11, 1296},
	} {
		h, ok := hyperellipticJacobianOrderModP(tc.M, "x", tc.genus, tc.p)
		if !ok || !h.IsInt64() || h.Int64() != tc.h {
			t.Fatalf("%s mod %d: h = %v (ok=%v), want %d", tc.M, tc.p, h, ok, tc.h)
		}
	}
}
