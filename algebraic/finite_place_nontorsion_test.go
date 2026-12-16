package algebraic

import "testing"

// Ferratica-5qyf, blocker 2. The reported target
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^4)), x) does not terminate because the elementarity decision
// is routed through BuildSplitFieldComplete on a degree-6 R(z) over Q(sqrt 3) (measured: no output
// in 60 minutes). The same question is settled by reduction mod good primes in milliseconds.
//
// The pole places are the roots of x^3 + a^3 with a = 1 + sqrt 3, so a^3 = 10 + 6*sqrt 3. A prime
// is usable when sqrt 3 exists in F_p AND that cubic has an F_p-rational root AND the two places
// over it are F_p-rational.

// targetPoleXAt reduces the target's pole place: a root of x^3 + (10 + 6*sqrt 3) in F_p.
func targetPoleXAt(p int64) (int64, bool) {
	s3, ok := modpSqrt(3, p)
	if !ok {
		return 0, false // p does not split in Q(sqrt 3)
	}
	a3 := modFp(10+6*s3, p)
	for x := int64(0); x < p; x++ {
		if modFp(modFp(modFp(x*x, p)*x, p)+a3, p) == 0 {
			return x, true
		}
	}
	return 0, false // cubic has no F_p-rational root
}

// TestQuarticFinitePlaceOrderModP_TargetOrders pins the orders that make the certificate work. If
// the group law, the Weierstrass reduction, or the order search regresses, these move.
func TestQuarticFinitePlaceOrderModP_TargetOrders(t *testing.T) {
	// Independently computed for y^2 = x^4 + 1 at a root of x^3 + 10 + 6*sqrt(3).
	want := map[int64]int64{13: 10, 23: 6, 37: 6, 59: 10, 61: 26, 109: 58, 131: 66, 157: 30}
	for p, wantOrd := range want {
		x0, ok := targetPoleXAt(p)
		if !ok {
			t.Fatalf("p=%d: expected a usable pole place", p)
		}
		got, ok := quarticFinitePlaceOrderModP(1, x0, p)
		if !ok {
			t.Fatalf("p=%d: quarticFinitePlaceOrderModP declined, expected order %d", p, wantOrd)
		}
		if got != wantOrd {
			t.Fatalf("p=%d: order = %d, want %d", p, got, wantOrd)
		}
	}
}

// TestCertifyFinitePlaceDivisorNonTorsion_Target is the verdict the target needs: the residue
// divisor's place-pair class is NON-torsion, which is what makes the integral non-elementary. It
// agrees with the exact height computation in Q(sqrt 3, sqrt(29+16*sqrt 3)) recorded in
// finite_place_nontorsion.go.
func TestCertifyFinitePlaceDivisorNonTorsion_Target(t *testing.T) {
	cert, ok := certifyFinitePlaceDivisorNonTorsion(1, targetPoleXAt, smallOddPrimesForReduction(400), 8)
	if !ok || cert == nil {
		t.Fatal("expected a certified non-torsion verdict for the reported target")
	}
	if cert.PrimeP == cert.PrimeQ {
		t.Fatalf("certificate must cite two distinct primes, got %d and %d", cert.PrimeP, cert.PrimeQ)
	}
	if cert.OrderP <= 0 || cert.OrderQ <= 0 {
		t.Fatalf("certificate orders must be positive, got %d and %d", cert.OrderP, cert.OrderQ)
	}
	if !twoPrimeOrdersForceNonTorsion(cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ) {
		t.Fatalf("cited orders do not actually force non-torsion: %d mod %d, %d mod %d",
			cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ)
	}
	if cert.Description == "" || len(cert.SourceCitations) == 0 {
		t.Fatal("certificate must carry a description and source citations")
	}
}

// TestQuarticFinitePlaceOrderModP_Declines pins the typed declines. Each is a case where a verdict
// would be unsound, so returning ok=false matters more than returning a number.
func TestQuarticFinitePlaceOrderModP_Declines(t *testing.T) {
	cases := []struct {
		name     string
		A, x0, p int64
	}{
		{"prime too small", 1, 1, 3},
		{"singular reduction A==0 mod p", 5, 1, 5},
		{"branch place x0^4+A==0", 1, 2, 17}, // 16+1 = 17 ≡ 0
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			if _, ok := quarticFinitePlaceOrderModP(tc.A, tc.x0, tc.p); ok {
				t.Fatalf("expected a decline for A=%d x0=%d p=%d", tc.A, tc.x0, tc.p)
			}
		})
	}
}

// TestQuarticFinitePlaceOrderModP_NonRationalPlacesDecline checks the F_p-rationality guard: when
// x0^4+A is a non-residue the two places are conjugate over F_p^2 and this int64 kernel must
// decline rather than silently work with a wrong point.
func TestQuarticFinitePlaceOrderModP_NonRationalPlacesDecline(t *testing.T) {
	found := false
	for p := int64(5); p < 200; p++ {
		if !isPrimeInt64Small(p) {
			continue
		}
		for x0 := int64(0); x0 < p; x0++ {
			rad := modFp(modFp(modFp(x0*x0, p)*modFp(x0*x0, p), p)+1, p)
			if rad == 0 {
				continue
			}
			if _, ok := modpSqrt(rad, p); ok {
				continue
			}
			found = true
			if _, ok := quarticFinitePlaceOrderModP(1, x0, p); ok {
				t.Fatalf("p=%d x0=%d: places are not F_p-rational, must decline", p, x0)
			}
		}
	}
	if !found {
		t.Fatal("test is vacuous: found no non-residue radicand value")
	}
}

// TestCertifyFinitePlaceDivisorNonTorsion_CompatibleOrdersDoNotCertify guards the rule that a
// certificate never comes from agreement. A place whose class is genuinely principal has order 1
// at every prime, so the orders are always compatible and there must be no verdict.
func TestCertifyFinitePlaceDivisorNonTorsion_CompatibleOrdersDoNotCertify(t *testing.T) {
	// x0 = 0 on y^2 = x^4 + 1 gives y0 = ±1 and X = 2(±1), Y = 0: both are 2-torsion points, so
	// [P₊−P₋] is a fixed small-order class and no incompatibility can arise.
	zeroAt := func(int64) (int64, bool) { return 0, true }
	if cert, ok := certifyFinitePlaceDivisorNonTorsion(1, zeroAt, smallOddPrimesForReduction(200), 8); ok {
		t.Fatalf("compatible orders must never certify; got %+v", cert)
	}
}

func isPrimeInt64Small(n int64) bool {
	if n < 2 {
		return false
	}
	for d := int64(2); d*d <= n; d++ {
		if n%d == 0 {
			return false
		}
	}
	return true
}
