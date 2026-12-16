package algebraic

import (
	"testing"
)

// Stage (b1) regressions: the elliptic group law over F_p on the Mordell curve
// Y^2 = X^3 - 1 (a=0, b=-1), the genus-1 model of the corpus curves.

// TestECGroupLawAxioms checks identity, inverse, commutativity, associativity, and
// closure on every F_p-point of Y^2 = X^3 - 1 for several good primes.
func TestECGroupLawAxioms(t *testing.T) {
	for _, p := range []int64{5, 7, 11, 13, 17, 19, 23, 31} {
		a, b := int64(0), modFp(-1, int64(p))
		var pts []ecPointFp
		pts = append(pts, ecInfinityFp())
		for x := int64(0); x < p; x++ {
			rhs := modFp(modFp(modFp(x*x, p)*x, p)+b, p)
			for y := int64(0); y < p; y++ {
				if modFp(y*y, p) == rhs {
					pts = append(pts, ecPointFp{x: x, y: y})
				}
			}
		}
		if int64(len(pts)) != weierstrassOrderModP(a, b, p) {
			t.Fatalf("p=%d: enumerated %d points, counter says %d", p, len(pts), weierstrassOrderModP(a, b, p))
		}
		O := ecInfinityFp()
		for _, P := range pts {
			// Closure + on-curve.
			if !ecIsOnCurveFp(P, a, b, p) {
				t.Fatalf("p=%d: point %v not on curve", p, P)
			}
			// Identity.
			if !ecEqualFp(ecAddFp(P, O, a, p), P) || !ecEqualFp(ecAddFp(O, P, a, p), P) {
				t.Fatalf("p=%d: identity law failed for %v", p, P)
			}
			// Inverse.
			if !ecAddFp(P, ecNegFp(P, p), a, p).isInf() {
				t.Fatalf("p=%d: P + (-P) != O for %v", p, P)
			}
			for _, Q := range pts {
				sumPQ := ecAddFp(P, Q, a, p)
				// Closure.
				if !ecIsOnCurveFp(sumPQ, a, b, p) {
					t.Fatalf("p=%d: %v + %v = %v not on curve", p, P, Q, sumPQ)
				}
				// Commutativity.
				if !ecEqualFp(sumPQ, ecAddFp(Q, P, a, p)) {
					t.Fatalf("p=%d: addition not commutative for %v, %v", p, P, Q)
				}
				// Associativity with a third point (sample the first few R).
				for ri := 0; ri < len(pts) && ri < 4; ri++ {
					R := pts[ri]
					left := ecAddFp(sumPQ, R, a, p)
					right := ecAddFp(P, ecAddFp(Q, R, a, p), a, p)
					if !ecEqualFp(left, right) {
						t.Fatalf("p=%d: associativity failed for %v,%v,%v", p, P, Q, R)
					}
				}
			}
		}
	}
}

// TestECPointOrderDividesGroupOrder pins that every point's order divides #E(F_p) and that
// (order)·P = O while no proper divisor annihilates P.
func TestECPointOrderDividesGroupOrder(t *testing.T) {
	for _, p := range []int64{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} {
		a, b := int64(0), modFp(-1, p)
		N := weierstrassOrderModP(a, b, p)
		for x := int64(0); x < p; x++ {
			rhs := modFp(modFp(modFp(x*x, p)*x, p)+b, p)
			for y := int64(0); y < p; y++ {
				if modFp(y*y, p) != rhs {
					continue
				}
				P := ecPointFp{x: x, y: y}
				ord, ok := ecPointOrderFp(P, a, b, p)
				if !ok {
					t.Fatalf("p=%d: order failed for %v", p, P)
				}
				if N%ord != 0 {
					t.Fatalf("p=%d: ord(%v)=%d does not divide #E=%d", p, P, ord, N)
				}
				if !ecScalarMulFp(ord, P, a, p).isInf() {
					t.Fatalf("p=%d: ord(%v)=%d but ord·P != O", p, P, ord)
				}
				if ord > 1 && ecScalarMulFp(ord-1, P, a, p).isInf() {
					t.Fatalf("p=%d: (ord-1)·P = O — order not minimal for %v", p, P)
				}
			}
		}
	}
}

// TestECMordellTwoTorsion pins the hand-verified 2-torsion point of Y^2 = X^3 - 1:
// (1, 0) has order 2 (it is the unique rational 2-torsion, matching E(Q) = Z/2).
func TestECMordellTwoTorsion(t *testing.T) {
	for _, p := range []int64{5, 7, 11, 13, 17, 19, 23} {
		a, b := int64(0), modFp(-1, p)
		P := ecPointFp{x: 1, y: 0} // 1^3 - 1 = 0, so Y=0: 2-torsion
		if !ecIsOnCurveFp(P, a, b, p) {
			t.Fatalf("p=%d: (1,0) not on Y^2=X^3-1", p)
		}
		ord, ok := ecPointOrderFp(P, a, b, p)
		if !ok || ord != 2 {
			t.Fatalf("p=%d: ord(1,0) = %d (ok=%v), want 2", p, ord, ok)
		}
	}
}
