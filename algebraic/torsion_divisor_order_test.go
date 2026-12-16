package algebraic_test

// Phase 1 of implementation_plan_torsion_divisor_over_constant_field.md: pin the torsion facts
// the whole plan rests on, before any integrator code changes.
//
// WHY THIS EXISTS AND WHY IT USES THE GROUP LAW. The plan's claim is that the pole of
// int x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)) dx is a point of EXACT ORDER 4 on y^2 = x^3+1, so the
// divisor (P+)-(P-) has class 2P of order 2 and the log part carries 1/2. No repository source
// states division polynomials, so rather than trust a memorised psi_4 this test derives the
// condition from the elliptic group law:
//
//	P has order 4  <=>  2P is 2-torsion  <=>  y(2P) = 0
//	y(2P) = lambda*(x0 - x(2P)) - y0  with lambda = 3*x0^2/(2*y0),  x(2P) = lambda^2 - 2*x0
//	y(2P) = 0  <=>  3*x0^2*(x0 - x(2P)) = 2*y0^2
//	                <=>  36*x0^3*y0^2 - 27*x0^6 = 8*y0^4
//	  and with y0^2 = 1 + x0^3 (the curve),  <=>  x0^6 + 20*x0^3 - 8 = 0.
//
// Everything is exact in K = Q(sqrt 3); y0 itself is irrational over K but only y0^2 appears.
//
// If these facts are false the plan is wrong at its root and no later phase should be built.

import (
	"math/big"
	"testing"
)

// k3 is an element p + q*sqrt(3) of K = Q(sqrt 3).
type k3 struct{ p, q *big.Rat }

func nk(p, q int64) k3 {
	return k3{big.NewRat(p, 1), big.NewRat(q, 1)}
}
func (a k3) add(b k3) k3 {
	return k3{new(big.Rat).Add(a.p, b.p), new(big.Rat).Add(a.q, b.q)}
}
func (a k3) mul(b k3) k3 {
	// (p+q√3)(r+s√3) = (pr + 3qs) + (ps + qr)√3
	pr := new(big.Rat).Mul(a.p, b.p)
	qs := new(big.Rat).Mul(a.q, b.q)
	qs.Mul(qs, big.NewRat(3, 1))
	ps := new(big.Rat).Mul(a.p, b.q)
	qr := new(big.Rat).Mul(a.q, b.p)
	return k3{new(big.Rat).Add(pr, qs), new(big.Rat).Add(ps, qr)}
}
func (a k3) scale(n int64) k3 {
	r := big.NewRat(n, 1)
	return k3{new(big.Rat).Mul(a.p, r), new(big.Rat).Mul(a.q, r)}
}
func (a k3) isZero() bool { return a.p.Sign() == 0 && a.q.Sign() == 0 }
func (a k3) String() string {
	return a.p.RatString() + " + " + a.q.RatString() + "*sqrt(3)"
}

// TestWelzPoleIsExactlyOrder4 pins the plan's central claim.
func TestWelzPoleIsExactlyOrder4(t *testing.T) {
	// 10 + 6*sqrt(3) = (1+sqrt(3))^3, so the pole of the integrand is x0 = -(1+sqrt(3)).
	c := nk(1, 1)
	c3 := c.mul(c).mul(c)
	if want := nk(10, 6); !c3.add(want.scale(-1)).isZero() {
		t.Fatalf("(1+sqrt3)^3 = %s, expected 10 + 6*sqrt(3)", c3)
	}
	x0 := c.scale(-1)
	x0_3 := x0.mul(x0).mul(x0)

	// On y^2 = x^3 + 1 the pole point is P = (x0, y0) with y0^2 = 1 + x0^3.
	y0sq := nk(1, 0).add(x0_3)
	if y0sq.isZero() {
		t.Fatal("y0^2 = 0: P would be 2-torsion, contradicting the plan")
	}
	t.Logf("x0^3 = %s", x0_3)
	t.Logf("y0^2 = 1 + x0^3 = %s (nonzero => not 2-torsion)", y0sq)

	// Not 3-torsion: psi_3 = 3x^4 + 12bx with b = 1. Independently, 3-torsion points are the
	// inflection points, and a nonzero value here rules them out.
	x0_2 := x0.mul(x0)
	x0_4 := x0_2.mul(x0_2)
	psi3 := x0_4.scale(3).add(x0.scale(12))
	if psi3.isZero() {
		t.Fatalf("psi_3(x0) = 0: P is 3-torsion, contradicting the plan")
	}
	t.Logf("psi_3(x0) = %s (nonzero => not 3-torsion)", psi3)

	// Order 4, derived from the group law as documented above:
	//     y(2P) = 0  <=>  x0^6 + 20*x0^3 - 8 = 0.
	x0_6 := x0_3.mul(x0_3)
	cond := x0_6.add(x0_3.scale(20)).add(nk(-8, 0))
	if !cond.isZero() {
		t.Fatalf("x0^6 + 20*x0^3 - 8 = %s, expected 0: the pole is NOT order 4 and the "+
			"torsion-divisor plan is wrong at its root", cond)
	}
	t.Logf("x0^6 + 20*x0^3 - 8 = 0 => 2P is 2-torsion => P has EXACT ORDER 4")
	t.Logf("=> class of (P+)-(P-) is 2P, of order 2 => log part carries 1/2")
}

// TestPassingCasePoleIsOrder6 cross-checks the same rule against the integrand that already
// works: int (1+x)/((-2+x)*sqrt(1+x^3)) dx returns a single log with coefficient -1/3. Its pole
// is (2,3), which generates E(Q)_tors = Z/6Z for y^2 = x^3+1, so the divisor class 2P has order
// 3 -- exactly the 1/3. The rule that predicts that value is the rule this plan relies on.
func TestPassingCasePoleIsOrder6(t *testing.T) {
	x0 := nk(2, 0)
	x0_3 := x0.mul(x0).mul(x0)
	if y0sq := nk(1, 0).add(x0_3); y0sq.p.Cmp(big.NewRat(9, 1)) != 0 || y0sq.q.Sign() != 0 {
		t.Fatalf("expected y0^2 = 9 at x0 = 2, got %s", y0sq)
	}
	// Not 4-torsion: the order-4 condition above must FAIL here.
	x0_6 := x0_3.mul(x0_3)
	if cond := x0_6.add(x0_3.scale(20)).add(nk(-8, 0)); cond.isZero() {
		t.Fatal("(2,3) satisfies the order-4 condition; the two cases would not be distinguishable")
	}
	// Not 3-torsion either, so with 2P of order 3 the point has order 6.
	x0_2 := x0.mul(x0)
	if psi3 := x0_2.mul(x0_2).scale(3).add(x0.scale(12)); psi3.isZero() {
		t.Fatal("(2,3) is 3-torsion; then 2P would be 3-torsion only if P had order 3 or 6")
	}
	t.Logf("(2,3): not 2-, 3- or 4-torsion => order 6, so 2P has order 3, matching the -1/3 " +
		"coefficient in the answer this repository already returns")
}
