package algebraic

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the good-reduction order bound of the torsion log part (quadratic_torsion_order_bound.go).
//
// The orders 9, 10 and 12 below are rational torsion orders on genus-1 curves, built from Kubert's
// Tate normal forms y² + (1 − c)xy − by = x³ − bx² and checked by exact rational arithmetic
// (repeated chord-tangent addition):
//   - y² = x³ − 39x² + 288x + 2304 carries P₀ = (0, 48) of order 9 (P₀ … 8P₀ have x = 0, 48, 16, 24,
//     24, 16, 48, 0). On an odd-degree model ι(P) = −P, so [P − ι(P)] = 2P: order 9 at x = 0, 48 and
//     24, order 3 at x = 16 (P = 3P₀).
//   - y² = x⁴ + 142x² + 768x + 1201 and y² = x⁴ + 222x² + 2880x + 3681 are quartic models (the degree-2
//     function t = (Y + Y₁)/(X − X₁), poles at O and R = (X₁, Y₁)) of Kubert curves with Z/10 and Z/12,
//     and the places over x = 5 (y = ±96) and x = −9 (y = ±48) have [P₊ − P₋] = 2P₊ − R of order 10
//     and 12.
// The 16-row cap the bound replaces stops at l = 8 for a linear pole, so all of them were Undecided.

// qtbPoly is Σ coeffs[i]·xⁱ.
func qtbPoly(coeffs ...int64) *polynomial.PolyMV {
	x := polynomial.NewPolyVar("x")
	acc := polynomial.NewPolyConst(big.NewRat(0, 1))
	pow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for _, c := range coeffs {
		acc = acc.Add(pow.Mul(polynomial.NewPolyConst(big.NewRat(c, 1))))
		pow = pow.Mul(x)
	}
	return acc
}

func TestGoodReductionCommonOrder(t *testing.T) {
	red := func(pairs ...int64) []QuadraticTorsionReduction {
		var out []QuadraticTorsionReduction
		for i := 0; i < len(pairs); i += 2 {
			out = append(out, QuadraticTorsionReduction{Order: pairs[i], Prime: pairs[i+1]})
		}
		return out
	}
	cases := []struct {
		name string
		reds []QuadraticTorsionReduction
		want int64
		ok   bool
	}{
		{"target: order 2 mod 7 and mod 17", red(2, 7, 2, 17), 2, true},
		{"the p-part drops at p: order 10 is 2 mod 5", red(2, 5, 10, 7), 10, true},
		{"both parts drop: order 15 is 5 mod 3 and 3 mod 5", red(5, 3, 3, 5), 15, true},
		{"principal everywhere", red(1, 3, 1, 5, 1, 7), 1, true},
		{"three primes agree", red(9, 5, 9, 7, 9, 11), 9, true},
		{"order 12 is 4 mod 3", red(4, 3, 12, 5, 12, 7), 12, true},
		// Schultz, Example 6.3 (printed p.25): 24·11^a = 39·13^b has no solution.
		{"Schultz example 6.3", red(24, 11, 39, 13), 0, false},
		// x/((x+2)·√(1+x⁴)): its class is non-torsion.
		{"measured non-torsion row", red(10, 13, 22, 43), 0, false},
		// Pairwise compatible with the first, but the second and third exclude each other.
		{"third prime breaks it", red(5, 3, 3, 5, 5, 7), 0, false},
	}
	for _, tc := range cases {
		got, ok := goodReductionCommonOrder(tc.reds)
		if ok != tc.ok || got != tc.want {
			t.Errorf("%s: got (%d, %v), want (%d, %v)", tc.name, got, ok, tc.want, tc.ok)
		}
	}
}

func TestQuadraticTorsionOrderBound_SearchOrders(t *testing.T) {
	cases := []struct {
		name   string
		bound  quadraticTorsionOrderBound
		dTotal int
		want   []int
	}{
		// Pinned: one order, however large; the §7 cap does not apply.
		{"pinned", quadraticTorsionOrderBound{Pinned: true, Order: 12}, 1, []int{12}},
		{"pinned, quadratic pole", quadraticTorsionOrderBound{Pinned: true, Order: 12}, 2, []int{12}},
		// One reduction (p, ord_p): ord_p·p^a under the cap (16 rows, l <= 12).
		{"one reduction", quadraticTorsionOrderBound{Reductions: []QuadraticTorsionReduction{{Prime: 3, Order: 1}}}, 1, []int{1, 3}},
		{"one reduction, prime power", quadraticTorsionOrderBound{Reductions: []QuadraticTorsionReduction{{Prime: 2, Order: 1}}}, 1, []int{1, 2, 4, 8}},
		// No reduction: the old capped ladder, which misses 9, 10 and 12.
		{"fallback, linear pole", quadraticTorsionOrderBound{}, 1, []int{1, 2, 3, 4, 5, 6, 7, 8}},
		{"fallback, quadratic pole", quadraticTorsionOrderBound{}, 2, []int{1, 2, 3, 4}},
	}
	for _, tc := range cases {
		if got := tc.bound.searchOrders(tc.dTotal); !reflect.DeepEqual(got, tc.want) {
			t.Errorf("%s: searchOrders(%d) = %v, want %v", tc.name, tc.dTotal, got, tc.want)
		}
	}
}

// qtbOrderOfPoint is the order of P in E(F_p), E: y² = x³ + ax + b, by repeated addition.
func qtbOrderOfPoint(P ecPointFp, a, p int64) int64 {
	Q := P
	for n := int64(1); n <= 4*p; n++ {
		if Q.isInf() {
			return n
		}
		Q = ecAddFp(Q, P, a, p)
	}
	return 0
}

// TestFpAntiInvariantClassOrder_AgreesWithTheGroupLaw cross-checks the F_p Riemann-Roch order of
// [D̄ − ι(D̄)] against chord-tangent arithmetic on y² = x³ + ax + b, where ι(P) = −P and the class of
// P₁ + … + P_k − ι(P₁) − … − ι(P_k) is 2(P₁ + … + P_k). Two places are tested as one block over
// (x − x₁)(x − x₂) with the interpolating branch, and as two blocks, which must agree.
func TestFpAntiInvariantClassOrder_AgreesWithTheGroupLaw(t *testing.T) {
	checked := 0
	for _, ab := range [][2]int64{{-1, 1}, {2, 3}, {-4, 0}, {1, 1}, {-2, 5}} {
		a, b := ab[0], ab[1]
		for _, p := range []int64{7, 11, 13, 17, 19, 23} {
			if modFp(4*a*a*a+27*b*b, p) == 0 {
				continue // bad reduction
			}
			h, ok := hyperellipticJacobianOrderModP(qtbPoly(b, a, 0, 1), "x", 1, p)
			if !ok {
				t.Fatalf("y^2 = x^3%+dx%+d mod %d: no class number", a, b, p)
			}
			m := []int64{modFp(b, p), modFp(a, p), 0, 1}
			var pts []ecPointFp
			for x0 := int64(0); x0 < p; x0++ {
				rhs := modFp(x0*x0%p*x0+a*x0+b, p)
				if y0, ok := modpSqrt(rhs, p); ok && y0 != 0 {
					pts = append(pts, ecPointFp{x: x0, y: y0})
				}
			}
			for i, P := range pts {
				want := qtbOrderOfPoint(ecAddFp(P, P, a, p), a, p)
				got, ok := fpAntiInvariantClassOrder(m, []fpBranchBlock{{q: []int64{modFp(-P.x, p), 1}, r: []int64{P.y}}}, 1, h.Int64(), p)
				if !ok || got != want {
					t.Fatalf("y^2 = x^3%+dx%+d mod %d, P = (%d, %d): order %d (ok=%v), want %d", a, b, p, P.x, P.y, got, ok, want)
				}
				checked++
				if i+1 >= len(pts) {
					continue
				}
				Q := pts[i+1]
				if Q.x == P.x {
					continue
				}
				S := ecAddFp(P, Q, a, p)
				want2 := qtbOrderOfPoint(ecAddFp(S, S, a, p), a, p)
				// r(x) = y_P + (y_Q − y_P)/(x_Q − x_P)·(x − x_P), the branch through both places.
				slopeInv, _ := modpInv(Q.x-P.x, p)
				lam := modFp((Q.y-P.y)*slopeInv, p)
				r := modpTrim([]int64{modFp(P.y-lam*P.x, p), lam})
				q := modpMul([]int64{modFp(-P.x, p), 1}, []int64{modFp(-Q.x, p), 1}, p)
				one, ok1 := fpAntiInvariantClassOrder(m, []fpBranchBlock{{q: q, r: r}}, 2, h.Int64(), p)
				two, ok2 := fpAntiInvariantClassOrder(m, []fpBranchBlock{
					{q: []int64{modFp(-P.x, p), 1}, r: []int64{P.y}},
					{q: []int64{modFp(-Q.x, p), 1}, r: []int64{Q.y}},
				}, 2, h.Int64(), p)
				if !ok1 || !ok2 || one != want2 || two != want2 {
					t.Fatalf("y^2 = x^3%+dx%+d mod %d, P+Q with P = (%d, %d), Q = (%d, %d): one block %d (%v), two blocks %d (%v), want %d",
						a, b, p, P.x, P.y, Q.x, Q.y, one, ok1, two, ok2, want2)
				}
				checked++
			}
		}
	}
	if checked < 200 {
		t.Fatalf("only %d classes checked", checked)
	}
}

// TestFpAntiInvariantClassOrder_AgreesWithQuarticKernel cross-checks the even-degree case, with two
// places at infinity, against quarticFinitePlaceOrderModP (the Weierstrass map of y² = x⁴ + A).
func TestFpAntiInvariantClassOrder_AgreesWithQuarticKernel(t *testing.T) {
	checked := 0
	for _, A := range []int64{1, 2, 3, -1, 5, 7, -4} {
		for _, p := range []int64{7, 11, 13, 17, 19, 23, 29} {
			h, ok := hyperellipticJacobianOrderModP(qtbPoly(A, 0, 0, 0, 1), "x", 1, p)
			if !ok {
				continue // bad reduction (p | A, or x^4 + A not squarefree)
			}
			m := []int64{modFp(A, p), 0, 0, 0, 1}
			for x0 := int64(0); x0 < p; x0++ {
				want, ok := quarticFinitePlaceOrderModP(A, x0, p)
				if !ok {
					continue // branch place or places not F_p-rational
				}
				y0, _ := modpSqrt(modFp(x0*x0%p*x0%p*x0+A, p), p)
				got, ok := fpAntiInvariantClassOrder(m, []fpBranchBlock{{q: []int64{modFp(-x0, p), 1}, r: []int64{y0}}}, 1, h.Int64(), p)
				if !ok || got != want {
					t.Fatalf("y^2 = x^4%+d mod %d at x = %d: order %d (ok=%v), want %d", A, p, x0, got, ok, want)
				}
				checked++
			}
		}
	}
	if checked < 100 {
		t.Fatalf("only %d classes checked", checked)
	}
}

// TestQuadraticTorsionOrderBound_PrunesTheTarget: on x/((x+1)·√(1+x⁴)) the class has order 2 at every
// reduction, so Cor 6.5 leaves 2 as the only possible order and l = 1 is never searched.
func TestQuadraticTorsionOrderBound_PrunesTheTarget(t *testing.T) {
	const expr = "x/((x+1)*sqrt(1+x^4))"
	f, basis, D, field := qtFixture(t, expr)
	cert, _, why := certifyQuadraticTorsionLogPartRemainderUncached(f, basis, D, field)
	if cert == nil || len(cert.Orbits) != 1 {
		t.Fatalf("%s: declined: %s", expr, why)
	}
	o := cert.Orbits[0]
	if !o.OrderPinned || o.Order != 2 || len(o.Reductions) < 2 {
		t.Fatalf("%s: order %d pinned=%v reductions %+v, want order 2 pinned by two or more", expr, o.Order, o.OrderPinned, o.Reductions)
	}
	for _, r := range o.Reductions {
		if r.Order != 2 || r.ClassNumber%2 != 0 {
			t.Fatalf("%s: reduction %+v, want order 2 dividing the class number", expr, r)
		}
	}
	b := quadraticTorsionOrderBound{Reductions: o.Reductions, Pinned: true, Order: 2}
	if got := b.searchOrders(o.PoleDegree); !reflect.DeepEqual(got, []int{2}) {
		t.Fatalf("%s: searchOrders = %v, want [2] (l = 1 excluded by Cor 6.5)", expr, got)
	}
	if !strings.Contains(cert.Description, "reductions order 2 mod") {
		t.Fatalf("%s: description does not record the reductions: %q", expr, cert.Description)
	}
}

// TestQuadraticTorsionLogPart_OrdersBeyondTheOldCap: torsion orders 9, 10 and 12, which the 16-row
// cap (l <= 8) missed, are pinned by the reductions and certified. Order 3 is a pinned control
// inside the old cap.
func TestQuadraticTorsionLogPart_OrdersBeyondTheOldCap(t *testing.T) {
	const cubic = "sqrt(x^3-39*x^2+288*x+2304)"
	cases := []struct {
		expr  string
		order int
	}{
		{"1/(x*" + cubic + ")", 9},
		{"x/((x-48)*" + cubic + ")", 9},
		{"1/((x-24)*" + cubic + ")", 9},
		{"1/((x-16)*" + cubic + ")", 3},
		{"1/((x-5)*sqrt(x^4+142*x^2+768*x+1201))", 10},
		{"1/((x+9)*sqrt(x^4+222*x^2+2880*x+3681))", 12},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			f, basis, D, field := qtFixture(t, tc.expr)
			cert, _, why := certifyQuadraticTorsionLogPartRemainderUncached(f, basis, D, field)
			if cert == nil {
				t.Fatalf("%s: declined: %s", tc.expr, why)
			}
			if len(cert.Orbits) != 2 {
				t.Fatalf("%s: %d orbits, want the two rational residues ±1/y0", tc.expr, len(cert.Orbits))
			}
			for _, o := range cert.Orbits {
				if o.Order != tc.order || !o.OrderPinned {
					t.Fatalf("%s: orbit %v order %d pinned=%v, want order %d pinned", tc.expr, o.Orbit, o.Order, o.OrderPinned, tc.order)
				}
				fallback := quadraticTorsionOrderBound{}.searchOrders(o.PoleDegree)
				inCap := false
				for _, l := range fallback {
					inCap = inCap || l == tc.order
				}
				if inCap != (tc.order <= 8) {
					t.Fatalf("%s: order %d inside the old cap %v = %v", tc.expr, tc.order, fallback, inCap)
				}
			}
			if cert.Holomorphic == nil && cert.Obstruction == nil {
				t.Fatalf("%s: no proof attached", tc.expr)
			}
			if want := fmt.Sprintf("order %d; reductions order %d mod", tc.order, tc.order); !strings.Contains(cert.Description, want) {
				t.Fatalf("%s: description %q lacks %q", tc.expr, cert.Description, want)
			}
		})
	}
}
