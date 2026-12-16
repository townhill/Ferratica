package algebraic

import (
	"math/big"
	"reflect"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-wvm8j (HANG_INVESTIGATION.md, section 8 D): solveLinearCombination solves
// sum_i c_i v_i = t with constant c_i one power of the algebraic generator at a time, and unknown i
// enters the block of y^k only when v_i has a nonzero y^k coefficient. The blocks therefore split
// into independent groups (unknowns linked through shared powers of y); a group none of whose powers
// carries a nonzero target coefficient is solved by zero. Dropping it changes neither solvability nor
// the verified answer. The report's case is y^2 = P with the target at y^1 only and a span whose
// derivatives are each at y^0 or at y^1: the y^0 block, 123.6 s on the free-i presentation of RUBI
// 4.3.1.2 row 231, is never needed.

type wvm8jFixture struct {
	ext  *AlgebraicExtension
	D    *polynomial.DiffOperator
	vecs []*AlgebraicFunction
}

// newWvm8jFixture: y^2 = x^3 + x over Q(a)(x), with vectors
//
//	v0 = 1/x, v1 = x (y^0 only); v2 = y/x, v3 = y (y^1 only); v4 = x + a*y (both powers).
func newWvm8jFixture() wvm8jFixture {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x, a := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("a")
	rf := polynomial.NewRationalFunc
	c := func(r *polynomial.RationalFunc) *polynomial.PolyOverField { return polynomial.NewPolyOverFieldConst(r) }
	ym := func(r *polynomial.RationalFunc) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial("y", r, 1)
	}
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Sub(c(rf(x.Mul(x).Mul(x).Add(x), one)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	af := func(p *polynomial.PolyOverField) *AlgebraicFunction { return NewAlgebraicFunction(p, ext) }
	return wvm8jFixture{
		ext: ext,
		D: &polynomial.DiffOperator{
			VarDeriv:     map[string]*polynomial.RationalFunc{"x": polynomial.NewRationalOne()},
			ConstantVars: map[string]bool{"a": true},
		},
		vecs: []*AlgebraicFunction{
			af(c(rf(one, x))),                     // v0
			af(c(rf(x, one))),                     // v1
			af(ym(rf(one, x))),                    // v2
			af(ym(rf(one, one))),                  // v3
			af(c(rf(x, one)).Add(ym(rf(a, one)))), // v4
		},
	}
}

// combination is sum c_i v_i for rational constants c (nil = 0).
func (fx wvm8jFixture) combination(cs ...*big.Rat) *AlgebraicFunction {
	out := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), fx.ext)
	for i, c := range cs {
		if c != nil {
			out = out.Add(fx.vecs[i].Scale(polynomial.NewRationalConst(c)))
		}
	}
	return out
}

// TestConstantCombinationActiveBlocksWvm8j: which unknowns and which powers of y survive.
func TestConstantCombinationActiveBlocksWvm8j(t *testing.T) {
	fx := newWvm8jFixture()
	r := func(n int64) *big.Rat { return big.NewRat(n, 1) }
	yOnly := fx.combination(nil, nil, r(3), r(-2)) // 3y/x - 2y
	both := fx.combination(r(1), nil, r(1))        // 1/x + y/x
	unsupported := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), fx.ext)
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), fx.ext)

	for _, tc := range []struct {
		name       string
		vecs       []*AlgebraicFunction
		target     *AlgebraicFunction
		wantActive []int
		wantExps   []int
	}{
		{"target at y^1, decoupled span: the y^0 block drops", fx.vecs[:4], yOnly, []int{2, 3}, []int{1}},
		{"a mixed vector couples the blocks", fx.vecs, yOnly, []int{0, 1, 2, 3, 4}, []int{0, 1}},
		{"target at both powers keeps both", fx.vecs[:4], both, []int{0, 1, 2, 3}, []int{0, 1}},
		{"zero target keeps nothing", fx.vecs[:4], zero, nil, nil},
		{"target where no vector reaches stays, with no unknowns", fx.vecs[:2], unsupported, nil, []int{1}},
		{"a nil vector is a zero vector", []*AlgebraicFunction{nil, fx.vecs[2]}, yOnly, []int{1}, []int{1}},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			active, exps := constantCombinationActiveBlocks(tc.vecs, tc.target)
			if !reflect.DeepEqual(active, tc.wantActive) || !reflect.DeepEqual(exps, tc.wantExps) {
				t.Fatalf("active %v, exps %v; want %v, %v", active, exps, tc.wantActive, tc.wantExps)
			}
		})
	}
}

// TestSolveLinearCombinationDropsZeroBlocksWvm8j: the reduced solve agrees with the full solve on
// solvability, and every solution it returns reproduces the target exactly.
func TestSolveLinearCombinationDropsZeroBlocksWvm8j(t *testing.T) {
	fx := newWvm8jFixture()
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	yOverX2 := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(one, x.Mul(x)), 1), fx.ext)

	for _, tc := range []struct {
		name     string
		vecs     []*AlgebraicFunction
		target   *AlgebraicFunction
		solvable bool
	}{
		{"y^1 target in the y^1 span", fx.vecs[:4], fx.combination(nil, nil, r(3, 1), r(-2, 7)), true},
		{"y^1 target outside the span", fx.vecs[:4], yOverX2, false},
		{"both powers", fx.vecs[:4], fx.combination(r(5, 1), r(-1, 2), r(1, 1)), true},
		{"coupled by a mixed vector", fx.vecs, fx.combination(nil, r(-1, 1), nil, nil, r(1, 1)), true},
		{"coupled, y^1 part alone", fx.vecs, fx.combination(nil, nil, r(2, 1), r(1, 1)), true},
		{"zero target", fx.vecs[:4], NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), fx.ext), true},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			for _, drop := range []bool{false, true} {
				prev := solveLinearCombinationDropsZeroBlocks
				solveLinearCombinationDropsZeroBlocks = drop
				sol, ok := solveLinearCombination(tc.vecs, tc.target, fx.ext, fx.D)
				solveLinearCombinationDropsZeroBlocks = prev
				if ok != tc.solvable {
					t.Fatalf("drop=%v: solvable %v, want %v", drop, ok, tc.solvable)
				}
				if !ok {
					continue
				}
				if len(sol) != len(tc.vecs) {
					t.Fatalf("drop=%v: %d coefficients for %d vectors", drop, len(sol), len(tc.vecs))
				}
				sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), fx.ext)
				for i, c := range sol {
					if c != nil && !c.IsZero() {
						sum = sum.Add(tc.vecs[i].Scale(c))
					}
				}
				if !sum.Rep.Sub(tc.target.Rep).IsZero() {
					t.Fatalf("drop=%v: sum c_i v_i = %v, want %v (c = %v)", drop, sum.Rep, tc.target.Rep, sol)
				}
			}
		})
	}
}

// TestSolveLinearCombinationDeclinesNilVectorWvm8j: a nil vector is a derivative the caller failed
// to compute (IntegrateViaRiemannRoch leaves derivs[i] nil when b.Deriv errors). The solve must
// decline rather than treat it as zero, even when the rest of the span reaches the target.
func TestSolveLinearCombinationDeclinesNilVectorWvm8j(t *testing.T) {
	fx := newWvm8jFixture()
	target := fx.combination(nil, nil, big.NewRat(3, 1)) // 3y/x, in the span of v2 alone
	for _, drop := range []bool{false, true} {
		prev := solveLinearCombinationDropsZeroBlocks
		solveLinearCombinationDropsZeroBlocks = drop
		sol, ok := solveLinearCombination([]*AlgebraicFunction{nil, fx.vecs[2]}, target, fx.ext, fx.D)
		solveLinearCombinationDropsZeroBlocks = prev
		if ok {
			t.Fatalf("drop=%v: solved over a nil vector (c = %v), want a decline", drop, sol)
		}
	}
}

// TestIntegrateViaRiemannRochDropsZeroBlocksWvm8j: the elimination fires inside the real
// Riemann-Roch search, not only on hand-built systems. On y^2 = x^3 + x (genus 1) the span's
// derivatives each sit at one power of y, so an anti-invariant integrand (target at y^1 only) never
// builds the y^0 block, an integrand in Q(x) never builds the y^1 block, and a mixed one keeps both.
// Every antiderivative found differentiates back to the integrand.
func TestIntegrateViaRiemannRochDropsZeroBlocksWvm8j(t *testing.T) {
	fx := newWvm8jFixture()
	basis, err := ComputeIntegralBasis(fx.ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xy := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y",
		polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), one), 1), fx.ext)
	dxy, err := xy.Deriv(nil) // y*(5x^2+3)/(2(x^2+1))
	if err != nil {
		t.Fatalf("derivative of x*y: %v", err)
	}
	oneF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), fx.ext)

	for _, tc := range []struct {
		name        string
		f           *AlgebraicFunction
		wantPowers  int
		wantDropped bool
	}{
		{"anti-invariant d(x*y)/dx: only y^1", dxy, 1, true},
		{"1, in Q(x): only y^0", oneF, 1, true},
		// Both powers stay; one unknown still drops: the constant basis function, whose derivative
		// is the zero vector and so occurs at no power at all.
		{"mixed 1 + d(x*y)/dx: both powers", oneF.Add(dxy), 2, true},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			type solve struct{ n, kn, p, kp int }
			var solves []solve
			solveLinearCombinationTrace = func(n, kn, p, kp int) { solves = append(solves, solve{n, kn, p, kp}) }
			defer func() { solveLinearCombinationTrace = nil }()
			anti, err := IntegrateViaRiemannRoch(tc.f, basis, nil)
			if err != nil || anti == nil {
				t.Fatalf("no antiderivative (err %v)", err)
			}
			d, err := anti.Deriv(nil)
			if err != nil || !d.Rep.Sub(tc.f.Rep).IsZero() {
				t.Fatalf("antiderivative %v differentiates to %v, want %v (err %v)", anti.Rep, d, tc.f.Rep, err)
			}
			if len(solves) == 0 {
				t.Fatalf("the search never reached solveLinearCombination")
			}
			s := solves[len(solves)-1]
			if s.p != 2 || s.kp != tc.wantPowers {
				t.Errorf("powers %d -> %d, want 2 -> %d", s.p, s.kp, tc.wantPowers)
			}
			if dropped := s.kn < s.n; dropped != tc.wantDropped {
				t.Errorf("unknowns %d -> %d: dropped=%v, want %v", s.n, s.kn, dropped, tc.wantDropped)
			}
			t.Logf("unknowns %d -> %d, powers %d -> %d; antiderivative %v", s.n, s.kn, s.p, s.kp, anti.Rep)
		})
	}
}
