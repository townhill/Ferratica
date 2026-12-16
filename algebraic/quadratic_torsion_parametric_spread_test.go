package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Tests for Ferratica-n1ixe: the integer points that pin a parametric torsion order must not
// all lie on one coordinate hyperplane.
//
// The fixture is the differential of RUBI 4.5.x sqrt(a+b*sec(x))/(c+d*sec(x)) in t = tan(x/2),
// written in x for t: 2y/((1 + x²)(c(x²−1) − d(x²+1))) on y² = ((a−b)x² − (a+b))(x² − 1). The shells are enumerated
// lexicographically, so the first three good points are (a, b, c, d) = (1, 2, 1, 3), (1, 2, 2, 3),
// (1, 2, 3, 1). On the hyperplane pair a = 1, b = 2 the class has order 2 for every c, d, while at
// (1, 3, 1, 2) it is non-torsion (order 2 mod 5, order 3 mod 13: Trager Cor 6.5). Stopping on the
// three agreeing points sent the generator search to l = 2 over Q(a, b, c, d), where it ran 108 s
// before its work budget declined it.

// spreadSecFixture is the differential above; withFrequency divides it by f, as sec(e+f*x) does.
func spreadSecFixture(t *testing.T, withFrequency bool) (*lbk5Fixture, *polynomial.PolyOverField) {
	t.Helper()
	a, b, c, d, x := i53aV("a"), i53aV("b"), i53aV("c"), i53aV("d"), i53aV("x")
	one := i53aC(1)
	x2 := x.Mul(x)
	M := a.Sub(b).Mul(x2).Sub(a.Add(b)).Mul(x2.Sub(one))
	den := c.Mul(x2.Sub(one)).Sub(d.Mul(x2.Add(one)))
	// dx = 2 dt/(1 + t²): the differential the core integrates, poles at t = ±i included.
	denom := x2.Add(one).Mul(den)
	if withFrequency {
		denom = denom.Mul(i53aV("f"))
	}
	fx := lbk5Curve(t, M, 2, i53aC(2), 1, denom)
	factors, err := factorResiduePolynomial(fx.Rz, fx.field)
	if err != nil {
		t.Fatalf("residue factorization: %v", err)
	}
	var orbit *polynomial.PolyOverField
	for _, f := range factors {
		if f == nil || f.Degree() < 1 || f.Const == nil || f.Const.IsZero() {
			continue
		}
		if orbit != nil {
			t.Fatalf("more than one nonzero residue orbit in %s", fx.Rz)
		}
		orbit = f
	}
	if orbit == nil {
		t.Fatalf("no nonzero residue orbit in %s", fx.Rz)
	}
	return fx, orbit
}

func spreadSecInput(fx *lbk5Fixture) parametricResidueInput {
	return parametricResidueInput{A: fx.A, DPrime: fx.DPrime, den: fx.den, Rz: fx.Rz, f: fx.h, basis: fx.basis, D: fx.D, field: fx.field}
}

// TestQuadraticTorsionParametricOrderBoundTrapIsReal pins the premise: the three points the
// lexicographic shells reach first agree on order 2, and the point that varies b is non-torsion.
func TestQuadraticTorsionParametricOrderBoundTrapIsReal(t *testing.T) {
	fx, orbit := spreadSecFixture(t, false)
	in := spreadSecInput(fx)
	in.skipInfinityResidues = true
	ctx, why := newParametricReductionContext(in)
	if ctx == nil {
		t.Fatalf("no reduction context: %s", why)
	}
	at := func(vals map[string]int) quadraticTorsionOrderBound {
		t.Helper()
		spec, status, reason := ctx.specialize(vals)
		if status == parametricSigmaBad || spec == nil {
			t.Fatalf("sigma %v rejected: %s", vals, reason)
		}
		assign := map[string]*big.Rat{}
		for k, v := range vals {
			assign[k] = big.NewRat(int64(v), 1)
		}
		bound, usable := parametricOrderAtSigma(orbit, spec, assign, 4)
		if !usable {
			t.Fatalf("sigma %v unusable", vals)
		}
		return bound
	}
	for _, cd := range [][2]int{{1, 3}, {2, 3}, {3, 1}} {
		bound := at(map[string]int{"a": 1, "b": 2, "c": cd[0], "d": cd[1]})
		if !bound.Pinned || bound.Order != 2 {
			t.Errorf("a=1 b=2 c=%d d=%d: %s, want order 2 pinned", cd[0], cd[1], bound.describe())
		}
	}
	if bound := at(map[string]int{"a": 1, "b": 3, "c": 1, "d": 2}); !bound.NonTorsion {
		t.Errorf("a=1 b=3 c=1 d=2: %s, want non-torsion", bound.describe())
	}
}

// TestQuadraticTorsionParametricOrderBoundSpreadsItsPoints: the bound proves the class non-torsion
// instead of pinning order 2 on points that share a and b. With the frequency f as a fifth parameter
// the eight good points of the budget all have a = 1, b = 2 unless points that do not advance the
// spread are skipped.
func TestQuadraticTorsionParametricOrderBoundSpreadsItsPoints(t *testing.T) {
	for _, withFrequency := range []bool{false, true} {
		fx, orbit := spreadSecFixture(t, withFrequency)
		bound := quadraticTorsionParametricOrderBound(orbit, spreadSecInput(fx), 4)
		if !bound.NonTorsion || bound.Pinned {
			t.Errorf("frequency=%v: bound = %s (pinned=%v order=%d), want non-torsion", withFrequency, bound.describe(), bound.Pinned, bound.Order)
		}
	}
}

// TestParametricPointsSpread is the stopping rule on its own.
func TestParametricPointsSpread(t *testing.T) {
	for _, tc := range []struct {
		pts  [][]int
		want bool
	}{
		{nil, false},
		{[][]int{{1}}, false},
		{[][]int{{1}, {2}}, true},
		{[][]int{{1, 2, 1, 3}, {1, 2, 2, 3}, {1, 2, 3, 1}}, false}, // a and b never vary
		{[][]int{{1, 2, 1, 3}, {1, 2, 2, 3}, {1, 3, 3, 1}}, false}, // a never varies
		{[][]int{{1, 2, 1, 3}, {2, 2, 2, 3}, {1, 3, 3, 1}}, true},
		{[][]int{{1, 2}, {2, 1}}, true},
	} {
		var s parametricPointSpread
		for _, pt := range tc.pts {
			s.add(pt)
		}
		if got := s.spread(); got != tc.want {
			t.Errorf("%v: spread = %v, want %v", tc.pts, got, tc.want)
		}
	}
	var s parametricPointSpread
	for _, c := range []struct {
		pt   []int
		want bool
	}{
		{[]int{1, 2, 1, 3}, true}, // nothing recorded yet
		{[]int{1, 2, 2, 3}, true}, // one point: any other point varies something
	} {
		if got := s.advances(c.pt); got != c.want {
			t.Errorf("advances(%v) = %v, want %v", c.pt, got, c.want)
		}
		s.add(c.pt)
	}
	for _, c := range []struct {
		pt   []int
		want bool
	}{
		{[]int{1, 2, 3, 3}, false}, // only c changes, and c has varied
		{[]int{1, 2, 2, 1}, true},  // d has not varied
		{[]int{1, 3, 1, 3}, true},  // b has not varied
	} {
		if got := s.advances(c.pt); got != c.want {
			t.Errorf("advances(%v) = %v, want %v", c.pt, got, c.want)
		}
	}
	for _, pt := range [][]int{{2, 3, 1, 1}} {
		s.add(pt)
	}
	if !s.spread() || !s.advances([]int{1, 2, 1, 3}) {
		t.Errorf("a spread set must advance every point (spread=%v)", s.spread())
	}
}
