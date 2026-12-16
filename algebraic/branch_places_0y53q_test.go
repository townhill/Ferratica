package algebraic

// Regressions for Ferratica-0y53q.6 (review finding A3) and 0y53q.7 (A4).
//
// A4: the Puiseux places over a rational point x = a found characteristic roots over Q only, and
// the fallback emitted the DOUBLE root 0 of F(a, y) as an unramified branch: on y^2 = x^3 - x above
// x = 0 the place set was one bogus e = 1 "place", sum e = 1 of 2 (Stichtenoth Prop 3.7.3, printed
// p.122: one place, e = 2, f = 1). The places are now certified by the Newton polygon of
// F(x + a, y): one place per irreducible factor of each squarefree residual polynomial, e from the
// slope, f from the factor degree (finite_point_places.go), so sum e f = n (Thm 3.1.11).
//
// A3: the residue divisor demanded ord_P(A - c D') >= e_P at a branch place, where Trager's
// condition (Thm 5.2 / Prop 5.3, printed pp.275, 277) is order ONE in the local uniformizer, so the
// place over x = 0 of y^2 = x^3 + k x was dropped from the residue divisor of
// D(2y + log(3x + 2y)) and 1/(2x) was left unintegrated; with A4 unfixed the place was not even
// enumerated for k = -1, 2, 3, -4.

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"testing"

	"ferratica/polynomial"
)

// bpModel builds the extension sum_j coeffs[j](x) y^j (coefficients as x-coefficient lists).
func bpModel(coeffs ...[]int64) *AlgebraicExtension {
	rep := polynomial.NewPolyOverFieldZero()
	for j, cs := range coeffs {
		p := tyPolyX(cs...)
		if p.IsZero() {
			continue
		}
		rf := polynomial.NewRationalFunc(p, polynomial.NewPolyConst(big.NewRat(1, 1)))
		if j == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(rf))
		} else {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y", rf, j))
		}
	}
	return NewAlgebraicExtension(rep, "x", "y")
}

type bpEF struct{ e, f int }

func bpPlaceProfile(places *PuiseuxPlaceCollection) []bpEF {
	var out []bpEF
	for _, pl := range places.Places {
		out = append(out, bpEF{pl.Ramification, pl.residueDegreeOrOne()})
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].e != out[j].e {
			return out[i].e < out[j].e
		}
		return out[i].f < out[j].f
	})
	return out
}

// TestNewtonCertifiedPlacesAboveRationalPoint: the place sets of A4 and the families around it,
// against hand-derived (e, f) profiles. Every set must be certified complete with sum e f = n,
// and every place of residue degree 1 must carry a branch that satisfies the curve.
func TestNewtonCertifiedPlacesAboveRationalPoint(t *testing.T) {
	cases := []struct {
		name   string
		ext    func(t *testing.T) *AlgebraicExtension
		a      int64
		want   []bpEF
		scaled bool // the (single) ramified place needs a scaled uniformizer
	}{
		// A4 as reported: y^2 = x^3 + k x with v(radicand) = 1 at the point and the residual root
		// lambda = radicand'(a) not a square: one place, e = 2, f = 1 -- never an e = 1 branch.
		{"y^2=x^3-x @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, -1, 0, 1) }, 0, []bpEF{{2, 1}}, true},
		{"y^2=x^3-x @1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, -1, 0, 1) }, 1, []bpEF{{2, 1}}, true},
		{"y^2=x^3-x @-1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, -1, 0, 1) }, -1, []bpEF{{2, 1}}, true},
		{"y^2=x^3+1 @-1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 1, 0, 0, 1) }, -1, []bpEF{{2, 1}}, true},
		{"y^2=x^3+2x @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, 2, 0, 1) }, 0, []bpEF{{2, 1}}, true},
		{"y^2=x^3+3x @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, 3, 0, 1) }, 0, []bpEF{{2, 1}}, true},
		{"y^2=x^3-4x @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, -4, 0, 1) }, 0, []bpEF{{2, 1}}, true},
		// Rational residual root that is a square: the historic rational branch y = x^(1/2).
		{"y^2=x^3+x @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, 1, 0, 1) }, 0, []bpEF{{2, 1}}, false},
		{"y^2=1-x^2 @1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 1, 0, -1) }, 1, []bpEF{{2, 1}}, true},
		// Ramified of index 3 with lambda not a cube.
		{"y^3=2x^2 @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 3, 0, 0, 2) }, 0, []bpEF{{3, 1}}, true},
		{"y^3=x^3-1 @1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 3, -1, 0, 0, 1) }, 1, []bpEF{{3, 1}}, true},
		// Irreducible residual factor of degree 2: residue degree 2.
		{"y^2=x+2 @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 2, 1) }, 0, []bpEF{{1, 2}}, false},
		{"y^3=x @1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 3, 0, 1) }, 1, []bpEF{{1, 1}, {1, 2}}, false},
		{"y^4=x^4+3x^2+1 @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 4, 1, 0, 3, 0, 1) }, 0, []bpEF{{1, 1}, {1, 1}, {1, 2}}, false},
		{"y^3=x^3+x+1 @-1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 3, 1, 1, 0, 1) }, -1, []bpEF{{1, 1}, {1, 2}}, false},
		// Ramified AND of residue degree 2: y^4 = 3x^2, chi = Z^2 - 3 on the slope-1/2 segment.
		{"y^4=3x^2 @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 4, 0, 0, 3) }, 0, []bpEF{{2, 2}}, false},
		// Irreducible residual factor of degree 3.
		{"y^3=x^2+1 @1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 3, 1, 0, 1) }, 1, []bpEF{{1, 3}}, false},
		{"y^6=2x^3 @0", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 6, 0, 0, 0, 2) }, 0, []bpEF{{2, 3}}, false},
		// Completely split.
		{"y^3-y=x @0", func(t *testing.T) *AlgebraicExtension { return bpModel([]int64{0, -1}, []int64{-1}, nil, []int64{1}) }, 0, []bpEF{{1, 1}, {1, 1}, {1, 1}}, false},
		{"y^2=x @1", func(t *testing.T) *AlgebraicExtension { return tyCurve(t, 2, 0, 1) }, 1, []bpEF{{1, 1}, {1, 1}}, false},
		// Two segments: y^3 + y^2 = x has the ramified place y ~ x^(1/2) and y = -1.
		{"y^3+y^2=x @0", func(t *testing.T) *AlgebraicExtension { return bpModel([]int64{0, -1}, nil, []int64{1}, []int64{1}) }, 0, []bpEF{{1, 1}, {2, 1}}, false},
		// Spurious c = 0 roots in the historic enumeration: y^4 + x^2 y^2 - x^6.
		{"y^4+x^2y^2-x^6 @0", func(t *testing.T) *AlgebraicExtension {
			return bpModel([]int64{0, 0, 0, 0, 0, 0, -1}, nil, []int64{0, 0, 1}, nil, []int64{1})
		}, 0, []bpEF{{1, 1}, {1, 1}, {1, 2}}, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := tc.ext(t)
			n := ext.MinimalPoly.Degree()
			places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(tc.a, 1)))
			if err != nil || places == nil {
				t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
			}
			if err := places.RequireComplete(); err != nil {
				t.Fatalf("not certified complete: %v", err)
			}
			got := bpPlaceProfile(places)
			if fmt.Sprint(got) != fmt.Sprint(tc.want) {
				t.Fatalf("places (e, f) = %v, want %v", got, tc.want)
			}
			sum := 0
			for _, pl := range places.Places {
				sum += pl.Ramification * pl.residueDegreeOrOne()
				if pl.residueDegreeOrOne() == 1 {
					if pl.PuiseuxBranch == nil {
						t.Fatalf("a rational place has no branch")
					}
					if _, err := ensurePuiseuxPlaceCertified(pl, pl.Ramification+1); err != nil {
						t.Fatalf("the branch of a place with e=%d does not satisfy the curve: %v", pl.Ramification, err)
					}
				} else if pl.PuiseuxBranch != nil {
					t.Fatalf("a place of residue degree %d carries a rational branch", pl.ResidueDegree)
				}
				if tc.scaled && pl.Ramification > 1 && pl.UniformizerScale == nil {
					t.Fatalf("the ramified place should use a scaled uniformizer (irrational leading coefficient)")
				}
				if !tc.scaled && pl.UniformizerScale != nil {
					t.Fatalf("unexpected scaled uniformizer %v", pl.UniformizerScale)
				}
			}
			if sum != n || places.TotalRamification != n {
				t.Fatalf("sum e f = %d (recorded %d), want n = %d", sum, places.TotalRamification, n)
			}
		})
	}
}

// TestNewtonPlacesRequireCertifiedFactorization: a residual polynomial whose factorization is not
// certified (the bounded LLL degrade, forced here) leaves the collection incomplete
// (Ferratica-peu9), and a residual polynomial with a repeated factor declines.
func TestNewtonPlacesRequireCertifiedFactorization(t *testing.T) {
	ext := tyCurve(t, 3, 1, 0, 1) // y^3 = x^2 + 1 above x = 1: chi = Z^3 - 2
	restore := hessForceUncertifiedFactorizations()
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(1, 1)))
	restore()
	if err != nil || places == nil {
		t.Fatalf("ComputePuiseuxPlacesAbove: %v", err)
	}
	if places.IsComplete() {
		t.Fatalf("an uncertified residual factorization produced a complete place set")
	}
	if err := places.RequireComplete(); !errors.Is(err, ErrIncompletePlaceSet) {
		t.Fatalf("RequireComplete = %v, want ErrIncompletePlaceSet", err)
	}
	// Certified again: complete.
	resetNewtonPointMemo()
	again, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(1, 1)))
	if err != nil || again == nil || !again.IsComplete() {
		t.Fatalf("certified factorization: want a complete set, got %v", err)
	}
}

func bpFunc(ext *AlgebraicExtension, ys ...*polynomial.PolyMV) *AlgebraicFunction {
	return tyElem(ext, ys...)
}

// TestScaledUniformizerPlaceOrdersAndResidues: at the place over x = 0 of y^2 = x^3 + 2x the
// leading coefficient sqrt(2) is irrational, so the branch is written with x = 2 s^2,
// y = 2 s + ...; orders are those of the place (ord x = 2, ord y = 1) and residues carry the
// factor mu = 2 of dx = mu ds: res(dx/x) = 2 = e, res(dlog(3x + 2y)) = ord(3x + 2y) = 1. The same on
// y^3 = 2x^2 (e = 3, mu = 2, ord y = 2).
func TestScaledUniformizerPlaceOrdersAndResidues(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")
	type ordCase struct {
		name string
		f    func(*AlgebraicExtension) *AlgebraicFunction
		ord  int
	}
	type resCase struct {
		name string
		f    func(*testing.T, *AlgebraicExtension) *AlgebraicFunction
		res  *big.Rat
	}
	dlog := func(u func(*AlgebraicExtension) *AlgebraicFunction) func(*testing.T, *AlgebraicExtension) *AlgebraicFunction {
		return func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction {
			return tyMixed(t, bpFunc(e), u(e), big.NewRat(1, 1), D)
		}
	}
	inv := func(p *polynomial.PolyMV) func(*testing.T, *AlgebraicExtension) *AlgebraicFunction {
		return func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction {
			f, err := bpFunc(e, p).Inv()
			if err != nil {
				t.Fatalf("inverse: %v", err)
			}
			return f
		}
	}
	curves := []struct {
		name string
		ext  *AlgebraicExtension
		e    int
		ords []ordCase
		ress []resCase
	}{
		{"y^2=x^3+2x", radicalExtension(t, 2, tyPolyX(0, 2, 0, 1)), 2,
			[]ordCase{
				{"x", func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, tyPolyX(0, 1)) }, 2},
				{"y", func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, nil, tyPolyX(1)) }, 1},
				{"3x+2y", func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, tyPolyX(0, 3), tyPolyX(2)) }, 1},
				{"x^2+y", func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, tyPolyX(0, 0, 1), tyPolyX(1)) }, 1},
				{"1/y", func(e *AlgebraicExtension) *AlgebraicFunction { f, _ := bpFunc(e, nil, tyPolyX(1)).Inv(); return f }, -1},
			},
			[]resCase{
				{"dx/x", inv(tyPolyX(0, 1)), big.NewRat(2, 1)},
				{"dx/y", func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction {
					f, err := bpFunc(e, nil, tyPolyX(1)).Inv()
					if err != nil {
						t.Fatal(err)
					}
					return f
				}, big.NewRat(0, 1)},
				{"dlog(3x+2y)", dlog(func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, tyPolyX(0, 3), tyPolyX(2)) }), big.NewRat(1, 1)},
				{"dlog(y)", dlog(func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, nil, tyPolyX(1)) }), big.NewRat(1, 1)},
			}},
		{"y^3=2x^2", radicalExtension(t, 3, tyPolyX(0, 0, 2)), 3,
			[]ordCase{
				{"x", func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, tyPolyX(0, 1)) }, 3},
				{"y", func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, nil, tyPolyX(1)) }, 2},
				{"y^2/x", func(e *AlgebraicExtension) *AlgebraicFunction {
					f := bpFunc(e, nil, nil, tyPolyX(1))
					xi, _ := bpFunc(e, tyPolyX(0, 1)).Inv()
					return f.Mul(xi)
				}, 1},
			},
			[]resCase{
				{"dx/x", inv(tyPolyX(0, 1)), big.NewRat(3, 1)},
				{"dlog(y)", dlog(func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, nil, tyPolyX(1)) }), big.NewRat(2, 1)},
				{"dlog(y + x)", dlog(func(e *AlgebraicExtension) *AlgebraicFunction { return bpFunc(e, tyPolyX(0, 1), tyPolyX(1)) }), big.NewRat(2, 1)},
			}},
	}
	for _, cv := range curves {
		places, err := ComputePuiseuxPlacesAbove(cv.ext, polynomial.NewRationalZero())
		if err != nil || places == nil || len(places.Places) != 1 || !places.IsComplete() {
			t.Fatalf("%s: want one complete place over 0: %v", cv.name, err)
		}
		pl := places.Places[0]
		if pl.UniformizerScale == nil || pl.Ramification != cv.e {
			t.Fatalf("%s: want a scaled place of ramification %d, got e=%d mu=%v", cv.name, cv.e, pl.Ramification, pl.UniformizerScale)
		}
		if _, err := CertifyPuiseuxPlace(pl, 2*cv.e+2); err != nil {
			t.Fatalf("%s: the scaled branch fails the curve: %v", cv.name, err)
		}
		for _, oc := range cv.ords {
			f := oc.f(cv.ext)
			v, err := pl.PuiseuxValuation(f)
			if err != nil || v != oc.ord {
				t.Errorf("%s: ord(%s) = %d (%v), want %d", cv.name, oc.name, v, err, oc.ord)
			}
			vals, err := places.exactValuations(f)
			if err != nil || vals[0] != oc.ord {
				t.Errorf("%s: exactValuations(%s) = %v (%v), want %d", cv.name, oc.name, vals, err, oc.ord)
			}
		}
		for _, rc := range cv.ress {
			res, err := computePuiseuxResidue(rc.f(t, cv.ext), pl, D)
			if err != nil {
				t.Errorf("%s: residue of %s: %v", cv.name, rc.name, err)
				continue
			}
			got, ok := ratFromConstRationalFunc(res)
			if !ok || got.Cmp(rc.res) != 0 {
				t.Errorf("%s: residue of %s = %v, want %v", cv.name, rc.name, res, rc.res)
			}
		}
	}
}

// TestExactValuationsNormComplement: over x = 1 on y^3 = x the places are y = 1 (degree 1) and the
// degree-2 place y^2 + y + 1 = 0 (no rational branch). Its order comes from
// v_{x-1}(N(g)) = sum f_P ord_P(g).
func TestExactValuationsNormComplement(t *testing.T) {
	ext := tyCurve(t, 3, 0, 1)
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(1, 1)))
	if err != nil || places == nil || !places.IsComplete() || len(places.Places) != 2 || places.Places[1].ResidueDegree != 2 {
		t.Fatalf("want the complete set {y = 1, degree-2 place}: %v", err)
	}
	for _, tc := range []struct {
		name string
		g    *AlgebraicFunction
		want []int
	}{
		{"y - 1", tyElem(ext, tyPolyX(-1), tyPolyX(1)), []int{1, 0}},
		{"y^2 + y + 1", tyElem(ext, tyPolyX(1), tyPolyX(1), tyPolyX(1)), []int{0, 1}},
		{"x - 1", tyElem(ext, tyPolyX(-1, 1)), []int{1, 1}},
		{"(y^2 + y + 1)^2 / (y - 1)", func() *AlgebraicFunction {
			a := tyElem(ext, tyPolyX(1), tyPolyX(1), tyPolyX(1))
			b, err := tyElem(ext, tyPolyX(-1), tyPolyX(1)).Inv()
			if err != nil {
				t.Fatal(err)
			}
			return a.Mul(a).Mul(b)
		}(), []int{-1, 2}},
	} {
		vals, err := places.exactValuations(tc.g)
		if err != nil || fmt.Sprint(vals) != fmt.Sprint(tc.want) {
			t.Errorf("ord(%s) = %v (%v), want %v", tc.name, vals, err, tc.want)
		}
		// valuationAtPlaceWithPuiseux reads the same numbering.
		for idx, want := range tc.want {
			v, err := valuationAtPlaceWithPuiseux(tc.g, Place{Kind: PlaceFinite, Prime: linearPrime("x", 1), BranchIdx: idx},
				&IntegralBasis{Extension: ext})
			if err != nil || v != want {
				t.Errorf("valuationAtPlaceWithPuiseux(%s, Place{x-1,%d}) = %d (%v), want %d", tc.name, idx, v, err, want)
			}
		}
	}
}

// TestExactValuationsTwoNonRationalPlaces: over x = 0 on y^4 = x + 4 both places have residue
// degree 2 (y^2 = 2 and y^2 = -2), so the norm alone cannot separate them; each is a simple residue
// factor of F(0, Y) and its order is read by Hess's unramified local test.
// (y^2 - 2)(y^2 + 2) = x, so ord(y^2 - 2) is 1 at the first place and 0 at the second.
func TestExactValuationsTwoNonRationalPlaces(t *testing.T) {
	ext := tyCurve(t, 4, 4, 1)
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil || places == nil || !places.IsComplete() || len(places.Places) != 2 {
		t.Fatalf("want two complete places over x = 0: %v", err)
	}
	minus := -1 // the place y^2 = 2
	for i, pl := range places.Places {
		if pl.ResidueDegree != 2 || pl.PuiseuxBranch != nil {
			t.Fatalf("place %d: residue degree %d, branch %v", i, pl.ResidueDegree, pl.PuiseuxBranch)
		}
		if c0, ok := ratOfPOFCoeff(pl.newton.psi, 0); ok && c0.Cmp(big.NewRat(-2, 1)) == 0 {
			minus = i
		}
	}
	if minus < 0 {
		t.Fatalf("no place with residue factor c^2 - 2")
	}
	g := tyElem(ext, tyPolyX(-2), nil, tyPolyX(1)) // y^2 - 2
	vals, err := places.exactValuations(g)
	if err != nil {
		t.Fatalf("exactValuations: %v", err)
	}
	for i, v := range vals {
		want := 0
		if i == minus {
			want = 1
		}
		if v != want {
			t.Errorf("ord(y^2 - 2) at place %d = %d, want %d", i, v, want)
		}
	}
	// x = (y^2 - 2)(y^2 + 2) has order 1 at both; 1/x has order -1.
	xi, err := tyElem(ext, tyPolyX(0, 1)).Inv()
	if err != nil {
		t.Fatal(err)
	}
	if vals, err := places.exactValuations(xi); err != nil || fmt.Sprint(vals) != "[-1 -1]" {
		t.Errorf("ord(1/x) = %v (%v), want [-1 -1]", vals, err)
	}
}

// TestResidueDivisorDeclinesOnIncompletePlaces: over a pole prime whose place set cannot be
// certified ((y - x)^2 = x^3 above x = 0) the residue divisor is UNDECIDED -- never THE divisor,
// and never the norm-only guess of residueDivisorFromIdeal. What comes back is at most a
// CANDIDATE, tagged errResidueDivisorCandidateOnly, which only logTermFromResidueDivisor uses (for
// a generator search whose verdicts it discards).
func TestResidueDivisorDeclinesOnIncompletePlaces(t *testing.T) {
	ext := bpModel([]int64{0, 0, 1, -1}, []int64{0, -2}, []int64{1}) // y^2 - 2xy + x^2 - x^3
	basis := &IntegralBasis{Extension: ext}
	denom := polynomial.NewPolyOverFieldVar("x")
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	D := polynomial.CreateBaseDiffOperator("x")
	A := tyElem(ext, nil, tyPolyX(1))
	for _, c := range []int64{1, 2} {
		cRF := polynomial.NewRationalConst(big.NewRat(c, 1))
		if div, err := residueDivisorWithPuiseux(A, DPrime, denom, basis, cRF, D); !errors.Is(err, ErrResidueDivisorUndecided) ||
			!errors.Is(err, errResidueDivisorCandidateOnly) {
			t.Errorf("c=%d: residueDivisorWithPuiseux = %v, %v; want a candidate-only ErrResidueDivisorUndecided", c, div, err)
		}
		if div, err := residueDivisorForClass(A, DPrime, denom, basis, cRF, D, 1); !errors.Is(err, ErrResidueDivisorUndecided) {
			t.Errorf("c=%d: residueDivisorForClass = %v, %v; want the decline, not the ideal fallback", c, div, err)
		}
		if term, ok, err := logTermFromResidueDivisor(A, DPrime, denom, basis, cRF, D); err != nil {
			t.Errorf("c=%d: logTermFromResidueDivisor reported %v from a candidate divisor; want no verdict", c, err)
		} else if ok {
			t.Logf("c=%d: candidate generator %v (left to the exact derivative gate)", c, term.Argument)
		}
		if errors.Is(ErrResidueDivisorUndecided, ErrNonElementaryLogPart) {
			t.Fatalf("the decline must never read as a non-elementary verdict")
		}
	}
}

// bpA3Integrand is D(c*y + log(a x + b y)) on y^2 = x^3 + k x. a x + b y has a simple zero at the
// branch place over x = 0 (ord x = 2, ord y = 1), so the integrand has residue 1 there.
func bpA3Integrand(t *testing.T, k int64, c *big.Rat, a, b int64) (*AlgebraicFunction, *polynomial.DiffOperator) {
	t.Helper()
	ext := tyCurve(t, 2, 0, k, 0, 1)
	D := polynomial.CreateBaseDiffOperator("x")
	cy := polynomial.NewPolyConst(new(big.Rat).Set(c))
	v := tyElem(ext, nil, cy)
	u := tyElem(ext, tyPolyX(0, a), tyPolyX(b))
	return tyMixed(t, v, u, big.NewRat(1, 1), D), D
}

// TestA3BranchPlaceResidueFamily: the review's family (k = 1, 4, 9: rational branch; k = -1, 2, 3,
// -4: irrational leading coefficient) and variations in c, a, b. Each must integrate and verify
// EXACTLY in the function field.
func TestA3BranchPlaceResidueFamily(t *testing.T) {
	for _, k := range []int64{1, 4, 9, -1, 2, 3, -4} {
		t.Run(fmt.Sprintf("D(2y+log(3x+2y)) on y^2=x^3%+dx", k), func(t *testing.T) {
			h, D := bpA3Integrand(t, k, big.NewRat(2, 1), 3, 2)
			res, err := IntegrateWithField(h, nil, D, nil)
			if err != nil {
				t.Fatalf("IntegrateWithField: %v", err)
			}
			tyAssertExactPrimitive(t, h, res, D)
		})
	}
	for _, v := range []struct {
		k    int64
		c    *big.Rat
		a, b int64
	}{
		{5, big.NewRat(1, 1), 1, 1},
		{-2, big.NewRat(-3, 1), -2, 5},
		{6, big.NewRat(1, 2), 4, -3},
		{-3, big.NewRat(2, 3), 1, 2},
		{7, big.NewRat(-1, 1), 5, 1},
	} {
		t.Run(fmt.Sprintf("D(%s*y+log(%dx%+dy)) on y^2=x^3%+dx", v.c.RatString(), v.a, v.b, v.k), func(t *testing.T) {
			h, D := bpA3Integrand(t, v.k, v.c, v.a, v.b)
			res, err := IntegrateWithField(h, nil, D, nil)
			if err != nil {
				t.Fatalf("IntegrateWithField: %v", err)
			}
			tyAssertExactPrimitive(t, h, res, D)
		})
	}
}

// TestA3RamifiedNonlinearPrimeResidue: the analogue over a NONLINEAR prime. On y^2 = x^3 + k x
// (x^2 + k irreducible) u = y + x^3 + k x vanishes to order one at the branch place over x^2 + k
// (e = 2), at the branch place over x = 0 and over x^3 + k x - 1, so D(2y + log u) has residue 1 at
// a ramified place of residue degree 2. The residue-divisor test there used to demand that the
// residue factor y divide A - c D' to order e (review finding A3, the analogous test).
func TestA3RamifiedNonlinearPrimeResidue(t *testing.T) {
	for _, k := range []int64{2, 3, -2} {
		t.Run(fmt.Sprintf("D(2y+log(y+x^3%+dx)) on y^2=x^3%+dx", k, k), func(t *testing.T) {
			ext := tyCurve(t, 2, 0, k, 0, 1)
			D := polynomial.CreateBaseDiffOperator("x")
			v := tyElem(ext, nil, tyPolyX(2))
			u := tyElem(ext, tyPolyX(0, k, 0, 1), tyPolyX(1))
			h := tyMixed(t, v, u, big.NewRat(1, 1), D)
			res, err := IntegrateWithField(h, nil, D, nil)
			if err != nil {
				t.Fatalf("IntegrateWithField: %v", err)
			}
			tyAssertExactPrimitive(t, h, res, D)
		})
	}
}

// TestResidueDivisorRamifiedNonlinearPrimeOrderOne pins the nonlinear-prime analogue of A3 at the
// unit level. On y^2 = x^3 + 2x the prime x^2 + 2 has ONE place, totally ramified (e = 2, Eisenstein:
// v(x^3 + 2x) = 1), whose residue factor is y with multiplicity 2 in F mod (x^2 + 2). With
// D = x^2 + 2, D' = 2x, the place belongs to D_c iff ord_P(A - c D') >= 1: for A = y, c = 0 the
// order is 1 -- the old test demanded that y^2 divide A - c D' modulo the prime and dropped it.
func TestResidueDivisorRamifiedNonlinearPrimeOrderOne(t *testing.T) {
	ext := tyCurve(t, 2, 0, 2, 0, 1)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	prime := polynomial.NewPolyOverFieldVar("x").Mul(polynomial.NewPolyOverFieldVar("x")).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	DPrime := polynomial.NewPolyOverFieldVar("x").Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	D := polynomial.CreateBaseDiffOperator("x")
	zero := polynomial.NewRationalConst(big.NewRat(0, 1))
	for _, tc := range []struct {
		name string
		A    *AlgebraicFunction
		want bool
	}{
		{"A = y", tyElem(ext, nil, tyPolyX(1)), true},
		{"A = x y", tyElem(ext, nil, tyPolyX(0, 1)), true},
		{"A = y + 1", tyElem(ext, tyPolyX(1), tyPolyX(1)), false},
	} {
		div, err := residueDivisorWithPuiseux(tc.A, DPrime, prime, basis, zero, D)
		if err != nil || div == nil {
			t.Fatalf("%s: residueDivisorWithPuiseux: %v", tc.name, err)
		}
		got := len(div.Coeffs) == 1
		for pl, k := range div.Coeffs {
			if pl.Prime == nil || pl.Prime.Degree() != 2 || pl.BranchIdx != 0 || k != 1 {
				t.Errorf("%s: unexpected divisor entry %v -> %d", tc.name, pl, k)
			}
		}
		if got != tc.want || (!tc.want && len(div.Coeffs) != 0) {
			t.Errorf("%s: divisor %v, want the ramified place: %v", tc.name, div.Coeffs, tc.want)
		}
	}
}

// TestDegreeOneModelPlaces: a degree-1 model -- a linear component y, y - 1 or x y - 1 of a function
// algebra (Schultz §7) -- is Q(x) itself, so every point has exactly one place, e = f = 1, and the
// set is complete. The Newton certificate first read the model y as "zero constant coefficient,
// reducible", which made the residue-at-infinity suppression stand down and the log part of the
// ZERO integrand on y(y - 1) fail (TestIntegrateOnFunctionAlgebra_UsesComputedIntegralBases).
func TestDegreeOneModelPlaces(t *testing.T) {
	for _, tc := range []struct {
		name string
		ext  *AlgebraicExtension
		a    int64
	}{
		{"y @0", bpModel(nil, []int64{1}), 0},
		{"y @3", bpModel(nil, []int64{1}), 3},
		{"y-1 @0", bpModel([]int64{-1}, []int64{1}), 0},
		{"xy-1 @0", bpModel([]int64{-1}, []int64{0, 1}), 0},
		{"xy-1 @2", bpModel([]int64{-1}, []int64{0, 1}), 2},
	} {
		places, err := ComputePuiseuxPlacesAbove(tc.ext, polynomial.NewRationalConst(big.NewRat(tc.a, 1)))
		if err != nil || places == nil {
			t.Fatalf("%s: %v", tc.name, err)
		}
		if err := places.RequireComplete(); err != nil {
			t.Errorf("%s: not complete: %v", tc.name, err)
			continue
		}
		if got := bpPlaceProfile(places); fmt.Sprint(got) != "[{1 1}]" {
			t.Errorf("%s: places %v, want one place e = f = 1", tc.name, got)
		}
		if places.Places[0].PuiseuxBranch == nil {
			t.Errorf("%s: the place has no branch", tc.name)
		}
	}
	// The component integrals themselves: 0 and 1/(x+1) on y(y - 1).
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	T := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(-1, 1)), 1))
	ext := NewAlgebraicExtension(T, "x", "y")
	D := polynomial.CreateBaseDiffOperator("x")
	for _, f := range []*AlgebraicFunction{
		NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext),
		NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			polynomial.NewPolyConst(big.NewRat(1, 1)), tyPolyX(1, 1))), ext),
	} {
		algebra, ok := DetectFunctionAlgebra(ext)
		if !ok {
			t.Fatalf("y(y-1) not detected as a function algebra")
		}
		res, err := IntegrateOnFunctionAlgebra(f, algebra, D, polynomial.NewDifferentialField("x"))
		if err != nil || res == nil || !res.IsElementary {
			t.Errorf("IntegrateOnFunctionAlgebra(%v): res=%v err=%v", f, res, err)
		}
	}
}
