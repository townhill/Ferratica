// riemann_roch_hess_test.go
//
// Tests for hessRiemannRochBasis (riemann_roch_hess.go): Hess's exact Riemann-Roch algorithm
// (JSC 33 (2002), pp.431-435). Helpers from riemann_roch_hyperelliptic_test.go (linearPrime,
// quadraticPrime, splitBranchIndices, mustDivisor) and class_group_bounds_reduction_test.go
// (buildHyperellipticBasis, polyFromCoeffs) are shared.
package algebraic

import (
	"math/big"
	"os"
	"testing"

	"ferratica/polynomial"
)

// hessRadicalBasis builds the integral basis of y^n = f(x).
func hessRadicalBasis(t *testing.T, n int, f *polynomial.PolyMV) *IntegralBasis {
	t.Helper()
	fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed for y^%d = %s: %v", n, f.String(), err)
	}
	return basis
}

// hessFlatten writes every element over one common denominator and returns the coefficient
// vectors (over Q) of the numerators, y-power by y-power, padded to a common length.
func hessFlatten(t *testing.T, fs []*AlgebraicFunction) [][]*big.Rat {
	t.Helper()
	if len(fs) == 0 {
		return nil
	}
	ext := fs[0].Extension
	n := ext.MinimalPoly.Degree()
	elems := make([]hessElem, len(fs))
	den := hzInt(1)
	maxDeg := 0
	for i, f := range fs {
		e, ok := hessElemFromAlg(f, ext.BaseVar, n)
		if !ok {
			t.Fatalf("hessFlatten: element %d has a coefficient outside Q(x)", i)
		}
		elems[i] = e
		den = hzLCM(den, e.den)
	}
	for i := range elems {
		quo, _, _ := hzDivMod(den, elems[i].den)
		for k := range elems[i].num {
			elems[i].num[k] = hzMul(elems[i].num[k], quo)
			if d := hzDeg(elems[i].num[k]); d > maxDeg {
				maxDeg = d
			}
		}
	}
	out := make([][]*big.Rat, len(fs))
	for i := range elems {
		row := make([]*big.Rat, n*(maxDeg+1))
		for k := 0; k < n; k++ {
			for d := 0; d <= maxDeg; d++ {
				row[k*(maxDeg+1)+d] = new(big.Rat).Set(hzCoef(elems[i].num[k], d))
			}
		}
		out[i] = row
	}
	return out
}

// hessRank is the rank over Q of the rows.
func hessRank(rows [][]*big.Rat) int {
	if len(rows) == 0 {
		return 0
	}
	m := len(rows[0])
	// rank = number of rows - dim of the left kernel; compute through the transpose's nullspace.
	trans := make([][]*big.Rat, m)
	for j := 0; j < m; j++ {
		trans[j] = make([]*big.Rat, len(rows))
		for i := range rows {
			trans[j][i] = rows[i][j]
		}
	}
	return len(rows) - len(rationalNullspaceBasis(trans, len(rows)))
}

// hessSpansEqual reports whether the two lists of elements span the same Q-vector space.
func hessSpansEqual(t *testing.T, a, b []*AlgebraicFunction) bool {
	t.Helper()
	all := append(append([]*AlgebraicFunction{}, a...), b...)
	rows := hessFlatten(t, all)
	ra := hessRank(rows[:len(a)])
	rb := hessRank(rows[len(a):])
	rall := hessRank(rows)
	return ra == rb && ra == rall
}

// polyAlgebraic builds the element c0 + c1*x + ... + (d0 + d1 x + ...)*y + ... from integer
// coefficient lists: coeffs[k] is the list of the coefficients of x^i in the y^k coefficient.
func polyAlgebraic(ext *AlgebraicExtension, coeffs [][]int64) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldZero()
	for k, cs := range coeffs {
		p := polynomial.NewPolyZero()
		for i, c := range cs {
			if c == 0 {
				continue
			}
			p = p.Add(polynomial.NewPolyMVTerm("x", i).Mul(polynomial.NewPolyConst(big.NewRat(c, 1))))
		}
		rf := polynomial.NewRationalFunc(p, polynomial.NewPolyConst(big.NewRat(1, 1)))
		if k == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(rf))
		} else {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y", rf, k))
		}
	}
	return NewAlgebraicFunction(rep, ext)
}

// ---------------------------------------------------------------------------------------
// Hess Example 6.3 (p.435): y^2 = x^3 + 1, D = 3*inf - P1, P1 = (2, 3). L(D) = <x-2, y-3>.
// ---------------------------------------------------------------------------------------

func TestHessExample63(t *testing.T) {
	basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	plus, _ := splitBranchIndices(t, ext, 2) // the branch y = +3 over x = 2
	P1 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 2), BranchIdx: plus}
	D := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(InfinitePlace(ext), 3)
		d.AddPlace(P1, -1)
	})
	space, vs, ds, ok, err := hessRiemannRochBasis(D, basis)
	if err != nil || !ok {
		t.Fatalf("hessRiemannRochBasis: ok=%v err=%v reason=%q", ok, err, hessDeclineReason(D, basis))
	}
	if len(space) != 2 {
		t.Fatalf("dim L(3inf - P1) = %d, want 2", len(space))
	}
	if len(vs) != 2 || ds[0] != 0 || ds[1] != 0 {
		t.Errorf("k[x]-invariants = %v, want [0 0] (Hess Example 6.3)", ds)
	}
	want := []*AlgebraicFunction{
		polyAlgebraic(ext, [][]int64{{-2, 1}}),   // x - 2
		polyAlgebraic(ext, [][]int64{{-3}, {1}}), // y - 3
	}
	if !hessSpansEqual(t, space, want) {
		t.Errorf("L(3inf - P1) is not spanned by {x-2, y-3}")
	}
}

// ---------------------------------------------------------------------------------------
// Exact oracle on y^n = x. The function field is Q(y) (x = y^n), so every place is a prime
// polynomial pi(y) (or y = infinity) and the divisor of r(y) = N/Dn is read off by exact
// polynomial valuations. This is independent of every local-ring computation in the code under
// test.
// ---------------------------------------------------------------------------------------

type hessOraclePlace struct {
	name  string
	place Place  // the repo's name for the place
	pi    hzPoly // the prime polynomial in y; nil for the place at infinity
}

func hzCompose(a hzPoly, n int) hzPoly {
	ta := hzTrim(a)
	if len(ta) == 0 {
		return nil
	}
	out := make(hzPoly, (len(ta)-1)*n+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, c := range ta {
		out[i*n].Set(c)
	}
	return hzTrim(out)
}

// oracleRational returns r = element as N(y)/Dn(y) in Q(y) for y^n = x.
func oracleRational(t *testing.T, f *AlgebraicFunction, n int) (hzPoly, hzPoly) {
	t.Helper()
	e, ok := hessElemFromAlg(f, f.Extension.BaseVar, n)
	if !ok {
		t.Fatalf("oracleRational: coefficient outside Q(x)")
	}
	var num hzPoly
	for k, c := range e.num {
		if hzIsZero(c) {
			continue
		}
		num = hzAdd(num, hzShiftUp(hzCompose(c, n), k))
	}
	return num, hzCompose(e.den, n)
}

// oracleCheck verifies that the space is EXACTLY L(D) on y^n = x: every element has
// (r) + D >= 0 at every named place and nowhere else a pole (only the named places and y=inf can
// carry one, because every pole of an element of the space lies in the support by construction
// of D), and dim = max(0, deg D + 1) with the elements independent.
func oracleCheck(t *testing.T, label string, n int, D map[string]int, places map[string]hessOraclePlace, space []*AlgebraicFunction) {
	t.Helper()
	wdeg := 0
	for name, c := range D {
		pl := places[name]
		if pl.pi == nil {
			wdeg += c
		} else {
			wdeg += c * hzDeg(pl.pi)
		}
	}
	want := wdeg + 1
	if want < 0 {
		want = 0
	}
	if len(space) != want {
		t.Errorf("%s: dim = %d, want max(0, deg D + 1) = %d (deg D = %d)", label, len(space), want, wdeg)
	}
	rows := hessFlatten(t, space)
	if r := hessRank(rows); r != len(space) {
		t.Errorf("%s: the %d returned elements have rank %d", label, len(space), r)
	}
	for si, f := range space {
		num, den := oracleRational(t, f, n)
		if hzIsZero(num) {
			t.Errorf("%s: element %d is zero", label, si)
			continue
		}
		// Reduce r = num/den to lowest terms before reading orders.
		if g := hzGCD(num, den); hzDeg(g) > 0 {
			num, _, _ = hzDivMod(num, g)
			den, _, _ = hzDivMod(den, g)
		}
		// Poles: every irreducible factor of den must be a named finite place with room.
		for name, pl := range places {
			dcoef := D[name]
			var ord int
			if pl.pi == nil {
				ord = hzDeg(den) - hzDeg(num)
			} else {
				ord = hzVal(num, pl.pi) - hzVal(den, pl.pi)
			}
			if ord < -dcoef {
				t.Errorf("%s: element %d has order %d < -D_P = %d at %s", label, si, ord, -dcoef, name)
			}
		}
		// No pole at an unnamed finite place: den must be a product of named primes.
		rest := den
		for _, pl := range places {
			if pl.pi == nil {
				continue
			}
			for {
				quo, rem, _ := hzDivMod(rest, pl.pi)
				if len(rem) != 0 || hzIsZero(quo) {
					break
				}
				rest = quo
			}
		}
		if hzDeg(rest) > 0 {
			t.Errorf("%s: element %d has a pole at an unnamed place (leftover denominator %s)", label, si, hzString(rest))
		}
	}
}

// hessRationalBranchIdx returns the index of the Puiseux place above x = a with y = b.
func hessRationalBranchIdx(t *testing.T, ext *AlgebraicExtension, a, b int64) int {
	t.Helper()
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(a, 1)))
	if err != nil || places == nil {
		t.Fatalf("ComputePuiseuxPlacesAbove(x=%d): %v", a, err)
	}
	for i, pl := range places.Places {
		br := pl.PuiseuxBranch
		if br != nil && br.InitialExp != nil && br.InitialExp.Sign() == 0 && len(br.Coefficients) > 0 &&
			br.Coefficients[0] != nil && br.Coefficients[0].Cmp(big.NewRat(b, 1)) == 0 {
			return i
		}
		// An unramified branch that starts at a positive exponent has value 0.
		if b == 0 && br != nil && br.InitialExp != nil && br.InitialExp.Sign() > 0 && br.Ramification == 1 {
			return i
		}
	}
	t.Fatalf("no Puiseux branch y=%d above x=%d", b, a)
	return -1
}

func hessFinitePlace(prime *polynomial.PolyOverField, idx int) Place {
	return Place{Kind: PlaceFinite, Prime: prime, BranchIdx: idx}
}

// hessPolyPrime builds a monic-or-not polynomial prime from {exp: coeff}.
func hessPolyPrime(coeffs map[int]int64) *polynomial.PolyOverField {
	res := polynomial.NewPolyOverFieldZero()
	for e, c := range coeffs {
		if c == 0 {
			continue
		}
		res = res.Add(polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(c, 1)), e))
	}
	return res
}

func hzFromInts(cs ...int64) hzPoly {
	out := make(hzPoly, len(cs))
	for i, c := range cs {
		out[i] = big.NewRat(c, 1)
	}
	return hzTrim(out)
}

func TestHessBeadCounterexampleY3EqX(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{1: 1}))
	ext := basis.Extension
	Q0 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 0), BranchIdx: 0}
	P1 := Place{Kind: PlaceFinite, Prime: linearPrime("x", 1), BranchIdx: 0}
	D := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(Q0, 1)
		d.AddPlace(P1, -1)
	})
	// What the old span claimed (recorded for the report; the old function is left untouched).
	oldSpace, oldExact, oldErr := riemannRochBasisGeneralExact(D, basis)
	t.Logf("old riemannRochBasisGeneralExact: dim=%d exact=%v err=%v", len(oldSpace), oldExact, oldErr)

	space, _, ds, ok, err := hessRiemannRochBasis(D, basis)
	if err != nil || !ok {
		t.Fatalf("hessRiemannRochBasis: ok=%v err=%v reason=%q", ok, err, hessDeclineReason(D, basis))
	}
	if len(space) != 1 {
		t.Fatalf("l(Q0 - P1) = %d (d=%v), want 1 (degree 0, genus 0: principal)", len(space), ds)
	}
	// div(f) = P1 - Q0 for f = (y-1)/y; the element must be a constant multiple of it.
	want := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))), ext)
	invY, _ := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext).Inv()
	f := want.Mul(invY) // (y - 1)/y
	if !hessSpansEqual(t, space, []*AlgebraicFunction{f}) {
		t.Errorf("L(Q0 - P1) is not spanned by (y-1)/y")
	}
}

// TestHessGenus0OracleSuperelliptic checks hessRiemannRochBasis against the exact oracle on
// y^n = x (n = 2..5): finite places over linear primes (rational branches, and for even n the
// complementary places over the same prime, rational or not), the totally ramified places over
// x = 0 and x = infinity, and places over nonlinear primes of residue degree 2n.
func TestHessGenus0OracleSuperelliptic(t *testing.T) {
	type divCase map[string]int
	divisors := []divCase{
		{"Q0": 1, "P1": -1},
		{"Q0": 3, "INF": -1},
		{"P1": 2},
		{"P1": 2, "Pm1": 1, "INF": 1},
		{"S": 1, "Q0": -2},
		{"S": -1, "INF": 7},
		{"Q0": 5, "P2": 3, "P1": -2, "S": 1, "INF": -3},
		{},
		{"INF": 4, "P2": -2, "Pm1": -1},
		{"Q0": -1, "INF": -1},
		{"S": 2, "P1": -1, "Q0": 1},
		{"P1": 1, "P2": 1, "Pm1": 1, "Q0": 1, "INF": 1},
		{"P2": 4, "P1": 4},
		{"P1": 3, "Pm1": -1},
	}
	for n := 2; n <= 5; n++ {
		n := n
		t.Run("n="+string(rune('0'+n)), func(t *testing.T) {
			basis := hessRadicalBasis(t, n, polyFromCoeffs(map[int]int64{1: 1}))
			ext := basis.Extension
			ipow := func(b int64) int64 {
				r := int64(1)
				for i := 0; i < n; i++ {
					r *= b
				}
				return r
			}
			yMinus := func(b int64) hzPoly { return hzFromInts(-b, 1) }
			places := map[string]hessOraclePlace{
				"Q0":  {name: "Q0", place: hessFinitePlace(linearPrime("x", 0), 0), pi: hzFromInts(0, 1)},
				"INF": {name: "INF", place: Place{Kind: PlaceInfinite, BranchIdx: 0}, pi: nil},
				"P1":  {name: "P1", place: hessFinitePlace(linearPrime("x", ipow(1)), hessRationalBranchIdx(t, ext, ipow(1), 1)), pi: yMinus(1)},
				"P2":  {name: "P2", place: hessFinitePlace(linearPrime("x", ipow(2)), hessRationalBranchIdx(t, ext, ipow(2), 2)), pi: yMinus(2)},
				"Pm1": {name: "Pm1", place: hessFinitePlace(linearPrime("x", ipow(-1)), hessRationalBranchIdx(t, ext, ipow(-1), -1)), pi: yMinus(-1)},
			}
			// A nonlinear prime over which y^n - x stays irreducible.
			switch n {
			case 2:
				places["S"] = hessOraclePlace{name: "S", place: hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 0: 1}), 0), pi: hzFromInts(1, 0, 0, 0, 1)} // y^4+1
			case 3:
				places["S"] = hessOraclePlace{name: "S", place: hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 1: 1, 0: 1}), 0), pi: hzFromInts(1, 0, 0, 1, 0, 0, 1)} // y^6+y^3+1
			default:
				pi := make(hzPoly, 2*n+1)
				for i := range pi {
					pi[i] = new(big.Rat)
				}
				pi[0].SetInt64(-2)
				pi[2*n].SetInt64(1)
				places["S"] = hessOraclePlace{name: "S", place: hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 0: -2}), 0), pi: hzTrim(pi)} // y^{2n} - 2
			}
			for di, dc := range divisors {
				D := NewDivisor(ext)
				for name, c := range dc {
					D.AddPlace(places[name].place, c)
				}
				label := "n=" + string(rune('0'+n)) + " D#" + string(rune('A'+di))
				space, _, _, ok, err := hessRiemannRochBasis(D, basis)
				if err != nil {
					t.Errorf("%s: error: %v", label, err)
					continue
				}
				if !ok {
					t.Errorf("%s: declined: %s", label, hessDeclineReason(D, basis))
					continue
				}
				oracleCheck(t, label, n, dc, places, space)
			}
		})
	}
}

// ---------------------------------------------------------------------------------------
// Genus-1 cubic y^3 = x^3 + 1.
//
// Named places (weighted degree in brackets):
//
//	P = (0, 1)        over x          [1]  unramified, rational
//	Q = (-1, 0)       over x + 1      [1]  totally ramified (e = 3)
//	R                 the rational place at infinity (y/x -> 1) [1]
//	S                 over x^2 - x + 1 [2] totally ramified (e = 3), residue field Q(zeta_3)
//	U                 over x^2 + 1    [6]  unramified, residue field of degree 6
//
// Unnamed places that nevertheless carry conditions: the degree-2 place over x = 0
// (y^2 + y + 1 = 0), the degree-2 place R' at infinity.
//
// Principal divisors, derived by hand from div(y-1) = 3P - R - R', div(x+1) = 3Q - R - R',
// div(y) = Q + S - R - R', div(y-x) = 2R - R', div(y-x-1) = P + Q - R':
//
//	P + Q - 2R ~ 0,  3P ~ 3Q ~ 3R,  2Q ~ S,  2P - Q - R ~ 0,
//
// so with origin R the classes P - R = T and Q - R = -T have order exactly 3.
// ---------------------------------------------------------------------------------------

func hessCubicPlaces(t *testing.T, ext *AlgebraicExtension) map[string]Place {
	t.Helper()
	details, ok := infinitePlaceDetailsAtInfinity(ext)
	if !ok {
		t.Fatalf("infinitePlaceDetailsAtInfinity declined for y^3 = x^3+1")
	}
	rIdx := -1
	for i, d := range details {
		if d.Ramification == 1 && d.ResidueDegree == 1 {
			rIdx = i
		}
	}
	if rIdx < 0 {
		t.Fatalf("no rational place at infinity among %v", details)
	}
	return map[string]Place{
		"P": hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, 1)),
		"Q": hessFinitePlace(linearPrime("x", -1), 0),
		"R": {Kind: PlaceInfinite, BranchIdx: rIdx},
		"S": hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 1: -1, 0: 1}), 0),
		"U": hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 0: 1}), 0),
	}
}

var hessCubicDegrees = map[string]int{"P": 1, "Q": 1, "R": 1, "S": 2, "U": 6}

func TestHessGenus1Cubic(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	if g := Genus(basis); g != 1 {
		t.Fatalf("Genus(y^3 = x^3+1) = %d, want 1", g)
	}
	places := hessCubicPlaces(t, ext)

	type dcase struct {
		d map[string]int
		// principal: for degree 0, whether D is principal (l(D) = 1); -1 = unknown.
		principal int
	}
	cases := []dcase{
		// degree 0, class known from the relations above
		{map[string]int{"P": 1, "Q": -1}, 0},
		{map[string]int{"P": 1, "R": -1}, 0},
		{map[string]int{"Q": 1, "R": -1}, 0},
		{map[string]int{"P": 3, "Q": -3}, 1},
		{map[string]int{"P": 3, "R": -3}, 1},
		{map[string]int{"Q": 3, "R": -3}, 1},
		{map[string]int{"P": 1, "Q": 1, "R": -2}, 1},
		{map[string]int{"P": 2, "Q": -1, "R": -1}, 1},
		{map[string]int{"Q": 2, "S": -1}, 1},
		{map[string]int{"S": 1, "R": -2}, 0},
		{map[string]int{"S": 1, "Q": -1, "P": -1}, 0},
		{map[string]int{"U": 1, "R": -6}, -1},
		{map[string]int{"U": 1, "P": -3, "Q": -3}, -1},
		// degree 1..4: dim = deg D
		{map[string]int{"R": 1}, -1},
		{map[string]int{"P": 1}, -1},
		{map[string]int{"Q": 2, "P": -1}, -1},
		{map[string]int{"S": 1, "Q": -1}, -1},
		{map[string]int{"U": 1, "R": -5}, -1},
		{map[string]int{"P": 1, "Q": 1}, -1},
		{map[string]int{"S": 1}, -1},
		{map[string]int{"R": 2}, -1},
		{map[string]int{"P": 3, "Q": -1}, -1},
		{map[string]int{"S": 2, "R": -2}, -1},
		{map[string]int{"P": 1, "Q": 1, "R": 1}, -1},
		{map[string]int{"R": 3}, -1},
		{map[string]int{"S": 1, "P": 2, "Q": -1}, -1},
		{map[string]int{"P": 2, "Q": 2, "R": -1}, -1},
		{map[string]int{"S": 2}, -1},
		{map[string]int{"S": 1, "P": 1, "Q": 1}, -1},
		{map[string]int{"R": 5, "P": -1}, -1},
		{map[string]int{"Q": 4}, -1},
		{map[string]int{"P": 2, "Q": 1, "R": 1}, -1},
		{map[string]int{"U": 1}, -1},
		// negative degree
		{map[string]int{"P": -1}, -1},
		{map[string]int{"R": -1, "Q": 1, "S": -1}, -1},
		{map[string]int{}, -1},
	}
	independentChecks := 0
	for ci, c := range cases {
		D := NewDivisor(ext)
		wdeg := 0
		for name, k := range c.d {
			D.AddPlace(places[name], k)
			wdeg += k * hessCubicDegrees[name]
		}
		label := "case#" + string(rune('A'+ci)) + " " + divisorLabel(c.d)
		res, reason, err := hessRiemannRochCompute(D, basis)
		if err != nil {
			t.Errorf("%s: error: %v", label, err)
			continue
		}
		if res == nil {
			t.Errorf("%s: declined: %s", label, reason)
			continue
		}
		dim := len(res.space)
		if res.weightedDeg != wdeg {
			t.Errorf("%s: weighted degree %d, want %d", label, res.weightedDeg, wdeg)
		}
		if !res.genusIndependent || res.genus != 1 {
			t.Errorf("%s: genus from D = 0 is %d (independently confirmed: %v), want 1 confirmed", label, res.genus, res.genusIndependent)
		}
		sumD := 0
		for _, d := range res.ds {
			sumD += d
		}
		if want := wdeg + 1 - 1 - 3; sumD != want {
			t.Errorf("%s: Cor 5.5: sum d_i = %d, want deg D + (1-g) - n = %d", label, sumD, want)
		}
		switch {
		case wdeg >= 1:
			if dim != wdeg {
				t.Errorf("%s: dim = %d, want deg D = %d (Riemann-Roch, g = 1)", label, dim, wdeg)
			}
		case wdeg == 0:
			if dim != 0 && dim != 1 {
				t.Errorf("%s: dim = %d for a degree-0 divisor", label, dim)
			}
			if c.principal >= 0 && dim != c.principal {
				t.Errorf("%s: dim = %d, want %d (class computed by hand)", label, dim, c.principal)
			}
		default:
			if dim != 0 {
				t.Errorf("%s: dim = %d for a divisor of negative degree", label, dim)
			}
		}
		independentChecks += hessAssertMembership(t, label, ext, basis, c.d, places, res.space)
	}
	if independentChecks < 40 {
		t.Errorf("only %d independent local-order checks ran; the cross-check is not exercising the places", independentChecks)
	}
	t.Logf("independent local-order checks passed: %d", independentChecks)
}

func divisorLabel(d map[string]int) string {
	keys := make([]string, 0, len(d))
	for k := range d {
		keys = append(keys, k)
	}
	hessSortStrings(keys)
	s := ""
	for _, k := range keys {
		s += " " + k + ":" + hessItoa(d[k])
	}
	return s
}

func hessSortStrings(a []string) {
	for i := 1; i < len(a); i++ {
		for j := i; j > 0 && a[j] < a[j-1]; j-- {
			a[j], a[j-1] = a[j-1], a[j]
		}
	}
}

func hessItoa(i int) string {
	return big.NewInt(int64(i)).String()
}

// hessSeriesValuation is the exact order of f at a rational Puiseux place of a linear prime,
// read from the first nonzero coefficient of its local expansion (branchSeriesExpansion), in
// units of the local uniformizer. ok = false when the expansion is unavailable or the order lies
// beyond the computed window.
func hessSeriesValuation(f *AlgebraicFunction, ext *AlgebraicExtension, a int64, idx int) (int, bool) {
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(big.NewRat(a, 1)))
	if err != nil || places == nil || idx >= len(places.Places) {
		return 0, false
	}
	exp, ok := places.Places[idx].branchSeriesExpansion(f, big.NewRat(a, 1), 14)
	if !ok {
		return 0, false
	}
	k, found := exp.firstNonzeroUnit()
	if !found {
		return 0, false
	}
	return int(k), true
}

// hessAssertMembership checks (f) + D >= 0 at the named finite places with the repo's own
// local-expansion code, independent of the code under test:
//   - at a rational place over a linear prime the order is read exactly from the first nonzero
//     coefficient of the Puiseux expansion of f (units of the local uniformizer, so e*v_P for ramification e);
//   - at a nonlinear prime valuationAtPlaceWithPuiseux counts a residue factor, a LOWER bound,
//     so reaching the required order is a sufficient test and falling short is inconclusive.
//
// Infinite places are covered by the dimension count and Cor 5.5, not here (the repo's order at
// an infinite place of a degree-3 curve is a norm average, not an exact valuation).
func hessAssertMembership(t *testing.T, label string, ext *AlgebraicExtension, basis *IntegralBasis,
	d map[string]int, places map[string]Place, space []*AlgebraicFunction) int {
	t.Helper()
	checked := 0
	for si, f := range space {
		for name, k := range d {
			pl := places[name]
			if pl.IsInfinite() {
				continue
			}
			if pl.Prime.Degree() == 1 {
				a := -int64(0)
				roots, err := extractRootsOfFactor(pl.Prime)
				if err != nil || len(roots) == 0 {
					continue
				}
				ar, ok := ratFromConstRationalFunc(roots[0])
				if !ok || !ar.IsInt() {
					continue
				}
				a = ar.Num().Int64()
				val, okv := hessSeriesValuation(f, ext, a, pl.BranchIdx)
				if !okv {
					continue
				}
				// val is in units of the uniformizer: the required order is e * (-D_P).
				e := 1
				if places, err := ComputePuiseuxPlacesAbove(ext, roots[0]); err == nil && pl.BranchIdx < len(places.Places) {
					e = places.Places[pl.BranchIdx].Ramification
				}
				checked++
				if val < -k*e {
					t.Errorf("%s: element %d has Puiseux order %d < e*(-D_%s) = %d", label, si, val, name, -k*e)
				}
				continue
			}
			val, err := valuationAtPlaceWithPuiseux(f, pl, basis)
			if err != nil {
				continue
			}
			if val >= -k {
				checked++
				continue
			}
			t.Logf("%s: element %d: repo lower bound %d at nonlinear %s is below %d (inconclusive)", label, si, val, name, -k)
		}
	}
	return checked
}

// ---------------------------------------------------------------------------------------
// Degree 2: agreement with hyperellipticRiemannRochExact on its documented scope.
// ---------------------------------------------------------------------------------------

type hessQuadPlace struct {
	name  string
	place Place
}

func hessQuadraticPlaces(t *testing.T, ext *AlgebraicExtension, f *polynomial.PolyMV) []hessQuadPlace {
	t.Helper()
	var out []hessQuadPlace
	out = append(out, hessQuadPlace{"inf", InfinitePlace(ext)})
	fPOF, _ := polyMVToPolyOverField(f, "x")
	for a := int64(-3); a <= 3; a++ {
		val := hzEval(mustDense(t, fPOF), big.NewRat(a, 1))
		prime := linearPrime("x", a)
		switch {
		case val.Sign() == 0:
			out = append(out, hessQuadPlace{"ram" + hessItoa(int(a)), hessFinitePlace(prime, 0)})
		default:
			if _, isSq := ratSquareRoot(val); isSq {
				plus, minus := splitBranchIndices(t, ext, a)
				out = append(out, hessQuadPlace{"sp+" + hessItoa(int(a)), hessFinitePlace(prime, plus)})
				out = append(out, hessQuadPlace{"sp-" + hessItoa(int(a)), hessFinitePlace(prime, minus)})
			} else {
				out = append(out, hessQuadPlace{"in" + hessItoa(int(a)), hessFinitePlace(prime, 0)})
			}
		}
	}
	return out
}

func mustDense(t *testing.T, p *polynomial.PolyOverField) hzPoly {
	t.Helper()
	d, ok := hessPOFToDense(p)
	if !ok {
		t.Fatalf("not a rational polynomial")
	}
	return d
}

func TestHessAgreesWithHyperellipticExact(t *testing.T) {
	curves := []struct {
		name string
		f    map[int]int64
	}{
		{"y2=x", map[int]int64{1: 1}},
		{"y2=x3+1", map[int]int64{3: 1, 0: 1}},
		{"y2=x3-x", map[int]int64{3: 1, 1: -1}},
		{"y2=x5-x", map[int]int64{5: 1, 1: -1}},
		{"y2=x5+1", map[int]int64{5: 1, 0: 1}},
	}
	rng := newHessRand(20261001)
	compared := 0
	for _, cv := range curves {
		f := polyFromCoeffs(cv.f)
		basis := buildHyperellipticBasis(t, f)
		ext := basis.Extension
		pls := hessQuadraticPlaces(t, ext, f)
		for trial := 0; trial < 40; trial++ {
			D := NewDivisor(ext)
			k := 1 + rng.intn(4)
			label := cv.name
			for i := 0; i < k; i++ {
				pl := pls[rng.intn(len(pls))]
				c := rng.intn(9) - 3 // -3..5
				D.AddPlace(pl.place, c)
				label += " " + pl.name + ":" + hessItoa(c)
			}
			want, wantDeg, supported, herr := hyperellipticRiemannRochExact(D, basis)
			if herr != nil || !supported {
				continue
			}
			res, reason, err := hessRiemannRochCompute(D, basis)
			if err != nil {
				t.Errorf("%s: error: %v", label, err)
				continue
			}
			if res == nil {
				t.Errorf("%s: hess declined (%s) a divisor the hyperelliptic solver supports", label, reason)
				continue
			}
			compared++
			if len(res.space) != len(want) {
				t.Errorf("%s: dim hess = %d, hyperelliptic = %d", label, len(res.space), len(want))
				continue
			}
			if res.weightedDeg != wantDeg {
				t.Errorf("%s: weighted degree hess = %d, hyperelliptic = %d", label, res.weightedDeg, wantDeg)
			}
			if len(want) > 0 && !hessSpansEqual(t, res.space, want) {
				t.Errorf("%s: the two spaces differ", label)
			}
		}
	}
	if compared < 100 {
		t.Errorf("only %d divisors were compared; the sample is too thin", compared)
	}
	t.Logf("compared %d divisors against hyperellipticRiemannRochExact", compared)
}

// hessRand is a tiny deterministic generator (the test must not depend on math/rand's seeding).
type hessRand struct{ s uint64 }

func newHessRand(seed uint64) *hessRand { return &hessRand{s: seed} }

func (r *hessRand) intn(n int) int {
	r.s = r.s*6364136223846793005 + 1442695040888963407
	return int((r.s >> 33) % uint64(n))
}

// ---------------------------------------------------------------------------------------
// Declines: an unsupported shape returns ok = false with a reason, never ok = true.
// ---------------------------------------------------------------------------------------

func hessExtFromPOF(minPoly *polynomial.PolyOverField) *AlgebraicExtension {
	return NewAlgebraicExtension(minPoly, "x", "y")
}

func hessConstRF(c int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(c, 1))
}

func hessXPowRF(e int, c int64) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(
		polynomial.NewPolyMVTerm("x", e).Mul(polynomial.NewPolyConst(big.NewRat(c, 1))),
		polynomial.NewPolyConst(big.NewRat(1, 1)))
}

func TestHessDeclines(t *testing.T) {
	expectDecline := func(t *testing.T, label string, D *Divisor, basis *IntegralBasis, wantSubstr string) {
		t.Helper()
		space, vs, ds, ok, err := hessRiemannRochBasis(D, basis)
		if ok || err != nil || space != nil || vs != nil || ds != nil {
			t.Errorf("%s: want a clean decline, got ok=%v err=%v (dim %d)", label, ok, err, len(space))
			return
		}
		reason := hessDeclineReason(D, basis)
		t.Logf("%s: declined: %s", label, reason)
		if reason == "" || !containsSubstr(reason, wantSubstr) {
			t.Errorf("%s: decline reason %q does not mention %q", label, reason, wantSubstr)
		}
	}

	t.Run("BranchIdx out of range", func(t *testing.T) {
		basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
		D := mustDivisor(basis.Extension, func(d *Divisor) { d.AddPlace(hessFinitePlace(linearPrime("x", 2), 5), 1) })
		expectDecline(t, "x-2 branch 5", D, basis, "outside the Puiseux place list")
	})

	t.Run("infinite place of an even-degree quadratic", func(t *testing.T) {
		basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{4: 1, 0: 1}))
		D := mustDivisor(basis.Extension, func(d *Divisor) { d.AddPlace(InfinitePlace(basis.Extension), 2) })
		expectDecline(t, "y^2 = x^4+1 at infinity", D, basis, "BranchIdx convention")
	})

	t.Run("infinite branch index out of range", func(t *testing.T) {
		basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
		D := mustDivisor(basis.Extension, func(d *Divisor) { d.AddPlace(Place{Kind: PlaceInfinite, BranchIdx: 7}, 1) })
		expectDecline(t, "y^3=x^3+1 branch 7 at infinity", D, basis, "outside the places over infinity")
	})

	t.Run("reducible prime", func(t *testing.T) {
		basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
		D := mustDivisor(basis.Extension, func(d *Divisor) {
			d.AddPlace(hessFinitePlace(hessPolyPrime(map[int]int64{2: 1, 0: -1}), 0), 1)
		})
		expectDecline(t, "x^2-1", D, basis, "not irreducible")
	})

	t.Run("ramified place of a non-radical curve", func(t *testing.T) {
		// y^3 + x*y + x: one totally ramified place over x = 0 whose local structure is not a
		// simple radical, so no exact local coordinates are available there.
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
			Add(polynomial.NewPolyOverFieldMonomial("y", hessXPowRF(1, 1), 1)).
			Add(polynomial.NewPolyOverFieldConst(hessXPowRF(1, 1)))
		ext := hessExtFromPOF(minPoly)
		basis, err := ComputeIntegralBasisGeneral(ext)
		if err != nil {
			t.Skipf("no integral basis for the non-radical cubic: %v", err)
		}
		D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(hessFinitePlace(linearPrime("x", 0), 0), 1) })
		expectDecline(t, "y^3+xy+x at x=0", D, basis, "")
	})

	t.Run("singular radical prime with gcd(n, v) > 1", func(t *testing.T) {
		// y^2 = x^2 (x + 1): over x = 0 two unramified branches y = +-x*sqrt(1+x) through a
		// double residue root; neither the Eisenstein formula (gcd(2,2) = 2) nor a simple
		// residue factor applies.
		f := polyFromCoeffs(map[int]int64{3: 1, 2: 1})
		fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
		ext := hessExtFromPOF(minPoly)
		basis, err := ComputeIntegralBasisGeneral(ext)
		if err != nil {
			t.Skipf("no integral basis: %v", err)
		}
		D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(hessFinitePlace(linearPrime("x", 0), 0), 1) })
		expectDecline(t, "y^2=x^2(x+1) at x=0", D, basis, "")
	})

	t.Run("symbolic parameter in the defining polynomial", func(t *testing.T) {
		// y^2 = x^3 + a with a a free symbol: the constant field is not Q.
		cRF := polynomial.NewRationalFunc(
			polynomial.NewPolyMVTerm("x", 3).Add(polynomial.NewPolyVar("a")),
			polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldConst(cRF.Neg()))
		ext := hessExtFromPOF(minPoly)
		basis := &IntegralBasis{Extension: ext}
		D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(InfinitePlace(ext), 1) })
		expectDecline(t, "y^2 = x^3 + a", D, basis, "outside Q[x]")
	})

	t.Run("degree one extension", func(t *testing.T) {
		minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1).
			Add(polynomial.NewPolyOverFieldConst(hessXPowRF(1, -1)))
		ext := hessExtFromPOF(minPoly)
		D := NewDivisor(ext)
		expectDecline(t, "y = x", D, &IntegralBasis{Extension: ext}, "degree")
	})

	t.Run("nil inputs are errors", func(t *testing.T) {
		if _, _, _, ok, err := hessRiemannRochBasis(nil, nil); ok || err == nil {
			t.Errorf("nil inputs: ok=%v err=%v, want an error", ok, err)
		}
	})
}

func containsSubstr(s, sub string) bool {
	if sub == "" {
		return true
	}
	for i := 0; i+len(sub) <= len(s); i++ {
		if s[i:i+len(sub)] == sub {
			return true
		}
	}
	return false
}

// A model that is not a radical still gets exact conditions at its UNRAMIFIED places:
// y^2 + y = x^3 - x (conductor 37, genus 1) with finite places over x = 0, 1, 2, no place at
// infinity named (its infinite place is ramified and the model is not a radical).
func TestHessNonRadicalUnramifiedPlaces(t *testing.T) {
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1)).
		Add(polynomial.NewPolyOverFieldConst(hessXPowRF(3, -1).Add(hessXPowRF(1, 1))))
	ext := hessExtFromPOF(minPoly)
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Skipf("no integral basis for y^2+y=x^3-x: %v", err)
	}
	p0 := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, 0))  // (0, 0)
	pm := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, -1)) // (0, -1)
	p1 := hessFinitePlace(linearPrime("x", 1), hessRationalBranchIdx(t, ext, 1, 0))  // (1, 0)
	p2 := hessFinitePlace(linearPrime("x", 2), hessRationalBranchIdx(t, ext, 2, 2))  // (2, 2)
	for _, tc := range []struct {
		name string
		d    map[Place]int
		want int // dim L(D)
	}{
		{"P0", map[Place]int{p0: 1}, 1},
		{"P0+Pm", map[Place]int{p0: 1, pm: 1}, 2},
		{"2P0+P2", map[Place]int{p0: 2, p2: 1}, 3},
		{"3P0-Pm+P2", map[Place]int{p0: 3, pm: -1, p2: 1}, 3},
		{"P0+P1+P2-Pm", map[Place]int{p0: 1, p1: 1, p2: 1, pm: -1}, 2},
		{"P0-Pm", map[Place]int{p0: 1, pm: -1}, 0},
		{"P0-P2", map[Place]int{p0: 1, p2: -1}, 0},
	} {
		D := NewDivisor(ext)
		for pl, c := range tc.d {
			D.AddPlace(pl, c)
		}
		res, reason, err := hessRiemannRochCompute(D, basis)
		if err != nil {
			t.Errorf("%s: error: %v", tc.name, err)
			continue
		}
		if res == nil {
			t.Errorf("%s: declined: %s", tc.name, reason)
			continue
		}
		if len(res.space) != tc.want {
			t.Errorf("%s: dim = %d, want %d", tc.name, len(res.space), tc.want)
		}
		if res.genusIndependent {
			t.Errorf("%s: the genus must not be claimed independently for a non-radical model", tc.name)
		}
		if res.genus != 1 {
			t.Errorf("%s: genus from the D = 0 normal form is %d, want 1", tc.name, res.genus)
		}
	}
}

// ---------------------------------------------------------------------------------------
// y^3 = x^3 + 1: principal divisors read off from explicit functions. With R2 the degree-2
// place at infinity (y/x -> a primitive cube root of unity), the divisors of
//
//	x+1    : 3Q - R - R2          y-1   : 3P - R - R2
//	y      : Q + S - R - R2       y-x   : 2R - R2
//	y-x-1  : P + Q - R2
//
// are exact. L(-div f) contains f and, the divisor having degree 0, is spanned by it. This
// exercises the totally ramified places Q, S, the unramified places P, R and the residue-degree-2
// unramified place R2 at infinity, each with its true coefficient.
// ---------------------------------------------------------------------------------------

func TestHessCubicPrincipalGenerators(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	places := hessCubicPlaces(t, ext)
	details, _ := infinitePlaceDetailsAtInfinity(ext)
	r2Idx := -1
	for i, d := range details {
		if d.ResidueDegree == 2 {
			r2Idx = i
		}
	}
	if r2Idx < 0 {
		t.Fatalf("no residue-degree-2 place at infinity")
	}
	places["R2"] = Place{Kind: PlaceInfinite, BranchIdx: r2Idx}

	y := polyAlgebraic(ext, [][]int64{nil, {1}})
	cases := []struct {
		name string
		f    *AlgebraicFunction
		div  map[string]int // div(f)
	}{
		{"x+1", polyAlgebraic(ext, [][]int64{{1, 1}}), map[string]int{"Q": 3, "R": -1, "R2": -1}},
		{"y-1", polyAlgebraic(ext, [][]int64{{-1}, {1}}), map[string]int{"P": 3, "R": -1, "R2": -1}},
		{"y", y, map[string]int{"Q": 1, "S": 1, "R": -1, "R2": -1}},
		{"y-x", polyAlgebraic(ext, [][]int64{{0, -1}, {1}}), map[string]int{"R": 2, "R2": -1}},
		{"y-x-1", polyAlgebraic(ext, [][]int64{{-1, -1}, {1}}), map[string]int{"P": 1, "Q": 1, "R2": -1}},
	}
	for _, c := range cases {
		// D = -div(f): f in L(D), and deg D = 0 so L(D) = <f>.
		D := NewDivisor(ext)
		for name, k := range c.div {
			D.AddPlace(places[name], -k)
		}
		space, _, _, ok, err := hessRiemannRochBasis(D, basis)
		if err != nil || !ok {
			t.Errorf("%s: ok=%v err=%v reason=%q", c.name, ok, err, hessDeclineReason(D, basis))
			continue
		}
		if len(space) != 1 {
			t.Errorf("%s: dim L(-div f) = %d, want 1", c.name, len(space))
			continue
		}
		if !hessSpansEqual(t, space, []*AlgebraicFunction{c.f}) {
			t.Errorf("%s: L(-div f) is not spanned by f", c.name)
		}
		// Shifting one coefficient by +1 must lose f (f then has a pole beyond the allowance
		// only if the shift is negative) -- check the neighbour D - P: no element, as the
		// divisor has degree -1.
		D2 := D.Add(NewDivisor(ext))
		D2.AddPlace(places["R"], -1)
		sp2, _, _, ok2, err2 := hessRiemannRochBasis(D2, basis)
		if err2 != nil || !ok2 {
			t.Errorf("%s: neighbour: ok=%v err=%v", c.name, ok2, err2)
		} else if len(sp2) != 0 {
			t.Errorf("%s: L(-div f - R) has dimension %d, want 0 (negative degree)", c.name, len(sp2))
		}
	}
}

// ---------------------------------------------------------------------------------------
// A non-radical cubic with three UNRAMIFIED rational places at infinity, y/x^2 -> 1,
// y/x -> 1 and y -> 1 (Newton-polygon slopes p = 0, 1, 2 in Y = y t^2, t = 1/x): this is the
// only test that gives the rescaling Y = t^p W at infinity p > 0. There is no independent
// genus, so the oracle is the INVARIANT of Hess Cor 5.5: for every divisor,
// sum d_i - deg D = 1 - g - n has the same value, which the D = 0 computation fixes.
// ---------------------------------------------------------------------------------------

func TestHessNonRadicalCubicInvariant(t *testing.T) {
	// F = (y-1)(y-x)(y-x^2) + 1 = y^3 - (x^2+x+1) y^2 + (x^3+x^2+x) y - x^3 + 1
	x := func(e int, c int64) *polynomial.RationalFunc { return hessXPowRF(e, c) }
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", x(2, -1).Add(x(1, -1)).Add(hessConstRF(-1)), 2)).
		Add(polynomial.NewPolyOverFieldMonomial("y", x(3, 1).Add(x(2, 1)).Add(x(1, 1)), 1)).
		Add(polynomial.NewPolyOverFieldConst(x(3, -1).Add(hessConstRF(1))))
	ext := hessExtFromPOF(minPoly)
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Skipf("no integral basis: %v", err)
	}
	details, ok := infinitePlaceDetailsAtInfinity(ext)
	if !ok || len(details) != 3 {
		t.Fatalf("expected three places at infinity, got %v ok=%v", details, ok)
	}
	slopes := map[int]bool{}
	for _, d := range details {
		if d.Ramification != 1 || d.ResidueDegree != 1 {
			t.Fatalf("expected unramified rational places at infinity, got %v", details)
		}
		slopes[d.SlopeNum] = true
	}
	if !slopes[0] || !slopes[1] || !slopes[2] {
		t.Fatalf("expected Newton-polygon slopes {0,1,2}, got %v", details)
	}
	pInf := func(i int) Place { return Place{Kind: PlaceInfinite, BranchIdx: i} }
	// x = 1: (y-1)^3 + 1 = y (y^2 - 3y + 3): the rational place (1, 0) and a degree-2 place.
	p10 := hessFinitePlace(linearPrime("x", 1), hessRationalBranchIdx(t, ext, 1, 0))
	// x = 0: y^3 - y^2 + 1 is irreducible: a single place of degree 3.
	q0 := hessFinitePlace(linearPrime("x", 0), 0)

	zero, reason, err := hessRiemannRochCompute(NewDivisor(ext), basis)
	if err != nil || zero == nil {
		t.Fatalf("D = 0: res=%v reason=%q err=%v", zero != nil, reason, err)
	}
	sumD0 := 0
	for _, d := range zero.ds {
		sumD0 += d
	}
	oneMinusGMinusN := sumD0 // = deg D + (1-g) - n at deg D = 0
	g := 1 - 3 - sumD0
	if g < 0 {
		t.Fatalf("D = 0 gives genus %d", g)
	}
	t.Logf("genus from the D = 0 normal form: %d (sum d_i = %d)", g, sumD0)

	type dc struct {
		d    map[Place]int
		wdeg int
	}
	cases := []dc{
		{map[Place]int{pInf(0): 1}, 1},
		{map[Place]int{pInf(1): 2, pInf(2): -1}, 1},
		{map[Place]int{pInf(0): 3, pInf(1): 1, pInf(2): 1}, 5},
		{map[Place]int{p10: 2, pInf(0): 1}, 3},
		{map[Place]int{p10: 1, q0: 1, pInf(2): 2}, 6},
		{map[Place]int{p10: -2, q0: 1, pInf(1): 4}, 5},
		{map[Place]int{q0: 2, pInf(0): -1, pInf(1): -1, pInf(2): 5}, 9},
		{map[Place]int{p10: 3, q0: -1, pInf(0): 2}, 2},
		{map[Place]int{p10: -1}, -1},
		{map[Place]int{q0: -2, pInf(1): 3}, -3},
		{map[Place]int{p10: 4, pInf(2): -4}, 0},
	}
	for ci, c := range cases {
		D := NewDivisor(ext)
		for pl, k := range c.d {
			D.AddPlace(pl, k)
		}
		label := "case#" + hessItoa(ci)
		res, reason, err := hessRiemannRochCompute(D, basis)
		if err != nil {
			t.Errorf("%s: error: %v", label, err)
			continue
		}
		if res == nil {
			t.Errorf("%s: declined: %s", label, reason)
			continue
		}
		if res.weightedDeg != c.wdeg {
			t.Errorf("%s: weighted degree %d, want %d", label, res.weightedDeg, c.wdeg)
		}
		sumD := 0
		for _, d := range res.ds {
			sumD += d
		}
		if sumD-res.weightedDeg != oneMinusGMinusN {
			t.Errorf("%s: sum d_i - deg D = %d, want the constant 1 - g - n = %d from D = 0", label, sumD-res.weightedDeg, oneMinusGMinusN)
		}
		dim := len(res.space)
		if c.wdeg > 2*g-2 && dim != c.wdeg+1-g {
			t.Errorf("%s: dim = %d, want deg D + 1 - g = %d (non-special divisor)", label, dim, c.wdeg+1-g)
		}
		if c.wdeg < 0 && dim != 0 {
			t.Errorf("%s: dim = %d for negative degree", label, dim)
		}
	}
}

// ---------------------------------------------------------------------------------------
// A residue factor of multiplicity > 1 over a prime that carries a positive coefficient: the
// complementary place is a ramified lump this code cannot express, so the divisor declines; the
// same curve with only a negative coefficient (c_p = 0, nothing at the lump) is exact.
// F = y^3 + y^2 - y - 1 - x = (y-1)(y+1)^2 - x: over x = 0 the place A (y = 1) is unramified and
// y = -1 is a double residue root carrying a ramified place (u = y + 1: x = u^2 (u - 2), so the
// field is Q(u)).
// ---------------------------------------------------------------------------------------

func TestHessComplementaryLumpDeclines(t *testing.T) {
	x := func(e int, c int64) *polynomial.RationalFunc { return hessXPowRF(e, c) }
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)).
		Add(polynomial.NewPolyOverFieldMonomial("y", hessConstRF(-1), 1)).
		Add(polynomial.NewPolyOverFieldConst(x(1, -1).Add(hessConstRF(-1))))
	ext := hessExtFromPOF(minPoly)
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Skipf("no integral basis: %v", err)
	}
	A := hessFinitePlace(linearPrime("x", 0), hessRationalBranchIdx(t, ext, 0, 1))

	pos := mustDivisor(ext, func(d *Divisor) { d.AddPlace(A, 2) })
	if _, _, _, ok, err := hessRiemannRochBasis(pos, basis); ok || err != nil {
		t.Errorf("2A: want a decline, got ok=%v err=%v", ok, err)
	} else if r := hessDeclineReason(pos, basis); !containsSubstr(r, "multiplicity") {
		t.Errorf("2A: decline reason %q does not mention the multiplicity", r)
	}

	neg := mustDivisor(ext, func(d *Divisor) { d.AddPlace(A, -1) })
	res, reason, err := hessRiemannRochCompute(neg, basis)
	if err != nil || res == nil {
		t.Fatalf("-A: res=%v reason=%q err=%v", res != nil, reason, err)
	}
	if len(res.space) != 0 {
		t.Errorf("l(-A) = %d, want 0 (negative degree)", len(res.space))
	}
}

// ---------------------------------------------------------------------------------------
// hessKnownGenus (Riemann-Hurwitz for an absolutely irreducible simple radical) against the
// repo's Genus (polynomial.SuperellipticGenus / the quadratic closed form).
// ---------------------------------------------------------------------------------------

func TestHessKnownGenusAgreesWithRepoGenus(t *testing.T) {
	cases := []struct {
		n int
		f map[int]int64
	}{
		{2, map[int]int64{3: 1, 0: 1}},
		{2, map[int]int64{5: 1, 1: -1}},
		{2, map[int]int64{7: 1, 0: 3}},
		{3, map[int]int64{3: 1, 0: 1}},
		{3, map[int]int64{4: 1, 0: -1}},
		{3, map[int]int64{1: 1}},
		{4, map[int]int64{3: 1, 0: 2}},
		{5, map[int]int64{2: 1, 0: 1}},
		{3, map[int]int64{2: 1, 1: 1}}, // y^3 = x^2 (x+1): multiplicities 2, 1
		{4, map[int]int64{5: 1, 4: 1}}, // y^4 = x^4 (x+1)
		{6, map[int]int64{3: 1, 0: 1}}, // gcd(6, 3)...: y^6 = x^3+1 is reducible over Q-bar? no: x^3+1 squarefree
	}
	for _, c := range cases {
		basis := hessRadicalBasis(t, c.n, polyFromCoeffs(c.f))
		model, why := hessFiniteModel(basis.Extension)
		if model == nil {
			t.Fatalf("n=%d f=%v: %s", c.n, c.f, why)
		}
		g, known := hessKnownGenus(basis.Extension, model)
		if !known {
			t.Logf("n=%d f=%v: genus not claimed (reducible over the algebraic closure or unsupported)", c.n, c.f)
			continue
		}
		if want := Genus(basis); g != want {
			t.Errorf("y^%d = %v: hessKnownGenus = %d, Genus = %d", c.n, c.f, g, want)
		}
	}
}

// ---------------------------------------------------------------------------------------
// Higher-genus superelliptic curves: random divisors over every place the code can name. There
// is no independent oracle, so the test relies on three things that cannot all hold by accident:
// the Cor 5.5 self-check inside the code (sum d_i = deg D + 1 - g - n, which any wrong local
// condition breaks), Riemann-Roch's dimension for deg D > 2g-2, and l(D) = 0 for deg D < 0.
// ---------------------------------------------------------------------------------------

func TestHessHigherGenusSuperelliptic(t *testing.T) {
	curves := []struct {
		name string
		n    int
		f    map[int]int64
		g    int
	}{
		{"y3=x4-1", 3, map[int]int64{4: 1, 0: -1}, 3},
		{"y4=x3+2", 4, map[int]int64{3: 1, 0: 2}, 3},
		{"y5=x2+1", 5, map[int]int64{2: 1, 0: 1}, 2},
		{"y2=x7+3", 2, map[int]int64{7: 1, 0: 3}, 3},
	}
	rng := newHessRand(77)
	total := 0
	for _, cv := range curves {
		basis := hessRadicalBasis(t, cv.n, polyFromCoeffs(cv.f))
		ext := basis.Extension
		model, why := hessFiniteModel(ext)
		if model == nil {
			t.Fatalf("%s: %s", cv.name, why)
		}
		if g, known := hessKnownGenus(ext, model); !known || g != cv.g {
			t.Fatalf("%s: hessKnownGenus = %d known=%v, want %d", cv.name, g, known, cv.g)
		}
		// Collect the places the resolution accepts, with their weighted degrees.
		type cand struct {
			pl  Place
			deg int
		}
		var cands []cand
		primes := []*polynomial.PolyOverField{}
		for a := int64(-4); a <= 4; a++ {
			primes = append(primes, linearPrime("x", a))
		}
		primes = append(primes,
			hessPolyPrime(map[int]int64{2: 1, 0: 1}),
			hessPolyPrime(map[int]int64{2: 1, 1: 1, 0: 1}),
			hessPolyPrime(map[int]int64{2: 1, 0: -2}))
		for _, pr := range primes {
			dense, _ := hessPOFToDense(pr)
			q := hzMonic(dense)
			qPOF := makeMonic(pr)
			for idx := 0; idx < 4; idx++ {
				ps, _ := hessResolveFinitePrime(ext, model, q, qPOF, map[int]int{idx: 1})
				if ps == nil {
					continue
				}
				for pi := range ps.named {
					cands = append(cands, cand{hessFinitePlace(pr, idx), ps.places[pi].residueDegree()})
				}
			}
		}
		infModel, _, why := hessInfinityModel(ext)
		if infModel == nil {
			t.Fatalf("%s: %s", cv.name, why)
		}
		for idx := 0; idx < 4; idx++ {
			ps, _ := hessResolveInfinity(ext, infModel, map[int]int{idx: 1})
			if ps == nil {
				continue
			}
			for pi := range ps.named {
				cands = append(cands, cand{Place{Kind: PlaceInfinite, BranchIdx: idx}, ps.places[pi].residueDegree()})
			}
		}
		if len(cands) < 6 {
			t.Fatalf("%s: only %d nameable places", cv.name, len(cands))
		}
		t.Logf("%s: %d nameable places", cv.name, len(cands))
		trials := 12
		if os.Getenv("BL_SLOW_TESTS") == "1" {
			trials = 200
		}
		for trial := 0; trial < trials; trial++ {
			D := NewDivisor(ext)
			wdeg := 0
			label := cv.name
			k := 1 + rng.intn(4)
			for i := 0; i < k; i++ {
				c := cands[rng.intn(len(cands))]
				coef := rng.intn(10) - 3 // -3..6
				if coef == 0 {
					continue
				}
				D.AddPlace(c.pl, coef)
				wdeg += coef * c.deg
				label += " " + c.pl.String() + ":" + hessItoa(coef)
			}
			res, reason, err := hessRiemannRochCompute(D, basis)
			if err != nil {
				t.Errorf("%s: error: %v", label, err)
				continue
			}
			if res == nil {
				// A decline is allowed only for a combination whose complement holds a lump; the
				// reason must say so.
				if !containsSubstr(reason, "multiplicity") && !containsSubstr(reason, "ramification") {
					t.Errorf("%s: unexpected decline: %s", label, reason)
				}
				continue
			}
			total++
			if res.weightedDeg != wdeg {
				t.Errorf("%s: weighted degree %d, want %d", label, res.weightedDeg, wdeg)
			}
			dim := len(res.space)
			if wdeg > 2*cv.g-2 && dim != wdeg+1-cv.g {
				t.Errorf("%s: dim = %d, want deg D + 1 - g = %d", label, dim, wdeg+1-cv.g)
			}
			if wdeg < 0 && dim != 0 {
				t.Errorf("%s: dim = %d for deg D = %d < 0", label, dim, wdeg)
			}
			if dim < wdeg+1-cv.g {
				t.Errorf("%s: dim = %d below the Riemann-Roch lower bound %d", label, dim, wdeg+1-cv.g)
			}
		}
	}
	if total < 25 {
		t.Errorf("only %d divisors were computed", total)
	}
}

// The detail list is the (e, f) list of infinitePlacesAtInfinity with the segment data attached:
// same order, same length, the factor degree is f, and the slope denominator is e.
func TestInfinitePlaceDetailsMatchInfos(t *testing.T) {
	for _, tc := range []struct {
		n int
		f map[int]int64
	}{
		{3, map[int]int64{3: 1, 0: 1}},
		{3, map[int]int64{3: -1, 0: 1}},
		{3, map[int]int64{1: 1}},
		{4, map[int]int64{3: 1, 0: 2}},
		{5, map[int]int64{2: 1, 0: 1}},
		{2, map[int]int64{4: 1, 0: 1}},
		{2, map[int]int64{3: 1, 0: 1}},
	} {
		basis := hessRadicalBasis(t, tc.n, polyFromCoeffs(tc.f))
		infos, ok1 := infinitePlacesAtInfinity(basis.Extension)
		details, ok2 := infinitePlaceDetailsAtInfinity(basis.Extension)
		if ok1 != ok2 || len(infos) != len(details) {
			t.Fatalf("y^%d = %v: infos %v (%v) against details (%d, %v)", tc.n, tc.f, infos, ok1, len(details), ok2)
		}
		total := 0
		for i := range infos {
			d := details[i]
			if d.infinitePlaceInfo != infos[i] {
				t.Errorf("y^%d = %v: place %d: %v against %v", tc.n, tc.f, i, d.infinitePlaceInfo, infos[i])
			}
			if d.SlopeDen != d.Ramification || d.Factor == nil || d.Factor.Degree() != d.ResidueDegree || d.SlopeNum < 0 {
				t.Errorf("y^%d = %v: place %d has inconsistent segment data %+v", tc.n, tc.f, i, d)
			}
			total += d.Ramification * d.ResidueDegree
		}
		if total != tc.n {
			t.Errorf("y^%d = %v: sum e*f = %d, want %d", tc.n, tc.f, total, tc.n)
		}
	}
}

// ---------------------------------------------------------------------------------------
// Nonlinear primes over which y^n - x splits: every place gets its BranchIdx from the repo's
// residue-field enumeration, and the oracle identifies it by the irreducible factor pi(y) of
// p(y^n) that the residue factor phi divides over K_p = Q[x]/(p).
// ---------------------------------------------------------------------------------------

func TestHessGenus0OracleSplitNonlinearPrimes(t *testing.T) {
	cases := []struct {
		n     int
		prime map[int]int64
	}{
		{2, map[int]int64{2: 1, 1: 1, 0: 1}}, // x^2+x+1: y^4+y^2+1 = (y^2+y+1)(y^2-y+1), two places of degree 2
		{3, map[int]int64{2: 1, 0: 1}},       // x^2+1: y^6+1 = (y^2+1)(y^4-y^2+1), places of degree 2 and 4
		{4, map[int]int64{2: 1, 0: 1}},
		{3, map[int]int64{2: 1, 1: 1, 0: 1}},
	}
	rng := newHessRand(5)
	for _, tc := range cases {
		basis := hessRadicalBasis(t, tc.n, polyFromCoeffs(map[int]int64{1: 1}))
		ext := basis.Extension
		primePOF := hessPolyPrime(tc.prime)
		dense, _ := hessPOFToDense(primePOF)
		q := hzMonic(dense)
		branches, err := finitePrimeBranchesFromResidueField(ext, makeMonic(primePOF))
		if err != nil {
			t.Fatalf("n=%d: branches: %v", tc.n, err)
		}
		// p(y^n) and its irreducible factors over Q.
		composed := hzCompose(q, tc.n)
		cPOF := polynomial.NewPolyOverFieldZero()
		for i, c := range composed {
			if c.Sign() != 0 {
				cPOF = cPOF.Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(c), i))
			}
		}
		facs, err := polynomial.FactorUnivariateQ(cPOF)
		if err != nil {
			t.Fatalf("n=%d: factoring p(y^n): %v", tc.n, err)
		}
		var cand []hzPoly
		for _, f := range facs {
			if f != nil && f.Degree() > 0 {
				d, _ := hessPOFToDense(f)
				cand = append(cand, hzMonic(d))
			}
		}
		places := map[string]hessOraclePlace{
			"Q0":  {name: "Q0", place: hessFinitePlace(linearPrime("x", 0), 0), pi: hzFromInts(0, 1)},
			"INF": {name: "INF", place: Place{Kind: PlaceInfinite}, pi: nil},
		}
		R1 := hzRing{q}
		for idx, br := range branches {
			phi := make(hwPoly, br.Factor.Degree()+1)
			for k := range phi {
				var rf *polynomial.RationalFunc
				if k == 0 {
					rf = br.Factor.Const
				} else {
					for tm := br.Factor.Head; tm != nil; tm = tm.Next {
						if tm.Exp == k {
							rf = tm.Coeff
						}
					}
				}
				if rf == nil || rf.IsZero() {
					continue
				}
				num, den, _ := hessRFToDense(rf, "x")
				dinv, _ := R1.inv(den)
				phi[k] = R1.mul(R1.red(num), dinv)
			}
			var pi hzPoly
			matches := 0
			for _, c := range cand {
				pw := make(hwPoly, len(c))
				for i := range c {
					pw[i] = hzConst(c[i])
				}
				_, rem, ok := R1.wDivMod(pw, R1.wTrim(phi))
				if ok && R1.wIsZero(rem) {
					pi = c
					matches++
				}
			}
			if matches != 1 {
				t.Fatalf("n=%d: residue factor %d divides %d candidate primes", tc.n, idx, matches)
			}
			name := "B" + hessItoa(idx)
			places[name] = hessOraclePlace{name: name, place: hessFinitePlace(primePOF, idx), pi: pi}
		}
		names := []string{}
		for nm := range places {
			names = append(names, nm)
		}
		hessSortStrings(names)
		for trial := 0; trial < 14; trial++ {
			dc := map[string]int{}
			D := NewDivisor(ext)
			for i, k := 0, 1+rng.intn(4); i < k; i++ {
				nm := names[rng.intn(len(names))]
				c := rng.intn(8) - 3
				if c == 0 {
					continue
				}
				dc[nm] += c
				D.AddPlace(places[nm].place, c)
			}
			label := "n=" + hessItoa(tc.n) + " prime " + hzString(q) + divisorLabel(dc)
			space, _, _, ok, err := hessRiemannRochBasis(D, basis)
			if err != nil {
				t.Errorf("%s: error: %v", label, err)
				continue
			}
			if !ok {
				t.Errorf("%s: declined: %s", label, hessDeclineReason(D, basis))
				continue
			}
			oracleCheck(t, label, tc.n, dc, places, space)
		}
	}
}

// A Place whose Prime is a scalar multiple of the monic prime, and a divisor that spells one place
// as two Place keys (different Prime pointers), mean the same divisor.
func TestHessPrimeNormalizationAndMergedPlaces(t *testing.T) {
	basis := hessRadicalBasis(t, 3, polyFromCoeffs(map[int]int64{3: 1, 0: 1}))
	ext := basis.Extension
	places := hessCubicPlaces(t, ext)

	ref := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(places["Q"], 2)
		d.AddPlace(places["S"], -1)
	})
	refRes, _, err := hessRiemannRochCompute(ref, basis)
	if err != nil || refRes == nil {
		t.Fatalf("reference: %v", err)
	}

	// Q over 3x + 3 instead of x + 1, S over 5(x^2-x+1) instead of x^2-x+1.
	scaledQ := Place{Kind: PlaceFinite, Prime: hessPolyPrime(map[int]int64{1: 3, 0: 3}), BranchIdx: 0}
	scaledS := Place{Kind: PlaceFinite, Prime: hessPolyPrime(map[int]int64{2: 5, 1: -5, 0: 5}), BranchIdx: 0}
	alt := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(scaledQ, 2)
		d.AddPlace(scaledS, -1)
	})
	altRes, reason, err := hessRiemannRochCompute(alt, basis)
	if err != nil || altRes == nil {
		t.Fatalf("scaled primes: reason=%q err=%v", reason, err)
	}
	if len(altRes.space) != len(refRes.space) || !hessSpansEqual(t, altRes.space, refRes.space) {
		t.Errorf("scaled primes changed the space: dim %d against %d", len(altRes.space), len(refRes.space))
	}

	// 2Q as two Place keys with distinct Prime pointers: Q once over x+1 and once over 2x+2.
	merged := mustDivisor(ext, func(d *Divisor) {
		d.AddPlace(places["Q"], 1)
		d.AddPlace(Place{Kind: PlaceFinite, Prime: hessPolyPrime(map[int]int64{1: 2, 0: 2}), BranchIdx: 0}, 1)
		d.AddPlace(places["S"], -1)
	})
	mergedRes, reason, err := hessRiemannRochCompute(merged, basis)
	if err != nil || mergedRes == nil {
		t.Fatalf("merged places: reason=%q err=%v", reason, err)
	}
	if len(mergedRes.space) != len(refRes.space) || !hessSpansEqual(t, mergedRes.space, refRes.space) {
		t.Errorf("merged places changed the space: dim %d against %d", len(mergedRes.space), len(refRes.space))
	}
	if refRes.weightedDeg != mergedRes.weightedDeg || refRes.weightedDeg != altRes.weightedDeg {
		t.Errorf("weighted degrees differ: %d %d %d", refRes.weightedDeg, altRes.weightedDeg, mergedRes.weightedDeg)
	}
}
