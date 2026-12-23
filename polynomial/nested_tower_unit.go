package polynomial

import (
	"math/big"
	"sort"
)

// nested_tower_unit.go (Ferratica-6nbz4): a PROOF that an element of a tower ring is a unit,
// without computing its inverse over the coefficient field.
//
// WHY. R = K[y_1..y_m]/(P_1..P_m) is a free K-module of rank N, K = Q(x, theta, ..) the coefficient
// field. Multiplication by a in R is a K-linear map with matrix M_a, and
//
//	a is a unit of R  <=>  that map is injective  <=>  det(M_a) != 0,
//
// because an injective endomorphism of a finite-dimensional vector space is surjective, so 1 = a*u for
// some u. Computing u over K = Q(x, theta) by Gauss-Jordan elimination is exact but swells: for the
// denominator of a formally differentiated fraction on a sextic it took minutes. Only the fact
// det(M_a) != 0 is needed, and a nonzero VALUE proves a rational function nonzero.
//
// THE PROOF. Let p be a rational point (a rational number for every symbol of K that occurs) at which
// every structure constant of R and every coordinate of a is regular. Evaluation at p is a ring
// homomorphism from the local ring of p in K, so it maps R (over that local ring) onto
// R_p = Q[y_1..y_m]/(P_1(p)..P_m(p)), the element a to a(p), and M_a to the matrix of a(p) in R_p:
// det(M_a)(p) = det(M_{a(p)}). If a(p) has an inverse in R_p, which inverse() computes over Q and
// checks by multiplication, that determinant is nonzero, hence det(M_a) != 0 and a is a unit of R.
// R_p need not be reduced or a field for this.
//
// ONE DIRECTION ONLY. A point where a(p) is not invertible proves nothing: a may be a unit whose
// determinant vanishes there. provedUnit then tries the next point and finally answers false, which
// callers read as "not proved", never as "zero divisor".

// nestedTowerUnitPoints is how many rational points provedUnit tries.
//
// CLAUDE.md §7 override (Ferratica-6nbz4): det(M_a) is a nonzero rational function for every
// unit a, and it vanishes on a proper subvariety only, so some point always works; the search here
// stops after this many fixed points and reports "not proved". The complete version would continue
// (or compute the inverse over K). A unit that is not proved costs a certificate, never correctness.
const nestedTowerUnitPoints = 6

// nestedTowerUnitPrimes are the values the points are built from.
var nestedTowerUnitPrimes = []int64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}

// nestedTowerUnitPoint is the k-th point for the given symbols: a positive rational other than 1 for
// each symbol, a quotient of two of the primes above chosen by the symbol's position and by k.
func nestedTowerUnitPoint(symbols []string, k int) map[string]*big.Rat {
	point := make(map[string]*big.Rat, len(symbols))
	n := len(nestedTowerUnitPrimes)
	for i, s := range symbols {
		num := nestedTowerUnitPrimes[(i+5*k)%n]
		den := nestedTowerUnitPrimes[(i+6*k+3)%n]
		if num == den {
			den = 1
		}
		point[s] = big.NewRat(num, den)
	}
	return point
}

// symbols collects the non-generator symbols of the ring's relations into vars.
func (r *nestedTowerRing) symbols(vars map[string]bool) {
	for _, rule := range r.rels {
		for _, e := range rule {
			for _, c := range e {
				collectRationalFuncVars(c, vars)
			}
		}
	}
}

// rationalFuncAt evaluates c at the point; ok=false when a symbol is unbound or the denominator
// vanishes there.
func rationalFuncAt(c *RationalFunc, point map[string]*big.Rat) (*RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return rationalZero, true
	}
	num, ok := evalPolyMVAtRatPoint(c.Num, point)
	if !ok {
		return nil, false
	}
	den, ok := evalPolyMVAtRatPoint(c.Den, point)
	if !ok || den.Sign() == 0 {
		return nil, false
	}
	return NewRationalConst(new(big.Rat).Quo(num, den)), true
}

// at is the ring R_p: the same generators and degrees, every structure constant evaluated at the
// point. ok=false when one of them is not regular there.
func (r *nestedTowerRing) at(point map[string]*big.Rat) (*nestedTowerRing, bool) {
	out := newNestedTowerRing()
	for i, name := range r.gens {
		rule := make([]towerElem, len(r.rels[i]))
		for j, e := range r.rels[i] {
			rule[j] = make(towerElem, len(e))
			for b, c := range e {
				v, ok := rationalFuncAt(c, point)
				if !ok {
					return nil, false
				}
				rule[j][b] = v
			}
		}
		if err := out.adjoin(name, r.degs[i], rule); err != nil {
			return nil, false
		}
	}
	return out, true
}

// withRootOf is the ring R[z]/(s(z)): R with one more generator z = s.Var, a root of the polynomial s
// of degree at least 1 whose coefficients lie in the coefficient field K (no generator of R in them).
// ok=false when s is not of that shape. R itself is not modified.
//
// WHY. A root-sum term is a sum over the roots alpha of s, with alpha in its argument. For each root,
// z -> alpha is a ring homomorphism from R[z]/(s) to R with alpha adjoined to its constants, and a
// homomorphism maps units to units. So an argument proved a unit HERE is a unit at every root; s need
// not be squarefree or irreducible for that. The converse is not used: an argument that is not proved
// a unit here is refused, although it may be a unit at some of the roots.
func (r *nestedTowerRing) withRootOf(s *PolyOverField) (*nestedTowerRing, bool) {
	if s == nil || s.Degree() < 1 || s.Var == "" || r.genIndex(s.Var) >= 0 {
		return nil, false
	}
	d := s.Degree()
	lead := coeffAtPolyOverField(s, d)
	rule := make([]towerElem, d)
	for j := 0; j <= d; j++ {
		c := coeffAtPolyOverField(s, j)
		if !r.freeOfGens(c.Num) || !r.freeOfGens(c.Den) || rationalFuncDependsOnVar(c, s.Var) {
			return nil, false
		}
		if j < d {
			rule[j] = r.scalar(c.Div(lead).Neg())
		}
	}
	out := &nestedTowerRing{
		gens:  append([]string(nil), r.gens...),
		degs:  append([]int(nil), r.degs...),
		sizes: append([]int(nil), r.sizes...),
		rels:  append([][]towerElem(nil), r.rels...),
	}
	if err := out.adjoin(s.Var, d, rule); err != nil {
		return nil, false
	}
	return out, true
}

// provedUnitPoly reports whether the image in R of the polynomial p (in the ring's generators and
// symbols of K) is PROVED a unit, by the argument of the file comment. The polynomial is evaluated at
// the point BEFORE its normal form is taken, so the cost does not depend on its size over K.
func (r *nestedTowerRing) provedUnitPoly(p *PolyMV) bool {
	if p == nil || p.IsZero() {
		return false
	}
	vars := map[string]bool{}
	r.symbols(vars)
	for v := range collectAllVariablesPolyMV(p) {
		vars[v] = true
	}
	for _, g := range r.gens {
		delete(vars, g)
	}
	symbols := make([]string, 0, len(vars))
	for v := range vars {
		symbols = append(symbols, v)
	}
	sort.Strings(symbols)
	for k := 0; k < nestedTowerUnitPoints; k++ {
		point := nestedTowerUnitPoint(symbols, k)
		ringAt, ok := r.at(point)
		if !ok {
			continue
		}
		image := ringAt.fromPolyMV(substituteRatAssignmentPolyMV(p, point))
		if _, ok := ringAt.inverse(image); ok {
			return true
		}
	}
	return false
}

// provedUnit is provedUnitPoly for an element given by its coordinates.
func (r *nestedTowerRing) provedUnit(a towerElem) bool {
	if len(a) != r.size() || towerElemIsZero(a) {
		return false
	}
	f := r.toRationalFunc(a)
	// The denominator is a nonzero element of K, a unit; only the numerator decides.
	return r.provedUnitPoly(f.Num)
}
