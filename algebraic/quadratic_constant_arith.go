// algebraic/quadratic_constant_arith.go
//
// Exact arithmetic in K = Q[c]/(c^2 + m1*c + m0), a quadratic constant field, and in K[x]: the
// coordinate ring of the relative fraction-free derivative trace (dlog_trace_fraction_free_relative.go).
//
// A constant of K is a0 + a1*c with rational a_i (kqConst); an element of K[x] is a pair of dense
// polynomials over Q, a0(x) + a1(x)*c (kxElem, the hz* toolkit of riemann_roch_hess_local.go). The
// Galois conjugate is c -> -m1 - c and the norm a*conj(a) = a0^2 - m1*a0*a1 + m0*a1^2 lies in Q
// (respectively Q[x]), so an inverse in K, and a denominator in K[x], are rationalized in closed
// form with no gcd and no linear solve.
package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// ---------------------------------------------------------------------------------------
// K = Q[c]/(c^2 + m1 c + m0) and K[x]
// ---------------------------------------------------------------------------------------

// kqConst is a constant a0 + a1*c of K.
type kqConst [2]*big.Rat

// kqField is K = Q[c]/(c^2 + m1*c + m0), cVar the name the repo gives c in its multivariate
// polynomials. The relation is monic: a non-monic minimal polynomial is divided by its lead.
type kqField struct {
	cVar   string
	m1, m0 *big.Rat
}

func kqZero() kqConst { return kqConst{new(big.Rat), new(big.Rat)} }
func kqOne() kqConst  { return kqConst{big.NewRat(1, 1), new(big.Rat)} }

func (k kqConst) isZero() bool { return k[0].Sign() == 0 && k[1].Sign() == 0 }

func (f *kqField) cAdd(a, b kqConst) kqConst {
	return kqConst{new(big.Rat).Add(a[0], b[0]), new(big.Rat).Add(a[1], b[1])}
}

func (f *kqField) cSub(a, b kqConst) kqConst {
	return kqConst{new(big.Rat).Sub(a[0], b[0]), new(big.Rat).Sub(a[1], b[1])}
}

func (f *kqField) cNeg(a kqConst) kqConst {
	return kqConst{new(big.Rat).Neg(a[0]), new(big.Rat).Neg(a[1])}
}

func (f *kqField) cScale(a kqConst, s *big.Rat) kqConst {
	return kqConst{new(big.Rat).Mul(a[0], s), new(big.Rat).Mul(a[1], s)}
}

// cMul uses c^2 = -m1*c - m0.
func (f *kqField) cMul(a, b kqConst) kqConst {
	a1b1 := new(big.Rat).Mul(a[1], b[1])
	r0 := new(big.Rat).Mul(a[0], b[0])
	r0.Sub(r0, new(big.Rat).Mul(f.m0, a1b1))
	r1 := new(big.Rat).Mul(a[0], b[1])
	r1.Add(r1, new(big.Rat).Mul(a[1], b[0]))
	r1.Sub(r1, new(big.Rat).Mul(f.m1, a1b1))
	return kqConst{r0, r1}
}

// cConj is the Galois conjugate: c -> -m1 - c, the other root of the relation.
func (f *kqField) cConj(a kqConst) kqConst {
	r0 := new(big.Rat).Sub(a[0], new(big.Rat).Mul(f.m1, a[1]))
	return kqConst{r0, new(big.Rat).Neg(a[1])}
}

// cNorm is a*conj(a) = a0^2 - m1 a0 a1 + m0 a1^2, a rational number.
func (f *kqField) cNorm(a kqConst) *big.Rat {
	n := new(big.Rat).Mul(a[0], a[0])
	n.Sub(n, new(big.Rat).Mul(f.m1, new(big.Rat).Mul(a[0], a[1])))
	n.Add(n, new(big.Rat).Mul(f.m0, new(big.Rat).Mul(a[1], a[1])))
	return n
}

// cInv is conj(a)/N(a); ok = false for a = 0.
func (f *kqField) cInv(a kqConst) (kqConst, bool) {
	n := f.cNorm(a)
	if n.Sign() == 0 {
		return kqConst{}, false
	}
	return f.cScale(f.cConj(a), new(big.Rat).Inv(n)), true
}

// kqFieldOf reads the constant field of the differential field: exactly one algebraic constant
// whose minimal polynomial is a rational quadratic. Anything else is a decline.
func kqFieldOf(field *polynomial.DifferentialField) (*kqField, string) {
	if field == nil || field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		return nil, "the coefficient field is not Q with exactly one algebraic constant"
	}
	ac := field.ConstField.AlgebraicConstants[0]
	if ac == nil || ac.MinimalPoly == nil {
		return nil, "the algebraic constant has no minimal polynomial"
	}
	cVar := ac.MinimalPoly.Var
	if cVar == "" && ac.Rep != nil {
		cVar = ac.Rep.Var
	}
	if cVar == "" {
		return nil, "the algebraic constant has no variable"
	}
	coeffs, ok := univariateRatCoeffs(ac.MinimalPoly, cVar)
	if !ok || len(coeffs) != 3 || coeffs[2].Sign() == 0 {
		return nil, "the minimal polynomial of the algebraic constant is not a rational quadratic"
	}
	lead := coeffs[2]
	return &kqField{
		cVar: cVar,
		m1:   new(big.Rat).Quo(coeffs[1], lead),
		m0:   new(big.Rat).Quo(coeffs[0], lead),
	}, ""
}

// kqMaxXDegree and kqMaxConstExponent bound the exponents kqRead accepts (CLAUDE.md section 7
// cost guardrail: a larger exponent declines to the unchanged elimination, never changes a value).
// The terms of a log argument or of its derivative are far below both.
const (
	kqMaxXDegree       = 1 << 12
	kqMaxConstExponent = 256
)

// kqRead reads a polynomial in the variables xVar and the constant c (rational coefficients only)
// as an element of K[x]: coordinates a0(x) + a1(x)*c with c^j reduced by the relation. Any other
// variable, or a missing coefficient, is a decline.
func (f *kqField) kqRead(p *polynomial.PolyMV, xVar string) (kxElem, bool) {
	if p == nil || p.IsZero() {
		return kxElem{}, true
	}
	// cPow[j] = c^j in the basis 1, c; grown on demand.
	cPow := []kqConst{kqOne(), {new(big.Rat), big.NewRat(1, 1)}}
	cPowOf := func(j int) kqConst {
		for len(cPow) <= j {
			cPow = append(cPow, f.cMul(cPow[len(cPow)-1], cPow[1]))
		}
		return cPow[j]
	}
	var acc [2]map[int]*big.Rat
	for i := range acc {
		acc[i] = map[int]*big.Rat{}
	}
	add := func(xe, ce int, coeff *big.Rat) {
		if coeff == nil || coeff.Sign() == 0 {
			return
		}
		cp := cPowOf(ce)
		for i := 0; i < 2; i++ {
			if cp[i].Sign() == 0 {
				continue
			}
			t := new(big.Rat).Mul(coeff, cp[i])
			if cur, ok := acc[i][xe]; ok {
				cur.Add(cur, t)
			} else {
				acc[i][xe] = t
			}
		}
	}
	var walk func(q *polynomial.PolyMV, xe, ce int) bool
	walk = func(q *polynomial.PolyMV, xe, ce int) bool {
		if q == nil || q.IsZero() {
			return true
		}
		// A decline, not a loop: the powers of the constant are built one multiplication at a time and
		// the x-coordinates are dense, so an absurd exponent must not become absurd work.
		if xe > kqMaxXDegree || ce > kqMaxConstExponent {
			return false
		}
		if q.Var == "" {
			if q.Head != nil || q.Const == nil {
				return false
			}
			add(xe, ce, q.Const)
			return true
		}
		if q.Var != xVar && q.Var != f.cVar {
			return false
		}
		if q.Const != nil && q.Const.Sign() != 0 {
			add(xe, ce, q.Const)
		}
		for t := q.Head; t != nil; t = t.Next {
			if t.Exp < 0 {
				return false
			}
			nx, nc := xe, ce
			if q.Var == xVar {
				nx += t.Exp
			} else {
				nc += t.Exp
			}
			if !walk(t.Coeff, nx, nc) {
				return false
			}
		}
		return true
	}
	if !walk(p, 0, 0) {
		return kxElem{}, false
	}
	var out kxElem
	for i := 0; i < 2; i++ {
		deg := -1
		for xe := range acc[i] {
			if xe > deg {
				deg = xe
			}
		}
		if deg < 0 {
			continue
		}
		poly := make(hzPoly, deg+1)
		for j := range poly {
			poly[j] = new(big.Rat)
		}
		for xe, c := range acc[i] {
			poly[xe].Set(c)
		}
		out[i] = hzTrim(poly)
	}
	return out, true
}

// kqReadConst reads a RationalFunc free of x as a constant of K: numerator times the inverse of
// the denominator in K.
func (f *kqField) kqReadConst(rf *polynomial.RationalFunc, xVar string) (kqConst, bool) {
	if rf == nil || rf.IsZero() {
		return kqZero(), true
	}
	num, ok := f.kqRead(rf.Num, xVar)
	if !ok {
		return kqConst{}, false
	}
	nc, ok := kxToConst(num)
	if !ok {
		return kqConst{}, false
	}
	if rf.Den == nil || rf.Den.IsOne() {
		return nc, true
	}
	den, ok := f.kqRead(rf.Den, xVar)
	if !ok {
		return kqConst{}, false
	}
	dc, ok := kxToConst(den)
	if !ok {
		return kqConst{}, false
	}
	inv, ok := f.cInv(dc)
	if !ok {
		return kqConst{}, false
	}
	return f.cMul(nc, inv), true
}

// kxElem is an element a0(x) + a1(x)*c of K[x]: two dense polynomials over Q, never mutated, each
// trimmed (nil is zero).
type kxElem [2]hzPoly

func kxToConst(e kxElem) (kqConst, bool) {
	out := kqZero()
	for i := 0; i < 2; i++ {
		t := hzTrim(e[i])
		switch {
		case len(t) == 0:
		case len(t) == 1:
			out[i].Set(t[0])
		default:
			return kqConst{}, false
		}
	}
	return out, true
}

func kxFromConst(c kqConst) kxElem {
	return kxElem{hzConst(c[0]), hzConst(c[1])}
}

func kxIsZero(a kxElem) bool { return len(hzTrim(a[0])) == 0 && len(hzTrim(a[1])) == 0 }

func kxEqual(a, b kxElem) bool { return hzEq(a[0], b[0]) && hzEq(a[1], b[1]) }

func kxAdd(a, b kxElem) kxElem { return kxElem{hzAdd(a[0], b[0]), hzAdd(a[1], b[1])} }
func kxSub(a, b kxElem) kxElem { return kxElem{hzSub(a[0], b[0]), hzSub(a[1], b[1])} }

// kxScaleX multiplies by a polynomial s(x) over Q.
func kxScaleX(a kxElem, s hzPoly) kxElem { return kxElem{hzMul(a[0], s), hzMul(a[1], s)} }

// kxMulConst multiplies by a constant of K.
func (f *kqField) kxMulConst(a kxElem, k kqConst) kxElem {
	a1k1 := hzScale(a[1], k[1])
	r0 := hzSub(hzScale(a[0], k[0]), hzScale(a1k1, f.m0))
	r1 := hzAdd(hzScale(a[0], k[1]), hzScale(a[1], k[0]))
	r1 = hzSub(r1, hzScale(a1k1, f.m1))
	return kxElem{r0, r1}
}

// kxMul is the product in K[x], c^2 = -m1*c - m0.
func (f *kqField) kxMul(a, b kxElem) kxElem {
	a1b1 := hzMul(a[1], b[1])
	r0 := hzSub(hzMul(a[0], b[0]), hzScale(a1b1, f.m0))
	r1 := hzAdd(hzMul(a[0], b[1]), hzMul(a[1], b[0]))
	r1 = hzSub(r1, hzScale(a1b1, f.m1))
	return kxElem{r0, r1}
}

// kxConj is the Galois conjugate, c -> -m1 - c.
func (f *kqField) kxConj(a kxElem) kxElem {
	return kxElem{hzSub(a[0], hzScale(a[1], f.m1)), hzNeg(a[1])}
}

// kxNorm is a*conj(a) = a0^2 - m1 a0 a1 + m0 a1^2, a polynomial over Q.
func (f *kqField) kxNorm(a kxElem) hzPoly {
	n := hzMul(a[0], a[0])
	n = hzSub(n, hzScale(hzMul(a[0], a[1]), f.m1))
	return hzAdd(n, hzScale(hzMul(a[1], a[1]), f.m0))
}
