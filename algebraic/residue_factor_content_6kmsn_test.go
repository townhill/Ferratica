package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-6kmsn: residueFactorParameterPrimitivePart divides a parametric residue orbit by
// the content of its coefficients, which leaves its roots, and so the orbit, unchanged (Trager Ch.5,
// printed p.276; Brown 1971 Algorithm C, p.483).

// contentTestPoly builds sum coef * prod(letters of mono) over Q.
func contentTestPoly(terms map[string]int64) *polynomial.PolyMV {
	out := polynomial.NewPolyZero()
	for mono, coef := range terms {
		term := polynomial.NewPolyConst(big.NewRat(coef, 1))
		for _, v := range mono {
			term = term.Mul(polynomial.NewPolyVar(string(v)))
		}
		out = out.Add(term)
	}
	return out
}

func contentTestPow(p *polynomial.PolyMV, k int) *polynomial.PolyMV {
	out := polynomial.NewPolyConst(big.NewRat(1, 1))
	for i := 0; i < k; i++ {
		out = out.Mul(p)
	}
	return out
}

// residueOrbitOf builds lc*z^2 + l1*z + p0 (l1 may be nil).
func residueOrbitOf(lc, l1, p0 *polynomial.PolyMV) *polynomial.PolyOverField {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	p := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalFunc(lc, one), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(p0, one)))
	if l1 != nil {
		p = p.Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalFunc(l1, one), 1))
	}
	return p
}

func orbitCoeff(r *polynomial.PolyOverField, e int) *polynomial.RationalFunc {
	if e == 0 {
		if r.Const == nil {
			return polynomial.NewRationalZero()
		}
		return r.Const
	}
	for t := r.Head; t != nil; t = t.Next {
		if t.Exp == e && t.Coeff != nil {
			return t.Coeff
		}
	}
	return polynomial.NewRationalZero()
}

// sameOrbit reports whether q = p/c for a nonzero c in K: q_i * p_n = p_i * q_n for every i.
func sameOrbit(p, q *polynomial.PolyOverField) bool {
	n := p.Degree()
	if q.Degree() != n {
		return false
	}
	lp, lq := orbitCoeff(p, n), orbitCoeff(q, n)
	for e := 0; e < n; e++ {
		if !orbitCoeff(q, e).Mul(lp).Sub(orbitCoeff(p, e).Mul(lq)).Simplify().IsZero() {
			return false
		}
	}
	return true
}

// leadingIsRationalMultipleOf reports whether the leading coefficient of q is lc times a rational.
func leadingIsRationalMultipleOf(q *polynomial.PolyOverField, lc *polynomial.PolyMV) bool {
	ratio := orbitCoeff(q, q.Degree()).Div(polynomial.NewRationalFunc(lc, polynomial.NewPolyConst(big.NewRat(1, 1)))).Simplify()
	return ratio.Num.IsConstant() && ratio.Den.IsConstant()
}

func TestResidueFactorParameterPrimitivePart(t *testing.T) {
	// The shape of the residue orbit of (f+g*x)*(a+b*arcsin(c*x))/(d+e*x)^4: the square residue is
	// p0/lc with lc = 36*(c^2*d^2 - 1)^5 (e = 1 here), and the residue polynomial carried both with a
	// common factor (c^2*d^2 - e^2)^19 that PolyMVGCD's PRS path gives up on.
	p0 := contentTestPoly(map[string]int64{"ffdddd": 4, "gfddddd": 4, "ggdddddd": 1}).
		Mul(contentTestPoly(map[string]int64{"cccccc": 1}))
	w := contentTestPoly(map[string]int64{"ccdd": 1, "": -1})
	lc := contentTestPoly(map[string]int64{"": 36}).Mul(contentTestPow(w, 5))
	l1 := contentTestPoly(map[string]int64{"bc": 2, "d": -1})
	for _, tc := range []struct {
		name    string
		k       int
		l1      *polynomial.PolyMV
		content *polynomial.PolyMV
	}{
		{"content w", 1, nil, nil},
		{"content 3*b*w^7", 7, nil, contentTestPoly(map[string]int64{"b": 3})},
		{"content 3*b*w^19", 19, nil, contentTestPoly(map[string]int64{"b": 3})},
		{"three terms, content w^3", 3, l1, nil},
	} {
		content := contentTestPow(w, tc.k)
		if tc.content != nil {
			content = content.Mul(tc.content)
		}
		var l1c *polynomial.PolyMV
		if tc.l1 != nil {
			l1c = tc.l1.Mul(content)
		}
		orbit := residueOrbitOf(lc.Mul(content), l1c, p0.Mul(content))
		got := residueFactorParameterPrimitivePart(orbit)
		if !sameOrbit(orbit, got) {
			t.Fatalf("%s: %v is not an associate of %v", tc.name, got, orbit)
		}
		if !leadingIsRationalMultipleOf(got, lc) {
			t.Fatalf("%s: leading coefficient %v still carries the content", tc.name, orbitCoeff(got, 2))
		}
	}
}

// TestResidueFactorParameterPrimitivePartLeavesOthers: orbits over Q, linear factors, coprime
// coefficients and coefficients with a parametric denominator keep their representative.
func TestResidueFactorParameterPrimitivePartLeavesOthers(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	a := polynomial.NewPolyVar("a")
	linear := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalFunc(a.Mul(a), one), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(a, one)))
	ratDen := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalFunc(a, a.Add(one)), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(a.Mul(a), one)))
	for _, tc := range []struct {
		name  string
		orbit *polynomial.PolyOverField
	}{
		{"orbit over Q", residueOrbitOf(polynomial.NewPolyConst(big.NewRat(2, 1)), nil, polynomial.NewPolyConst(big.NewRat(-1, 1)))},
		{"linear factor", linear},
		{"coprime coefficients", residueOrbitOf(a, nil, a.Add(one))},
		{"parametric denominator", ratDen},
	} {
		if got := residueFactorParameterPrimitivePart(tc.orbit); got.String() != tc.orbit.String() {
			t.Fatalf("%s changed: %v -> %v", tc.name, tc.orbit, got)
		}
	}
}
