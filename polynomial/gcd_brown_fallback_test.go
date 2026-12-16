package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-47d15: ∫1/((d+e·x)(a+b·x+c·x²)⁵)dx over Q(a,b,c,d,e) ran for hours and
// allocated 5 TB because PolyMVGCD returned 1 whenever its PRS path bailed out, so
// RationalFunc.Simplify shipped unreduced parametric fractions that compounded at every
// Hermite step. These tests pin the three repairs: the certified Brown fallback in PolyMVGCD,
// Henrici's rule in the fraction arithmetic, and the exact scaling in makeIntegralPoly.

func fb47Var(name string) *PolyMV { return NewPolyVar(name) }

func fb47Const(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }

// fb47Pow returns p^n.
func fb47Pow(p *PolyMV, n int) *PolyMV {
	out := fb47Const(1)
	for i := 0; i < n; i++ {
		out = out.Mul(p)
	}
	return out
}

// fb47ResultantLikeFactor is (b²−4ac)·(cd²−bde+ae²), the shape of the constants that divide
// the Hermite cofactors of the 47d15 integrand.
func fb47ResultantLikeFactor() *PolyMV {
	a, b, c, d, e := fb47Var("a"), fb47Var("b"), fb47Var("c"), fb47Var("d"), fb47Var("e")
	disc := b.Mul(b).Sub(fb47Const(4).Mul(a).Mul(c))
	res := c.Mul(d).Mul(d).Sub(b.Mul(d).Mul(e)).Add(a.Mul(e).Mul(e))
	return disc.Mul(res)
}

// fb47BigCoprimePair returns two dense 5-variable polynomials p, q with no common factor and
// several hundred terms each, so that g·p and g·q exceed maxGCDTermSize.
func fb47BigCoprimePair() (*PolyMV, *PolyMV) {
	a, b, c, d, e := fb47Var("a"), fb47Var("b"), fb47Var("c"), fb47Var("d"), fb47Var("e")
	p := fb47Pow(a.Add(b).Add(c).Add(d).Add(e).Add(fb47Const(1)), 5)
	q := fb47Pow(a.Sub(b).Add(c).Sub(d).Add(e).Add(fb47Const(2)), 5)
	return p, q
}

// fb47Associate reports whether got = unit·want for a nonzero rational unit.
func fb47Associate(got, want *PolyMV) bool {
	if got == nil || want == nil || got.IsZero() || want.IsZero() {
		return false
	}
	q, err := PolyMVExactDiv(got, want)
	return err == nil && q != nil && q.IsConstant()
}

func fb47Divides(t *testing.T, g, p *PolyMV, what string) {
	t.Helper()
	if _, err := PolyMVExactDiv(p, g); err != nil {
		t.Fatalf("%s: %v does not divide %s", what, g, what)
	}
}

func TestPolyMVGCDBrownFallbackWhenPRSGivesUp(t *testing.T) {
	g := fb47ResultantLikeFactor()
	p, q := fb47BigCoprimePair()
	A := g.Mul(p)
	B := g.Mul(q)
	if n := countPolyMVTerms(A) + countPolyMVTerms(B); n <= maxGCDTermSize {
		t.Fatalf("operands too small to exercise the bailout: %d terms", n)
	}
	// The PRS path must give up on these operands; otherwise the test is not exercising the
	// fallback and should be rebuilt with larger operands.
	ctx := newPolyMVGCDContext()
	prs := polyMVGCDWithContext(ctx, A, B, 0)
	if !ctx.gaveUp {
		t.Fatalf("PRS path did not give up on %d-term operands (returned %v); enlarge the inputs", countPolyMVTerms(A)+countPolyMVTerms(B), prs)
	}
	G := PolyMVGCD(A, B)
	if G == nil || G.IsZero() || G.IsConstant() {
		t.Fatalf("PolyMVGCD returned %v: the PRS bailout was shipped as gcd 1 (Ferratica-47d15)", G)
	}
	fb47Divides(t, G, A, "A")
	fb47Divides(t, G, B, "B")
	// G is an associate of g: g | G as well.
	fb47Divides(t, g, G, "G")
	if countPolyMVTerms(G) != countPolyMVTerms(g) {
		t.Fatalf("gcd has %d terms, want %d (g = %v, G = %v)", countPolyMVTerms(G), countPolyMVTerms(g), g, G)
	}
}

func TestRationalFuncMulCancelsCrossFactorsOnReducedOperands(t *testing.T) {
	g := fb47ResultantLikeFactor()
	p, q := fb47BigCoprimePair()
	a := fb47Var("a")
	// r = p/(g·q), s = q·(a+1)/(g·p): the product is (a+1)/g².
	r := &RationalFunc{Num: p, Den: g.Mul(q)}
	s := &RationalFunc{Num: q.Mul(a.Add(fb47Const(1))), Den: g.Mul(p)}
	prod := r.Mul(s)
	wantNum := a.Add(fb47Const(1))
	wantDen := g.Mul(g)
	if !fb47Associate(prod.Num, wantNum) || !fb47Associate(prod.Den, wantDen) {
		t.Fatalf("product not reduced: got (%d-term)/(%d-term), want (a+1)/g² = (%d-term)/(%d-term)",
			countPolyMVTerms(prod.Num), countPolyMVTerms(prod.Den), countPolyMVTerms(wantNum), countPolyMVTerms(wantDen))
	}
}

func TestRationalFuncAddUsesHenriciDenominator(t *testing.T) {
	g := fb47ResultantLikeFactor()
	p, q := fb47BigCoprimePair()
	// 1/(g·p) + 1/(g·q) = (p+q)/(g·p·q): the denominator carries g once, not g².
	r := &RationalFunc{Num: fb47Const(1), Den: g.Mul(p)}
	s := &RationalFunc{Num: fb47Const(1), Den: g.Mul(q)}
	sum := r.Add(s)
	wantDen := g.Mul(p).Mul(q)
	if !fb47Associate(sum.Den, wantDen) {
		t.Fatalf("sum denominator has %d terms, want g·p·q with %d terms", countPolyMVTerms(sum.Den), countPolyMVTerms(wantDen))
	}
	if !fb47Associate(sum.Num, p.Add(q)) {
		t.Fatalf("sum numerator has %d terms, want p+q with %d terms", countPolyMVTerms(sum.Num), countPolyMVTerms(p.Add(q)))
	}
}

func TestDenseRationalMulAndAddStayReduced(t *testing.T) {
	g := fb47ResultantLikeFactor()
	p, q := fb47BigCoprimePair()
	a := fb47Var("a")
	// Through the dense layer that PolyOverField arithmetic uses: (p/(g·q))·(q·(a+1)/(g·p)).
	r := normalizeDenseRational(polyMVToDense(p), polyMVToDense(g.Mul(q)))
	s := normalizeDenseRational(polyMVToDense(q.Mul(a.Add(fb47Const(1)))), polyMVToDense(g.Mul(p)))
	prod := denseRationalMul(r, s)
	if !fb47Associate(densePolyToPolyMV(prod.num), a.Add(fb47Const(1))) || !fb47Associate(densePolyToPolyMV(prod.den), g.Mul(g)) {
		t.Fatalf("dense product not reduced: (%d-term)/(%d-term)", len(prod.num), len(prod.den))
	}
	one := normalizeDenseRational(polyMVToDense(fb47Const(1)), polyMVToDense(g.Mul(p)))
	two := normalizeDenseRational(polyMVToDense(fb47Const(1)), polyMVToDense(g.Mul(q)))
	sum := denseRationalAdd(one, two)
	if !fb47Associate(densePolyToPolyMV(sum.den), g.Mul(p).Mul(q)) {
		t.Fatalf("dense sum denominator has %d terms, want g·p·q with %d terms", len(sum.den), countPolyMVTerms(g.Mul(p).Mul(q)))
	}
}

func TestMakeIntegralPolyScalesByExactDivision(t *testing.T) {
	g := fb47ResultantLikeFactor()
	p, q := fb47BigCoprimePair()
	// P(x) = 1/(g·p) + x/(g·q); lcm = g·p·q; the scaled polynomial is q + p·x with unit denominators.
	P := NewPolyOverFieldConst(&RationalFunc{Num: fb47Const(1), Den: g.Mul(p)}).
		Add(NewPolyOverFieldMonomial("x", &RationalFunc{Num: fb47Const(1), Den: g.Mul(q)}, 1))
	lcm := g.Mul(p).Mul(q)
	out := makeIntegralPoly(P, lcm)
	c0 := out.Const
	if c0 == nil || !c0.Den.IsOne() || !fb47Associate(c0.Num, q) {
		t.Fatalf("constant coefficient = %v, want q with unit denominator", c0)
	}
	var c1 *RationalFunc
	for term := out.Head; term != nil; term = term.Next {
		if term.Exp == 1 {
			c1 = term.Coeff
		}
	}
	if c1 == nil || !c1.Den.IsOne() || !fb47Associate(c1.Num, p) {
		t.Fatalf("x coefficient = %v, want p with unit denominator", c1)
	}
}
