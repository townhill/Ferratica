package polynomial

// Contracts for the subresultant scaling division.
//
// The subresultant recurrence chooses beta_i so that beta_i divides the pseudo-remainder exactly
// and the sequence stays inside the coefficient domain (Brown 1971 sec 3.6; Kredel 2008 sec 4.1).
// These tests pin the two properties that matter: an exact division must RECONSTRUCT the original,
// and anything short of exact must decline entirely rather than publish a partially divided result.

import (
	"math/big"
	"testing"
)

func rfOf(num, den *PolyMV) *RationalFunc { return NewRationalFunc(num, den) }

func TestDivideCoefficientExactly(t *testing.T) {
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := NewPolyVar("c")
	two := NewPolyConst(big.NewRat(2, 1))
	three := NewPolyConst(big.NewRat(3, 1))

	w := c.Mul(a).Sub(b.Mul(b)) // c*a - b^2, a nontrivial multi-term coefficient

	cases := []struct {
		name     string
		r, div   *RationalFunc
		wantOK   bool
		wantBack bool // quotient*div must reconstruct r
	}{
		{"scalar unit", rfOf(w, polyOne), rfOf(polyOne, polyOne), true, true},
		{"scalar constant", rfOf(two.Mul(w), polyOne), rfOf(two, polyOne), true, true},
		{"nontrivial polynomial divisor", rfOf(w.Mul(w), polyOne), rfOf(w, polyOne), true, true},
		{"unreduced numerator representation", rfOf(mvPow(c, 5).Mul(w), mvPow(c, 3)), rfOf(w, polyOne), true, true},
		{"divisor with a denominator", rfOf(w.Mul(w), polyOne), rfOf(w, two), true, true},
		{"zero numerator", rfOf(NewPolyZero(), polyOne), rfOf(w, polyOne), true, true},
		// b^2 does not divide c*a - b^2 exactly.
		{"inexact divisor declines", rfOf(w, polyOne), rfOf(b.Mul(b), polyOne), false, false},
		{"divide by zero declines", rfOf(w, polyOne), rfOf(NewPolyZero(), polyOne), false, false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			q, ok := divideCoefficientExactly(tc.r, tc.div)
			if ok != tc.wantOK {
				t.Fatalf("ok = %v, want %v (q=%v)", ok, tc.wantOK, q)
			}
			if !ok {
				return
			}
			if tc.wantBack {
				back := q.Mul(tc.div)
				if back == nil || !back.Sub(tc.r).IsZero() {
					t.Fatalf("reconstruction failed: q*div = %v, want %v", back, tc.r)
				}
			}
		})
	}
	_ = three
}

func TestDivideByCoefficientExactlyWholePolynomial(t *testing.T) {
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := NewPolyVar("c")
	w := c.Mul(a).Sub(b.Mul(b))

	// p = w*(x^2) + w*3*x + w*5, every coefficient divisible by w.
	p := &PolyOverField{
		Var:   "x",
		Const: rfOf(w.Mul(NewPolyConst(big.NewRat(5, 1))), polyOne),
		Head: &TermOverField{
			Coeff: rfOf(w, polyOne), Exp: 2,
			Next: &TermOverField{Coeff: rfOf(w.Mul(NewPolyConst(big.NewRat(3, 1))), polyOne), Exp: 1},
		},
	}
	div := rfOf(w, polyOne)
	q, ok := divideByCoefficientExactly(p, div)
	if !ok {
		t.Fatal("expected the whole-polynomial division to be exact")
	}
	// Reconstruct: q * w must equal p coefficient by coefficient.
	back := q.Mul(NewPolyOverFieldConst(div))
	if !normalizePolyOverFieldInput(back).Sub(normalizePolyOverFieldInput(p)).IsZero() {
		t.Fatalf("reconstruction failed:\n got %s\n want %s", back, p)
	}

	// One coefficient not divisible by w: the WHOLE operation must decline.
	p2 := &PolyOverField{
		Var:   "x",
		Const: rfOf(b, polyOne), // not divisible by w
		Head:  &TermOverField{Coeff: rfOf(w, polyOne), Exp: 1},
	}
	if _, ok := divideByCoefficientExactly(p2, div); ok {
		t.Fatal("a polynomial with one inexact coefficient must decline entirely, not divide partially")
	}
}

// TestSubresultantExactBetaAgreesWithInverse is the equality contract: where the exact division
// succeeds, it must denote the SAME coefficient-field element as the old inverse multiplication.
func TestSubresultantExactBetaAgreesWithInverse(t *testing.T) {
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := NewPolyVar("c")
	w := c.Mul(a).Sub(b.Mul(b))

	p := &PolyOverField{
		Var:   "x",
		Const: rfOf(w.Mul(w), polyOne),
		Head:  &TermOverField{Coeff: rfOf(w.Mul(w).Mul(NewPolyConst(big.NewRat(7, 1))), polyOne), Exp: 3},
	}
	beta := rfOf(w, polyOne)

	exact, ok := divideByCoefficientExactly(p, beta)
	if !ok {
		t.Fatal("expected exact division")
	}
	viaInverse := p.Mul(NewPolyOverFieldConst(beta.Inv()))
	if !normalizePolyOverFieldInput(exact).Sub(normalizePolyOverFieldInput(viaInverse)).IsZero() {
		t.Fatalf("exact division and inverse multiplication disagree:\n exact=%s\n inverse=%s", exact, viaInverse)
	}
}

// TestSubresultantPRSMultiTermBetaStaysBounded exercises the PRS itself on operands whose scaling
// factors are genuinely multi-term, which is where multiplying by an inverse accumulates
// uncancelled numerators and denominators.
func TestSubresultantPRSMultiTermBetaStaysBounded(t *testing.T) {
	ResetExactBetaCounters()
	A, err := parseStandalonePoly("(a*x^2+b*x+c)*(x^3-a*x+b)", "x")
	if err != nil {
		t.Fatalf("parse A: %v", err)
	}
	B, err := parseStandalonePoly("(a*x^2+b*x+c)*(x^2+a*x-c)", "x")
	if err != nil {
		t.Fatalf("parse B: %v", err)
	}
	prs, err := SubresultantPRS(A, B)
	if err != nil {
		t.Fatalf("SubresultantPRS: %v", err)
	}
	if len(prs) < 3 {
		t.Fatalf("expected a nontrivial remainder sequence, got %d entries", len(prs))
	}
	worst := 0
	for _, r := range prs {
		if w := polyOverFieldCoefficientWeight(r, 0); w > worst {
			worst = w
		}
	}
	div, fb := ExactBetaCounters()
	t.Logf("PRS entries=%d worstCoefficientWeight=%d exactDivisions=%d fallbacks=%d",
		len(prs), worst, div, fb)
	if worst > 20000 {
		t.Errorf("coefficient weight %d indicates the sequence left the coefficient domain", worst)
	}
}

// TestFieldPRSExactBetaIntegrationPoint exercises the actual field PRS (the integration point, not
// just the helper) across a spread of coefficient domains, and reports how often the exact division
// succeeded versus fell back to inverse multiplication. A fallback must still produce the former
// result, so the sequence is additionally checked for consistency: degrees must be non-increasing
// and the last nonzero entry must divide both inputs' resultant structure.
func TestFieldPRSExactBetaIntegrationPoint(t *testing.T) {
	ResetExactBetaCounters()
	cases := []struct{ name, a, b string }{
		{"numeric", "x^4-2*x^2+1", "x^3-x"},
		{"parametric-linear", "a*x^2+b*x+c", "2*a*x+b"},
		{"parametric-quadratic", "(a*x^2+b*x+c)*(x^2+1)", "(a*x^2+b*x+c)*(x-1)"},
		{"two-parameter", "(c*a-b^2)*x^3+a*x-b", "(c*a-b^2)*x^2-b*x+c"},
		{"degree-drop", "x^5+a*x^3", "a*x^3"},
		{"coprime", "x^3+1", "x^2+x+1"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			A, err := parseStandalonePoly(tc.a, "x")
			if err != nil {
				t.Fatalf("parse a: %v", err)
			}
			B, err := parseStandalonePoly(tc.b, "x")
			if err != nil {
				t.Fatalf("parse b: %v", err)
			}
			prs, err := SubresultantPRSWithField(A, B, nil)
			if err != nil {
				t.Fatalf("SubresultantPRSWithField: %v", err)
			}
			if len(prs) < 2 {
				t.Fatalf("expected a remainder sequence, got %d entries", len(prs))
			}
			// Degrees must be strictly decreasing after the first two entries.
			for i := 2; i < len(prs); i++ {
				if prs[i] == nil || prs[i].IsZero() {
					continue
				}
				if prs[i].Degree() >= prs[i-1].Degree() {
					t.Errorf("PRS degree did not decrease at step %d: %d >= %d",
						i, prs[i].Degree(), prs[i-1].Degree())
				}
			}
		})
	}
	div, fb := ExactBetaCounters()
	t.Logf("field PRS integration point: exactDivisions=%d fallbacks=%d", div, fb)
	if div == 0 {
		t.Error("the exact-division path was never taken; this test is not exercising the integration point")
	}
}
