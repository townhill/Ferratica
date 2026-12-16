package polynomial

import (
	"math/big"
	"testing"
)

// Plan R3.2 regressions: Trager's squarefree-norm factorization over number fields and the
// coefficient-extraction bug it exposed.
//
// Hand-verified model: K = Q[z]/(P) with P = 343z^6 + 49z^3 + 4 (the 3x3 corpus pieces'
// residue polynomial) contains sqrt(-7) = (98z^3+7)/3 (square it: 9604z^6 reduces via
// 343z^6 = -49z^3-4 to -1372z^3-112, so the numerator is -63 and the quotient -7). Hence
// q = x^2 + x + 2 (disc -7) must split over K, with roots rho = (49z^3+2)/3 and
// -(49z^3+5)/3: 9*rho^2 = (49z^3+2)^2 = 2401z^6+196z^3+4 = -343z^3-28+196z^3+4, so
// rho^2 = (-49z^3-8)/3 and rho^2+rho+2 = 0 exactly.

func sqfrNormCorpusField(t *testing.T) (*PolyOverField, *PolyOverField) {
	t.Helper()
	one := NewRationalConst(big.NewRat(1, 1))
	q := NewPolyOverFieldMonomial("x", one, 2).
		Add(NewPolyOverFieldMonomial("x", one, 1)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	P := NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(343, 1)), 6).
		Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(49, 1)), 3)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))))
	return q, P
}

// TestExtractCoefficientOfVarConstantTerm pins the latent extraction bug: the z^0
// coefficient of a z-bearing polynomial whose constant part is stored as an Exp==0 head
// term (the normal result of PolyMV arithmetic) was silently dropped, corrupting every
// norm computed via reinterpretAsPolyIn.
func TestExtractCoefficientOfVarConstantTerm(t *testing.T) {
	z := NewPolyVar("z")
	c1 := NewRationalFunc(
		z.Mul(z).Sub(z).Add(NewPolyConst(big.NewRat(2, 1))),
		NewPolyConst(big.NewRat(1, 1)))
	got := extractCoefficientOfVar(c1, "z", 0)
	if got == nil || got.String() != "2" {
		t.Fatalf("coeff of z^0 in z^2-z+2 = %v, want 2", got)
	}
	c2 := NewRationalFunc(
		z.Mul(NewPolyConst(big.NewRat(-2, 1))).Add(NewPolyConst(big.NewRat(1, 1))),
		NewPolyConst(big.NewRat(1, 1)))
	got2 := extractCoefficientOfVar(c2, "z", 0)
	if got2 == nil || got2.String() != "1" {
		t.Fatalf("coeff of z^0 in -2z+1 = %v, want 1", got2)
	}
}

// TestComputeNormPolynomialShifted pins the full norm N(q(x - z)) over K against the
// hand/numerically cross-verified expansion of prod_j q(x - z_j). Before the extraction
// fix the z^0 coefficient of the bivariate form lost "+x+2" and the norm was garbage.
func TestComputeNormPolynomialShifted(t *testing.T) {
	q, P := sqfrNormCorpusField(t)
	shifted, err := shiftMainVarByAlgebraic(q, "z", "x", -1)
	if err != nil {
		t.Fatalf("shift: %v", err)
	}
	norm, err := ComputeNormPolynomial(shifted, P, "z", "x")
	if err != nil {
		t.Fatalf("norm: %v", err)
	}
	want := "117649*x^12 + 705894*x^11 + 3176523*x^10 + 9445534*x^9 + 23092818*x^8 + 43362060*x^7 + 68712161*x^6 + 85781556*x^5 + 90314301*x^4 + 72248540*x^3 + 47964336*x^2 + 20487684*x + 6887848"
	if norm.String() != want {
		t.Fatalf("norm = %v\nwant  %v", norm, want)
	}
}

// TestFactorOverNumberFieldSquarefreeNorm pins the squarefree-norm route end to end.
func TestFactorOverNumberFieldSquarefreeNorm(t *testing.T) {
	one := NewRationalConst(big.NewRat(1, 1))

	// Corpus case: q splits into two K-linear factors with the hand-verified roots.
	q, P := sqfrNormCorpusField(t)
	factors, err := FactorOverNumberField(q, P, "z", "x")
	if err != nil {
		t.Fatalf("factor: %v", err)
	}
	if len(factors) != 2 || factors[0].Degree() != 1 || factors[1].Degree() != 1 {
		t.Fatalf("q over K: got %v, want two linear factors", factors)
	}
	// Verify each root exactly: rho^2 + rho + 2 = 0 in K.
	for _, g := range factors {
		if g.Const == nil {
			t.Fatalf("monic linear factor missing constant: %v", g)
		}
		rho := g.Const.Neg() // g = x + c => root -c
		rho2 := MultiplyInK(rho, rho, P, "z")
		val := rho2.Add(rho).Add(NewRationalConst(big.NewRat(2, 1)))
		val = MultiplyInK(val, NewRationalOne(), P, "z") // reduce mod P
		if !val.IsZero() {
			t.Fatalf("claimed root rho=%v does not satisfy q: rho^2+rho+2 = %v", rho, val)
		}
	}

	// sqrt(2) sanity: x^2 - 2 over Q(sqrt2) splits as (x-z)(x+z).
	x2m2 := NewPolyOverFieldMonomial("x", one, 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1))))
	m2 := NewPolyOverFieldMonomial("z", one, 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1))))
	f2, err := FactorOverNumberField(x2m2, m2, "z", "x")
	if err != nil || len(f2) != 2 {
		t.Fatalf("x^2-2 over Q(sqrt2): %v (err=%v), want 2 factors", f2, err)
	}

	// Negative control: x^2 + x + 1 (disc -3) stays irreducible over Q(sqrt2).
	x2x1 := NewPolyOverFieldMonomial("x", one, 2).
		Add(NewPolyOverFieldMonomial("x", one, 1)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))
	f3, err := FactorOverNumberField(x2x1, m2, "z", "x")
	if err != nil || len(f3) != 1 || f3[0].Degree() != 2 {
		t.Fatalf("x^2+x+1 over Q(sqrt2): %v (err=%v), want irreducible", f3, err)
	}
}
