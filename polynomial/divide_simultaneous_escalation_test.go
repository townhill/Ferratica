package polynomial

import (
	"fmt"
	"math/big"
	"testing"
)

func TestPartialFraction_SimultaneousEscalationWorkedExample(t *testing.T) {
	x := NewPolyOverFieldVar("x")

	// N(x) = x^5 - 7x^4 + 6x^3 + 52x^2 - 136x + 96
	n := NewPolyOverFieldMonomial("x", rfRat(1, 1), 5).
		Add(NewPolyOverFieldMonomial("x", rfRat(-7, 1), 4)).
		Add(NewPolyOverFieldMonomial("x", rfRat(6, 1), 3)).
		Add(NewPolyOverFieldMonomial("x", rfRat(52, 1), 2)).
		Add(NewPolyOverFieldMonomial("x", rfRat(-136, 1), 1)).
		Add(NewPolyOverFieldConst(rfRat(96, 1)))

	d1 := x.Add(NewPolyOverFieldConst(rfRat(-1, 1))) // x - 1
	d2 := x.Add(NewPolyOverFieldConst(rfRat(1, 1)))  // x + 1
	d3 := x.Add(NewPolyOverFieldConst(rfRat(2, 1)))  // x + 2

	denoms := []*PolyOverField{d1, d2, d3}
	exps := []int{3, 2, 1}

	res, err := PartialFraction(n, denoms, exps)
	if err != nil {
		t.Fatalf("PartialFraction error: %v", err)
	}
	if res.PolynomialPart != nil && !res.PolynomialPart.IsZero() {
		t.Fatalf("expected zero polynomial part, got %s", res.PolynomialPart)
	}
	if len(res.Terms) != 3 {
		t.Fatalf("expected 3 denominator terms, got %d", len(res.Terms))
	}

	// For x-1 (power 1,2,3): 305/36, -53/12, 1
	assertConstPolyCoeff(t, res.Terms[0].Numerators[0], 305, 36)
	assertConstPolyCoeff(t, res.Terms[0].Numerators[1], -53, 12)
	assertConstPolyCoeff(t, res.Terms[0].Numerators[2], 1, 1)

	// For x+1 (power 1,2): 27/4, -135/4
	assertConstPolyCoeff(t, res.Terms[1].Numerators[0], 27, 4)
	assertConstPolyCoeff(t, res.Terms[1].Numerators[1], -135, 4)

	// For x+2 (power 1): -128/9
	assertConstPolyCoeff(t, res.Terms[2].Numerators[0], -128, 9)

	reconstructed, err := reconstructNumeratorFromPF(res, denoms, exps)
	if err != nil {
		t.Fatalf("failed to reconstruct numerator from decomposition: %v", err)
	}
	if !reconstructed.Sub(n).IsZero() {
		t.Fatalf("reconstructed numerator mismatch:\nwant: %s\ngot:  %s", n, reconstructed)
	}
}

func TestPartialFraction_SimultaneousEscalationNonMonicLinearFactors(t *testing.T) {
	// d1 = 2x - 1, d2 = 3x + 2
	d1 := NewPolyOverFieldMonomial("x", rfRat(2, 1), 1).Add(NewPolyOverFieldConst(rfRat(-1, 1)))
	d2 := NewPolyOverFieldMonomial("x", rfRat(3, 1), 1).Add(NewPolyOverFieldConst(rfRat(2, 1)))

	A := rfRat(5, 1)
	B := rfRat(-7, 3)
	C := rfRat(11, 2)

	// Build numerator from target decomposition:
	// A/(d1^2) + B/d1 + C/d2 over common denominator d1^2*d2.
	// => num = A*d2 + B*d1*d2 + C*d1^2
	num := d2.Mul(NewPolyOverFieldConst(A)).
		Add(d1.Mul(d2).Mul(NewPolyOverFieldConst(B))).
		Add(d1.Mul(d1).Mul(NewPolyOverFieldConst(C)))

	denoms := []*PolyOverField{d1, d2}
	exps := []int{2, 1}

	res, err := PartialFraction(num, denoms, exps)
	if err != nil {
		t.Fatalf("PartialFraction error: %v", err)
	}
	if res.PolynomialPart != nil && !res.PolynomialPart.IsZero() {
		t.Fatalf("expected zero polynomial part, got %s", res.PolynomialPart)
	}
	if len(res.Terms) != 2 {
		t.Fatalf("expected 2 denominator terms, got %d", len(res.Terms))
	}

	// For d1: numerators are [B, A] for powers [1,2]
	assertConstPolyCoeff(t, res.Terms[0].Numerators[0], -7, 3)
	assertConstPolyCoeff(t, res.Terms[0].Numerators[1], 5, 1)
	// For d2: numerator is [C]
	assertConstPolyCoeff(t, res.Terms[1].Numerators[0], 11, 2)

	reconstructed, err := reconstructNumeratorFromPF(res, denoms, exps)
	if err != nil {
		t.Fatalf("failed to reconstruct numerator from decomposition: %v", err)
	}
	if !reconstructed.Sub(num).IsZero() {
		t.Fatalf("reconstructed numerator mismatch:\nwant: %s\ngot:  %s", num, reconstructed)
	}
}

func reconstructNumeratorFromPF(
	res *PartialFractionResult,
	denominators []*PolyOverField,
	exponents []int,
) (*PolyOverField, error) {
	if res == nil {
		return nil, fmt.Errorf("nil partial fraction result")
	}
	if len(denominators) != len(exponents) || len(res.Terms) != len(denominators) {
		return nil, fmt.Errorf("shape mismatch in partial fraction reconstruction")
	}

	total := NewPolyOverFieldConst(rationalOne)
	for i, d := range denominators {
		pow, err := polyPow(d, exponents[i])
		if err != nil {
			return nil, err
		}
		total = total.Mul(pow)
	}

	acc := NewPolyOverFieldZero()
	if res.PolynomialPart != nil && !res.PolynomialPart.IsZero() {
		acc = acc.Add(res.PolynomialPart.Mul(total))
	}

	for i, term := range res.Terms {
		if len(term.Numerators) != exponents[i] {
			return nil, fmt.Errorf("unexpected term count for factor %d", i)
		}
		denPow := NewPolyOverFieldConst(rationalOne)
		for j := 0; j < len(term.Numerators); j++ {
			denPow = denPow.Mul(term.Denominator)
			if term.Numerators[j] == nil || term.Numerators[j].IsZero() {
				continue
			}
			q, r, err := PolyDivide(total, denPow)
			if err != nil {
				return nil, err
			}
			if !r.IsZero() {
				return nil, fmt.Errorf("total denominator not divisible by denominator power")
			}
			acc = acc.Add(term.Numerators[j].Mul(q))
		}
	}
	return acc, nil
}

func assertConstPolyCoeff(t *testing.T, p *PolyOverField, wantNum, wantDen int64) {
	t.Helper()
	if p == nil {
		t.Fatalf("expected constant coefficient, got <nil>")
	}
	if p.Degree() > 0 {
		t.Fatalf("expected constant coefficient, got polynomial %s", p)
	}
	want := NewRationalConst(big.NewRat(wantNum, wantDen))
	if p.Const == nil || !p.Const.Sub(want).IsZero() {
		got := "<nil>"
		if p.Const != nil {
			got = p.Const.String()
		}
		t.Fatalf("unexpected coefficient: want %s, got %s", want, got)
	}
}

func rfRat(num, den int64) *RationalFunc {
	return NewRationalConst(big.NewRat(num, den))
}
