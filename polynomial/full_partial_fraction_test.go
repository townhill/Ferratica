package polynomial

import (
	"math/big"
	"testing"
)

func TestFullPartialFraction_ReconstructsOriginalRational(t *testing.T) {
	x := NewPolyVar("x")
	xMinus1 := x.Sub(polyOne)
	den := x.Mul(xMinus1).Mul(xMinus1)
	num := x.Mul(x).Add(NewPolyConst(big.NewRat(3, 1)).Mul(x)).Add(NewPolyConst(big.NewRat(2, 1)))

	f := NewRationalFunc(num, den).Simplify()
	pf, err := FullPartialFraction(f, "x")
	if err != nil {
		t.Fatalf("FullPartialFraction failed: %v", err)
	}
	if pf == nil {
		t.Fatalf("expected non-nil partial fraction result")
	}
	if len(pf.Terms) < 2 {
		t.Fatalf("expected at least two denominator factors, got %d", len(pf.Terms))
	}

	reconstructed := partialFractionResultToRational(pf).Simplify()
	if !reconstructed.Sub(f).Simplify().IsZero() {
		t.Fatalf("partial fraction reconstruction mismatch: got=%v want=%v", reconstructed, f)
	}
}

func TestLaurentSeries_FiltersMultiplicityBlockTerms(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	xMinus2 := x.Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	x2Minus1 := x.Mul(x).Sub(NewPolyOverFieldConst(rationalOne))
	D := xMinus2.Mul(x2Minus1).Mul(x2Minus1)
	A := NewPolyOverFieldConst(NewRationalConst(big.NewRat(36, 1)))

	res, err := LaurentSeries(A, D, x2Minus1, 2)
	if err != nil {
		t.Fatalf("LaurentSeries failed: %v", err)
	}
	if res == nil {
		t.Fatalf("expected non-nil Laurent contribution")
	}
	if len(res.Terms) == 0 {
		t.Fatalf("expected non-empty Laurent contribution terms")
	}
	for _, term := range res.Terms {
		if len(term.Numerators) != 2 {
			t.Fatalf("expected multiplicity-2 terms, got %d", len(term.Numerators))
		}
		_, rem, err := PolyDivide(x2Minus1, term.Denominator)
		if err != nil || !rem.IsZero() {
			t.Fatalf("term denominator %v is not a factor of F=x^2-1", term.Denominator)
		}
	}
}

func TestIntegrateBaseCaseViaCRTPartialFractions_UsesFullPartialFraction(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	den := x.Mul(x.Sub(NewPolyOverFieldConst(rationalOne))).Mul(x.Add(NewPolyOverFieldConst(rationalOne)))
	num := NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))
	field := NewDifferentialField("x")

	_, ok, err := tryIntegrateBaseCaseViaCRTPartialFractions(num, den, field, NoOpTracer{})
	if err != nil {
		t.Fatalf("tryIntegrateBaseCaseViaCRTPartialFractions failed: %v", err)
	}
	if !ok {
		t.Fatalf("expected CRT partial fraction path to apply")
	}
}

func TestFullPartialFraction_CoefficientFieldQuadraticParameter(t *testing.T) {
	rf, _, err := parseStandaloneRational("1/(x^2-a^2)", "x")
	if err != nil {
		t.Fatalf("parseStandaloneRational failed: %v", err)
	}

	pf, err := FullPartialFraction(rf, "x")
	if err != nil {
		t.Fatalf("FullPartialFraction failed: %v", err)
	}
	if pf == nil {
		t.Fatalf("expected non-nil partial fraction result")
	}
	if len(pf.Terms) != 2 {
		t.Fatalf("expected 2 linear denominator factors, got %d", len(pf.Terms))
	}

	reconstructed := partialFractionResultToRational(pf).Simplify()
	if !reconstructed.Sub(rf).Simplify().IsZero() {
		t.Fatalf("partial fraction reconstruction mismatch: got=%v want=%v", reconstructed, rf)
	}
}

func TestFullPartialFraction_RepeatedLinearPolesKeepCorrectSigns(t *testing.T) {
	rf, _, err := parseStandaloneRational("1/(x^2*(x-1)^2)", "x")
	if err != nil {
		t.Fatalf("parseStandaloneRational failed: %v", err)
	}

	pf, err := FullPartialFraction(rf, "x")
	if err != nil {
		t.Fatalf("FullPartialFraction failed: %v", err)
	}
	if pf == nil {
		t.Fatalf("expected non-nil partial fraction result")
	}

	want := map[string][]string{
		"x":     {"2", "1"},
		"x - 1": {"-2", "1"},
	}
	if len(pf.Terms) != len(want) {
		t.Fatalf("expected %d denominator factors, got %d", len(want), len(pf.Terms))
	}

	for _, term := range pf.Terms {
		key := normalizePolyOverFieldInput(term.Denominator).String()
		wantNums, ok := want[key]
		if !ok {
			t.Fatalf("unexpected denominator factor %q", key)
		}
		if len(term.Numerators) != len(wantNums) {
			t.Fatalf("factor %q has %d numerators, want %d", key, len(term.Numerators), len(wantNums))
		}
		for i, wantNum := range wantNums {
			got := normalizePolyOverFieldInput(term.Numerators[i]).String()
			if got != wantNum {
				t.Fatalf("factor %q numerator[%d] = %q, want %q", key, i, got, wantNum)
			}
		}
	}

	reconstructed := partialFractionResultToRational(pf).Simplify()
	if !reconstructed.Sub(rf).Simplify().IsZero() {
		t.Fatalf("partial fraction reconstruction mismatch: got=%v want=%v", reconstructed, rf)
	}
}

func partialFractionResultToRational(pf *PartialFractionResult) *RationalFunc {
	if pf == nil {
		return rationalZero
	}

	polyPart := NewPolyOverFieldZero()
	if pf.PolynomialPart != nil {
		polyPart = pf.PolynomialPart
	}
	sum, err := polyOverFieldFracToRationalFuncMultivariate(polyPart, NewPolyOverFieldConst(rationalOne))
	if err != nil {
		return rationalZero
	}

	for _, term := range pf.Terms {
		if term.Denominator == nil || term.Denominator.IsZero() {
			continue
		}
		denPow := NewPolyOverFieldConst(rationalOne)
		for _, num := range term.Numerators {
			denPow = denPow.Mul(term.Denominator)
			if num == nil || num.IsZero() {
				continue
			}
			termRF, err := polyOverFieldFracToRationalFuncMultivariate(num, denPow)
			if err != nil {
				return rationalZero
			}
			sum = sum.Add(termRF)
		}
	}
	return sum
}
