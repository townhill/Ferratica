package polynomial

import (
	"math/big"
	"testing"
)

func rf(num, den int64) *RationalFunc {
	return NewRationalConst(big.NewRat(num, den))
}

func TestPadeApproximationFromSeries_Exp33(t *testing.T) {
	// e^x truncated through x^6 terms.
	coeffs := []*RationalFunc{
		rf(1, 1),
		rf(1, 1),
		rf(1, 2),
		rf(1, 6),
		rf(1, 24),
		rf(1, 120),
		rf(1, 720),
	}

	res, err := PadeApproximationFromSeries(coeffs, 7, 4, "x")
	if err != nil {
		t.Fatalf("Padé failed: %v", err)
	}
	if !res.Solvable {
		t.Fatalf("expected solvable Padé approximation")
	}
	if res.Denominator == nil || res.Denominator.Const == nil || !res.Denominator.Const.IsOne() {
		t.Fatalf("expected denominator normalized to t(0)=1, got %v", res.Denominator)
	}

	wantNum := NewPolyOverFieldConst(rf(1, 1)).
		Add(NewPolyOverFieldMonomial("x", rf(1, 2), 1)).
		Add(NewPolyOverFieldMonomial("x", rf(1, 10), 2)).
		Add(NewPolyOverFieldMonomial("x", rf(1, 120), 3))
	wantDen := NewPolyOverFieldConst(rf(1, 1)).
		Add(NewPolyOverFieldMonomial("x", rf(-1, 2), 1)).
		Add(NewPolyOverFieldMonomial("x", rf(1, 10), 2)).
		Add(NewPolyOverFieldMonomial("x", rf(-1, 120), 3))
	if !res.Numerator.Sub(wantNum).IsZero() || !res.Denominator.Sub(wantDen).IsZero() {
		t.Fatalf("unexpected Padé approximant\nwant: (%s)/(%s)\n got: (%s)/(%s)",
			wantNum, wantDen, res.Numerator, res.Denominator)
	}

	// Verify congruence modulo x^7.
	mod := NewPolyOverFieldMonomial("x", rationalOne, 7)
	_, rem, err := PolyDivide(res.Numerator.Sub(res.Denominator.Mul(res.TruncatedSeries)), mod)
	if err != nil {
		t.Fatalf("congruence check failed: %v", err)
	}
	if !rem.IsZero() {
		t.Fatalf("Padé congruence failed, remainder=%s", rem)
	}
}

func TestPadeApproximationFromSeries_Unsolvable(t *testing.T) {
	coeffs := []*RationalFunc{
		rf(1, 1),
		rf(1, 1),
		rf(0, 1),
	}
	res, err := PadeApproximationFromSeries(coeffs, 3, 0, "x")
	if err != nil {
		t.Fatalf("Padé failed: %v", err)
	}
	if res.Solvable {
		t.Fatalf("expected unsolvable for k=0 and nonzero series")
	}
}

func TestPadeApproximationFromSeries_RejectsShortInput(t *testing.T) {
	coeffs := []*RationalFunc{rf(1, 1), rf(1, 1)}
	if _, err := PadeApproximationFromSeries(coeffs, 3, 1, "x"); err == nil {
		t.Fatalf("expected short coefficient input error")
	}
}
