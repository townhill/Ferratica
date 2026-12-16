package polynomial

import (
	"math/big"
	"testing"
)

// WeakNormalizer is Bronstein's p.183 algorithm on f (Ferratica-rjcsr.3). The previous
// version took den(f) and returned its special factors, which this test used to pin. Over
// Dt = 1 + t^2, f = 4/(t-1) + 1/(t^2+1): t-1 is normal with residue 4/D(t-1)|_{t=1} = 4/2 = 2, so
// q = (t-1)^2; the special factor t^2+1 never enters q.
func TestWeakNormalizer_BronsteinP183(t *testing.T) {
	D := CreateHypertangentDiffOperator("t", rationalOne)
	tVar := NewPolyVar("t")
	one := NewPolyConst(big.NewRat(1, 1))
	tMinusOne := tVar.Sub(one)
	tSquaredPlusOne := tVar.Mul(tVar).Add(one)
	f := NewRationalFunc(NewPolyConst(big.NewRat(4, 1)), tMinusOne).Add(NewRationalFunc(one, tSquaredPlusOne))

	q, err := WeakNormalizer(f, D, "t")
	if err != nil {
		t.Fatalf("WeakNormalizer failed: %v", err)
	}
	want := convertPolyMVToPolyOverField(tMinusOne.Mul(tMinusOne), "t")
	qMonic, _, _ := PolyMonic(q)
	if !normalizePolyOverFieldInput(qMonic.Sub(want)).IsZero() {
		t.Fatalf("WeakNormalizer = %v, want (t-1)^2", q)
	}
	// f - Dq/q has residue 0 at t = 1 and is therefore weakly normalized.
	qRF, _ := PolyOverFieldToRationalFuncMultivariate(q)
	fBar := f.Sub(D.DerivRationalFunc(qRF).Div(qRF)).Simplify()
	if again, err := WeakNormalizer(fBar, D, "t"); err != nil || again.Degree() != 0 {
		t.Fatalf("f - Dq/q = %v is not weakly normalized: q' = %v, err %v", fBar, again, err)
	}
}

func TestSPDENoCancel_ConsumesNoCancel2ParametricResult(t *testing.T) {
	D := CreateHypertangentDiffOperator("t", rationalOne)
	b := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
	c := NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1)))

	q, err := SPDENoCancel(b, c, D, "t", 0)
	if err != nil {
		t.Fatalf("SPDENoCancel failed: %v", err)
	}
	if q == nil {
		t.Fatalf("expected solution, got nil")
	}
	if q.Degree() != 0 || q.Const == nil {
		t.Fatalf("expected constant solution, got %v", q)
	}

	want := NewRationalConst(big.NewRat(2, 1))
	if !q.Const.Sub(want).IsZero() {
		t.Fatalf("expected q=2, got %v", q)
	}

	Dq, err := D.DerivPolyOverField(q)
	if err != nil {
		t.Fatalf("failed to compute D(q): %v", err)
	}
	if !Dq.Add(b.Mul(q)).Sub(c).IsZero() {
		t.Fatalf("solution does not satisfy DE: q=%v", q)
	}
}

func TestSPDENoCancel_ConsumesNoCancel3ParametricResult(t *testing.T) {
	// Hypertangent setting Dt = t^2 + 1, equation Dq - t*q = 1 has solution q=t.
	D := CreateHypertangentDiffOperator("t", rationalOne)
	b := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(-1, 1)), 1)
	c := NewPolyOverFieldConst(rationalOne)

	q, err := SPDENoCancel(b, c, D, "t", 5)
	if err != nil {
		t.Fatalf("SPDENoCancel failed: %v", err)
	}
	if q == nil {
		t.Fatalf("expected solution, got nil")
	}
	if q.Degree() != 1 {
		t.Fatalf("expected degree-1 solution, got q=%v", q)
	}

	want := NewPolyOverFieldVar("t")
	if !q.Sub(want).IsZero() {
		t.Fatalf("expected q=t, got %v", q)
	}

	Dq, err := D.DerivPolyOverField(q)
	if err != nil {
		t.Fatalf("failed to compute D(q): %v", err)
	}
	if !Dq.Add(b.Mul(q)).Sub(c).IsZero() {
		t.Fatalf("solution does not satisfy DE: q=%v", q)
	}
}
