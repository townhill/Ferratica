package polynomial

import "testing"

func TestTryIntegrateHyperexponentialLaurent_BasicMonomialDenominator(t *testing.T) {
	df := NewDifferentialField("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionExp, xRF, "t"); err != nil {
		t.Fatalf("failed to construct exp extension: %v", err)
	}

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldMonomial("t", rationalOne, 1)
	got, ok, err := tryIntegrateHyperexponentialLaurent(fNum, fDen, df, "t")
	if err != nil {
		t.Fatalf("tryIntegrateHyperexponentialLaurent returned error: %v", err)
	}
	if !ok || got == nil {
		t.Fatalf("expected laurent fast-path to apply, got ok=%v result=%+v", ok, got)
	}
	if !got.IsElementary {
		t.Fatalf("expected elementary result for 1/t in exp extension")
	}
	if got.PolyPart == nil || !got.PolyPart.IsZero() {
		t.Fatalf("expected zero polynomial part, got %v", got.PolyPart)
	}

	gRF := radicalPolyOverFieldFractionToRationalFunc(got.GNum, got.GDen, "t").Simplify()
	want := NewRationalFuncFromInt(-1).Div(NewRationalFunc(NewPolyVar("t"), polyOne)).Simplify()
	if !gRF.Sub(want).Simplify().IsZero() {
		t.Fatalf("expected antiderivative -1/t, got %v", gRF)
	}
}

func TestTryIntegrateHyperexponentialLaurent_RejectsNonMonomialDenominator(t *testing.T) {
	df := NewDifferentialField("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := df.ConstructElementaryExtension(ExtensionExp, xRF, "t"); err != nil {
		t.Fatalf("failed to construct exp extension: %v", err)
	}

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldMonomial("t", rationalOne, 1).Add(NewPolyOverFieldConst(rationalOne))
	got, ok, err := tryIntegrateHyperexponentialLaurent(fNum, fDen, df, "t")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if ok || got != nil {
		t.Fatalf("expected no laurent fast-path for non-monomial denominator, got ok=%v result=%+v", ok, got)
	}
}
