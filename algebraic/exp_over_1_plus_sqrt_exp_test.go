package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"strings"
	"testing"
)

func TestQuadraticTranscendentalRadicand_ExpOver1PlusSqrtExp(t *testing.T) {
	// Repro for: exp(x)/(1+sqrt(exp(x))) where we model t=exp(x), y^2=t, integrand = t/(y+1).
	//
	// This must produce an elementary primitive involving y (i.e., sqrt(exp(x))).
	field := polynomial.NewDifferentialField("x")
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	if err := field.AddExpExtension(xRF, "t1"); err != nil {
		t.Fatalf("AddExpExtension failed: %v", err)
	}

	t1RF := polynomial.NewRationalFunc(polynomial.NewPolyVar("t1"), polynomial.NewPolyConst(big.NewRat(1, 1)))

	// minimal: y2^2 - t1 = 0
	minPoly := polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(t1RF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "t1", "y2")

	// f = t1/(y2+1)
	fNum := polynomial.NewPolyOverFieldConst(t1RF)
	fDen := polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	f, err := rationalToAlgebraicFunction(fNum, fDen, ext)
	if err != nil {
		t.Fatalf("rationalToAlgebraicFunction failed: %v", err)
	}

	polyRes, err := integrateQuadraticPolynomial(f, ext, field.DerivOp, field)
	if err != nil {
		t.Fatalf("integrateQuadraticPolynomial failed: %v", err)
	}
	if polyRes == nil || !polyRes.IsElementary {
		t.Fatalf("expected elementary result, got: %+v", polyRes)
	}

	// The rational part should involve y2 (sqrt(t1)) for this integrand.
	got := polynomial.FormatIntegrationResult(polyRes, "x")
	if !strings.Contains(got, "y2") {
		t.Fatalf("expected result to contain y2, got: %s", got)
	}
}

func TestIntegrateFromPolynomial_ExpOver1PlusSqrtExp(t *testing.T) {
	field := polynomial.NewDifferentialField("x")
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	if err := field.AddExpExtension(xRF, "t1"); err != nil {
		t.Fatalf("AddExpExtension failed: %v", err)
	}

	t1RF := polynomial.NewRationalFunc(polynomial.NewPolyVar("t1"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(t1RF.Neg()))
	fNum := polynomial.NewPolyOverFieldConst(t1RF)
	fDen := polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	// Mirror the full tower used by IntegrateString: include the algebraic extension in the field.
	if err := field.AddAlgebraicExtension(minPoly, "y2"); err != nil {
		t.Fatalf("AddAlgebraicExtension failed: %v", err)
	}

	res, err := integrateFromPolynomial(fNum, fDen, minPoly, "t1", "y2", field.DerivOp, field, polynomial.NoOpTracer{})
	if err != nil {
		t.Fatalf("integrateFromPolynomial failed: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected elementary result, got: %+v", res)
	}

	got := polynomial.FormatIntegrationResult(res, "x")
	if !strings.Contains(got, "y2") {
		t.Fatalf("expected result to contain y2, got: %s", got)
	}

	// The polynomial wrapper applies Rioboo simplification for display. That must not
	// drop y2-dependent log arguments or otherwise change the visible structure.
	if err := polynomial.ApplyRiobooSimplification(res, "y2"); err != nil {
		t.Fatalf("ApplyRiobooSimplification failed: %v", err)
	}
	got2 := polynomial.FormatIntegrationResult(res, "x")
	if !strings.Contains(got2, "y2") {
		t.Fatalf("after Rioboo, expected result to contain y2, got: %s", got2)
	}
}
