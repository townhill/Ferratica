package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIntegrate_TragerResiduePolynomialFormula7_SimpleRadicalDyOverYMinus1(t *testing.T) {
	// Source: Trager/images/Chapter 5/page_275.png, formula (7) defines the residue polynomial R(Z)
	// via nested resultants in the simple-poles setting.
	//
	// This test uses a simple radical extension y^2 = x and an integrand of the form
	// D(y-1)/(y-1), which must integrate to log(y-1) (up to an additive constant).
	//
	// The key requirement for Trager Chapter 5 is that, for a residue c, we can construct a
	// log argument that distinguishes *branches above the same x-prime* (Section 5.3). Here
	// x=1 has two points y=±1; the integrand has a pole only at y=1, so the log argument must
	// be proportional to (y-1), not just (x-1).

	x := polynomial.NewPolyOverFieldVar("x")

	// Minimal polynomial: y^2 - x = 0.
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))),
	))
	ext := NewAlgebraicExtension(minPoly, "x", "y")

	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")

	// v = y - 1.
	y := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1)
	vRep := y.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	v := NewAlgebraicFunction(vRep, ext)

	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("v.Deriv failed: %v", err)
	}
	invV, err := v.Inv()
	if err != nil {
		t.Fatalf("v.Inv failed: %v", err)
	}
	f := dv.Mul(invV)

	// Construct the Chapter 5 divisor-based log term for residue c=1 at the prime (x-1).
	// A = f * (x-1), D = x-1, D' = 1.
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	denom := polynomial.NewPolyOverFieldVar("x").Sub(one) // x - 1
	denomRat := polynomial.NewRationalFunc(denom.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	A := f.Scale(denomRat)
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	c := polynomial.NewRationalConst(big.NewRat(1, 1))

	div, err := residueDivisorWithPuiseux(A, DPrime, denom, basis, c, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux failed: %v", err)
	}
	if div == nil || div.IsZero() {
		t.Fatalf("expected non-zero residue divisor, got %v", div)
	}

	term, ok, err := logTermFromResidueDivisor(A, DPrime, denom, basis, c, D)
	if err != nil {
		t.Fatalf("logTermFromResidueDivisor failed: %v", err)
	}
	if !ok || term.Argument == nil {
		t.Fatalf("expected divisor-based reconstruction to succeed; got ok=%v, term=%v (div=%v)", ok, term, div)
	}

	// Ensure the reconstructed argument depends on y (i.e. distinguishes the two branches).
	if term.Argument.Rep == nil || term.Argument.Rep.Degree() == 0 {
		t.Fatalf("expected algebraic log argument (degree in y > 0), got %v", term.Argument)
	}

	// Differentiate c*log(arg) and compare to f.
	dArg, err := term.Argument.Deriv(D)
	if err != nil {
		t.Fatalf("log argument deriv failed: %v", err)
	}
	invArg, err := term.Argument.Inv()
	if err != nil {
		t.Fatalf("log argument inv failed: %v", err)
	}
	sum := dArg.Mul(invArg).Scale(term.Coeff)

	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	diff := sum.Add(f.Scale(minusOne))
	if !polyOverFieldZeroInField(diff.Rep, field) {
		t.Fatalf("d/dx(integral) != f: got %v, want %v (diff=%v)", sum.Rep, f.Rep, diff.Rep)
	}

	// Also ensure the end-to-end Chapter 5 log-part reconstruction selects an argument
	// in the algebraic extension (not just x-1), by going through the residue polynomial
	// path in algebraic/log_part.go.
	logs, err := IntegrateLogPart(f, basis, D, field, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}
	if len(logs) == 0 {
		t.Fatalf("expected log terms from IntegrateLogPart")
	}
	foundAlgArg := false
	sum2 := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for _, lt := range logs {
		if lt.Coeff == nil || lt.Argument == nil {
			continue
		}
		if lt.Argument.Rep != nil && lt.Argument.Rep.Degree() > 0 {
			foundAlgArg = true
		}
		dArg, err := lt.Argument.Deriv(D)
		if err != nil {
			t.Fatalf("IntegrateLogPart: argument deriv failed: %v", err)
		}
		invArg, err := lt.Argument.Inv()
		if err != nil {
			t.Fatalf("IntegrateLogPart: argument inv failed: %v", err)
		}
		sum2 = sum2.Add(dArg.Mul(invArg).Scale(lt.Coeff))
	}
	if !foundAlgArg {
		t.Fatalf("expected an algebraic log argument from IntegrateLogPart, got %v", logs)
	}
	diff2 := sum2.Add(f.Scale(minusOne))
	if !polyOverFieldZeroInField(diff2.Rep, field) {
		t.Fatalf("IntegrateLogPart derivative mismatch: got %v, want %v (diff=%v)", sum2.Rep, f.Rep, diff2.Rep)
	}
}

func TestIntegrateWithFieldTraced_EmitsTragerPipelineEvidence(t *testing.T) {
	// Source: Trager/images/Chapter 5/page_275.png, formula (7): a trace of the algebraic
	// integration route should expose the Hermite decomposition and residue-polynomial
	// construction, not only the final elementary/non-elementary verdict.
	x := polynomial.NewPolyOverFieldVar("x")
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))),
	))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")

	y := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1)
	v := NewAlgebraicFunction(
		y.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))),
		ext,
	)
	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("v.Deriv failed: %v", err)
	}
	invV, err := v.Inv()
	if err != nil {
		t.Fatalf("v.Inv failed: %v", err)
	}
	f := dv.Mul(invV)

	hermiteTracer := &recordingTracer{}
	res, err := IntegrateWithFieldTraced(f, basis, D, field, hermiteTracer)
	if err != nil {
		t.Fatalf("IntegrateWithFieldTraced failed: %v", err)
	}
	if res == nil || !res.IsElementary || len(res.LogTerms) == 0 {
		t.Fatalf("expected elementary logarithmic result, got %#v", res)
	}
	if !hermiteTracer.hasTitle("Hermite reduction") {
		t.Fatalf("expected Hermite reduction trace in %#v", hermiteTracer.steps)
	}

	residueTracer := &recordingTracer{}
	if _, err := IntegrateLogPart(f, basis, D, field, residueTracer); err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}
	for _, title := range []string{
		"Coordinate Computation",
		"Trace Matrix Solution",
		"Pole denominator",
		"Residue polynomial",
		"Residue factorization",
		"Divisor principality",
		"Residue Q-basis reduction",
	} {
		if !residueTracer.hasTitle(title) {
			t.Fatalf("expected trace title %q in %#v", title, residueTracer.steps)
		}
	}
}
