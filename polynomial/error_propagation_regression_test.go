package polynomial

import (
	"errors"
	"strings"
	"testing"
)

func TestIntegrateBaseCase_PropagatesRiobooError(t *testing.T) {
	old := applyRiobooSimplificationFn
	applyRiobooSimplificationFn = func(result *IntegrationResult, topVar string) error {
		return errors.New("forced rioboo failure")
	}
	// applyRiobooSimplificationFn is on IsDerivativeOfLog's legacy fallback path
	// (integrateBaseCase); IsDerivativeOfLog memoizes on (f, D), so if anything
	// reachable from it ran during this override, a result computed under the
	// broken hook could otherwise leak into a later test via the cache
	// (Ferratica-ue6m, round 2). Reset defensively.
	defer func() { applyRiobooSimplificationFn = old; resetLogDerivativeCacheForTest() }()

	field := NewDifferentialField("x")
	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldVar("x")

	_, err := integrateBaseCase(fNum, fDen, field, NoOpTracer{})
	if err == nil {
		t.Fatalf("expected Rioboo error propagation")
	}
	if !strings.Contains(err.Error(), "integrateBaseCase: Rioboo simplification failed") {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestIntegrateAlgebraicWrapper_PropagatesRiobooError(t *testing.T) {
	oldRioboo := applyRiobooSimplificationFn
	applyRiobooSimplificationFn = func(result *IntegrationResult, topVar string) error {
		return errors.New("forced rioboo failure")
	}
	// See TestIntegrateBaseCase_PropagatesRiobooError: applyRiobooSimplificationFn
	// is reachable from IsDerivativeOfLog's memoized legacy fallback path.
	defer func() { applyRiobooSimplificationFn = oldRioboo; resetLogDerivativeCacheForTest() }()

	oldAlg := algebraicIntegrator
	algebraicIntegrator = func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			LogParts: []LogPart{
				{CoeffPoly: NewPolyOverFieldConst(rationalOne), ArgPoly: NewPolyOverFieldVar(baseVar)},
			},
			IsElementary: true,
		}, nil
	}
	defer func() { algebraicIntegrator = oldAlg }()

	field := NewDifferentialField("x")
	// The radicand x lives in the coefficient field Q(x), not in the polynomial variable: subtracting
	// the polynomial "x" from y^3 mixed two variables and was read as y^3 - y (Ferratica-suq03).
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).Sub(
		NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("failed to add algebraic extension: %v", err)
	}

	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldConst(rationalOne)

	ext := field.GetTopExtension()
	if ext == nil {
		t.Fatalf("expected algebraic extension")
	}
	_, err := integrateAlgebraicWrapper(fNum, fDen, ext, field, NoOpTracer{})
	if err == nil {
		t.Fatalf("expected Rioboo error propagation")
	}
	if !strings.Contains(err.Error(), "integrateAlgebraicWrapper: Rioboo simplification failed") {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestIntegrateHyperexp_PropagatesResidueReduceError(t *testing.T) {
	old := residueReduceHyperexpFn
	residueReduceHyperexpFn = func(a, d *PolyOverField, D *DiffOperator, tracers ...Tracer) ([]LogPart, bool, *NoSolutionCertificate, error) {
		return nil, false, nil, errors.New("forced residue reduce failure")
	}
	defer func() { residueReduceHyperexpFn = old }()

	field := createTestHyperexpField("t")
	fNum := NewPolyOverFieldConst(rationalOne)
	fDen := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))

	_, err := IntegrateHyperexponential(fNum, fDen, field, "t")
	if err == nil {
		t.Fatalf("expected ResidueReduce error propagation")
	}
	if !strings.Contains(err.Error(), "IntegrateHyperexponentialWithField: ResidueReduce failed") {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestSolveCoupledRDESystem_NoSolutionUsesSentinel(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	D.VarDeriv["x"] = rationalZero // force D(q)=0 for all q(x)

	A := [][]*RationalFunc{{rationalZero}}
	G := []*RationalFunc{rationalOne}

	_, err := solveCoupledRDESystem(A, G, D, "x", nil)
	if err == nil {
		t.Fatalf("expected no-solution error")
	}
	if !errors.Is(err, errCoupledRDENoSolution) {
		t.Fatalf("expected coupled no-solution sentinel, got: %v", err)
	}
}

func TestCoupledDECancelPrim_PropagatesIntegratePolynomialDEError(t *testing.T) {
	field := NewDifferentialField("x")
	field.DerivOp = nil // force AnalyzeMonomial failure in integratePolynomialDE

	zero := NewPolyOverFieldZero()
	one := NewPolyOverFieldConst(rationalOne)

	_, err := CoupledDECancelPrim(zero, zero, one, one, field, "t", 0)
	if err == nil {
		t.Fatalf("expected integration error propagation")
	}
	if !strings.Contains(err.Error(), "CoupledDECancelPrim: integrating first equation failed") {
		t.Fatalf("unexpected error: %v", err)
	}
}
