package polynomial

import (
	"math/big"
	"sort"
	"testing"
)

func logPartSignatures(parts []LogPart) []string {
	sigs := make([]string, 0, len(parts))
	for _, lp := range parts {
		coeff := ""
		arg := ""
		if lp.CoeffPoly != nil {
			coeff = lp.CoeffPoly.String()
		}
		if lp.ArgPoly != nil {
			arg = lp.ArgPoly.String()
		}
		sigs = append(sigs, coeff+"|"+arg+"|atan="+boolToString(lp.IsArctan))
	}
	sort.Strings(sigs)
	return sigs
}

func boolToString(v bool) string {
	if v {
		return "true"
	}
	return "false"
}

func TestRegression_FindBaseVarRejectsNoUnitDerivative(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"t": NewRationalFunc(NewPolyVar("t"), polyOne), // D(t)=t, no base variable
		},
	}

	if got := findBaseVar(D); got != "" {
		t.Fatalf("findBaseVar should return empty when no D(v)=1 variable exists, got %q", got)
	}

	_, hasIntegral, err := integrateInBaseField(rationalOne, D)
	if err != nil || hasIntegral {
		t.Fatalf("expected clean no-solution without D(v)=1, got hasIntegral=%v err=%v", hasIntegral, err)
	}
}

func TestRegression_ResidueReduceHypertangentMatchesGeneralOnOnePlusT2(t *testing.T) {
	tVar := "t"
	tPoly := NewPolyVar(tVar)
	Dt := NewRationalFunc(tPoly.Mul(tPoly).Add(polyOne), NewPolyConst(big.NewRat(2, 1)))
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{tVar: Dt}}

	num := NewPolyOverFieldMonomial(tVar, rationalOne, 1)
	den := NewPolyOverFieldMonomial(tVar, rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))

	hyParts, hyElem, hyErr := ResidueReduceHypertangent(num, den, D, tVar)
	if hyErr != nil {
		t.Fatalf("ResidueReduceHypertangent returned error: %v", hyErr)
	}
	genParts, genElem, genErr := ResidueReduce(num, den, D)
	if genErr != nil {
		t.Fatalf("ResidueReduce returned error: %v", genErr)
	}

	if hyElem != genElem {
		t.Fatalf("elementary mismatch: hypertangent=%v general=%v", hyElem, genElem)
	}

	hySig := logPartSignatures(hyParts)
	genSig := logPartSignatures(genParts)
	if len(hySig) != len(genSig) {
		t.Fatalf("log-part count mismatch: hypertangent=%d general=%d (hy=%v gen=%v)", len(hySig), len(genSig), hySig, genSig)
	}
	for i := range hySig {
		if hySig[i] != genSig[i] {
			t.Fatalf("log-part mismatch at %d: hypertangent=%q general=%q", i, hySig[i], genSig[i])
		}
	}
}

func TestRegression_IntegrateRadicalQuadraticDelegatesToAlgebraicIntegrator(t *testing.T) {
	prev := algebraicIntegrator
	defer RegisterAlgebraicIntegrator(prev)

	called := 0
	RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		called++
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			LogParts: []LogPart{
				{
					CoeffPoly: NewPolyOverFieldConst(rationalOne),
					ArgPoly:   NewPolyOverFieldVar(extVar),
				},
			},
			IsElementary: true,
		}, nil
	})

	D := CreateBaseDiffOperator("x")
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	radicand := NewRationalFunc(NewPolyConst(big.NewRat(1, 1)).Sub(x.Mul(x)), polyOne)
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: radicand,
	}

	integrand := NewRationalFunc(polyOne, x) // Requires non-rational base part in local path.
	res, err := IntegrateRadicalWithField(integrand, D, ext, "x", field)
	if err != nil {
		t.Fatalf("IntegrateRadicalWithField returned error: %v", err)
	}
	if called == 0 {
		t.Fatalf("expected registered algebraic integrator to be used for quadratic radical case")
	}
	if res == nil || !res.Elementary {
		t.Fatalf("expected elementary delegated result, got %+v", res)
	}
	if len(res.LogParts) == 0 {
		t.Fatalf("expected delegated log parts to be preserved")
	}
}
