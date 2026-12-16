package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// Reuse helper from modular_poly_test.go
func TestIntegrateLogPartGeneralQuadraticZero(t *testing.T) {
	ext := simpleQuadraticExtension()
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral failed: %v", err)
	}
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	terms, err := IntegrateLogPartGeneral(f, basis, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPartGeneral errored: %v", err)
	}
	if len(terms) != 0 {
		t.Fatalf("expected no log terms for zero integrand, got %d", len(terms))
	}
}

// simpleCubicExtension builds y^3 = x for testing higher-degree paths.
func simpleCubicExtension() *AlgebraicExtension {
	x := polynomial.NewPolyOverFieldVar("x")
	minConst := polynomial.NewRationalFunc(x.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
		Add(polynomial.NewPolyOverFieldConst(minConst))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// Ensure constructAlgebraicLogTerm can produce a z-dependent, branch-distinguishing
// argument for an irreducible residue factor (Trager Ch.5, residues in a splitting field).
//
// Example: K = Q(x,y) with y^3 = x and integrand f = y/(x-1).
// Then A = y, D = x-1, D' = 1, so Norm(A - z·D') at x=1 yields R(z)=z^3-1.
// The irreducible factor z^2+z+1 corresponds to primitive cube roots of unity,
// and the correct log argument must depend on z (e.g. y - z), otherwise branches collapse.
func TestConstructAlgebraicLogTermCubicRootsUnity(t *testing.T) {
	ext := simpleCubicExtension()
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral cubic failed: %v", err)
	}

	// A = y, D = x - 1, D' = 1, P(z) = z^2 + z + 1
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	D := polynomial.NewPolyOverFieldVar(ext.BaseVar).Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))))
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	P := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	term, err := constructAlgebraicLogTerm(P, A, DPrime, D, basis, 1)
	if err != nil {
		t.Fatalf("constructAlgebraicLogTerm error: %v", err)
	}
	if term == nil || term.AlgArgument == nil {
		t.Fatalf("expected non-nil algebraic log term")
	}
	if term.CoeffPoly == nil || term.CoeffPoly.Degree() != 2 || term.CoeffPoly.Var != "z" {
		t.Fatalf("unexpected coefficient polynomial: %v", term.CoeffPoly)
	}
	if term.AlgArgument.Degree() != 1 || term.AlgArgument.Var != ext.ExtVar {
		t.Fatalf("unexpected log argument %v", term.AlgArgument)
	}
	if !polyOverFieldDependsOnVarName(term.AlgArgument, "z") {
		t.Fatalf("expected log argument to depend on z, got %v", term.AlgArgument)
	}
}

func TestConstructAlgArgumentFromLinearDenominator_NonlinearPrimeFactor(t *testing.T) {
	ext, basis, nonLinearPrime := buildY2MinusX2Plus2Extension(t)

	// A = y - 1, support D = x^2 + 1 (irreducible over Q).
	A := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1)))),
		ext,
	)
	DPrime := polynomial.NewPolyOverFieldZero()
	P := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	arg, ok, err := constructAlgArgumentFromLinearDenominator(P, A, DPrime, nonLinearPrime, basis)
	if err != nil {
		t.Fatalf("constructAlgArgumentFromLinearDenominator failed: %v", err)
	}
	if !ok || arg == nil || arg.IsZero() || arg.Degree() <= 0 {
		t.Fatalf("expected non-trivial algebraic argument for non-linear prime support, got ok=%v arg=%v", ok, arg)
	}
}

func TestReduceResidueTermsToQBasis_CombinesAlgebraicTermsWithSameCoeffPoly(t *testing.T) {
	ext := simpleCubicExtension()
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral cubic failed: %v", err)
	}

	coeffPoly := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	arg1 := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1) // y
	arg2 := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())) // y+1

	terms := []LogTerm{
		{CoeffPoly: coeffPoly, AlgArgument: arg1},
		{CoeffPoly: coeffPoly, AlgArgument: arg2},
	}

	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	reduced, err := reduceResidueTermsToQBasis(f, terms, basis, nil)
	if err != nil {
		t.Fatalf("reduceResidueTermsToQBasis failed: %v", err)
	}
	if len(reduced) != 1 {
		t.Fatalf("expected 1 combined algebraic term, got %d", len(reduced))
	}
	if reduced[0].CoeffPoly == nil || reduced[0].CoeffPoly.Degree() != 2 {
		t.Fatalf("expected preserved algebraic coefficient polynomial, got %v", reduced[0].CoeffPoly)
	}
	wantArg := arg1.Mul(arg2)
	if reduced[0].AlgArgument == nil || reduced[0].AlgArgument.String() != wantArg.String() {
		t.Fatalf("expected multiplied algebraic argument %v, got %v", wantArg, reduced[0].AlgArgument)
	}
}

func TestBuildResidueQBasisPlan_MixedRelationMatrix(t *testing.T) {
	coeffZ := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	coeffW := polynomial.NewPolyOverFieldMonomial("w", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))

	terms := []LogTerm{
		{Coeff: polynomial.NewRationalConst(big.NewRat(1, 2))},
		{Coeff: polynomial.NewRationalConst(big.NewRat(3, 4))},
		{CoeffPoly: coeffZ, AlgArgument: polynomial.NewPolyOverFieldVar("y")},
		{CoeffPoly: coeffZ, AlgArgument: polynomial.NewPolyOverFieldVar("y").Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))},
		{CoeffPoly: coeffW, AlgArgument: polynomial.NewPolyOverFieldVar("y").Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))},
	}

	plan, err := buildResidueQBasisPlan(terms)
	if err != nil {
		t.Fatalf("buildResidueQBasisPlan failed: %v", err)
	}
	if plan == nil {
		t.Fatalf("expected non-nil plan")
	}
	if len(plan.columns) != 3 {
		t.Fatalf("expected 3 basis columns (1 rational + 2 algebraic), got %d", len(plan.columns))
	}
	if len(plan.matrix) != len(terms) {
		t.Fatalf("expected %d matrix rows, got %d", len(terms), len(plan.matrix))
	}

	var rationalCol *residueBasisColumn
	for _, col := range plan.columns {
		if col.kind == residueBasisKindRational {
			rationalCol = col
			break
		}
	}
	if rationalCol == nil {
		t.Fatalf("expected rational basis column")
	}
	wantBase := polynomial.NewRationalConst(big.NewRat(1, 4))
	if rationalCol.rationalBase == nil || !rationalCol.rationalBase.Sub(wantBase).IsZero() {
		t.Fatalf("expected rational basis coefficient 1/4, got %v", rationalCol.rationalBase)
	}
	if got := rationalCol.rowCoeffs[0]; got == nil || got.Cmp(big.NewInt(2)) != 0 {
		t.Fatalf("expected row coefficient 2 for term 0, got %v", got)
	}
	if got := rationalCol.rowCoeffs[1]; got == nil || got.Cmp(big.NewInt(3)) != 0 {
		t.Fatalf("expected row coefficient 3 for term 1, got %v", got)
	}

	algebraicSizes := make([]int, 0, 2)
	for _, col := range plan.columns {
		if col.kind != residueBasisKindAlgebraic {
			continue
		}
		algebraicSizes = append(algebraicSizes, len(col.termIndices))
	}
	if len(algebraicSizes) != 2 {
		t.Fatalf("expected two algebraic basis columns, got %d", len(algebraicSizes))
	}
	if !((algebraicSizes[0] == 2 && algebraicSizes[1] == 1) || (algebraicSizes[0] == 1 && algebraicSizes[1] == 2)) {
		t.Fatalf("unexpected algebraic grouping sizes: %v", algebraicSizes)
	}
}
