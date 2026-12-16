package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestResidueDivisorWithPuiseuxQuadraticBranch(t *testing.T) {
	// y^2 = 1 - x^2
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))
	x2MinusOne := x2.Sub(one)
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x2MinusOne.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// A = y, D = x, c = 1
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	denom := polynomial.NewPolyOverFieldVar("x")
	c := polynomial.NewRationalConst(big.NewRat(1, 1))
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)

	root := polynomial.NewRationalConst(big.NewRat(0, 1))
	places, err := ComputePuiseuxPlacesAbove(ext, root)
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatalf("expected Puiseux places above x=0")
	}
	diffFunc := A.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))), ext))
	vals := make([]int, len(places.Places))
	for idx, pl := range places.Places {
		val, err := pl.PuiseuxValuation(diffFunc)
		if err != nil {
			t.Fatalf("PuiseuxValuation failed: %v", err)
		}
		vals[idx] = val
	}
	if len(vals) < 2 || vals[0] != 2 || vals[1] != 0 {
		t.Fatalf("expected valuations [2 0], got %v", vals)
	}

	div, err := residueDivisorWithPuiseux(A, DPrime, denom, basis, c, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux failed: %v", err)
	}
	if div == nil || len(div.Coeffs) == 0 {
		t.Fatalf("expected non-empty residue divisor")
	}
	candidate := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	candidate = candidate.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))), ext))
	target := div.clone()
	deg := divisorWeightedDegree(target)
	if deg != 0 {
		target.AddPlace(InfinitePlace(ext), -deg)
	}
	okMatch, err := divisorMatchesAtPlaces(candidate, target, basis)
	if err != nil {
		t.Fatalf("divisorMatchesAtPlaces failed: %v", err)
	}
	if okMatch {
		t.Fatalf("expected divisor mismatch for y-1 against D_c")
	}

	if logTerm, ok, err := logTermFromResidueDivisor(A, DPrime, denom, basis, c, D); err != nil {
		t.Fatalf("logTermFromResidueDivisor failed: %v", err)
	} else if ok || logTerm.Argument != nil {
		t.Fatalf("expected no log term from single residue divisor")
	}

	cNeg := polynomial.NewRationalConst(big.NewRat(-1, 1))
	divNeg, err := residueDivisorWithPuiseux(A, DPrime, denom, basis, cNeg, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux (c=-1) failed: %v", err)
	}
	combinedDiv := div.clone()
	for pl, n := range divNeg.Coeffs {
		combinedDiv.AddPlace(pl, -n)
	}
	if combinedDiv.IsZero() {
		t.Fatalf("expected non-zero combined divisor")
	}
	if gen, ok, err := principalDivisorGenerator(basis, combinedDiv); err != nil {
		t.Fatalf("principalDivisorGenerator failed: %v", err)
	} else if !ok || gen == nil {
		t.Fatalf("expected generator for combined divisor")
	}
	invDen := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denom.ToPolyMV())
	cand := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", invDen, 1), ext)
	cand = cand.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(invDen.Neg()), ext))
	okMatch, err = divisorMatchesAtPlaces(cand, combinedDiv, basis)
	if err != nil {
		t.Fatalf("divisorMatchesAtPlaces failed: %v", err)
	}
	if !okMatch {
		t.Fatalf("expected (y-1)/x to match combined divisor")
	}

	f := NewAlgebraicFunction(A.Rep.Mul(polynomial.NewPolyOverFieldConst(invDen)), ext)
	combined, ok, err := combineResidueLogTerm(f, []LogTerm{
		{Coeff: polynomial.NewRationalConst(big.NewRat(1, 1))},
		{Coeff: polynomial.NewRationalConst(big.NewRat(-1, 1))},
	}, basis, D)
	if err != nil {
		t.Fatalf("combineResidueLogTerm failed: %v", err)
	}
	if !ok || combined.Argument == nil || combined.Argument.Rep == nil {
		t.Fatalf("expected combined log term")
	}
	if combined.Coeff == nil || combined.Coeff.Num.Const.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("expected combined log coeff 1, got %v", combined.Coeff)
	}
	var prime *polynomial.PolyOverField
	for pl := range div.Coeffs {
		prime = pl.Prime
		break
	}
	if prime == nil {
		t.Fatalf("expected finite prime in divisor")
	}
	expected := NewDivisor(ext)
	expected.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 0}, 1)
	expected.AddPlace(Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 1}, -1)
	okMatch, err = divisorMatchesAtPlaces(combined.Argument, expected, basis)
	if err != nil {
		t.Fatalf("divisorMatchesAtPlaces failed: %v", err)
	}
	if !okMatch {
		t.Fatalf("expected combined log term divisor to match residue divisor")
	}
}

func TestResidueDivisorWithPuiseuxCompositeSquarefree(t *testing.T) {
	// y^2 = 1 - x^2, denominator x^3 - x is squarefree but reducible.
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	x3 := x2.Mul(x)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))
	x2MinusOne := x2.Sub(one)
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x2MinusOne.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	denom := x3.Sub(x)
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)
	DPrime, err := D.DerivPolyOverField(denom)
	if err != nil {
		t.Fatalf("DPrime failed: %v", err)
	}

	// A = -y
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(-1, 1)), 1), ext)

	cPos := polynomial.NewRationalConst(big.NewRat(1, 1))
	cNeg := polynomial.NewRationalConst(big.NewRat(-1, 1))

	divPos, err := residueDivisorWithPuiseux(A, DPrime, denom, basis, cPos, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux pos failed: %v", err)
	}
	divNeg, err := residueDivisorWithPuiseux(A, DPrime, denom, basis, cNeg, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux neg failed: %v", err)
	}

	if divPos == nil || len(divPos.Coeffs) != 1 {
		t.Fatalf("expected single-place divisor for c=1, got %v", divPos)
	}
	if divNeg == nil || len(divNeg.Coeffs) != 1 {
		t.Fatalf("expected single-place divisor for c=-1, got %v", divNeg)
	}

	var posPlace, negPlace Place
	for pl := range divPos.Coeffs {
		posPlace = pl
	}
	for pl := range divNeg.Coeffs {
		negPlace = pl
	}
	if posPlace.Prime == nil || posPlace.Prime.String() != "x" {
		t.Fatalf("expected prime x for c=1, got %v", posPlace.Prime)
	}
	if negPlace.Prime == nil || negPlace.Prime.String() != "x" {
		t.Fatalf("expected prime x for c=-1, got %v", negPlace.Prime)
	}
	if divPos.Coeffs[posPlace] != 1 || divNeg.Coeffs[negPlace] != 1 {
		t.Fatalf("expected multiplicity 1 for both residues")
	}
	if posPlace.BranchIdx == negPlace.BranchIdx {
		t.Fatalf("expected residues to land on different branches, got %d", posPlace.BranchIdx)
	}
}

func TestIntegrateLogPart_RationalResiduesConsolidatedToQBasis(t *testing.T) {
	// y^2 = 1 - x^2, f = y/x. Finite residues are +/-1 above x=0 and should be
	// consolidated to one Q-basis log term.
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))
	x2MinusOne := x2.Sub(one)
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x2MinusOne.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)

	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), x.ToPolyMV())
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", invX, 1), ext)

	terms, err := IntegrateLogPart(f, basis, D, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart failed: %v", err)
	}
	if len(terms) != 1 {
		t.Fatalf("expected 1 consolidated log term, got %d", len(terms))
	}
	if terms[0].Argument == nil || terms[0].Argument.Rep == nil {
		t.Fatalf("expected non-nil consolidated log argument")
	}
	if terms[0].Coeff == nil || !terms[0].Coeff.IsConstant() || terms[0].Coeff.Num == nil || terms[0].Coeff.Num.Const == nil || terms[0].Coeff.Den == nil || terms[0].Coeff.Den.Const == nil {
		t.Fatalf("expected constant rational coefficient, got %v", terms[0].Coeff)
	}
	if terms[0].Coeff.Den.Const.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("expected integer coefficient denominator 1, got %v", terms[0].Coeff.Den.Const)
	}
	absNum := new(big.Rat).Set(terms[0].Coeff.Num.Const)
	if absNum.Sign() < 0 {
		absNum.Neg(absNum)
	}
	if absNum.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("expected coefficient magnitude 1, got %v", terms[0].Coeff.Num.Const)
	}
}
