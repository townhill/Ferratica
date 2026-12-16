package polynomial

import "testing"

func assertLogPartsDifferentiateToRational(t *testing.T, num, den *PolyOverField, D *DiffOperator, parts []LogPart) {
	t.Helper()
	dLogNum, dLogDen, ok := tryComputeDg2ForLogParts(parts, D)
	if !ok {
		t.Fatalf("failed to reconstruct D(log-part sum)")
	}
	diff := dLogNum.Mul(den).Sub(num.Mul(dLogDen))
	if !diff.IsZero() {
		t.Fatalf("log parts differentiate to wrong value: diff=%s", diff)
	}
}

func resultantFactorMultiplicityForResidues(t *testing.T, num, den *PolyOverField, D *DiffOperator) int {
	t.Helper()
	dd, err := D.DerivPolyOverField(den)
	if err != nil {
		t.Fatalf("denominator derivative failed: %v", err)
	}
	zVar := generateUniqueVarName(num, den, "z")
	zPoly := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(zVar), polyOne))
	p := num.Sub(dd.Mul(zPoly))

	rxy, err := Resultant(den, p)
	if err != nil {
		t.Fatalf("resultant failed: %v", err)
	}
	rz, err := convertToZPoly(rxy, zVar)
	if err != nil {
		t.Fatalf("convert resultant to z-polynomial failed: %v", err)
	}
	sq, err := Squarefree(rz)
	if err != nil {
		t.Fatalf("squarefree decomposition failed: %v", err)
	}
	for m := len(sq) - 1; m >= 1; m-- {
		if sq[m] != nil && sq[m].Degree() > 0 {
			return m
		}
	}
	return 0
}

func TestResidueReduce_SubresultantMultiplicityPath_Quadratic(t *testing.T) {
	// d=(x-1)(x-2), num=d' gives equal residues at both poles => resultant factor multiplicity 2.
	den := polyFromIntCoeffs("x", 2, -3, 1)
	num := polyFromIntCoeffs("x", -3, 2)
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne}}

	if got := resultantFactorMultiplicityForResidues(t, num, den, D); got < 2 {
		t.Fatalf("expected resultant-factor multiplicity >=2, got %d", got)
	}

	logParts, elementary, err := ResidueReduce(num, den, D)
	if err != nil {
		t.Fatalf("ResidueReduce failed: %v", err)
	}
	if !elementary {
		t.Fatalf("expected elementary=true")
	}
	if len(logParts) == 0 {
		t.Fatalf("expected at least one log part")
	}
	foundLinearResidue := false
	for _, lp := range logParts {
		if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() == 1 {
			foundLinearResidue = true
			break
		}
	}
	if !foundLinearResidue {
		t.Fatalf("expected a linear-residue log part, got %+v", logParts)
	}
	assertLogPartsDifferentiateToRational(t, num, den, D, logParts)
}

func TestResidueReduce_SubresultantMultiplicityPath_Cubic(t *testing.T) {
	// d=(x-1)(x-2)(x-4), num=3x^2-14x+14 interpolates num(r)=d'(r), so all residues are 1
	// and the resultant has a multiplicity-3 factor at z=1.
	den := polyFromIntCoeffs("x", -8, 14, -7, 1)
	num := polyFromIntCoeffs("x", 14, -14, 3)
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne}}

	if got := resultantFactorMultiplicityForResidues(t, num, den, D); got < 3 {
		t.Fatalf("expected resultant-factor multiplicity >=3, got %d", got)
	}

	logParts, elementary, err := ResidueReduce(num, den, D)
	if err != nil {
		t.Fatalf("ResidueReduce failed: %v", err)
	}
	if !elementary {
		t.Fatalf("expected elementary=true")
	}
	if len(logParts) == 0 {
		t.Fatalf("expected at least one log part")
	}
	foundLinearResidue := false
	for _, lp := range logParts {
		if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() == 1 {
			foundLinearResidue = true
			break
		}
	}
	if !foundLinearResidue {
		t.Fatalf("expected a linear-residue log part, got %+v", logParts)
	}
	assertLogPartsDifferentiateToRational(t, num, den, D, logParts)
}
