package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

func TestTryNonNegativeInteger_SimplifiesBeforeCheck(t *testing.T) {
	x := NewPolyVar("x")
	twoX := x.Add(x)
	r := NewRationalFunc(twoX, x)

	n, ok := tryNonNegativeInteger(r)
	if !ok || n != 2 {
		t.Fatalf("expected simplified integer 2, got n=%d ok=%v", n, ok)
	}
}

// Dt = 0 makes t a constant of D, not a monomial, so RdeBoundDegreePrim (Bronstein p.198) does
// not apply. This test used to pin a bound >= 3 from a base-case "alpha fallback" (the D = d/dt
// rule -lc(b)/lc(a) = deg q), which is a different derivation. Since Ferratica-0y53q.9
// the exported function runs the Chapter 6 driver and declines a non-monomial with
// ErrRischDEUndecided instead of returning a bound for the wrong problem.
func TestRdeBoundDegreePrim_UsesAlphaFallbackWhenEtaZero(t *testing.T) {
	a := NewPolyOverFieldMonomial("t", rationalOne, 2)
	b := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(-3, 1)), 1)
	c := NewPolyOverFieldConst(rationalOne)
	D := CreatePrimitiveDiffOperator("t", rationalZero)

	res, err := RdeBoundDegreePrim(a, b, c, D, "t")
	if err == nil || !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("Dt = 0: expected a decline wrapping ErrRischDEUndecided, got %+v err=%v", res, err)
	}
}

func TestRdeBoundDegreeExp_UsesSimplifiedIntegerRatio(t *testing.T) {
	x := NewPolyVar("x")
	eta := NewRationalFunc(x, x) // intentionally unsimplified 1
	D := CreateHyperexponentialDiffOperator("t", eta)

	a := NewPolyOverFieldVar("t")
	b := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(-2, 1)), 1)
	c := NewPolyOverFieldConst(rationalOne)

	res, err := RdeBoundDegreeExp(a, b, c, D, "t")
	if err != nil {
		t.Fatalf("RdeBoundDegreeExp failed: %v", err)
	}
	if res.Bound < 2 {
		t.Fatalf("expected bound >= 2 from cancellation ratio, got %d", res.Bound)
	}
}

func TestRdeBoundDegreeExp_DetectsLogDerivativeShiftCancellation(t *testing.T) {
	// Hyperexponential monomial: Dt = t, with base derivation D(x)=1.
	x := NewPolyVar("x")
	tPoly := NewPolyVar("t")
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": NewRationalFunc(tPoly, polyOne),
		},
	}

	// a = t, b = -(1 + 1/x) t, c = 0
	// Then alpha = -lc(b)/lc(a) = 1 + 1/x = 1*lambda + D(log x),
	// so cancellation index m=1 is valid and degree bound must be at least 1.
	invX := NewRationalFunc(polyOne, x)
	bCoeff := NewRationalConst(big.NewRat(-1, 1)).Sub(invX)
	a := NewPolyOverFieldVar("t")
	b := NewPolyOverFieldMonomial("t", bCoeff, 1)
	c := NewPolyOverFieldZero()

	res, err := RdeBoundDegreeExp(a, b, c, D, "t")
	if err != nil {
		t.Fatalf("RdeBoundDegreeExp failed: %v", err)
	}
	if res.IsInfinite {
		t.Fatalf("expected finite bound, got infinite")
	}
	if res.Bound < 1 {
		t.Fatalf("expected bound >= 1 from alpha=m*lambda+Du/u cancellation, got %d", res.Bound)
	}

	// Witness solution: q = x*t has degree 1 and satisfies aDq + bq = 0.
	q := NewPolyOverFieldMonomial("t", NewRationalFunc(x, polyOne), 1)
	Dq, err := D.DerivPolyOverField(q)
	if err != nil {
		t.Fatalf("failed to compute Dq: %v", err)
	}
	lhs := a.Mul(Dq).Add(b.Mul(q))
	if !lhs.IsZero() {
		t.Fatalf("witness q=x*t should satisfy aDq+bq=0, got %v", lhs)
	}
}

func TestRdeBoundDegreeNonlinear_UsesSimplifiedIntegerRatio(t *testing.T) {
	x := NewPolyVar("x")
	eta := NewRationalFunc(x, x) // intentionally unsimplified 1
	D := CreateHypertangentDiffOperator("t", eta)

	a := NewPolyOverFieldVar("t")
	b := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(-2, 1)), 2)
	c := NewPolyOverFieldConst(rationalOne)

	res, err := RdeBoundDegreeNonlinear(a, b, c, D, "t", 2)
	if err != nil {
		t.Fatalf("RdeBoundDegreeNonlinear failed: %v", err)
	}
	if res.Bound < 2 {
		t.Fatalf("expected bound >= 2 from cancellation ratio, got %d", res.Bound)
	}
}

func TestPrimitiveCancellationIndex_DetectsLogDerivativeShift(t *testing.T) {
	xPoly := NewPolyVar("x")
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalOne,
		},
	}

	alpha := NewRationalConst(big.NewRat(2, 1)).Add(NewRationalFunc(polyOne, xPoly))
	m, found, ambiguous := primitiveCancellationIndex(alpha, rationalOne, D)
	if ambiguous {
		t.Fatalf("unexpected ambiguous result")
	}
	if !found {
		t.Fatalf("expected cancellation index to be found")
	}
	if m != 2 {
		t.Fatalf("expected m=2, got %d", m)
	}
}

func TestRdeBoundDegreePrim_NoCancellationWhenPolynomialPartsCannotMatch(t *testing.T) {
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalOne,
		},
	}
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	a := NewPolyOverFieldMonomial("t", rationalOne, 2)
	b := NewPolyOverFieldMonomial("t", x.Neg(), 1) // alpha = x
	c := NewPolyOverFieldConst(rationalOne)

	res, err := RdeBoundDegreePrim(a, b, c, D, "t")
	if err != nil {
		t.Fatalf("RdeBoundDegreePrim failed: %v", err)
	}
	if res.IsInfinite {
		t.Fatalf("expected finite bound (no cancellation), got %+v", res)
	}
}

func TestRdeBoundDegreePrim_LogDerivativeEtaYieldsInfiniteBoundWhenCancellationExists(t *testing.T) {
	x := NewPolyVar("x")
	eta := NewRationalFunc(polyOne, x) // 1/x = D(log x)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": eta,
		},
	}

	// alpha = 2/x + 1/(x+1) is a logarithmic derivative.
	alpha := NewRationalFuncFromInt(2).Mul(eta).Add(NewRationalFunc(polyOne, x.Add(polyOne)))

	a := NewPolyOverFieldMonomial("t", rationalOne, 2)
	b := NewPolyOverFieldMonomial("t", alpha.Neg(), 1)
	c := NewPolyOverFieldConst(rationalOne)

	// Bronstein p.198 (page_214.png): for d_b = d_a - 1 the test is alpha = m*Dt + Dz with z in
	// k, NOT alpha = m*eta + Du/u (that is the hyperexponential test of p.200). alpha - m/x =
	// (2 - m)/x + 1/(x+1) has residue 1 at x = -1, and Dz (z in Q(x)) has no residues, so there is
	// no m, and n = max(0, d_c - d_a + 1) = 0. This test used to pin an infinite bound (the old
	// Du/u reading); since Ferratica-0y53q.9 the decided book bound is returned.
	res, err := RdeBoundDegreePrim(a, b, c, D, "t")
	if err != nil {
		t.Fatalf("RdeBoundDegreePrim failed: %v", err)
	}
	if res.IsInfinite || res.NoSolution || res.Bound != 0 {
		t.Fatalf("expected the book bound 0, got %+v", res)
	}
}

func TestPrimitiveCancellationIndex_ResidueCongruence_NoSolution(t *testing.T) {
	x := NewPolyVar("x")
	xRF := NewRationalFunc(x, polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalOne,
		},
	}

	// alpha = 1/(3x), eta = 1/(2x)
	// Condition alpha - m*eta = Du/u requires 1/3 - m/2 ∈ Z, which has no integer m.
	alpha := NewRationalConst(big.NewRat(1, 3)).Div(xRF)
	eta := NewRationalConst(big.NewRat(1, 2)).Div(xRF)

	m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if ambiguous {
		t.Fatalf("expected residue-congruence subset to decide no-solution, got ambiguous")
	}
	if found {
		t.Fatalf("expected no cancellation index, got m=%d", m)
	}
}

func TestPrimitiveCancellationIndex_ResidueCongruence_FindsNonProportionalM(t *testing.T) {
	x := NewPolyVar("x")
	xRF := NewRationalFunc(x, polyOne)
	x2Plus1RF := NewRationalFunc(x.Mul(x).Add(polyOne), polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalOne,
		},
	}

	// eta has mixed poles and is not a simple radical log-derivative in this subset:
	// eta = 1/(2x) + 1/(x^2+1).
	// Let alpha = eta + 1/x, so alpha - eta = 1/x = D(log x) and m=1 is valid.
	eta := NewRationalConst(big.NewRat(1, 2)).Div(xRF).Add(rationalOne.Div(x2Plus1RF))
	alpha := eta.Add(rationalOne.Div(xRF))

	m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if ambiguous {
		t.Fatalf("expected decisive residue-congruence result, got ambiguous")
	}
	if !found {
		t.Fatalf("expected cancellation index m=1 to be found")
	}
	if m != 1 {
		t.Fatalf("expected m=1, got %d", m)
	}
}

func TestPrimitiveCancellationIndex_ResidueCongruence_IrreducibleQuadraticFactorFindsM(t *testing.T) {
	x := NewPolyVar("x")
	xRF := NewRationalFunc(x, polyOne)
	den := x.Mul(x).Add(polyOne) // x^2 + 1
	denRF := NewRationalFunc(den, polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalOne,
		},
	}

	eta := rationalOne.Div(denRF)
	// alpha = eta + D(log(x^2+1)) = (2x+1)/(x^2+1)
	alpha := eta.Add(NewRationalConst(big.NewRat(2, 1)).Mul(xRF).Div(denRF))

	m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if ambiguous {
		t.Fatalf("expected decisive result for irreducible quadratic pole subset")
	}
	if !found {
		t.Fatalf("expected cancellation index to be found")
	}
	if m != 1 {
		t.Fatalf("expected m=1, got %d", m)
	}
}

func TestPrimitiveCancellationIndex_ResidueCongruence_IrreducibleQuadraticFactorNoSolution(t *testing.T) {
	x := NewPolyVar("x")
	xRF := NewRationalFunc(x, polyOne)
	den := x.Mul(x).Add(polyOne) // x^2 + 1
	denRF := NewRationalFunc(den, polyOne)
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"t": rationalOne,
		},
	}

	eta := rationalOne.Div(denRF)
	// alpha = D(log(x^2+1)) + (1/3)eta
	// Requires m=1/3 to cancel non-integral residue part; no integer m exists.
	alpha := NewRationalConst(big.NewRat(2, 1)).Mul(xRF).Div(denRF).
		Add(NewRationalConst(big.NewRat(1, 3)).Div(denRF))

	m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if ambiguous {
		t.Fatalf("expected decisive no-solution result, got ambiguous")
	}
	if found {
		t.Fatalf("expected no cancellation index, got m=%d", m)
	}
}

func TestPrimitiveCancellationIndex_ResidueCongruence_NonRationalCoeffFieldFindsM(t *testing.T) {
	x := NewPolyVar("x")
	c := NewPolyVar("c")
	den := x.Mul(x).Add(polyOne) // x^2 + 1

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"c": rationalZero,
		},
	}

	eta := NewRationalFunc(c, den)
	// alpha - 3*eta = 2x/(x^2+1) = D(log(x^2+1))
	alphaNum := x.Mul(NewPolyConst(big.NewRat(2, 1))).
		Add(c.Mul(NewPolyConst(big.NewRat(3, 1))))
	alpha := NewRationalFunc(alphaNum, den)

	m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if ambiguous {
		t.Fatalf("expected decisive result in coefficient-field residue path")
	}
	if !found {
		t.Fatalf("expected cancellation index to be found")
	}
	if m != 3 {
		t.Fatalf("expected m=3, got %d", m)
	}
}

func TestPrimitiveCancellationIndex_ResidueCongruence_NonRationalCoeffFieldNoSolution(t *testing.T) {
	x := NewPolyVar("x")
	c := NewPolyVar("c")
	den := x.Mul(x).Add(polyOne) // x^2 + 1

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"c": rationalZero,
		},
	}

	eta := NewRationalFunc(c, den)
	// Non-constant residue basis coefficient would require m=(c+1)/c, not an integer.
	alphaNum := x.Mul(NewPolyConst(big.NewRat(2, 1))).
		Add(c).
		Add(polyOne)
	alpha := NewRationalFunc(alphaNum, den)

	m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if ambiguous {
		t.Fatalf("expected decisive no-solution in coefficient-field residue path")
	}
	if found {
		t.Fatalf("expected no cancellation index, got m=%d", m)
	}
}

func TestPrimitiveCancellationIndex_ResidueCongruence_NonRationalConstantResidueConstraint(t *testing.T) {
	x := NewPolyVar("x")
	c := NewPolyVar("c")
	xRF := NewRationalFunc(x, polyOne)
	cRF := NewRationalFunc(c, polyOne)

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"c": rationalZero,
		},
	}

	eta := cRF.Div(xRF)
	// alpha - 2*eta = 1/x = D(log(x))
	alpha := NewRationalConst(big.NewRat(2, 1)).Mul(cRF).Add(rationalOne).Div(xRF)

	m, found, ambiguous := primitiveCancellationIndex(alpha, eta, D)
	if ambiguous {
		t.Fatalf("expected decisive result for non-rational constant residue constraint")
	}
	if !found {
		t.Fatalf("expected cancellation index to be found")
	}
	if m != 2 {
		t.Fatalf("expected m=2, got %d", m)
	}
}

func TestPrimitiveCancellationConstantResidueConstraint_AlgebraicRelationMarkedUndecidable(t *testing.T) {
	// a = i^2 + 1, e = 1
	// In an algebraic constant field with relation i^2 + 1 = 0, this is equivalent to a=0.
	// A solver that ignores algebraic relations must not return a decisive impossibility.
	i := NewPolyVar("i")
	a := NewRationalFunc(i.Mul(i).Add(polyOne), polyOne)
	e := rationalOne

	_, _, _, _, impossible, decidable := primitiveCancellationConstantResidueConstraint(a, e)
	if decidable && impossible {
		t.Fatalf("expected undecidable (or solvable), got decisive impossible while algebraic relation may apply")
	}
}
