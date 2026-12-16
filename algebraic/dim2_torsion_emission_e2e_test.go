package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Phase 5 end-to-end regression: RootSum emission over a genuinely 2-dimensional common residue
// field on the LIVE production path (IntegrateLogPart / IntegrateWithField), where the classical
// Rothstein–Trager argument construction CANNOT succeed.
//
// Fixture: y³ = x²+2 (direct genus-1 model, E: Y²=X³−2 under X=y, Y=x). The point P=(2,√6) is
// exact 3-torsion over K=Q(√6) (ψ₃: X³=8 ⇒ X=2, Y²=6), and the conjugate places
// (x=±√6, y=2) are UNRAMIFIED, so the divisor class [P−P̄] has exact order 3: no function has
// divisor P−P̄, hence no order-1 classical log argument exists. The certified pipeline must carry
// it end to end: classical construction fails the exact derivative gate → reroute →
// common residue field Q(√6) → residue lattice → combination divisor → EC torsion (order 3) →
// Miller generator g with div(g)=3(P−P̄) → Phase 5I RootSum emission → exact dlog verification.
//
// The integrand is exactly the certified primitive's derivative:
//
//	f = (4/3)·(y+1)/(y²(y−2)) = (√6/3)·dlog( (x−√6(y−1)) / (x+√6(y−1)) ),
//
// simple poles only at (x=±√6, y=2) with residues ±√6 and no exact part, so the emitted terms
// alone integrate f. (Exact remainders are handled by the degree ≥ 3 completion step; non-exact
// remainders — first/second-kind components — decline, see the variant tests below.)

func dim2TorsionExtension(t *testing.T) (*AlgebraicExtension, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	return ext, basis, polynomial.CreateBaseDiffOperator("x")
}

func dim2TorsionLogDifferential(t *testing.T, ext *AlgebraicExtension) *AlgebraicFunction {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	oneF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(one), ext)
	num := yF.Add(oneF).Scale(polynomial.NewRationalConst(big.NewRat(4, 3)))
	ySqInv, err := yF.Mul(yF).Inv()
	if err != nil {
		t.Fatalf("1/y²: %v", err)
	}
	twoF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))), ext)
	yMinus2Inv, err := yF.Add(twoF.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))).Inv()
	if err != nil {
		t.Fatalf("1/(y−2): %v", err)
	}
	return num.Mul(ySqInv).Mul(yMinus2Inv)
}

// TestDim2TorsionEmission_LogPart drives IntegrateLogPart directly: the emitted terms must be
// RootSum terms over the coefficient polynomial z²−1/6 (values ±√6/6, i.e. ±(√6/3)/2 per
// tangent-line factor after the trace averaging) and pass exact dlog verification.
func TestDim2TorsionEmission_LogPart(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	f := dim2TorsionLogDifferential(t, ext)

	terms, err := IntegrateLogPart(f, basis, D, nil, nil)
	if err != nil {
		t.Fatalf("IntegrateLogPart: %v", err)
	}
	if len(terms) == 0 {
		t.Fatalf("expected emitted RootSum terms, got none")
	}
	for i, lt := range terms {
		if lt.CoeffPoly == nil || lt.CoeffPoly.Degree() != 2 {
			t.Fatalf("term %d: CoeffPoly=%v, want degree 2 (K=Q(√6) RootSum)", i, lt.CoeffPoly)
		}
		if lt.AlgArgument == nil || lt.AlgArgument.IsZero() {
			t.Fatalf("term %d: missing RootSum argument", i)
		}
	}
	verified, mismatch, verr := verifyLogPartDerivative(f, terms, basis, D)
	if verr != nil || !verified || mismatch {
		t.Fatalf("emitted terms failed exact dlog verification: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
}

// TestDim2TorsionEmission_IntegrateWithField drives the full entry point.
func TestDim2TorsionEmission_IntegrateWithField(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	f := dim2TorsionLogDifferential(t, ext)

	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || !res.IsElementary || len(res.LogTerms) == 0 {
		t.Fatalf("expected elementary result with log terms, got %+v", res)
	}
	verified, mismatch, verr := verifyLogPartDerivative(f, res.LogTerms, basis, D)
	if verr != nil || !verified || mismatch {
		t.Fatalf("returned log part failed exact verification: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
}

// TestDim2TorsionEmission_ExactPartVariantDeclines pins the soundness gate on the neighbouring
// integrand f = (y²+2y+4)/(x²−6): it has the SAME residues ±√6 at the same places, but its
// non-logarithmic remainder is NOT exact — in Weierstrass coordinates (X=y, Y=x) it is
// (3X+2)/(2Y)·dX, which contains the FIRST-KIND (holomorphic) component dX/Y — so the integrand
// is genuinely non-elementary (elliptic). The exact-part completion (RischDEAlgebraic on the
// remainder) must find no solution, and the pipeline must keep the typed elementary-generator
// decline: never return incomplete terms, and never claim non-elementary without a Phase 6
// obstruction certificate (recording the first-kind witness is Phase 6 scope, bead 0n1p.7).
func TestDim2TorsionEmission_ExactPartVariantDeclines(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	denRF := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)),
		x.Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(6, 1))))
	rep := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(2, 1)), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(4, 1)))).
		Mul(polynomial.NewPolyOverFieldConst(denRF))
	f := NewAlgebraicFunction(rep, ext)

	terms, err := IntegrateLogPart(f, basis, D, nil, nil)
	if err == nil {
		// If terms are returned they MUST verify (they must not — the exact part is missing).
		verified, _, verr := verifyLogPartDerivative(f, terms, basis, D)
		if verr == nil && verified {
			t.Fatalf("unexpected: exact-part variant verified — fixture assumption broken")
		}
		t.Fatalf("expected typed decline for the exact-part variant, got unverified terms: %v", terms)
	}
	if errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatalf("exact-part variant must NOT be declared non-elementary (it is elementary with an algebraic part): %v", err)
	}
	var unsupported *ElementaryGeneratorUnsupportedError
	if !errors.As(err, &unsupported) {
		t.Fatalf("expected ElementaryGeneratorUnsupportedError (derivative-mismatch decline), got: %v", err)
	}
	if len(unsupported.CandidateTerms) == 0 {
		t.Fatalf("derivative-mismatch decline should preserve the certified candidate terms for completion attempts")
	}
}

// TestDim2TorsionEmission_ExactPartCompletion: when the non-logarithmic remainder IS exact, the
// degree-3 tower must return the COMPLETE result G + Σc·log(v). Fixture: f2 = f + D(x/y) where f
// is the pure log differential of the 3-torsion generator — so the remainder after the emitted
// RootSum terms is exactly D(x/y), solvable by RischDEAlgebraic and re-verified.
func TestDim2TorsionEmission_ExactPartCompletion(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	f := dim2TorsionLogDifferential(t, ext)

	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}
	G := xF.Mul(yInv) // x/y
	dG, err := G.Deriv(D)
	if err != nil {
		t.Fatalf("D(x/y): %v", err)
	}
	f2 := f.Add(dG)

	res, err := IntegrateWithField(f2, basis, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || !res.IsElementary || len(res.LogTerms) == 0 {
		t.Fatalf("expected complete elementary result with log terms, got %+v", res)
	}
	if res.RationalPart == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.IsZero() {
		t.Fatalf("expected a nonzero rational (exact) part G in the completed result")
	}
	// Total verification: D(rational part) + Σ dlog(log terms) must equal f2 exactly.
	dRat, err := res.RationalPart.Deriv(D)
	if err != nil {
		t.Fatalf("D(rational part): %v", err)
	}
	total := dRat
	for i := range res.LogTerms {
		d, ok, derr := logTermDerivative(res.LogTerms[i], basis, D)
		if derr != nil || !ok || d == nil {
			t.Fatalf("term %d dlog unsupported: ok=%v err=%v", i, ok, derr)
		}
		total = total.Add(d)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(total.Add(f2.Scale(minusOne))) {
		t.Fatalf("completed result does not differentiate back to the integrand")
	}
}
