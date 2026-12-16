package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Primary-source worked examples (plan Phase 6 ground-truth requirement): the Trager/Davenport
// pair on y² = x⁴ + 10x² − 96x + c.
//
//	c = −71 (Trager's thesis; also Bronstein, Symbolic Integration I, the introductory example):
//	  ∫ x/√(x⁴+10x²−96x−71) dx IS ELEMENTARY —
//	  −(1/8)·log((x⁶+15x⁴−80x³+27x²−528x+781)·y − (x⁸+20x⁶−128x⁵+54x⁴−1408x³+3124x²+10001)),
//	  a degree-8 principal infinity-divisor argument with residues ±1 at the two places at ∞.
//	c = −72 (Davenport's variant): the same integrand shape is NOT elementary.
//
// Phase 6F: the c = −71 case now integrates NATIVELY via Abel's Pell construction
// (tryInfinityPellLogOutcome): the polynomial Pell solution A²−q·B²=c gives the infinity-divisor
// argument v = A+B·y with div(v) = 8(∞₋−∞₊), and the exact span identity yields κ = 1/8 —
// the famous logarithm, verified by the exact total derivative. The c = −72 variant has an
// aperiodic continued fraction (non-torsion divisor) and irrational infinity residues, so the
// sound outcome remains the typed decline (a certified non-torsion verdict is future work).

func tragerQuarticFixture(t *testing.T, c int64) (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	f := x.Mul(x).Mul(x).Mul(x).
		Add(polynomial.NewPolyConst(big.NewRat(10, 1)).Mul(x.Mul(x))).
		Add(polynomial.NewPolyConst(big.NewRat(-96, 1)).Mul(x)).
		Add(polynomial.NewPolyConst(big.NewRat(c, 1)))
	fRF := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(fRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}
	return xF.Mul(yInv), basis, D
}

// TestTragerWorkedExample_ElementaryNative: the c=−71 integrand must integrate elementarily via
// the infinity-divisor Pell construction, with the exact TOTAL derivative verified and the
// expected κ = ±1/8 coefficient on the degree-8 logarithm.
func TestTragerWorkedExample_ElementaryNative(t *testing.T) {
	f, basis, D := tragerQuarticFixture(t, -71)
	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("Trager's example must integrate natively now, got: %v", err)
	}
	if res == nil || !res.IsElementary || len(res.LogTerms) != 1 {
		t.Fatalf("expected elementary result with one infinity log term, got %+v", res)
	}
	coeff := res.LogTerms[0].Coeff
	if coeff == nil {
		t.Fatalf("missing log coefficient")
	}
	cs := coeff.String()
	if cs != "1/8" && cs != "-1/8" && cs != "(1/8)" && cs != "(-1/8)" {
		t.Fatalf("log coefficient = %s, want ±1/8 (div(A+B·y) = 8(∞₋−∞₊))", cs)
	}
	// Exact total verification: D(rational part) + Σ dlog(terms) == f.
	dRat, derr := res.RationalPart.Deriv(D)
	if derr != nil {
		t.Fatalf("D(rational part): %v", derr)
	}
	total := dRat
	for i := range res.LogTerms {
		d, ok, lerr := logTermDerivative(res.LogTerms[i], basis, D)
		if lerr != nil || !ok || d == nil {
			t.Fatalf("term %d dlog unsupported: ok=%v err=%v", i, ok, lerr)
		}
		total = total.Add(d)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(total.Add(f.Scale(minusOne))) {
		t.Fatalf("native Trager result does not differentiate back to the integrand")
	}
}

// TestDavenportVariant_ProvedNonElementary (Phase 6G): the c=−72 variant must now return a
// PROVED non-elementary verdict via the infinity-divisor non-torsion certificate — [∞₊−∞₋] has
// incompatible good-reduction orders (e.g. 3 in Jac(F₇), 13 in Jac(F₁₁), computed as fundamental
// mod-p Pell degrees), while the exact infinity residues ±1 force every candidate log argument
// onto that divisor.
func TestDavenportVariant_ProvedNonElementary(t *testing.T) {
	f, basis, D := tragerQuarticFixture(t, -72)
	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("Davenport's variant should be PROVED non-elementary now, got error: %v", err)
	}
	if res == nil || res.IsElementary {
		t.Fatalf("Davenport's variant ∫x/√(x⁴+10x²−96x−72)dx is NOT elementary; got: %+v", res)
	}
	if res.Certificate == nil || res.Certificate.InfinityNonTorsion == nil {
		t.Fatalf("expected the infinity-divisor non-torsion certificate, got %+v", res.Certificate)
	}
	cert := res.Certificate.InfinityNonTorsion
	if cert.OrderP <= 0 || cert.OrderQ <= 0 || cert.PrimeP == cert.PrimeQ {
		t.Fatalf("degenerate certificate: %+v", cert)
	}
	if !twoPrimeOrdersForceNonTorsion(cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ) {
		t.Fatalf("recorded orders do not force non-torsion: %+v", cert)
	}
	if len(cert.Residues) != 2 {
		t.Fatalf("expected the two exact infinity residues, got %v", cert.Residues)
	}
	sum := new(big.Rat).Add(cert.Residues[0], cert.Residues[1])
	if cert.Residues[0].Sign() == 0 || sum.Sign() != 0 {
		t.Fatalf("residues must be nonzero and cancel: %v", cert.Residues)
	}
}

// TestInfinityResidueDecline_DoesNotMatchNonElementary pins the error-type contract: the typed
// infinity-residue decline must not be mistaken for a proved non-elementary verdict.
func TestInfinityResidueDecline_DoesNotMatchNonElementary(t *testing.T) {
	err := error(&InfinityResidueLogPartError{Reason: "test"})
	if !errors.Is(err, ErrInfinityResidueLogPartUnsupported) {
		t.Fatal("must match ErrInfinityResidueLogPartUnsupported")
	}
	if errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatal("must NOT match ErrNonElementaryLogPart (would be an unjustified verdict)")
	}
}
