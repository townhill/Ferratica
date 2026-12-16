package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Hand-verified model for the verifier (plan R3.2/R1.4): on y^3 = x,
//
//	∫ y/(x(x-1)) dx = log(y-1) + Σ_{z^2+z+1=0} z·log(y-z)
//
// (u-substitution u = x^{1/3}: 3∫du/(u^3-1) = Σ_{ω^3=1} ω·log(u-ω); the residue at x=0 is
// zero). The derivative identities below are fully hand-derived:
//
//	d/dx log(y-1)                    = (x+y^2+y)/(3x(x-1))
//	d/dx Σ_{z^2+z+1} z·log(y-z)      = (-y^2+2y-x)/(3x(x-1))
//	sum                              = 3y/(3x(x-1)) = y/(x(x-1))  ✓
//
// Power sums of z^2+z+1: p0=2, p1=-1, p2=-1. For the 3x3 corpus polynomial
// 343z^6+49z^3+4: p3 = Σz^3 = 3(w1+w2) = 3·(-49/343) = -3/7 with p1=p2=p4=p5=0.

func cubeRootOfXExtension(t *testing.T) (*AlgebraicExtension, *IntegralBasis) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(xRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	return ext, basis
}

func TestResidueRootPowerSums(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// z^2+z+1: p0=2, p1=-1, p2=-1.
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", one, 1)).
		Add(polynomial.NewPolyOverFieldConst(one))
	sums, err := residueRootPowerSums(P, 2)
	if err != nil {
		t.Fatalf("power sums: %v", err)
	}
	want := []*big.Rat{big.NewRat(2, 1), big.NewRat(-1, 1), big.NewRat(-1, 1)}
	for i, w := range want {
		if sums[i].Cmp(w) != 0 {
			t.Fatalf("p%d = %v, want %v", i, sums[i], w)
		}
	}
	// 343z^6+49z^3+4: p0=6, p1=p2=0, p3=-3/7, p4=p5=0.
	P6 := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(343, 1)), 6).
		Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(49, 1)), 3)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(4, 1))))
	sums6, err := residueRootPowerSums(P6, 5)
	if err != nil {
		t.Fatalf("power sums deg 6: %v", err)
	}
	want6 := []*big.Rat{big.NewRat(6, 1), big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(-3, 7), big.NewRat(0, 1), big.NewRat(0, 1)}
	for i, w := range want6 {
		if sums6[i].Cmp(w) != 0 {
			t.Fatalf("deg-6 p%d = %v, want %v", i, sums6[i], w)
		}
	}
}

// TestAlgebraicLogTermDerivativeTrace pins the trace computation against the hand value:
// d/dx Σ_{z^2+z+1=0} z·log(y-z) = (-y^2+2y-x)/(3x(x-1)) on y^3 = x.
func TestAlgebraicLogTermDerivativeTrace(t *testing.T) {
	ext, basis := cubeRootOfXExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	D := polynomial.CreateBaseDiffOperator("x")
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", one, 1)).
		Add(polynomial.NewPolyOverFieldConst(one))
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	v := polynomial.NewPolyOverFieldMonomial("y", one, 1).
		Add(polynomial.NewPolyOverFieldConst(zRF.Neg()))
	got, ok, err := algebraicLogTermDerivative(P, v, nil, basis, D, nil)
	if err != nil || !ok || got == nil {
		t.Fatalf("trace derivative failed: ok=%v err=%v", ok, err)
	}
	// Expected: (-y^2 + 2y - x) / (3x(x-1)).
	x := polynomial.NewPolyVar("x")
	den := x.Mul(x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))).Mul(polynomial.NewPolyConst(big.NewRat(3, 1)))
	mk := func(num *polynomial.PolyMV) *polynomial.RationalFunc {
		return polynomial.NewRationalFunc(num, den)
	}
	expected := polynomial.NewPolyOverFieldMonomial("y", mk(polynomial.NewPolyConst(big.NewRat(-1, 1))), 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", mk(polynomial.NewPolyConst(big.NewRat(2, 1))), 1)).
		Add(polynomial.NewPolyOverFieldConst(mk(x.Neg())))
	diff := got.Add(NewAlgebraicFunction(expected, ext).Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !algebraicFunctionIsZero(diff) {
		t.Fatalf("trace derivative = %v, want (-y^2+2y-x)/(3x(x-1))", got.Rep)
	}
}

// TestVerifyLogPartDerivativeEndToEnd runs the verifier on the pipeline's own output for
// f = y/(x(x-1)) on y^3 = x (a complete, hand-verified log part) and pins both outcomes:
// the true log part verifies, and a tampered coefficient is detected as a MISMATCH.
func TestVerifyLogPartDerivativeEndToEnd(t *testing.T) {
	ext, basis := cubeRootOfXExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	x := polynomial.NewPolyVar("x")
	denMV := x.Mul(x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1))))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denMV)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)

	terms, err := IntegrateLogPart(f, basis, D, field, polynomial.NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateLogPart: %v", err)
	}
	if len(terms) == 0 {
		t.Fatalf("no log terms returned for y/(x(x-1))")
	}
	verified, mismatch, verr := verifyLogPartDerivative(f, terms, basis, D)
	if verr != nil {
		t.Fatalf("verifier error: %v", verr)
	}
	if mismatch {
		t.Fatalf("hand-verified log part reported as MISMATCH (terms=%v)", terms)
	}
	if !verified {
		t.Fatalf("hand-verified log part could not be verified (unsupported shape; terms=%v)", terms)
	}

	// Tamper: scale the first term's coefficient by 2 — must be detected exactly.
	tampered := make([]LogTerm, len(terms))
	copy(tampered, terms)
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	if tampered[0].CoeffPoly != nil {
		// Scale all roots' weights by doubling... not expressible; tamper the argument instead.
		tampered[0].AlgArgument = tampered[0].AlgArgument.Mul(tampered[0].AlgArgument)
	} else {
		tampered[0].Coeff = tampered[0].Coeff.Mul(two)
	}
	_, mismatch2, verr2 := verifyLogPartDerivative(f, tampered, basis, D)
	if verr2 != nil {
		t.Fatalf("verifier error on tampered terms: %v", verr2)
	}
	if !mismatch2 {
		t.Fatalf("tampered log part NOT detected as mismatch")
	}

	_ = one
}
