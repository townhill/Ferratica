package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"math/big"
	"strings"
	"testing"
)

func TestPrincipalDivisorGenerator_ReducedOrderIncompatibilityEvidence(t *testing.T) {
	ext := constructTestExtension(1) // y^2 = x^1 + x = 2x (genus 0 fixture)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("basis unavailable: %v", err)
	}

	Div := NewDivisor(ext)
	primeX := polynomial.NewPolyOverFieldVar("x")
	Div.AddPlace(Place{Kind: PlaceFinite, Prime: primeX, BranchIdx: 0}, 1)
	Div.AddPlace(InfinitePlace(ext), -1)
	Div.ReducedOrders = []ReducedDivisorOrder{
		{Prime: 11, Order: 24},
		{Prime: 13, Order: 39},
	}

	gen, ok, err := principalDivisorGenerator(basis, Div)
	if err == nil {
		t.Fatalf("expected reduced-order incompatibility error, got ok=%v gen=%v", ok, gen)
	}
	if !errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatalf("expected ErrNonElementaryLogPart wrapping, got %v", err)
	}
	if !strings.Contains(strings.ToLower(err.Error()), "incompat") {
		t.Fatalf("expected incompatibility reason in error, got %q", err.Error())
	}
}

func TestLogTermFromResidueDivisor_PropagatesReducedOrderIncompatibilityReason(t *testing.T) {
	// Curve: y^2 = 1 - x^2
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(x2.Sub(one).ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))),
		))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("basis unavailable: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	denom := polynomial.NewPolyOverFieldVar("x")
	c := polynomial.NewRationalConst(big.NewRat(1, 1))

	restore := setReducedOrderEvidenceProviderForTesting(func(div *Divisor, _ *IntegralBasis) []ReducedDivisorOrder {
		return []ReducedDivisorOrder{
			{Prime: 11, Order: 24},
			{Prime: 13, Order: 39},
		}
	})
	defer restore()

	_, _, err = logTermFromResidueDivisor(A, DPrime, denom, basis, c, D)
	if err == nil {
		t.Fatalf("expected non-elementary log-term error under incompatible reduced-order evidence")
	}
	if !errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatalf("expected ErrNonElementaryLogPart wrapping, got %v", err)
	}
	reason := strings.ToLower(strings.TrimSpace(err.Error()))
	if !strings.Contains(reason, "reduced-order incompatibility") {
		t.Fatalf("expected reduced-order incompatibility reason, got %q", err.Error())
	}
}
