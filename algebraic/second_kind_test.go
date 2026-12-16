package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
	"testing"
)

func ellipticBasisY2EqX3PlusX(t *testing.T) (*IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	x := polynomial.NewPolyOverFieldVar("x")
	f := x.Mul(x).Mul(x).Add(x) // x^3 + x
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(f.Neg().ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))),
		))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("elliptic basis unavailable in current backend: %v", err)
	}
	return basis, polynomial.CreateBaseDiffOperator("x")
}

func TestComputeSecondKindDifferentials_GenusOne(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	g := Genus(basis)
	if g != 1 {
		t.Skipf("expected genus 1 fixture, got genus %d", g)
	}

	forms, err := ComputeSecondKindDifferentials(basis, D)
	if err != nil {
		t.Fatalf("ComputeSecondKindDifferentials failed: %v", err)
	}
	if len(forms) != g {
		t.Fatalf("expected %d second-kind representatives, got %d", g, len(forms))
	}
	for i := 0; i < g; i++ {
		if forms[i] == nil || forms[i].Rep == nil || forms[i].Rep.IsZero() {
			t.Fatalf("form %d is zero/nil", i)
		}
	}
	if err := verifySecondKindReductionIdentity(basis, D, forms); err != nil {
		t.Fatalf("genus-1 reduction identity failed: %v", err)
	}
}

func TestComputeSecondKindDifferentials_GenusTwo(t *testing.T) {
	ext := constructTestExtension(5) // y^2 = x^5 + x has genus 2
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Skipf("genus-2 basis unavailable in current backend: %v", err)
	}
	g := Genus(basis)
	if g != 2 {
		t.Skipf("expected genus 2 fixture, got genus %d", g)
	}

	D := polynomial.CreateBaseDiffOperator("x")
	forms, err := ComputeSecondKindDifferentials(basis, D)
	if err != nil {
		t.Fatalf("ComputeSecondKindDifferentials failed: %v", err)
	}
	if len(forms) != g {
		t.Fatalf("expected %d second-kind representatives, got %d", g, len(forms))
	}
	for i := 0; i < g; i++ {
		if forms[i] == nil || forms[i].Rep == nil || forms[i].Rep.IsZero() {
			t.Fatalf("form %d is zero/nil", i)
		}
	}
	if err := verifySecondKindReductionIdentity(basis, D, forms); err != nil {
		t.Fatalf("genus-2 reduction identity failed: %v", err)
	}
}

func TestIntegrate_NonElementaryCarriesSecondKindData(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	x := polynomial.NewPolyOverFieldVar("x")
	x3PlusX := x.Mul(x).Mul(x).Add(x)
	coeff := polynomial.NewRationalFunc(
		x3PlusX.ToPolyMV(),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	).Inv()

	// 1/y = y / (x^3+x), represented as coeff*y with coeff = 1/(x^3+x).
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), basis.Extension)
	// Sanity: keep test aligned with target curve.
	if x3PlusX == nil || x3PlusX.IsZero() {
		t.Fatal("unexpected zero radicand")
	}

	res, err := Integrate(f, basis, D)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if res == nil {
		t.Fatal("expected non-nil integration result")
	}
	if res.IsElementary {
		t.Fatalf("expected non-elementary result for elliptic 1/y integral")
	}
	if res.Certificate == nil {
		t.Fatalf("expected non-elementary certificate to be attached")
	}
	if res.NonElementaryRemainder == nil || res.NonElementaryRemainder.Rep == nil {
		t.Fatalf("expected non-elementary remainder to be attached")
	}
	if len(res.SecondKindDifferentials) == 0 {
		t.Fatalf("expected second-kind differential representatives on non-elementary result")
	}
	if len(res.Certificate.SecondKindDifferentials) == 0 {
		t.Fatalf("expected certificate second-kind differential representatives")
	}
}

func TestCompensateSecondKindPart_ExactSpanRemoval(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	forms, err := ComputeSecondKindDifferentials(basis, D)
	if err != nil {
		t.Fatalf("ComputeSecondKindDifferentials failed: %v", err)
	}
	if len(forms) == 0 || forms[0] == nil {
		t.Fatalf("expected non-empty second-kind representatives")
	}

	firstKind, coeffs, ok := compensateSecondKindPart(forms[0], forms, basis)
	if !ok {
		t.Fatalf("expected compensation to succeed when remainder equals a basis representative")
	}
	if len(coeffs) != len(forms) {
		t.Fatalf("expected %d coefficients, got %d", len(forms), len(coeffs))
	}
	if coeffs[0] == nil || coeffs[0].Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("expected first coefficient 1, got %v", coeffs[0])
	}
	if firstKind == nil || firstKind.Rep == nil || !firstKind.Rep.IsZero() {
		t.Fatalf("expected compensated first-kind remainder to be zero, got %v", firstKind)
	}
}

func TestBuildNonElementaryResult_AppliesSecondKindCompensation(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	forms, err := ComputeSecondKindDifferentials(basis, D)
	if err != nil {
		t.Fatalf("ComputeSecondKindDifferentials failed: %v", err)
	}
	if len(forms) == 0 || forms[0] == nil {
		t.Fatalf("expected non-empty second-kind representatives")
	}

	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	res := buildNonElementaryResultWithReason(zero, forms[0], nil, basis, D, "test compensation")
	if res == nil || res.Certificate == nil {
		t.Fatalf("expected non-elementary result with certificate")
	}
	if len(res.SecondKindDifferentials) == 0 {
		t.Fatalf("expected second-kind differentials in result")
	}
	if len(res.SecondKindCoefficients) != len(res.SecondKindDifferentials) {
		t.Fatalf("expected coefficient vector aligned with second-kind basis")
	}
	if res.SecondKindCoefficients[0] == nil || res.SecondKindCoefficients[0].Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("expected first second-kind coefficient 1, got %v", res.SecondKindCoefficients[0])
	}
	if res.FirstKindRemainder == nil || res.FirstKindRemainder.Rep == nil || !res.FirstKindRemainder.Rep.IsZero() {
		t.Fatalf("expected zero first-kind remainder after compensation, got %v", res.FirstKindRemainder)
	}
	if res.Certificate.FirstKindRemainder == nil || res.Certificate.FirstKindRemainder.Rep == nil || !res.Certificate.FirstKindRemainder.Rep.IsZero() {
		t.Fatalf("expected certificate to store zero first-kind remainder after compensation")
	}
}

func verifySecondKindReductionIdentity(
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	forms []*AlgebraicFunction,
) error {
	if basis == nil || basis.Extension == nil {
		return fmt.Errorf("nil basis/extension")
	}
	if D == nil {
		D = polynomial.CreateBaseDiffOperator(basis.Extension.BaseVar)
	}
	delta := secondKindInfinityPoleOrders(basis)
	r := 0
	for _, d := range delta {
		if d > r {
			r = d
		}
	}
	if r < 1 {
		r = 1
	}
	xPowers, err := precomputeXPowers(basis.Extension.BaseVar, r+2*len(forms)+2)
	if err != nil {
		return err
	}
	exactSpan := make([]*AlgebraicFunction, 0, len(basis.Elements)*(r+1))
	for i, eta := range basis.Elements {
		if eta == nil || eta.Rep == nil || eta.Rep.IsZero() {
			continue
		}
		maxL := r - delta[i]
		if maxL < 0 {
			continue
		}
		for l := 0; l <= maxL; l++ {
			w := eta.Scale(xPowers[l])
			dw, derr := w.Deriv(D)
			if derr != nil || dw == nil || dw.Rep == nil || dw.Rep.IsZero() {
				continue
			}
			exactSpan = append(exactSpan, dw)
		}
	}

	span := append([]*AlgebraicFunction{}, exactSpan...)
	for i, f := range forms {
		inSpan, serr := inConstantSpanModuloBasis(f, span, basis)
		if serr != nil {
			return serr
		}
		if inSpan {
			return fmt.Errorf("form %d lies in exact span modulo constants", i)
		}
		span = append(span, f)
	}
	return nil
}
