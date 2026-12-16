package polynomial

import (
	"math/big"
	"testing"
)

// Regression for Ferratica-ugo5: numeric nth-root coefficients ignored the selected
// constant-field representation.
//
// THE INVARIANT. The production route enables SetPromoteNumericRadicalsToConstantField when the
// integrand carries numeric radical coefficients, because those belong to the COEFFICIENT field K
// rather than the algebraic-function tower -- a tower generator wrongly raises the function-field
// degree and lets the numeric radical be eliminated when a norm is taken over the curve. buildSqrt
// honoured that request; buildRationalPower never read the flag, so sqrt(2) became a constant while
// 2^(1/3), 2^(2/3) and 3^(1/4) still became tower extensions.
//
// THE TRAP THIS AVOIDS. Naively adjoining a q-th root of base^p would fix the flag but introduce a
// worse bug: 2^(1/3) gives c1^3 = 2, then 2^(2/3) independently gives c2^3 = 4, with nothing
// recording c2 = c1^2. ConstantFieldSpec's CombinedMinPoly is documented "for future use" and
// AddAlgebraicConstant simply appends, so those behave as two independent cubic adjunctions and
// identities relating them do not reduce. tryExpressRootViaExistingSimpleRadical cannot prevent it:
// it searches Field.Extensions, never ConstField.AlgebraicConstants. Promotion therefore
// canonicalises on the ROOT FAMILY -- one constant c with c^q = base, exponent applied afterwards.

func ugo5Builder() *FieldBuilder {
	fb := NewFieldBuilder("x")
	fb.SetPromoteNumericRadicalsToConstantField(true)
	return fb
}

func ugo5ConstCount(fb *FieldBuilder) int {
	if fb.Field == nil || fb.Field.ConstField == nil {
		return 0
	}
	return len(fb.Field.ConstField.AlgebraicConstants)
}

// TestNumericCubeRootBecomesConstantNotExtension is the core bug: 2^(1/3) under promotion must be
// an algebraic CONSTANT, not a function-field generator.
func TestNumericCubeRootBecomesConstantNotExtension(t *testing.T) {
	fb := ugo5Builder()
	base := NewRationalFunc(NewPolyConst(big.NewRat(2, 1)), polyOne)

	got, err := fb.buildRationalPower(base, nil, 1, 3)
	if err != nil {
		t.Fatalf("buildRationalPower(2^(1/3)): %v", err)
	}
	if got == nil {
		t.Fatal("expected a value for 2^(1/3)")
	}
	if n := ugo5ConstCount(fb); n != 1 {
		t.Fatalf("2^(1/3) must adjoin exactly ONE algebraic constant, got %d", n)
	}
	if len(fb.Field.Extensions) != 0 {
		t.Fatalf("2^(1/3) must NOT create a function-field extension under promotion, got %d "+
			"(a tower generator raises the function-field degree and lets the numeric radical be "+
			"eliminated by a norm over the curve)", len(fb.Field.Extensions))
	}
}

// TestDependentNumericRootsShareOneConstant is the trap guard, and the reason this bead needed more
// than a copy of the sqrt path.
func TestDependentNumericRootsShareOneConstant(t *testing.T) {
	fb := ugo5Builder()
	base := NewRationalFunc(NewPolyConst(big.NewRat(2, 1)), polyOne)

	third, err := fb.buildRationalPower(base, nil, 1, 3)
	if err != nil {
		t.Fatalf("2^(1/3): %v", err)
	}
	twoThirds, err := fb.buildRationalPower(base, nil, 2, 3)
	if err != nil {
		t.Fatalf("2^(2/3): %v", err)
	}

	if n := ugo5ConstCount(fb); n != 1 {
		t.Fatalf("2^(1/3) and 2^(2/3) must SHARE one cubic constant c with c^3 = 2, got %d "+
			"constants -- independent adjunctions c1^3=2 and c2^3=4 lose the relation c2 = c1^2 "+
			"and identities between the two powers stop reducing", n)
	}
	if len(fb.Field.Extensions) != 0 {
		t.Fatalf("neither power may create a function-field extension, got %d", len(fb.Field.Extensions))
	}

	// The representations must actually be c and c^2 over the same generator.
	cVar, ok := rationalFuncSingleGeneratorVar(third)
	if !ok {
		t.Fatalf("2^(1/3) should be a single generator, got %v", third)
	}
	sq := twoThirds.String()
	if sq == third.String() {
		t.Fatalf("2^(2/3) must differ from 2^(1/3), both are %s", sq)
	}
	if !containsVarName(sq, cVar) {
		t.Fatalf("2^(2/3) must be expressed over the SAME generator %s, got %s", cVar, sq)
	}
}

// TestNumericFourthRootBecomesConstant covers the third reported case, 3^(1/4).
func TestNumericFourthRootBecomesConstant(t *testing.T) {
	fb := ugo5Builder()
	base := NewRationalFunc(NewPolyConst(big.NewRat(3, 1)), polyOne)

	if _, err := fb.buildRationalPower(base, nil, 1, 4); err != nil {
		t.Fatalf("3^(1/4): %v", err)
	}
	if n := ugo5ConstCount(fb); n != 1 {
		t.Fatalf("3^(1/4) must adjoin exactly one degree-4 constant, got %d", n)
	}
	if len(fb.Field.Extensions) != 0 {
		t.Fatalf("3^(1/4) must not create a fourth-root function extension, got %d",
			len(fb.Field.Extensions))
	}
}

// TestReducibleBinomialIsNotPromoted is the guard on "every exact numeric radical is too broad".
//
// 4^(1/4) is sqrt(2), of algebraic degree 2, and x^4-4 = (x^2-2)(x^2+2) is REDUCIBLE. Adjoining it
// as a degree-4 "minimal polynomial" would record a false degree in exact constant-field
// arithmetic, so promotion declines and leaves the existing path to handle it.
func TestReducibleBinomialIsNotPromoted(t *testing.T) {
	fb := ugo5Builder()
	base := NewRationalFunc(NewPolyConst(big.NewRat(4, 1)), polyOne)

	if _, err := fb.buildRationalPower(base, nil, 1, 4); err != nil {
		t.Fatalf("4^(1/4): %v", err)
	}
	// Nothing may be promoted under a reducible binomial. ConstField staying nil is itself the
	// expected outcome here: the decline adjoins nothing at all.
	if fb.Field != nil && fb.Field.ConstField != nil {
		for _, ac := range fb.Field.ConstField.AlgebraicConstants {
			if ac == nil || ac.MinimalPoly == nil {
				continue
			}
			if d := ac.MinimalPoly.Degree(); d == 4 {
				t.Fatalf("4^(1/4) must not be promoted with the REDUCIBLE binomial x^4-4 as a "+
					"claimed minimal polynomial: its root is sqrt(2), of degree 2, but a "+
					"degree-%d relation was recorded", d)
			}
		}
	}
}

// TestNumericRootPromotionIsOptInOnly preserves the existing invariant: without the flag, nothing
// changes. Builders used downstream to construct or verify an ANSWER must not silently promote
// radicals that were never coefficients of the original integrand.
func TestNumericRootPromotionIsOptInOnly(t *testing.T) {
	fb := NewFieldBuilder("x") // promotion NOT enabled
	base := NewRationalFunc(NewPolyConst(big.NewRat(2, 1)), polyOne)

	if _, err := fb.buildRationalPower(base, nil, 1, 3); err != nil {
		t.Fatalf("2^(1/3) without promotion: %v", err)
	}
	if n := ugo5ConstCount(fb); n != 0 {
		t.Fatalf("without the opt-in flag, 2^(1/3) must NOT become an algebraic constant, got %d", n)
	}
}

func containsVarName(s, v string) bool {
	for i := 0; i+len(v) <= len(s); i++ {
		if s[i:i+len(v)] == v {
			return true
		}
	}
	return false
}
