package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestPrimitiveNilCoefficientGuards(t *testing.T) {
	p := &PolyOverField{
		Var:   "t",
		Head:  &TermOverField{Exp: 1},
		Const: rationalZero,
	}
	if got := p.Content(); got == nil || !got.IsZero() {
		t.Fatalf("Content with nil term coefficient = %v, want zero content", got)
	}

	if got := rationalGCD(nil, nil); got == nil || !got.IsZero() {
		t.Fatalf("rationalGCD(nil, nil) = %v, want zero", got)
	}
	if got := rationalGCD(nil, rationalOne); got == nil || !got.IsOne() {
		t.Fatalf("rationalGCD(nil, 1) = %v, want one", got)
	}

	if _, err := p.DivByCoeff(nil); err == nil {
		t.Fatalf("DivByCoeff(nil) succeeded, want division-by-zero coefficient error")
	}
}

func TestLimitedIntegrateAlgebraicInputGuards(t *testing.T) {
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	ext := &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
		Deriv:       rationalOne,
	}

	if _, _, _, err := limitedIntegrateAlgebraic(rationalOne, rationalOne, nil, nil, ext, "x"); err == nil || !strings.Contains(err.Error(), "DiffOperator") {
		t.Fatalf("limitedIntegrateAlgebraic with nil D error = %v, want DiffOperator guard", err)
	}

	emptyVarExt := &Extension{
		Type:        ExtensionAlgebraic,
		MinimalPoly: minPoly,
		Deriv:       rationalOne,
	}
	if _, _, _, err := limitedIntegrateAlgebraic(rationalOne, rationalOne, CreateBaseDiffOperator("x"), nil, emptyVarExt, "x"); err == nil || !strings.Contains(err.Error(), "field variable") {
		t.Fatalf("limitedIntegrateAlgebraic with empty field variable error = %v, want field variable guard", err)
	}
}

func TestLimitedIntegrateAlgebraicHelperGuards(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	if b, ok := tryLimitedIntegrateAlgebraicBaseFieldHermite(rationalOne, "y", "x", D, nil); ok || b != nil {
		t.Fatalf("base-field Hermite helper accepted nil derive callback: b=%v ok=%v", b, ok)
	}

	ext := &Extension{
		Var:         "y",
		Type:        ExtensionAlgebraic,
		MinimalPoly: NewPolyOverFieldMonomial("y", rationalOne, 2).Sub(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne))),
		Deriv:       rationalOne,
	}
	nonconstant := NewRationalFunc(NewPolyVar("x"), polyOne)
	if b, c, ok := tryLimitedIntegrateAlgebraicThetaDerivativeMultiple(nonconstant, ext, "y", nil, func(_, _ *RationalFunc) bool { return true }); ok || b != nil || c != nil {
		t.Fatalf("theta-derivative helper accepted nonconstant multiple without field derivation: b=%v c=%v ok=%v", b, c, ok)
	}

	constant := NewRationalConst(big.NewRat(2, 1))
	if b, c, ok := tryLimitedIntegrateAlgebraicThetaDerivativeMultiple(constant, ext, "y", nil, func(_, _ *RationalFunc) bool { return true }); !ok || b == nil || c == nil || !c.IsZero() {
		t.Fatalf("theta-derivative helper rejected constant multiple with nil field: b=%v c=%v ok=%v", b, c, ok)
	}
}
