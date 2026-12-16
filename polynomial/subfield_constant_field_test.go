package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-a69e. GetSubField built a subfield that dropped ConstField, so a subfield of
// Q(c1)(x, y2) claimed its constants were Q while its coefficients still mentioned c1. Downstream
// arithmetic then treated c1 as a free variable.
//
// Measured consequence: int(x/((x+sqrt(3))*sqrt(x^4+x+1)), x) produced no output. The field lineage
// showed HasAlgConst=true at completeLogPartWithExactRemainder becoming HasAlgConst=false one frame
// later in RischDEGeneral — rischDEQuadratic passes it field.GetSubField() — with "coefficient
// variables present: c1^2". The weak normalizer's gcd(p, Dp) on a degree-13 p then ran Euclid over
// Q(c1) as a rational FUNCTION field instead of the number field, compounding coefficient degree
// every step. PolyGCDInNumberField settles those exact operands in 0.06s; the field-less PolyGCD was
// still running after 20s.
//
// Dropping the top extension removes a GENERATOR, never a constant, so carrying ConstField is the
// mathematically correct behaviour and not a workaround.

func subfieldTestField(t *testing.T) *DifferentialField {
	t.Helper()
	// K = Q(c1) with c1^2 = 3, plus one extension so GetSubField has something to remove.
	minPoly := NewPolyVar("c1").Mul(NewPolyVar("c1")).Add(NewPolyConst(big.NewRat(-3, 1)))
	ac := NewAlgebraicNumber(minPoly, NewPolyVar("c1"), 0)
	if ac == nil {
		t.Fatal("NewAlgebraicNumber returned nil for c1^2-3")
	}
	return &DifferentialField{
		BaseVar: "x",
		Extensions: []*Extension{
			{Var: "y2", Type: ExtensionAlgebraic},
		},
		DerivOp: &DiffOperator{VarDeriv: map[string]*RationalFunc{
			"x":  NewRationalFunc(NewPolyConst(big.NewRat(1, 1)), NewPolyConst(big.NewRat(1, 1))),
			"y2": NewRationalFunc(NewPolyConst(big.NewRat(0, 1)), NewPolyConst(big.NewRat(1, 1))),
		}},
		ConstField: &ConstantFieldSpec{
			AlgebraicConstants: []*AlgebraicNumber{ac},
			ConstVar:           "c1",
		},
	}
}

func TestGetSubFieldPreservesConstantField(t *testing.T) {
	field := subfieldTestField(t)
	if !field.HasAlgebraicConstants() {
		t.Fatal("test setup: parent field must have algebraic constants")
	}

	sub := field.GetSubField()
	if sub == nil {
		t.Fatal("GetSubField returned nil for a field with one extension")
	}
	if len(sub.Extensions) != 0 {
		t.Fatalf("subfield should have dropped the single extension, has %d", len(sub.Extensions))
	}
	if !sub.HasAlgebraicConstants() {
		t.Fatal("subfield lost the algebraic constants: dropping a generator must not drop constants")
	}
	if sub.ConstField == nil || len(sub.ConstField.AlgebraicConstants) != 1 {
		t.Fatalf("subfield ConstField = %+v, want the parent's single constant", sub.ConstField)
	}
	got := sub.ConstField.AlgebraicConstants[0]
	if got == nil || got.MinimalPoly == nil || got.MinimalPoly.String() != "c1^2 - 3" {
		t.Fatalf("subfield constant minimal polynomial = %v, want c1^2 - 3", got)
	}
	if sub.ConstField.ConstVar != "c1" {
		t.Fatalf("subfield ConstVar = %q, want %q", sub.ConstField.ConstVar, "c1")
	}
}

// TestGetSubFieldInheritsCanonicalArithmeticFlag pins that the policy flag is INHERITED rather than
// recomputed. CanonicalConstantArithmetic documents that it "must NOT be inferred from
// HasAlgebraicConstants()", because the imaginary unit is an algebraic constant too and keying off
// that predicate changed results for complex integrands. A subfield must therefore take exactly the
// parent's decision, in both directions.
func TestGetSubFieldInheritsCanonicalArithmeticFlag(t *testing.T) {
	for _, want := range []bool{false, true} {
		field := subfieldTestField(t)
		field.CanonicalConstantArithmetic = want
		sub := field.GetSubField()
		if sub == nil {
			t.Fatal("GetSubField returned nil")
		}
		if sub.CanonicalConstantArithmetic != want {
			t.Fatalf("subfield CanonicalConstantArithmetic = %v, want %v (inherited)",
				sub.CanonicalConstantArithmetic, want)
		}
		if sub.UseCanonicalConstantArithmetic() != field.UseCanonicalConstantArithmetic() {
			t.Fatalf("subfield UseCanonicalConstantArithmetic = %v, parent = %v; must agree",
				sub.UseCanonicalConstantArithmetic(), field.UseCanonicalConstantArithmetic())
		}
	}
}

// TestGetSubFieldWithoutConstantsStaysNil is the no-change guard: a field with no algebraic
// constants must produce a subfield with none, so every existing rational-coefficient path is
// untouched.
func TestGetSubFieldWithoutConstantsStaysNil(t *testing.T) {
	field := subfieldTestField(t)
	field.ConstField = nil
	sub := field.GetSubField()
	if sub == nil {
		t.Fatal("GetSubField returned nil")
	}
	if sub.ConstField != nil || sub.HasAlgebraicConstants() {
		t.Fatalf("subfield invented a constant field: %+v", sub.ConstField)
	}
}
