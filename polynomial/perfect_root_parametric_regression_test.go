package polynomial

import "testing"

func TestPerfectNthRootInField_ParametricLinearSquareDoesNotPanic(t *testing.T) {
	// Regression for Ferratica-estj. Perfect-root detection may factor
	// polynomial squares over a parametric coefficient field. If it accepts a
	// candidate root, the root must be exact; otherwise it must decline the
	// optimization rather than returning a unit-scaled false square root.
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := NewPolyVar("c")
	d := NewPolyVar("d")
	factor := c.Mul(b).Sub(a.Mul(d))
	square := NewRationalFunc(factor.Mul(factor), polyOne)

	root, ok, err := tryPerfectNthRootInField(square, 2, "b")
	if err != nil {
		t.Fatalf("tryPerfectNthRootInField returned error: %v", err)
	}
	if ok && root == nil {
		t.Fatalf("tryPerfectNthRootInField reported ok with nil root")
	}
	if ok && root != nil {
		if diff := root.Mul(root).Sub(square).Simplify(); !diff.IsZero() {
			t.Fatalf("recovered root does not square to input: root=%s diff=%s", root, diff)
		}
	}
}

func TestPolyOverFieldRationalCoefficientRootEmbeddingClearsDenominators(t *testing.T) {
	// Same regression class: recovered algebraic factors can contain
	// rational-function coefficients such as (-d*c^2*a)/c. They must be embedded
	// into PolyMV by clearing coefficient denominators, not by ToPolyMV.
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := NewPolyVar("c")
	d := NewPolyVar("d")
	coeff := NewRationalFunc(d.Mul(c).Mul(c).Mul(a).Neg(), c)
	rootNum := NewPolyOverFieldMonomial("b", coeff, 1)
	rootDen := NewPolyOverFieldConst(rationalOne)

	root, err := polyOverFieldFracToRationalFuncMultivariate(rootNum, rootDen)
	if err != nil {
		t.Fatalf("denominator-clearing embedding failed: %v", err)
	}
	want := NewRationalFunc(d.Mul(c).Mul(c).Mul(a).Neg().Mul(b), c).Simplify()
	if diff := root.Sub(want).Simplify(); !diff.IsZero() {
		t.Fatalf("denominator-clearing embedding changed the rational coefficient: got=%s diff=%s", root, diff)
	}
}
