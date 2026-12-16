package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

// buildQuadraticExtension builds the extension y^2 - f = 0 for a base-field radicand f
// given as a PolyMV in "x" (and possibly other parametric variables such as "c").
// Mirrors the extension-construction pattern used in curve_model_contract_test.go.
func buildQuadraticExtension(f *polynomial.PolyMV) *AlgebraicExtension {
	rf := polynomial.NewRationalFunc(f, polynomial.NewPolyConst(big.NewRat(1, 1)))
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly := y2.Add(polynomial.NewPolyOverFieldConst(rf.Neg()))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// TestConstantSubextensionRadicand_PureMonomial covers y^2 = c*x^2: y/x = sqrt(c) is a new
// constant, so this is a constant-field extension in disguise and must be detected.
func TestConstantSubextensionRadicand_PureMonomial(t *testing.T) {
	c := polynomial.NewPolyMVTerm("c", 1)
	x2 := polynomial.NewPolyMVTerm("x", 2)
	f := c.Mul(x2)
	ext := buildQuadraticExtension(f)
	if !quadraticConstantSubextensionRadicand(ext) {
		t.Fatalf("expected y^2 = c*x^2 to be detected as a constant-field-extension radicand")
	}
}

// TestConstantSubextensionRadicand_ExtraSquareFactor covers y^2 = c*x^2*(x+1)^2: the odd
// kernel (after extracting all square factors) is still x-free (just "c"), so this remains
// a constant-field extension.
func TestConstantSubextensionRadicand_ExtraSquareFactor(t *testing.T) {
	c := polynomial.NewPolyMVTerm("c", 1)
	x2 := polynomial.NewPolyMVTerm("x", 2)
	xPlus1 := polynomial.NewPolyMVTerm("x", 1).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	xPlus1Sq := xPlus1.Mul(xPlus1)
	f := c.Mul(x2).Mul(xPlus1Sq)
	ext := buildQuadraticExtension(f)
	if !quadraticConstantSubextensionRadicand(ext) {
		t.Fatalf("expected y^2 = c*x^2*(x+1)^2 to be detected as a constant-field-extension radicand")
	}
}

// TestConstantSubextensionRadicand_NonSquareResidueDeclines covers y^2 = c*x^2*(x+1): the
// odd kernel after square-extraction is c*(x+1), which genuinely depends on x, so this is
// NOT a disguised constant-field extension (it's a legitimate function-field radicand up to
// the unit c) and must not be flagged.
func TestConstantSubextensionRadicand_NonSquareResidueDeclines(t *testing.T) {
	c := polynomial.NewPolyMVTerm("c", 1)
	x2 := polynomial.NewPolyMVTerm("x", 2)
	xPlus1 := polynomial.NewPolyMVTerm("x", 1).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	f := c.Mul(x2).Mul(xPlus1)
	ext := buildQuadraticExtension(f)
	if quadraticConstantSubextensionRadicand(ext) {
		t.Fatalf("expected y^2 = c*x^2*(x+1) NOT to be detected as a constant-field-extension radicand")
	}
}

// TestConstantSubextensionRadicand_SquarefreeCubicDeclines covers y^2 = x^3 + 1: a genuine
// squarefree base-field radicand with no parametric constant factor, not a constant-field
// extension.
func TestConstantSubextensionRadicand_SquarefreeCubicDeclines(t *testing.T) {
	x3 := polynomial.NewPolyMVTerm("x", 3)
	f := x3.Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	ext := buildQuadraticExtension(f)
	if quadraticConstantSubextensionRadicand(ext) {
		t.Fatalf("expected y^2 = x^3+1 NOT to be detected as a constant-field-extension radicand")
	}
}
