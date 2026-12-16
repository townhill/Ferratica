package polynomial

import (
	"math/big"
	"testing"
)

// rat is a helper to create *big.Rat values concisely in tests.
func rat(n, d int64) *big.Rat {
	return big.NewRat(n, d)
}

// rfConst creates a constant RationalFunc from a *big.Rat.
func rfConst(r *big.Rat) *RationalFunc {
	return NewRationalFunc(NewPolyConst(r), NewPolyConst(big.NewRat(1, 1)))
}

// pofConst creates a constant PolyOverField from a *big.Rat.
func pofConst(r *big.Rat) *PolyOverField {
	return NewPolyOverFieldConst(rfConst(r))
}

// pofVar creates a PolyOverField representing the variable.
func pofVar(v string) *PolyOverField {
	return NewPolyOverFieldVar(v)
}

func TestPolyMatrixConstruction(t *testing.T) {
	m := NewPolyMatrix(3, 4, "x")
	if m.Rows != 3 || m.Cols != 4 {
		t.Fatalf("Expected 3x4, got %dx%d", m.Rows, m.Cols)
	}
	for i := 0; i < 3; i++ {
		for j := 0; j < 4; j++ {
			if !m.Get(i, j).IsZero() {
				t.Errorf("Expected zero at (%d,%d)", i, j)
			}
		}
	}
}

func TestPolyMatrixIdentity(t *testing.T) {
	m := NewPolyMatrixIdentity(3, "x")
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			if i == j {
				if m.Get(i, j).IsZero() {
					t.Errorf("Expected nonzero at diagonal (%d,%d)", i, j)
				}
			} else {
				if !m.Get(i, j).IsZero() {
					t.Errorf("Expected zero at off-diagonal (%d,%d)", i, j)
				}
			}
		}
	}
}

func TestPolyMatrixSetGetClone(t *testing.T) {
	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")
	m.Set(0, 0, x)
	m.Set(1, 1, pofConst(rat(2, 1)))

	clone := m.Clone()
	if clone.Get(0, 0).IsZero() {
		t.Error("Clone should have nonzero (0,0)")
	}
	if !clone.Get(0, 1).IsZero() {
		t.Error("Clone should have zero (0,1)")
	}
}

func TestPolyMatrixSwapRows(t *testing.T) {
	m := NewPolyMatrix(2, 2, "x")
	m.Set(0, 0, pofConst(rat(1, 1)))
	m.Set(1, 1, pofConst(rat(2, 1)))

	m.SwapRows(0, 1)

	if !m.Get(0, 0).IsZero() {
		t.Error("After swap, (0,0) should be zero")
	}
	if m.Get(0, 1).IsZero() {
		t.Error("After swap, (0,1) should be nonzero")
	}
}

func TestPolyMatrixSwapCols(t *testing.T) {
	m := NewPolyMatrix(2, 2, "x")
	m.Set(0, 0, pofConst(rat(1, 1)))
	m.Set(1, 1, pofConst(rat(2, 1)))

	m.SwapCols(0, 1)

	if !m.Get(0, 0).IsZero() {
		t.Error("After col swap, (0,0) should be zero")
	}
	if m.Get(1, 0).IsZero() {
		t.Error("After col swap, (1,0) should be nonzero")
	}
}

func TestPolyMatrixHNF_Identity(t *testing.T) {
	m := NewPolyMatrixIdentity(3, "x")
	h := m.HermiteNormalForm()

	if !h.IsUpperTriangular() {
		t.Error("HNF of identity should be upper triangular")
	}
	for i := 0; i < 3; i++ {
		if h.Get(i, i).IsZero() {
			t.Errorf("HNF diagonal (%d,%d) should be nonzero", i, i)
		}
		for j := 0; j < 3; j++ {
			if i != j && !h.Get(i, j).IsZero() {
				t.Errorf("HNF off-diagonal (%d,%d) should be zero", i, j)
			}
		}
	}
}

func TestPolyMatrixHNF_2x2Simple(t *testing.T) {
	// M = [[x, 1], [x^2, x]]
	// HNF should be upper triangular with monic diagonal.
	//
	// Column 0: pivot is x (row 0 has degree 1, row 1 has degree 2)
	// Divide: x^2 = x * x + 0, so row 1 := row 1 - x * row 0
	// After: [[x, 1], [0, x - 1]]  ... actually let me compute:
	// row1 - x * row0 = [x^2 - x*x, x - x*1] = [0, 0]
	// Hmm, determinant is x*x - x^2*1 = 0. That's singular.
	// Let me use a different matrix.

	// M = [[x+1, 2], [x, 1]]
	// det = (x+1)*1 - 2*x = x + 1 - 2x = 1 - x
	// Column 0: pivot row 0 (deg 1), row 1 (deg 1)
	// Divide: x = 1*(x+1) + (-1), so row 1 := row 1 - 1*row 0
	// After: [[x+1, 2], [-1, -1]]
	// Now entry (-1, deg 0) < (x+1, deg 1), swap:
	// [[-1, -1], [x+1, 2]]
	// Divide: (x+1) = -(x+1)*(-1) + 0
	// row 1 := row 1 + (x+1)*row 0 = [x+1 + (x+1)*(-1), 2 + (x+1)*(-1)]
	//        = [0, 2 - x - 1] = [0, 1-x]
	// Make monic: row 0: scale by -1 → [1, 1]
	// row 1: 1-x has leading coeff -1 (for x), scale by -1 → [0, x-1]
	// Reduce above: 1 < deg(x-1)=1? No (1 = x^0, degree 0 < 1). OK already reduced.
	// HNF = [[1, 1], [0, x-1]]

	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")
	one := pofConst(rat(1, 1))
	two := pofConst(rat(2, 1))

	m.Set(0, 0, x.Add(one)) // x+1
	m.Set(0, 1, two)        // 2
	m.Set(1, 0, x)          // x
	m.Set(1, 1, one)        // 1

	h := m.HermiteNormalForm()

	if !h.IsUpperTriangular() {
		t.Errorf("HNF should be upper triangular, got:\n%s", h)
	}

	// Diagonal should be monic
	for i := 0; i < 2; i++ {
		diag := h.Get(i, i)
		if diag.IsZero() {
			t.Errorf("HNF diagonal (%d,%d) should be nonzero", i, i)
			continue
		}
		lc := diag.LeadingCoeff()
		if lc == nil || !lc.IsOne() {
			t.Errorf("HNF diagonal (%d,%d) should be monic, got lc=%v", i, i, lc)
		}
	}

	// Check h[0][0] = 1 (degree 0, monic constant)
	if h.Get(0, 0).Degree() != 0 {
		t.Errorf("Expected h[0][0] degree 0, got %d", h.Get(0, 0).Degree())
	}

	// Check h[1][1] = x-1 (degree 1, monic)
	if h.Get(1, 1).Degree() != 1 {
		t.Errorf("Expected h[1][1] degree 1, got %d", h.Get(1, 1).Degree())
	}

	// Check h[1][0] = 0
	if !h.Get(1, 0).IsZero() {
		t.Errorf("Expected h[1][0] = 0, got %v", h.Get(1, 0))
	}

	t.Logf("HNF:\n%s", h)
}

func TestPolyMatrixHNF_Diagonal(t *testing.T) {
	// A diagonal matrix [[x^2, 0], [0, x]] should already be in HNF
	// after making entries monic (which they already are).
	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")

	m.Set(0, 0, x.Mul(x)) // x^2
	m.Set(1, 1, x)        // x

	h := m.HermiteNormalForm()

	if !h.IsUpperTriangular() {
		t.Errorf("HNF of diagonal matrix should be upper triangular")
	}

	// Diagonal entries should be x^2 and x (or x and x^2 — HNF may reorder)
	d0 := polyDegree(h.Get(0, 0))
	d1 := polyDegree(h.Get(1, 1))
	if !((d0 == 2 && d1 == 1) || (d0 == 1 && d1 == 2)) {
		t.Errorf("Expected diagonal degrees {1,2}, got {%d,%d}", d0, d1)
	}
}

func TestPolyMatrixHNF_WithGCD(t *testing.T) {
	// M = [[2x, 4], [x, 2x]]
	// Column 0: both have degree 1. Divide: x = 0*(2x) + x? No.
	// Actually 2x / 2x = 1, and x / 2x = 1/2 ... but we're over k[x] where k=Q,
	// so division is fine: x = (1/2)*(2x) + 0
	// row 1 := row 1 - (1/2)*row 0 = [x - x, 2x - 2] = [0, 2x-2]
	// Make row 0 monic: 2x → x (scale by 1/2), 4 → 2
	// HNF = [[x, 2], [0, 2x-2]]
	// Make row 1 monic: 2x-2 → x-1 (scale by 1/2)
	// Reduce above: 2 / (x-1) → q=0, so no change.
	// HNF = [[x, 2], [0, x-1]]

	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")
	two := pofConst(rat(2, 1))
	four := pofConst(rat(4, 1))

	m.Set(0, 0, two.Mul(x)) // 2x
	m.Set(0, 1, four)       // 4
	m.Set(1, 0, x)          // x
	m.Set(1, 1, two.Mul(x)) // 2x

	h := m.HermiteNormalForm()

	if !h.IsUpperTriangular() {
		t.Errorf("HNF should be upper triangular, got:\n%s", h)
	}

	// Check structure
	if h.Get(0, 0).IsZero() || h.Get(1, 1).IsZero() {
		t.Error("Diagonal entries should be nonzero")
	}
	if !h.Get(1, 0).IsZero() {
		t.Errorf("Below diagonal should be zero, got %v", h.Get(1, 0))
	}

	// Check that diagonal entries are monic
	for i := 0; i < 2; i++ {
		lc := h.Get(i, i).LeadingCoeff()
		if lc == nil || !lc.IsOne() {
			t.Errorf("h[%d][%d] should be monic, leading coeff = %v", i, i, lc)
		}
	}

	// Check degree of above-diagonal entry is less than diagonal
	if !h.Get(0, 1).IsZero() {
		if polyDegree(h.Get(0, 1)) >= polyDegree(h.Get(1, 1)) {
			t.Errorf("Above diagonal entry degree %d should be < diagonal degree %d",
				polyDegree(h.Get(0, 1)), polyDegree(h.Get(1, 1)))
		}
	}

	t.Logf("HNF:\n%s", h)
}

func TestPolyMatrixHNF_3x3(t *testing.T) {
	// Test a 3x3 matrix to verify the algorithm works for larger sizes.
	// M = [[x, 0, 0],
	//      [1, x, 0],
	//      [0, 1, x]]
	// This is already lower triangular. HNF should transform it to upper triangular.

	m := NewPolyMatrix(3, 3, "x")
	x := pofVar("x")
	one := pofConst(rat(1, 1))

	m.Set(0, 0, x)
	m.Set(1, 0, one)
	m.Set(1, 1, x)
	m.Set(2, 1, one)
	m.Set(2, 2, x)

	h := m.HermiteNormalForm()

	if !h.IsUpperTriangular() {
		t.Errorf("HNF should be upper triangular, got:\n%s", h)
	}

	// All diagonal entries should be nonzero and monic
	for i := 0; i < 3; i++ {
		diag := h.Get(i, i)
		if diag.IsZero() {
			t.Errorf("Diagonal (%d,%d) should be nonzero", i, i)
			continue
		}
		lc := diag.LeadingCoeff()
		if lc == nil || !lc.IsOne() {
			t.Errorf("Diagonal (%d,%d) should be monic, got lc=%v", i, i, lc)
		}
	}

	t.Logf("HNF of 3x3:\n%s", h)
}

func TestPolyMatrixDeterminant_2x2(t *testing.T) {
	// M = [[x, 1], [1, x]]
	// det = x^2 - 1
	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")
	one := pofConst(rat(1, 1))

	m.Set(0, 0, x)
	m.Set(0, 1, one)
	m.Set(1, 0, one)
	m.Set(1, 1, x)

	det := m.Determinant()

	// det should be x^2 - 1
	if det.IsZero() {
		t.Fatal("Determinant should not be zero")
	}
	if det.Degree() != 2 {
		t.Errorf("Expected degree 2, got %d", det.Degree())
	}

	// Verify: evaluate at x=2 should give 4-1=3
	// We can check structure: leading coefficient should be 1 (monic)
	lc := det.LeadingCoeff()
	if lc == nil || !lc.IsOne() {
		t.Errorf("Determinant should have leading coeff 1, got %v", lc)
	}

	t.Logf("det = %v", det)
}

func TestPolyMatrixDeterminant_3x3(t *testing.T) {
	// M = [[1, 0, 0], [0, 1, 0], [0, 0, 1]] → det = 1
	m := NewPolyMatrixIdentity(3, "x")
	det := m.Determinant()

	if det.IsZero() {
		t.Fatal("det(I) should not be zero")
	}
	if det.Degree() != 0 {
		t.Errorf("det(I) should be degree 0, got %d", det.Degree())
	}
}

func TestPolyMatrixDeterminant_Singular(t *testing.T) {
	// M = [[1, 2], [2, 4]] → det = 4-4 = 0
	m := NewPolyMatrix(2, 2, "x")
	m.Set(0, 0, pofConst(rat(1, 1)))
	m.Set(0, 1, pofConst(rat(2, 1)))
	m.Set(1, 0, pofConst(rat(2, 1)))
	m.Set(1, 1, pofConst(rat(4, 1)))

	det := m.Determinant()
	if !det.IsZero() {
		t.Errorf("Expected singular matrix (det=0), got %v", det)
	}
}

func TestHessReduction_Diagonal(t *testing.T) {
	// For a diagonal matrix [[x^2, 0], [0, x^3]], the exponents should be {2, 3}.
	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")

	m.Set(0, 0, x.Mul(x))        // x^2
	m.Set(1, 1, x.Mul(x).Mul(x)) // x^3

	exponents, err := HessReduction(m)
	if err != nil {
		t.Fatalf("HessReduction error: %v", err)
	}

	if len(exponents) != 2 {
		t.Fatalf("Expected 2 exponents, got %d", len(exponents))
	}

	// Exponents should be 2 and 3 (in some order)
	sum := exponents[0] + exponents[1]
	if sum != 5 {
		t.Errorf("Expected sum of exponents = 5, got %d (exponents: %v)", sum, exponents)
	}

	t.Logf("Exponents: %v", exponents)
}

func TestHessReduction_Identity(t *testing.T) {
	// Identity matrix: all exponents should be 0.
	m := NewPolyMatrixIdentity(3, "x")

	exponents, err := HessReduction(m)
	if err != nil {
		t.Fatalf("HessReduction error: %v", err)
	}

	for i, e := range exponents {
		if e != 0 {
			t.Errorf("Expected exponent[%d] = 0, got %d", i, e)
		}
	}
}

func TestPolyOverFieldFromPoly(t *testing.T) {
	// Test the helper: create x^2 + 2x + 3
	p := polyOverFieldFromPoly("x", rat(3, 1), rat(2, 1), rat(1, 1))

	if p.IsZero() {
		t.Fatal("Polynomial should not be zero")
	}

	deg := p.Degree()
	if deg != 2 {
		t.Errorf("Expected degree 2, got %d", deg)
	}

	t.Logf("x^2 + 2x + 3 = %v", p)
}

func TestPolyMatrixHNF_SameDetAbs(t *testing.T) {
	// For any square matrix M, |det(HNF(M))| = |det(M)| (up to units in k).
	// Since HNF = U*M with det(U) a nonzero constant, and HNF diagonal product = det(HNF),
	// we have det(M) = det(U^{-1}) * product(diagonal of HNF).

	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")
	one := pofConst(rat(1, 1))

	m.Set(0, 0, x.Add(one)) // x+1
	m.Set(0, 1, one)        // 1
	m.Set(1, 0, x)          // x
	m.Set(1, 1, x)          // x

	detM := m.Determinant()
	h := m.HermiteNormalForm()

	// Product of diagonal of HNF
	diagProd := h.Get(0, 0).Mul(h.Get(1, 1))

	// Both should have the same degree
	if polyDegree(detM) != polyDegree(diagProd) {
		t.Errorf("det(M) degree %d != diag product degree %d",
			polyDegree(detM), polyDegree(diagProd))
	}

	t.Logf("det(M) = %v, diag product = %v", detM, diagProd)
}

func TestPolyMatrixHNF_UpperTriangularInput(t *testing.T) {
	// An upper triangular matrix with monic diagonal is already in HNF.
	// HNF should return the same matrix (after degree reduction above diagonal).
	m := NewPolyMatrix(2, 2, "x")
	x := pofVar("x")
	one := pofConst(rat(1, 1))

	m.Set(0, 0, one) // 1
	m.Set(0, 1, x)   // x (degree 1 >= degree of h[1][1]=1, so needs reduction: x mod x = 0...
	// actually x / x = 1 rem 0, so above entry becomes 0)
	m.Set(1, 1, x) // x

	h := m.HermiteNormalForm()

	if !h.IsUpperTriangular() {
		t.Errorf("Should still be upper triangular")
	}

	// h[0][1] should be reduced: deg(h[0][1]) < deg(h[1][1]) = 1
	// So h[0][1] should be degree 0 (constant)
	if !h.Get(0, 1).IsZero() && polyDegree(h.Get(0, 1)) >= polyDegree(h.Get(1, 1)) {
		t.Errorf("Above diagonal should have degree < diagonal: got deg(h[0][1])=%d, deg(h[1][1])=%d",
			polyDegree(h.Get(0, 1)), polyDegree(h.Get(1, 1)))
	}

	t.Logf("HNF of upper triangular:\n%s", h)
}
