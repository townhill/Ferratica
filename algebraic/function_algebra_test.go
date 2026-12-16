package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"math/big"
	"testing"
)

// TestDetectFunctionAlgebra_Reducible tests detection of a reducible defining
// polynomial (y² - x)(y³ - x) = 0. The algebra should decompose into two
// components: y² - x and y³ - x.
// Reference: Schultz §7.2, equation (7.1).
func TestDetectFunctionAlgebra_Reducible(t *testing.T) {
	// Build T(x,y) = (y² - x)(y³ - x) = y⁵ - xy³ - xy² + x²
	// In PolyOverField with main var "y", coefficients in k(x):
	//   y⁵ - x·y³ - x·y² + x²
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	negX := xRF.Neg()
	xSq := xRF.Mul(xRF)

	// T = y^5 + 0·y^4 + (-x)·y^3 + (-x)·y^2 + 0·y + x²
	y5 := polynomial.NewPolyOverFieldMonomial("y", one, 5)
	y3 := polynomial.NewPolyOverFieldMonomial("y", negX, 3)
	y2 := polynomial.NewPolyOverFieldMonomial("y", negX, 2)
	c := polynomial.NewPolyOverFieldConst(xSq)

	T := y5.Add(y3).Add(y2).Add(c)

	ext := NewAlgebraicExtension(T, "x", "y")

	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok {
		t.Fatal("expected DetectFunctionAlgebra to detect reducible polynomial")
	}

	if len(algebra.Components) != 2 {
		t.Fatalf("expected 2 components, got %d", len(algebra.Components))
	}

	// Check component degrees.
	degrees := make(map[int]bool)
	for _, comp := range algebra.Components {
		degrees[comp.MinimalPoly.Degree()] = true
	}
	if !degrees[2] || !degrees[3] {
		t.Errorf("expected components of degree 2 and 3, got degrees %v", degrees)
	}

	// Check that we have indicator functions.
	if len(algebra.Indicators) != 2 {
		t.Fatalf("expected 2 indicator functions, got %d", len(algebra.Indicators))
	}

	t.Log("Successfully detected 2 components and computed indicator functions")
}

// TestDetectFunctionAlgebra_Irreducible tests that an irreducible polynomial
// is not decomposed.
func TestDetectFunctionAlgebra_Irreducible(t *testing.T) {
	// Build T(x,y) = y² - x (irreducible over k(x))
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	negX := xRF.Neg()

	T := polynomial.NewPolyOverFieldMonomial("y", one, 2).Add(
		polynomial.NewPolyOverFieldConst(negX),
	)

	ext := NewAlgebraicExtension(T, "x", "y")

	_, ok := DetectFunctionAlgebra(ext)
	if ok {
		t.Fatal("expected DetectFunctionAlgebra to return false for irreducible polynomial y²-x")
	}
}

// TestDetectFunctionAlgebra_SimpleLinearSplit tests a simple split:
// T(x,y) = y(y-1) = y² - y.
func TestDetectFunctionAlgebra_SimpleLinearSplit(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	// T = y² - y
	y2 := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	y1 := polynomial.NewPolyOverFieldMonomial("y", negOne, 1)
	T := y2.Add(y1)

	ext := NewAlgebraicExtension(T, "x", "y")

	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok {
		t.Fatal("expected DetectFunctionAlgebra to detect y² - y as reducible")
	}
	if len(algebra.Components) != 2 {
		t.Fatalf("expected 2 components, got %d", len(algebra.Components))
	}

	// Both components should be linear in y.
	for i, comp := range algebra.Components {
		if comp.MinimalPoly.Degree() != 1 {
			t.Errorf("component %d: expected degree 1, got %d", i, comp.MinimalPoly.Degree())
		}
	}
}

// Regression for non-trivial reducible families that are not caught by simple
// y-c or y^k-x trial splits.
func TestDetectFunctionAlgebra_XDependentSplitFamilies(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	three := polynomial.NewRationalConst(big.NewRat(3, 1))

	xRF := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)

	// (y^2 - x - 1)(y^2 - x - 2)
	// = y^4 - (2x+3)y^2 + (x^2+3x+2)
	coeffY2 := xRF.Mul(two).Add(three).Neg()
	constTerm := xRF.Mul(xRF).Add(xRF.Mul(three)).Add(two)
	T1 := polynomial.NewPolyOverFieldMonomial("y", one, 4).
		Add(polynomial.NewPolyOverFieldMonomial("y", coeffY2, 2)).
		Add(polynomial.NewPolyOverFieldConst(constTerm))
	ext1 := NewAlgebraicExtension(T1, "x", "y")
	alg1, ok := DetectFunctionAlgebra(ext1)
	if !ok {
		t.Fatal("expected reducible detection for (y^2-x-1)(y^2-x-2)")
	}
	if len(alg1.Components) != 2 {
		t.Fatalf("expected 2 components for T1, got %d", len(alg1.Components))
	}
	d1 := map[int]int{}
	for _, c := range alg1.Components {
		d1[c.MinimalPoly.Degree()]++
	}
	if d1[2] != 2 {
		t.Fatalf("expected two quadratic components for T1, got degrees=%v", d1)
	}

	// (y-(x+1))(y^2+1) = y^3 -(x+1)y^2 + y -(x+1)
	coeffY2b := xRF.Add(one).Neg()
	constTermB := xRF.Add(one).Neg()
	T2 := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", coeffY2b, 2)).
		Add(polynomial.NewPolyOverFieldMonomial("y", one, 1)).
		Add(polynomial.NewPolyOverFieldConst(constTermB))
	ext2 := NewAlgebraicExtension(T2, "x", "y")
	alg2, ok := DetectFunctionAlgebra(ext2)
	if !ok {
		t.Fatal("expected reducible detection for (y-(x+1))(y^2+1)")
	}
	if len(alg2.Components) != 2 {
		t.Fatalf("expected 2 components for T2, got %d", len(alg2.Components))
	}
	d2 := map[int]int{}
	for _, c := range alg2.Components {
		d2[c.MinimalPoly.Degree()]++
	}
	if d2[1] != 1 || d2[2] != 1 {
		t.Fatalf("expected degree split 1+2 for T2, got degrees=%v", d2)
	}
}

// TestFormalDerivativePolyOverField tests the formal derivative computation.
func TestFormalDerivativePolyOverField(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	three := polynomial.NewRationalConst(big.NewRat(3, 1))

	// T = y³ + 2y + 3
	y3 := polynomial.NewPolyOverFieldMonomial("y", one, 3)
	y1 := polynomial.NewPolyOverFieldMonomial("y", two, 1)
	c := polynomial.NewPolyOverFieldConst(three)
	T := y3.Add(y1).Add(c)

	// T' = 3y² + 2
	Tp := formalDerivativePolyOverField(T)

	if Tp.Degree() != 2 {
		t.Fatalf("expected derivative degree 2, got %d", Tp.Degree())
	}

	// Leading coefficient should be 3.
	lc := Tp.LeadingCoeff()
	if lc == nil {
		t.Fatal("expected non-nil leading coefficient")
	}

	if !lc.IsConstant() {
		t.Errorf("expected constant leading coefficient, got %v", lc)
	} else {
		expected := big.NewRat(3, 1)
		lcRat := lc.Num.Const
		if lcRat == nil || lcRat.Cmp(expected) != 0 {
			t.Errorf("expected leading coefficient 3, got %v", lcRat)
		}
	}
}

// TestIndicatorFunctionProperties verifies the idempotent and partition
// properties of indicator functions: eᵢ² = eᵢ and Σeᵢ = 1 (mod T).
func TestIndicatorFunctionProperties(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	// T = y(y-1) = y² - y
	y2 := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	y1 := polynomial.NewPolyOverFieldMonomial("y", negOne, 1)
	T := y2.Add(y1)

	ext := NewAlgebraicExtension(T, "x", "y")

	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok {
		t.Fatal("expected reducible polynomial")
	}

	// The indicators live in the extension created internally by computeIndicatorFunctions.
	// Extract that extension from one of the indicators.
	algebraExt := algebra.Indicators[0].Extension

	// Check Σeᵢ = 1 (mod T).
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), algebraExt)
	for _, ei := range algebra.Indicators {
		sum = sum.Add(ei)
	}
	onePoly := polynomial.NewPolyOverFieldConst(one)
	diff := sum.Rep.Sub(onePoly)
	if diff != nil && !diff.IsZero() {
		// Reduce mod T
		_, rem, err := polynomial.PolyDivide(diff, T)
		if err != nil {
			t.Fatalf("PolyDivide error: %v", err)
		}
		if rem != nil && !rem.IsZero() {
			t.Errorf("Σeᵢ ≠ 1 (mod T): remainder = %v", rem)
		}
	}

	// Check eᵢ² = eᵢ (mod T) for each indicator.
	for i, ei := range algebra.Indicators {
		sq := ei.Mul(ei)
		diff := sq.Rep.Sub(ei.Rep)
		if diff != nil && !diff.IsZero() {
			_, rem, err := polynomial.PolyDivide(diff, T)
			if err != nil {
				t.Fatalf("PolyDivide error for indicator %d: %v", i, err)
			}
			if rem != nil && !rem.IsZero() {
				t.Errorf("e_%d² ≠ e_%d (mod T): remainder = %v", i, i, rem)
			}
		}
	}
}

// TestProjectToComponent tests projection from full algebra to component.
func TestProjectToComponent(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	// T = y(y-1) = y² - y
	y2 := polynomial.NewPolyOverFieldMonomial("y", one, 2)
	y1 := polynomial.NewPolyOverFieldMonomial("y", negOne, 1)
	T := y2.Add(y1)

	ext := NewAlgebraicExtension(T, "x", "y")

	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok {
		t.Fatal("expected reducible polynomial")
	}

	// f = y in the full algebra.
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldVar("y"), ext)

	// On component 0 (y = 0): f mod y = 0.
	// On component 1 (y - 1 = 0): f mod (y-1) = 1.
	for i, comp := range algebra.Components {
		fi := ProjectToComponent(f, comp)
		// Reduce fi.Rep mod Tᵢ
		_, rem, err := polynomial.PolyDivide(fi.Rep, comp.MinimalPoly)
		if err != nil {
			t.Fatalf("component %d: division error: %v", i, err)
		}
		t.Logf("Component %d (deg %d): y → %v", i, comp.MinimalPoly.Degree(), rem)
	}
}

func TestComputeFunctionAlgebraIntegralBasis_ReducibleExample(t *testing.T) {
	// T(x,y) = (y² - x)(y³ - x) = y⁵ - x*y³ - x*y² + x²
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("x"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	negX := xRF.Neg()
	xSq := xRF.Mul(xRF)
	T := polynomial.NewPolyOverFieldMonomial("y", one, 5).
		Add(polynomial.NewPolyOverFieldMonomial("y", negX, 3)).
		Add(polynomial.NewPolyOverFieldMonomial("y", negX, 2)).
		Add(polynomial.NewPolyOverFieldConst(xSq))

	ext := NewAlgebraicExtension(T, "x", "y")
	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok {
		t.Fatal("expected reducible function algebra")
	}

	fab, err := ComputeFunctionAlgebraIntegralBasis(algebra)
	if err != nil {
		t.Fatalf("ComputeFunctionAlgebraIntegralBasis failed: %v", err)
	}
	if fab == nil {
		t.Fatal("expected non-nil function algebra basis")
	}
	if len(fab.ComponentBases) != len(algebra.Components) {
		t.Fatalf("component basis count mismatch: got %d want %d", len(fab.ComponentBases), len(algebra.Components))
	}

	totalDegree := 0
	for i, cb := range fab.ComponentBases {
		if cb == nil {
			t.Fatalf("component basis %d is nil", i)
		}
		totalDegree += cb.Degree
	}
	if len(fab.Elements) != totalDegree {
		t.Fatalf("global basis size mismatch: got %d want %d", len(fab.Elements), totalDegree)
	}

	// Check CRT support property: basis elements from component i vanish mod T_j, j != i.
	idx := 0
	for i, cb := range fab.ComponentBases {
		for range cb.Elements {
			if idx >= len(fab.Elements) {
				t.Fatalf("index overflow while checking support")
			}
			elem := fab.Elements[idx]
			for j, Tj := range algebra.ComponentPolys {
				_, rem, err := polynomial.PolyDivide(elem.Rep, Tj)
				if err != nil {
					t.Fatalf("PolyDivide for component %d mod T_%d failed: %v", i, j, err)
				}
				if j != i && rem != nil && !rem.IsZero() {
					t.Fatalf("basis element %d from component %d should vanish mod component %d; remainder=%v", idx, i, j, rem)
				}
			}
			idx++
		}
	}
}

func TestIntegrateOnFunctionAlgebra_UsesComputedIntegralBases(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	// T = y(y-1) = y^2 - y (two linear components).
	T := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", negOne, 1))
	ext := NewAlgebraicExtension(T, "x", "y")
	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok {
		t.Fatal("expected reducible function algebra for y(y-1)")
	}

	// Use a trivial integrand so this test focuses on the function-algebra
	// decomposition and basis wiring, not unrelated higher-level RDE behavior.
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	res, err := IntegrateOnFunctionAlgebra(f, algebra, D, field)
	if err != nil {
		t.Fatalf("IntegrateOnFunctionAlgebra failed: %v", err)
	}
	if res == nil {
		t.Fatal("expected non-nil result")
	}
	if !res.IsElementary {
		t.Fatalf("expected elementary result, got non-elementary")
	}
	if algebra.ComponentBases == nil || len(algebra.ComponentBases) != len(algebra.Components) {
		t.Fatalf("expected component bases to be populated by integration path")
	}
}

func TestIntegrateOnFunctionAlgebra_RejectsUndefinedComponent(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	// T = y(y-1): component y=0 makes 1/y undefined.
	T := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", negOne, 1))
	ext := NewAlgebraicExtension(T, "x", "y")
	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok || len(algebra.Components) != 2 {
		t.Fatal("expected reducible function algebra for y(y-1)")
	}

	den := polynomial.NewPolyVar("y")
	fRF := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den)
	fRep := polynomial.NewPolyOverFieldConst(fRF)
	f := NewAlgebraicFunction(fRep, ext)

	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	_, err := IntegrateOnFunctionAlgebra(f, algebra, D, field)
	if err == nil {
		t.Fatal("expected undefined-component error for 1/y on y(y-1)=0")
	}
	var undefErr *FunctionAlgebraUndefinedComponentError
	if !errors.As(err, &undefErr) {
		t.Fatalf("expected FunctionAlgebraUndefinedComponentError, got %T: %v", err, err)
	}
}

func TestComputeFunctionAlgebraIntegralBasis_ReductionMetadata(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	negOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	// T = y(y-1) = y^2 - y.
	T := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", negOne, 1))
	ext := NewAlgebraicExtension(T, "x", "y")
	algebra, ok := DetectFunctionAlgebra(ext)
	if !ok {
		t.Fatal("expected reducible function algebra for y(y-1)")
	}

	fab, err := ComputeFunctionAlgebraIntegralBasis(algebra)
	if err != nil {
		t.Fatalf("ComputeFunctionAlgebraIntegralBasis failed: %v", err)
	}
	if fab == nil {
		t.Fatal("expected non-nil function algebra basis")
	}
	n := len(fab.Elements)
	if n == 0 {
		t.Fatal("expected non-empty basis")
	}
	if len(fab.FiniteRowTransform) != n || len(fab.ReducedChangeMatrix) != n {
		t.Fatalf("expected %dx%d reduction matrices, got row=%d reduced=%d", n, n, len(fab.FiniteRowTransform), len(fab.ReducedChangeMatrix))
	}
	for i := 0; i < n; i++ {
		if len(fab.FiniteRowTransform[i]) != n {
			t.Fatalf("expected row transform row %d width %d, got %d", i, n, len(fab.FiniteRowTransform[i]))
		}
		if len(fab.ReducedChangeMatrix[i]) != n {
			t.Fatalf("expected reduced matrix row %d width %d, got %d", i, n, len(fab.ReducedChangeMatrix[i]))
		}
	}
	if len(fab.DiagonalPowers) != n {
		t.Fatalf("expected %d diagonal powers, got %d", n, len(fab.DiagonalPowers))
	}
}

func TestMonomialPowerInBaseVar(t *testing.T) {
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	if d, ok := monomialPowerInBaseVar(x3, "x"); !ok || d != 3 {
		t.Fatalf("expected x^3 -> (3,true), got (%d,%v)", d, ok)
	}
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1)))
	if d, ok := monomialPowerInBaseVar(one, "x"); !ok || d != 0 {
		t.Fatalf("expected 1 -> (0,true), got (%d,%v)", d, ok)
	}
	xPlusOne := x.Add(one)
	if _, ok := monomialPowerInBaseVar(xPlusOne, "x"); ok {
		t.Fatalf("expected x+1 to be non-monomial")
	}
}
