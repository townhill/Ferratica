package polynomial

// Tests for Ferratica-81g2 stage 1 (open_cad.go): an OPEN cylindrical algebraic
// decomposition over Q. See open_cad.go's header for the math and sources (Collins 1975 LNCS 33;
// McCallum-Parusinski-Paunescu JSC 2019).

import (
	"fmt"
	"math/big"
	"testing"
)

// mvI builds a constant PolyMV from a small integer, for concise test fixtures.
func mvI(n int64) *PolyMV {
	return NewPolyConst(big.NewRat(n, 1))
}

// evalPolyMVSignAt substitutes `point` (one rational per variable, in `vars` order) into p and
// returns the sign of the resulting number. It fails the test if the substitution leaves a
// denominator or any variable unevaluated -- both would indicate a test-fixture bug, not
// something openCAD itself is responsible for.
func evalPolyMVSignAt(t *testing.T, p *PolyMV, vars []string, point []*big.Rat) int {
	t.Helper()
	if len(vars) != len(point) {
		t.Fatalf("evalPolyMVSignAt: vars/point length mismatch (%d vs %d)", len(vars), len(point))
	}
	subs := make(map[string]*RationalFunc, len(vars))
	for i, v := range vars {
		subs[v] = NewRationalConst(point[i])
	}
	rf, err := substitutePolyMV(p, subs)
	if err != nil {
		t.Fatalf("substitutePolyMV(%s) failed: %v", p.String(), err)
	}
	if rf.Den == nil || !rf.Den.IsOne() {
		t.Fatalf("evalPolyMVSignAt: unexpected denominator evaluating %s at %v", p.String(), point)
	}
	if !rf.Num.IsZero() && !rf.Num.IsConstant() {
		t.Fatalf("evalPolyMVSignAt: result not fully evaluated: %s (point=%v)", rf.Num.String(), point)
	}
	return rf.Num.Sign()
}

// signVectors evaluates each of `polys` at every cell's sample point, ALSO checking
// sign-invariance along the gap (gapLo, gapHi and the sample must all agree in sign, and none
// may be zero -- exactly the openCADCell contract). It returns the deduplicated SET of sign
// vectors (keyed by their string form) together with the per-cell list in cell order, so callers
// can either inspect which combinations occur or count how many cells have a given sign.
func signVectors(t *testing.T, cells []openCADCell, polys []*PolyMV, vars []string) (set map[string][]int, perCell [][]int) {
	t.Helper()
	set = make(map[string][]int, len(cells))
	perCell = make([][]int, len(cells))
	for ci, c := range cells {
		if len(c.sample) == 0 {
			t.Fatalf("cell %d has an empty sample", ci)
		}
		loPoint := make([]*big.Rat, len(c.sample))
		hiPoint := make([]*big.Rat, len(c.sample))
		copy(loPoint, c.sample)
		copy(hiPoint, c.sample)
		loPoint[len(loPoint)-1] = c.gapLo
		hiPoint[len(hiPoint)-1] = c.gapHi

		vec := make([]int, len(polys))
		for pi, p := range polys {
			sSample := evalPolyMVSignAt(t, p, vars, c.sample)
			sLo := evalPolyMVSignAt(t, p, vars, loPoint)
			sHi := evalPolyMVSignAt(t, p, vars, hiPoint)
			if sSample == 0 || sLo == 0 || sHi == 0 {
				t.Fatalf("cell %d poly %d (%s): sign is zero somewhere in the cell (sample=%d lo=%d hi=%d)",
					ci, pi, p.String(), sSample, sLo, sHi)
			}
			if sSample != sLo || sSample != sHi {
				t.Fatalf("cell %d poly %d (%s): sign not invariant along the gap (sample=%d lo=%d hi=%d)",
					ci, pi, p.String(), sSample, sLo, sHi)
			}
			vec[pi] = sSample
		}
		perCell[ci] = vec
		set[fmt.Sprint(vec)] = vec
	}
	return set, perCell
}

func requireOpenCADOK(t *testing.T, polys []*PolyMV, vars []string, lim openCADLimits) []openCADCell {
	t.Helper()
	cells, ok := openCAD(polys, vars, lim)
	if !ok {
		t.Fatalf("openCAD returned ok=false for polys=%v vars=%v", polys, vars)
	}
	return cells
}

// --- Table case 1: {x^2-2, x-1} over x. Expect 4 cells, 4 distinct sign vectors. ---
func TestOpenCADUnivariateTwoInputs(t *testing.T) {
	x := NewPolyVar("x")
	p1 := x.Mul(x).Sub(mvI(2)) // x^2 - 2
	p2 := x.Sub(mvI(1))        // x - 1
	vars := []string{"x"}
	cells := requireOpenCADOK(t, []*PolyMV{p1, p2}, vars, defaultOpenCADLimits)
	if len(cells) != 4 {
		t.Fatalf("expected 4 cells, got %d: %+v", len(cells), cells)
	}
	set, _ := signVectors(t, cells, []*PolyMV{p1, p2}, vars)
	if len(set) != 4 {
		t.Fatalf("expected 4 distinct sign vectors, got %d: %v", len(set), set)
	}
}

// --- Table case 2: {x^2+y^2-1} over x<y. Expect exactly 5 cells, exactly 1 with f<0. ---
func TestOpenCADUnitCircle(t *testing.T) {
	x, y := NewPolyVar("x"), NewPolyVar("y")
	f := x.Mul(x).Add(y.Mul(y)).Sub(mvI(1)) // x^2+y^2-1
	vars := []string{"x", "y"}
	cells := requireOpenCADOK(t, []*PolyMV{f}, vars, defaultOpenCADLimits)
	if len(cells) != 5 {
		t.Fatalf("expected exactly 5 cells, got %d: %+v", len(cells), cells)
	}
	_, perCell := signVectors(t, cells, []*PolyMV{f}, vars)
	negCount := 0
	for _, vec := range perCell {
		if vec[0] < 0 {
			negCount++
		}
	}
	if negCount != 1 {
		t.Fatalf("expected exactly 1 cell with f<0, got %d (perCell=%v)", negCount, perCell)
	}
}

// --- Table case 3: {x*y} over x<y (content x in y). Expect 4 cells, all 4 sign vectors of
// (x,y): this pins the MPP content fix (without it, only 2 cells would be produced, because the
// content x never enters the projection set and the x=0 branch cut is silently lost). ---
func TestOpenCADContentPinsMPPFix(t *testing.T) {
	x, y := NewPolyVar("x"), NewPolyVar("y")
	xy := x.Mul(y)
	vars := []string{"x", "y"}
	cells := requireOpenCADOK(t, []*PolyMV{xy}, vars, defaultOpenCADLimits)
	if len(cells) != 4 {
		t.Fatalf("expected 4 cells (content fix), got %d: %+v", len(cells), cells)
	}
	set, _ := signVectors(t, cells, []*PolyMV{x, y}, vars)
	if len(set) != 4 {
		t.Fatalf("expected all 4 sign vectors of (x,y), got %d: %v", len(set), set)
	}
	for _, want := range [][2]int{{-1, -1}, {-1, 1}, {1, -1}, {1, 1}} {
		key := fmt.Sprint([]int{want[0], want[1]})
		if _, ok := set[key]; !ok {
			t.Errorf("missing sign vector %v among %v", want, set)
		}
	}
}

// --- Table case 4: {2*u*v} over u<v (Im of (u+iv)^2), same content shape as case 3. Expect 4
// cells. ---
func TestOpenCADImaginaryPartContent(t *testing.T) {
	u, v := NewPolyVar("u"), NewPolyVar("v")
	im := mvI(2).Mul(u).Mul(v)
	vars := []string{"u", "v"}
	cells := requireOpenCADOK(t, []*PolyMV{im}, vars, defaultOpenCADLimits)
	if len(cells) != 4 {
		t.Fatalf("expected 4 cells, got %d: %+v", len(cells), cells)
	}
	set, _ := signVectors(t, cells, []*PolyMV{u, v}, vars)
	if len(set) != 4 {
		t.Fatalf("expected all 4 sign vectors of (u,v), got %d: %v", len(set), set)
	}
}

// --- Table case 5: two overlapping unit circles centred at (0,0) and (1,0), x<y. Expect all 4
// sign vectors {(-,-),(-,+),(+,-),(+,+)}. ---
func TestOpenCADOverlappingCircles(t *testing.T) {
	x, y := NewPolyVar("x"), NewPolyVar("y")
	f1 := x.Mul(x).Add(y.Mul(y)).Sub(mvI(1))                         // x^2+y^2-1
	f2 := x.Sub(mvI(1)).Mul(x.Sub(mvI(1))).Add(y.Mul(y)).Sub(mvI(1)) // (x-1)^2+y^2-1
	vars := []string{"x", "y"}
	cells := requireOpenCADOK(t, []*PolyMV{f1, f2}, vars, defaultOpenCADLimits)
	set, _ := signVectors(t, cells, []*PolyMV{f1, f2}, vars)
	want := map[string]bool{
		fmt.Sprint([]int{-1, -1}): true,
		fmt.Sprint([]int{-1, 1}):  true,
		fmt.Sprint([]int{1, -1}):  true,
		fmt.Sprint([]int{1, 1}):   true,
	}
	if len(set) != len(want) {
		t.Fatalf("expected sign vector set %v, got %v (cells=%d)", want, set, len(cells))
	}
	for k := range want {
		if _, ok := set[k]; !ok {
			t.Errorf("missing sign vector %s among %v", k, set)
		}
	}
}

// --- Table case 6: two TANGENT unit circles centred at (0,0) and (2,0), x<y. Expect exactly
// {(-,+),(+,-),(+,+)}: "inside both" is impossible since the circles only touch. ---
func TestOpenCADTangentCircles(t *testing.T) {
	x, y := NewPolyVar("x"), NewPolyVar("y")
	f1 := x.Mul(x).Add(y.Mul(y)).Sub(mvI(1))                         // x^2+y^2-1
	f2 := x.Sub(mvI(2)).Mul(x.Sub(mvI(2))).Add(y.Mul(y)).Sub(mvI(1)) // (x-2)^2+y^2-1
	vars := []string{"x", "y"}
	cells := requireOpenCADOK(t, []*PolyMV{f1, f2}, vars, defaultOpenCADLimits)
	set, _ := signVectors(t, cells, []*PolyMV{f1, f2}, vars)
	want := map[string]bool{
		fmt.Sprint([]int{-1, 1}): true,
		fmt.Sprint([]int{1, -1}): true,
		fmt.Sprint([]int{1, 1}):  true,
	}
	if len(set) != len(want) {
		t.Fatalf("expected sign vector set %v, got %v (cells=%d)", want, set, len(cells))
	}
	for k := range want {
		if _, ok := set[k]; !ok {
			t.Errorf("missing sign vector %s among %v", k, set)
		}
	}
	if _, bad := set[fmt.Sprint([]int{-1, -1})]; bad {
		t.Errorf("'inside both' (-,-) should be impossible for tangent circles, but occurred")
	}
}

// --- Table case 7: {x^2+y^2+z^2-1, z} over x<y<z. Expect all 4 sign vectors. ---
func TestOpenCADSphereAndZ(t *testing.T) {
	x, y, z := NewPolyVar("x"), NewPolyVar("y"), NewPolyVar("z")
	f := x.Mul(x).Add(y.Mul(y)).Add(z.Mul(z)).Sub(mvI(1))
	vars := []string{"x", "y", "z"}
	cells := requireOpenCADOK(t, []*PolyMV{f, z}, vars, defaultOpenCADLimits)
	set, _ := signVectors(t, cells, []*PolyMV{f, z}, vars)
	if len(set) != 4 {
		t.Fatalf("expected all 4 sign vectors, got %d: %v (cells=%d)", len(set), set, len(cells))
	}
}

// --- Table case 8: {y-x^2, y-1} over x<y. Expect all 4 sign vectors. ---
func TestOpenCADParabolaAndLine(t *testing.T) {
	x, y := NewPolyVar("x"), NewPolyVar("y")
	f := y.Sub(x.Mul(x)) // y - x^2
	g := y.Sub(mvI(1))   // y - 1
	vars := []string{"x", "y"}
	cells := requireOpenCADOK(t, []*PolyMV{f, g}, vars, defaultOpenCADLimits)
	set, _ := signVectors(t, cells, []*PolyMV{f, g}, vars)
	if len(set) != 4 {
		t.Fatalf("expected all 4 sign vectors, got %d: %v (cells=%d)", len(set), set, len(cells))
	}
}

// --- Table case 9: {x^2+y^2+1} over x<y. Expect 1 cell (never zero). ---
func TestOpenCADAlwaysPositive(t *testing.T) {
	x, y := NewPolyVar("x"), NewPolyVar("y")
	f := x.Mul(x).Add(y.Mul(y)).Add(mvI(1))
	vars := []string{"x", "y"}
	cells := requireOpenCADOK(t, []*PolyMV{f}, vars, defaultOpenCADLimits)
	if len(cells) != 1 {
		t.Fatalf("expected 1 cell, got %d: %+v", len(cells), cells)
	}
	set, _ := signVectors(t, cells, []*PolyMV{f}, vars)
	if len(set) != 1 {
		t.Fatalf("expected 1 sign vector, got %v", set)
	}
	for _, vec := range set {
		if vec[0] <= 0 {
			t.Fatalf("expected f>0 everywhere, got sign %d", vec[0])
		}
	}
}

// --- Guardrail: maxCells = 3 on the unit circle (which needs 5 cells) returns ok=false. ---
func TestOpenCADMaxCellsGuardrail(t *testing.T) {
	x, y := NewPolyVar("x"), NewPolyVar("y")
	f := x.Mul(x).Add(y.Mul(y)).Sub(mvI(1))
	vars := []string{"x", "y"}
	lim := defaultOpenCADLimits
	lim.maxCells = 3
	if _, ok := openCAD([]*PolyMV{f}, vars, lim); ok {
		t.Fatalf("expected ok=false with maxCells=3 on the unit circle (needs 5 cells)")
	}
}

// --- Validation hook: resultantInVar against hand-computed values. ---
func TestOpenCADResultantInVarHandComputed(t *testing.T) {
	assertResultantUpToSign := func(t *testing.T, name string, got, want *PolyMV) {
		t.Helper()
		if got == nil {
			t.Fatalf("%s: resultantInVar returned nil", name)
		}
		diff := got.Sub(want)
		sum := got.Add(want)
		if !diff.IsZero() && !sum.IsZero() {
			t.Fatalf("%s: got %s, want +-%s", name, got.String(), want.String())
		}
	}

	t.Run("res_y(y^2-x, y-1) = 1-x", func(t *testing.T) {
		x, y := NewPolyVar("x"), NewPolyVar("y")
		A := y.Mul(y).Sub(x) // y^2 - x
		B := y.Sub(mvI(1))   // y - 1
		got, ok := resultantInVar(A, B, "y")
		if !ok {
			t.Fatalf("resultantInVar returned ok=false")
		}
		want := mvI(1).Sub(x) // 1 - x
		assertResultantUpToSign(t, "res_y(y^2-x,y-1)", got, want)
	})

	t.Run("res_y(x*y^2+1, y+x) = x^3+1", func(t *testing.T) {
		x, y := NewPolyVar("x"), NewPolyVar("y")
		A := x.Mul(y).Mul(y).Add(mvI(1)) // x*y^2 + 1
		B := y.Add(x)                    // y + x
		got, ok := resultantInVar(A, B, "y")
		if !ok {
			t.Fatalf("resultantInVar returned ok=false")
		}
		want := mvPow(x, 3).Add(mvI(1)) // x^3 + 1
		assertResultantUpToSign(t, "res_y(x*y^2+1,y+x)", got, want)
	})

	// Guard the "PolyMV main var is not baseVar" trap: PolyMV canonicalises its own main
	// variable to the LEXICOGRAPHICALLY SMALLEST variable present, so for A=x+y, B=x-y the
	// canonical PolyMV main var is "x" (not "y"). ResultantPolyMV would resultant in x;
	// resultantInVar(A,B,"y") must still correctly resultant w.r.t. y, treating x as a
	// parameter: Res_y(x+y, x-y) = (x-y)|_{y=-x} = x-(-x) = 2x.
	t.Run("resultant in the NON-main variable", func(t *testing.T) {
		x, y := NewPolyVar("x"), NewPolyVar("y")
		A := x.Add(y) // x + y
		B := x.Sub(y) // x - y
		if A.Var != "x" {
			t.Fatalf("test fixture assumption broken: PolyMV canonical main var of x+y is %q, want \"x\"", A.Var)
		}
		got, ok := resultantInVar(A, B, "y")
		if !ok {
			t.Fatalf("resultantInVar returned ok=false")
		}
		want := mvI(2).Mul(x) // 2x
		assertResultantUpToSign(t, "res_y(x+y,x-y)", got, want)
	})
}
