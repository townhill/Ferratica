package algebraic

// Stage B, first half: the direct construction over a NONTRIVIAL coefficient field K.
//
// Over ℚ the curve y³ = 1 − x³ has two places at infinity (residue degrees 1 and 2). Over
// K = ℚ(ω) the degree-2 place SPLITS, because χ = Y³ + 1 has all three roots −1, −ω, −ω² in K.
// So the same divisor div(x+y) is now supported on THREE K-rational places:
//
//	div(x+y) = 2·Q_0 − Q_1 − Q_2,   weighted degree 2·1 − 1·1 − 1·1 = 0.
//
// This is the exact situation GPE6 is in — its common residue field contains ω — so it is the
// right rehearsal before feeding the real D_j in.

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// splitFieldQOmega builds K = ℚ(ω), ω² + ω + 1 = 0.
func splitFieldQOmega(t *testing.T) *polynomial.SplitField {
	t.Helper()
	f := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	sf, ok, err := polynomial.BuildSplitField(f, "z", 64)
	if err != nil || !ok || sf == nil {
		t.Fatalf("BuildSplitField(z^2+z+1): ok=%v err=%v", ok, err)
	}
	return sf
}

func TestGPE6Path_InfiniteBranchesSplitOverK(t *testing.T) {
	ext := cubicFermatExt(t)
	sf := splitFieldQOmega(t)
	brs, ok := liftInfiniteBranchesOverK(ext, sf, 12)
	if !ok {
		t.Fatal("liftInfiniteBranchesOverK declined over ℚ(ω)")
	}
	if len(brs) != 3 {
		t.Fatalf("got %d infinite places over ℚ(ω), want 3 (the degree-2 place splits)", len(brs))
	}
	// v(x) = v(y) = −1 at each.
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), one)), ext)
	for i, b := range brs {
		v, ok := b.valuation(xF, ext.BaseVar, 12)
		if !ok || v != -1 {
			t.Errorf("place %d: v(x) = %d (ok=%v), want -1", i, v, ok)
		}
	}
	// div(x+y): 2 at exactly one place, −1 at the other two; weighted degree 0.
	sum := algFuncXPlusY(ext)
	total, twos := 0, 0
	for i, b := range brs {
		v, ok := b.valuation(sum, ext.BaseVar, 12)
		if !ok {
			t.Fatalf("place %d: valuation failed", i)
		}
		t.Logf("place %d: v(x+y) = %d", i, v)
		total += v
		if v == 2 {
			twos++
		}
	}
	if twos != 1 {
		t.Errorf("expected exactly one place with v(x+y)=2, got %d", twos)
	}
	if total != 0 {
		t.Errorf("Σ v_P(x+y) = %d, want 0 (all places are K-rational)", total)
	}
}

func TestGPE6Path_FiniteBranchOverK(t *testing.T) {
	ext := cubicFermatExt(t)
	sf := splitFieldQOmega(t)
	K := splitFieldAdapter{sf: sf}

	// The K-rational point (0, 1): y³ = 1 − 0 = 1.
	rho := K.Zero()
	r := K.One()
	br, ok := liftFiniteBranchOverK(ext, K, rho, r, 12)
	if !ok {
		t.Fatal("liftFiniteBranchOverK at (0,1) declined")
	}
	g := algFuncYMinusOne(ext)
	v, ok := br.valuation(g, ext.BaseVar, 12)
	if !ok {
		t.Fatal("valuation failed")
	}
	if v != 3 {
		t.Errorf("v_{(0,1)}(y-1) = %d, want 3", v)
	}
	// A point on a different branch above x = 0: y = ω, where y − 1 is a unit.
	omega := sf.Roots[0]
	brOmega, ok := liftFiniteBranchOverK(ext, K, rho, omega, 12)
	if !ok {
		t.Fatal("liftFiniteBranchOverK at (0,ω) declined")
	}
	v, ok = brOmega.valuation(g, ext.BaseVar, 12)
	if !ok || v != 0 {
		t.Errorf("v_{(0,ω)}(y-1) = %d (ok=%v), want 0", v, ok)
	}
}

// TestGPE6Path_MixedDivisorOverK is the full Stage B path on a known generator, over K:
// div(y−1) = 3·(0,1) − Q_0 − Q_1 − Q_2 with every place K-rational.
func TestGPE6Path_MixedDivisorOverK(t *testing.T) {
	ext := cubicFermatExt(t)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	sf := splitFieldQOmega(t)
	K := splitFieldAdapter{sf: sf}
	const terms = 20

	infBrs, ok := liftInfiniteBranchesOverK(ext, sf, terms)
	if !ok {
		t.Fatal("infinite branches over K declined")
	}
	finBr, ok := liftFiniteBranchOverK(ext, K, K.Zero(), K.One(), terms)
	if !ok {
		t.Fatal("finite branch over K declined")
	}
	finBr.Label = "fin(0,1)"

	D := []gpe6DivisorTerm{{Branch: finBr, Mult: 3}}
	for _, b := range infBrs {
		D = append(D, gpe6DivisorTerm{Branch: b, Mult: -1})
	}

	workspace := &gpe6GeneratorWorkspace{}
	var warmup gpe6GeneratorReport
	_, _, _ = directGeneratorOverKWithWorkspace(
		ext, basis, K, D, nil, 1, terms, &warmup, workspace)
	misses := workspace.baseExpansionMisses
	if misses == 0 {
		t.Fatal("nested degree warmup did not populate exact candidate expansions")
	}
	hits := workspace.baseExpansionHits

	var rep gpe6GeneratorReport
	start := time.Now()
	cols, vec, ok := directGeneratorOverKWithWorkspace(
		ext, basis, K, D, nil, 3, terms, &rep, workspace)
	rep.Elapsed = time.Since(start)
	if !ok {
		t.Fatalf("directGeneratorOverK declined: %s", rep)
	}
	if workspace.baseExpansionMisses != misses {
		t.Fatalf("nested degree retry recomputed base expansions: misses %d -> %d",
			misses, workspace.baseExpansionMisses)
	}
	if workspace.baseExpansionHits <= hits {
		t.Fatal("nested degree retry did not reuse request-local candidate expansions")
	}
	t.Logf("report: %s", rep)
	if rep.Nullity != 1 {
		t.Fatalf("nullity = %d, want 1", rep.Nullity)
	}
	if rep.FinPlaces != 1 || rep.InfPlaces != 3 {
		t.Errorf("places: fin=%d inf=%d, want 1 and 3", rep.FinPlaces, rep.InfPlaces)
	}

	// Part 14C: reconstruct f from the K-nullspace via the STRUCTURAL column mapping and prove
	// f/(y−1) ∈ K*.
	f, ok := reconstructKFunc(K, ext, basis, cols, vec, nil)
	if !ok {
		t.Fatal("reconstructKFunc failed")
	}
	f, ok = normalizeByKStar(f)
	if !ok {
		t.Fatal("normalizeByKStar failed")
	}
	t.Logf("reconstructed f = %s", renderKFunc(f, sf))

	// div(f) = D exactly, at every place.
	for _, term := range D {
		v, ok := term.Branch.valuationKFunc(f, terms)
		if !ok {
			t.Fatalf("%s: valuation failed", term.Branch.describe())
		}
		if v != term.Mult {
			t.Errorf("%s: v(f) = %d, want %d", term.Branch.describe(), v, term.Mult)
		}
	}
	// Normalized, the generator should be exactly y − 1.
	if got := renderKFunc(f, sf); got != "(-1) + (1)*y" && got != "(1)*y + (-1)" {
		t.Logf("normalized form: %s", got)
	}
	nonzero := 0
	for r := range f.N {
		for k := range f.N[r] {
			if !K.IsZero(f.N[r][k]) {
				nonzero++
			}
		}
	}
	if nonzero != 2 {
		t.Errorf("reconstructed generator has %d nonzero coefficients; y-1 needs 2", nonzero)
	}
}

// TestKNullspace_RequiresNonRationalCoefficient is Part 0/14A: a system whose unique projective
// nullspace vector CANNOT be written with rational coordinates. If the solve were secretly
// restricted to ℚ this test fails.
func TestKNullspace_RequiresNonRationalCoefficient(t *testing.T) {
	sf := splitFieldQSqrt2(t)
	K := splitFieldAdapter{sf: sf}
	root2 := sf.Roots[0]

	// [1, −√2]·(c0,c1)ᵀ = 0  ⟹  c0 = √2·c1. With c1 = 1 the generator is (√2, 1).
	rows := [][][]*big.Rat{{K.One(), K.Sub(K.Zero(), root2)}}
	null, ok := nullspaceOverField(K, rows, 2)
	if !ok {
		t.Fatal("nullspaceOverField failed")
	}
	if len(null) != 1 {
		t.Fatalf("nullity = %d, want 1", len(null))
	}
	v := null[0]
	// The solution must satisfy the equation exactly...
	lhs, _ := K.Mul(K.One(), v[0])
	rhs, _ := K.Mul(K.Sub(K.Zero(), root2), v[1])
	if !K.IsZero(K.Add(lhs, rhs)) {
		t.Fatal("nullspace vector does not satisfy the system")
	}
	// ...and it cannot be rational: c0/c1 = √2.
	if K.IsZero(v[1]) {
		t.Fatal("degenerate solution")
	}
	inv, ok := K.Inv(v[1])
	if !ok {
		t.Fatal("Inv failed")
	}
	ratio, _ := K.Mul(v[0], inv)
	sq, _ := K.Mul(ratio, ratio)
	if !K.IsZero(K.Sub(sq, K.FromRat(big.NewRat(2, 1)))) {
		t.Fatalf("c0/c1 does not square to 2; the solve is not genuinely over K")
	}
	nonRat := false
	for i := 1; i < len(ratio); i++ {
		if ratio[i].Sign() != 0 {
			nonRat = true
		}
	}
	if !nonRat {
		t.Fatal("the nullspace generator is rational; the solve is restricted to ℚ")
	}
	t.Logf("nullspace generator ratio = %s (non-rational: %v)", renderKElem(ratio, sf), nonRat)
}
