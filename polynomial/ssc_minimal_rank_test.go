package polynomial

import (
	"math/big"
	"testing"
)

// Tests for Singer-Saunders-Caviness Proposition 5.2, criterion (5.1).
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_14.png (journal p. 979) for the statement,
// _Page_15.png (p. 980) for the proof and the two worked checks, and
// _Page_18.png (p. 983) for the Example 7.1 assertion.

func sscAssertMinimalRank(t *testing.T, src string, want bool) *PurelyExponentialTower {
	t.Helper()
	tower := sscTower(t, src)
	got, err := tower.IsMinimalRank()
	if err != nil {
		t.Fatalf("IsMinimalRank(%q): %v", src, err)
	}
	if got != want {
		v, _ := tower.CheckMinimalRank()
		t.Fatalf("IsMinimalRank(%q) = %v, want %v (violation: %s)", src, got, want, v.String())
	}
	return tower
}

// p. 980: "Using Proposition 5.2, we now can show that C(x, exp x^2, exp x, exp(exp x^2)) is of
// minimal rank over C(x). Here F_0 = C(x) subset F_1 = F_0(exp x, exp x^2) subset
// F_2 = F_1(exp(exp x^2)). We must check if n_0 exp x^2 in F_0 has a nonzero solution n_0 in the
// integers (which it clearly does not)."
func TestMinimalRankPaperExample52IsMinimal(t *testing.T) {
	tower := sscAssertMinimalRank(t, "exp(x^2) + exp(x) + exp(exp(x^2))", true)

	// The level-2 lattice must be trivial: n * u_21 in F_0 forces n = 0.
	basis, gens, err := tower.RelationLatticeAtLevel(2)
	if err != nil {
		t.Fatalf("RelationLatticeAtLevel(2): %v", err)
	}
	if len(gens) != 1 {
		t.Fatalf("m_2 = %d, want 1", len(gens))
	}
	if len(basis) != 0 {
		t.Fatalf("level-2 relation lattice must be trivial, got basis %v", basis)
	}
}

// p. 980: "Similarly we can reaffirm that C(x, exp(x^2), exp(exp x^2), exp(exp x^2 + x)) is not
// of minimal rank. Here F_0 = C(x) subset F_1 = F_0(exp x^2) subset
// F_2 = F_1(exp(exp x^2), exp(x + exp x^2)). Here theta_11 = exp x^2, u_11 = x^2,
// theta_21 = exp(exp x^2), u_21 = exp x^2, theta_22 = exp(x + exp x^2), u_22 = x + exp x^2.
// Note that u_21 - u_22 = -x in F_0."
func TestMinimalRankPaperExample51IsNotMinimal(t *testing.T) {
	tower := sscAssertMinimalRank(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)", false)

	v, err := tower.CheckMinimalRank()
	if err != nil {
		t.Fatalf("CheckMinimalRank: %v", err)
	}
	if v == nil {
		t.Fatal("expected a violation")
	}
	if v.Level != 2 {
		t.Fatalf("violation at level %d, want 2", v.Level)
	}
	if len(v.Generators) != 2 {
		t.Fatalf("m_2 = %d, want 2", len(v.Generators))
	}
	// The lattice is exactly the span of (1, -1): u_21 - u_22 = -x.
	if len(v.LatticeBasis) != 1 {
		t.Fatalf("relation lattice has rank %d, want 1 (basis %v)", len(v.LatticeBasis), v.LatticeBasis)
	}
	n := v.Witness
	if len(n) != 2 {
		t.Fatalf("witness has length %d, want 2", len(n))
	}
	// Up to overall sign the witness must be (1, -1): the two coefficients are nonzero and
	// opposite. The paper's own witness is u_21 - u_22; the negation spans the same lattice.
	if n[0].Sign() == 0 || n[1].Sign() == 0 {
		t.Fatalf("witness %v must have both coefficients nonzero", n)
	}
	if new(big.Int).Add(n[0], n[1]).Sign() != 0 {
		t.Fatalf("witness %v must satisfy n_1 + n_2 = 0 (the relation is u_21 - u_22 in F_0)", n)
	}

	// The combination must be +/- x, an element of F_0 = C(x).
	if !tower.InSubfield(v.Combination, 0) {
		t.Fatalf("combination %s must lie in F_0 = C(x)", v.Combination.String())
	}
	if tower.RankOfElement(v.Combination) != 0 {
		t.Fatalf("combination %s must have rank 0", v.Combination.String())
	}
	x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	negX := rationalZero.Sub(x).Simplify()
	if !v.Combination.Sub(x).Simplify().IsZero() && !v.Combination.Sub(negX).Simplify().IsZero() {
		t.Fatalf("combination = %s, want +x or -x", v.Combination.String())
	}
}

// p. 983: "Example 7.1. Let E = C(x, exp x, exp(-exp(2x)+x)). This is of minimal rank over C(x)."
// The whole section 7 exponent argument rests on that, so it is pinned directly.
func TestMinimalRankPaperExample71(t *testing.T) {
	sscAssertMinimalRank(t, "exp(x) + exp(-exp(2*x)+x)", true)
}

// The Example 1.2 field (p. 969) is likewise of minimal rank, so the section 7 machinery applies
// to it once F* has been formed.
func TestMinimalRankPaperExample12(t *testing.T) {
	sscAssertMinimalRank(t, "exp(x) + exp(-exp(x)+x/2)", true)
}

// A tower with a single level satisfies (5.1) vacuously: the criterion runs over i = 2, ..., r.
func TestMinimalRankSingleLevelIsVacuouslyMinimal(t *testing.T) {
	for _, src := range []string{
		"exp(x)",
		"exp(x) + exp(x^2) + exp(x^3)",
		"x^2 + 1/x", // no generators at all
	} {
		t.Run(src, func(t *testing.T) {
			sscAssertMinimalRank(t, src, true)
		})
	}
}

// Variations over the general family. The witness must be the real lattice generator, not a
// (1,-1) special case, and denominators in the operands must be cleared exactly.
func TestMinimalRankFamilyVariations(t *testing.T) {
	cases := []struct {
		name    string
		src     string
		minimal bool
		// level is the level at which (5.1) is expected to fail, and rank is the expected rank
		// of the relation lattice there. Both are ignored when minimal is true.
		level int
		rank  int
	}{
		{
			// u_21 = t1, u_22 = 2*t1 + x: the relation is 2*u_21 - u_22 = -x in F_0, witness (2,-1).
			// A PURE multiple would not survive: exp(2*t1) = t2^2 is algebraically dependent and the
			// field builder refuses it, so the "+x" is what keeps the generators independent while
			// still breaking minimal rank.
			name: "non-unit witness", src: "exp(x^2) + exp(exp(x^2)) + exp(2*exp(x^2)+x)",
			minimal: false, level: 2, rank: 1,
		},
		{
			// u_21 = t1, u_22 = t1/2 + x: the relation is u_21 - 2*u_22 = -2x, witness (1,-2).
			// Exercises denominator clearing: the raw condition is n_1 + n_2/2 = 0.
			name: "half-integer operand", src: "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)/2+x)",
			minimal: false, level: 2, rank: 1,
		},
		{
			// u = t1, t1 + x, t1 + x^3. Only the t1 coefficient must vanish, so the single condition
			// n_1 + n_2 + n_3 = 0 leaves a lattice of rank 2.
			name:    "rank two lattice",
			src:     "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x) + exp(exp(x^2)+x^3)",
			minimal: false, level: 2, rank: 2,
		},
		{
			// u_21 = t1, u_22 = t1 + x^3: differ by an element of F_0, so (1,-1) is a relation.
			name: "shift by a higher base element", src: "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x^3)",
			minimal: false, level: 2, rank: 1,
		},
		{
			// Two independent level-1 generators; u_21 = t1, u_22 = t2 are independent modulo F_0.
			name: "independent operands stay minimal", src: "exp(x) + exp(x^2) + exp(exp(x)) + exp(exp(x^2))",
			minimal: true,
		},
		{
			// u_21 = t1 + t2, u_22 = t1 - t2: independent modulo F_0.
			name: "mixed operands stay minimal", src: "exp(x) + exp(x^2) + exp(exp(x)+exp(x^2)) + exp(exp(x)-exp(x^2))",
			minimal: true,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tower := sscAssertMinimalRank(t, tc.src, tc.minimal)
			if tc.minimal {
				return
			}
			v, err := tower.CheckMinimalRank()
			if err != nil {
				t.Fatalf("CheckMinimalRank: %v", err)
			}
			if v.Level != tc.level {
				t.Fatalf("violation at level %d, want %d", v.Level, tc.level)
			}
			if len(v.LatticeBasis) != tc.rank {
				t.Fatalf("lattice rank %d, want %d (basis %v)", len(v.LatticeBasis), tc.rank, v.LatticeBasis)
			}
			// Every basis vector must genuinely satisfy (5.1).
			for bi, n := range v.LatticeBasis {
				combo, err := tower.combineOperands(v.Generators, n)
				if err != nil {
					t.Fatalf("combineOperands on basis vector %d: %v", bi, err)
				}
				if !tower.InSubfield(combo, v.Level-2) {
					t.Fatalf("basis vector %d = %v gives %s, which is not in F_%d",
						bi, n, combo.String(), v.Level-2)
				}
				allZero := true
				for _, c := range n {
					if c.Sign() != 0 {
						allZero = false
					}
				}
				if allZero {
					t.Fatalf("basis vector %d is zero", bi)
				}
			}
		})
	}
}

// A violation deeper in the tower must be found, and CheckMinimalRank must report the LOWEST
// failing level because that is the one Proposition 5.3's repair loop consumes.
func TestMinimalRankReportsLowestFailingLevel(t *testing.T) {
	// Level 2 is clean (t1 alone), level 3 carries the relation u_31 - u_32 = x.
	src := "exp(x^2) + exp(exp(x^2)) + exp(exp(exp(x^2))) + exp(exp(exp(x^2))+x)"
	tower := sscAssertMinimalRank(t, src, false)
	v, err := tower.CheckMinimalRank()
	if err != nil {
		t.Fatalf("CheckMinimalRank: %v", err)
	}
	if v.Level != 3 {
		t.Fatalf("violation reported at level %d, want 3", v.Level)
	}
	if !tower.InSubfield(v.Combination, 1) {
		t.Fatalf("combination %s must lie in F_1", v.Combination.String())
	}

	// Level 2 on its own must be clean.
	basis, _, err := tower.RelationLatticeAtLevel(2)
	if err != nil {
		t.Fatalf("RelationLatticeAtLevel(2): %v", err)
	}
	if len(basis) != 0 {
		t.Fatalf("level 2 must satisfy (5.1), got basis %v", basis)
	}
}

func TestRelationLatticeAtLevelRejectsOutOfRange(t *testing.T) {
	tower := sscTower(t, "exp(x) + exp(exp(x))")
	for _, i := range []int{-1, 0, 1, 3, 99} {
		if _, _, err := tower.RelationLatticeAtLevel(i); err == nil {
			t.Fatalf("RelationLatticeAtLevel(%d) must fail: valid range is [2, %d]", i, tower.NumLevels())
		}
	}
}

// partialDerivativeRF is the engine behind the membership test, so it is pinned on its own.
func TestPartialDerivativeRF(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	tv := NewRationalFunc(NewPolyVar("t"), polyOne).Simplify()
	one := NewRationalOne()

	// d/dt (t) = 1
	if got := partialDerivativeRF(tv, "t"); !got.Sub(one).Simplify().IsZero() {
		t.Fatalf("d/dt t = %s, want 1", got.String())
	}
	// d/dt (x) = 0
	if got := partialDerivativeRF(x, "t"); !got.IsZero() {
		t.Fatalf("d/dt x = %s, want 0", got.String())
	}
	// d/dt (t^2) = 2t
	tSq := tv.Mul(tv).Simplify()
	want := tv.Mul(NewRationalConst(big.NewRat(2, 1))).Simplify()
	if got := partialDerivativeRF(tSq, "t"); !got.Sub(want).Simplify().IsZero() {
		t.Fatalf("d/dt t^2 = %s, want 2t", got.String())
	}
	// d/dt (x/t) = -x/t^2  (exercises the quotient rule branch)
	xOverT := x.Div(tv).Simplify()
	wantQ := rationalZero.Sub(x.Div(tSq)).Simplify()
	if got := partialDerivativeRF(xOverT, "t"); !got.Sub(wantQ).Simplify().IsZero() {
		t.Fatalf("d/dt (x/t) = %s, want -x/t^2", got.String())
	}
	// d/dt (1/(t+x)) = -1/(t+x)^2
	tPlusX := tv.Add(x).Simplify()
	inv := one.Div(tPlusX).Simplify()
	wantInv := rationalZero.Sub(one.Div(tPlusX.Mul(tPlusX))).Simplify()
	if got := partialDerivativeRF(inv, "t"); !got.Sub(wantInv).Simplify().IsZero() {
		t.Fatalf("d/dt 1/(t+x) = %s, want -1/(t+x)^2", got.String())
	}
	// An element is free of t exactly when its t-partial vanishes.
	if !partialDerivativeRF(x.Mul(x).Add(one), "t").IsZero() {
		t.Fatal("x^2 + 1 must have zero t-partial")
	}
	if partialDerivativeRF(tPlusX, "t").IsZero() {
		t.Fatal("t + x must have nonzero t-partial")
	}
}

func TestCheckMinimalRankNilTower(t *testing.T) {
	var tower *PurelyExponentialTower
	if _, err := tower.CheckMinimalRank(); err == nil {
		t.Fatal("expected an error for a nil tower")
	}
}
