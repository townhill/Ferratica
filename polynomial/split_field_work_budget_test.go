package polynomial

import (
	"math/big"
	"testing"
)

// Regression tests for Ferratica-qb8s: BuildSplitFieldComplete was unbudgeted, so a
// single call could run without end.
//
// WHY THE ASSERTIONS ARE ON WORK, NOT ON TIME. The defect is a runaway, and the obvious test is a
// stopwatch — but a wall-clock budget in a test is exactly what false-fails under the 8-way
// parallel gate, where a legitimately slow case is simply competing for cores. The work
// accounting introduced with the fix is deterministic and load-independent, so every assertion
// below is on accounted work or on the ok/decline flag, never on elapsed time.

// qb8sQuadProduct builds (z^2-c_1)...(z^2-c_n) with the c_i of the requested bit size. This is
// the family the defect was characterised on: the SHAPE, the DEGREE and the tower are identical
// across bit sizes, so any cost difference is pure coefficient swell — the axis every
// pre-existing degree guard is blind to.
func qb8sQuadProduct(bits uint, n int) *PolyOverField {
	bases := []int64{2, 3, 5, 7, 11, 13}
	var f *PolyOverField
	for i := 0; i < n && i < len(bases); i++ {
		c := new(big.Int).Lsh(big.NewInt(bases[i]), bits)
		c.Add(c, big.NewInt(int64(2*i+1)))
		q := NewPolyOverFieldMonomial("z", NewRationalOne(), 2).
			Add(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Neg(new(big.Rat).SetInt(c)))))
		if f == nil {
			f = q
		} else {
			f = f.Mul(q)
		}
	}
	return f
}

// TestSplitFieldWorkIsBoundedByTheBudget is the core regression: with a budget in force, the work
// actually performed stops near it instead of running on to whatever the input happens to demand.
//
// The comparison is against the SAME input run unbudgeted, so the test states the property that
// was missing ("a budget bounds the work") rather than pinning a magic number that would have to
// be re-tuned whenever the arithmetic improves.
func TestSplitFieldWorkIsBoundedByTheBudget(t *testing.T) {
	for _, tc := range []struct {
		name string
		f    *PolyOverField
	}{
		{"5 quadratics, 8-bit constants", qb8sQuadProduct(8, 5)},
		{"5 quadratics, 24-bit constants", qb8sQuadProduct(24, 5)},
		{"5 quadratics, 32-bit constants", qb8sQuadProduct(32, 5)},
		{"6 quadratics, 32-bit constants", qb8sQuadProduct(32, 6)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			unbudgeted := qb8sSpendFor(t, tc.f, 0)
			// A quarter of the spend has to be a usable budget: 0 means "unlimited" to the
			// builder, so a case that barely spends anything cannot demonstrate the property
			// and would fail for the wrong reason.
			if unbudgeted < 8 {
				t.Fatalf("precondition: this input must reach the budgeted path and spend "+
					"measurable work, got %d bits", unbudgeted)
			}

			// A budget of a quarter of the natural spend must actually bite. One norm may be
			// charged as it is crossed — the loop bills, then breaks — so the guarantee is that
			// the run stops EARLY, not that it stops exactly on the line.
			budget := unbudgeted / 4
			spent := qb8sSpendFor(t, tc.f, budget)
			if spent >= unbudgeted {
				t.Fatalf("budget did not bound the work: spent %d with budget %d, "+
					"but the unbudgeted run spent only %d", spent, budget, unbudgeted)
			}
		})
	}
}

// qb8sSpendFor runs BuildSplitFieldComplete under the given work budget (0 = unlimited) and
// returns the work accounted. It restores the package budget before returning.
func qb8sSpendFor(t *testing.T, f *PolyOverField, budget int) int {
	t.Helper()
	saved := splitFieldWorkBudget
	defer func() { splitFieldWorkBudget = saved }()
	splitFieldWorkBudget = budget

	ext := NewNestedAlgebraicExtension()
	ext.AllowShiftedFactorization = true
	ext.WorkBudget = budget
	if _, _, err := buildSplitFieldInto(f, "z", 4096, ext); err != nil {
		t.Fatalf("BuildSplitFieldComplete: %v", err)
	}
	return ext.WorkSpent()
}

// TestSplitFieldWorkBudgetDeclinesCleanly: exhausting the budget must produce the documented
// typed decline — ok=false with NO error and no partial field — exactly like the dimension and
// norm-degree budgets it sits beside. A budget that reported an error, or that returned a field
// built from an abandoned factorization, would be a soundness bug rather than a cost guard.
func TestSplitFieldWorkBudgetDeclinesCleanly(t *testing.T) {
	saved := splitFieldWorkBudget
	defer func() { splitFieldWorkBudget = saved }()

	for _, tc := range []struct {
		name string
		f    *PolyOverField
	}{
		{"4 quadratics, 16-bit constants", qb8sQuadProduct(16, 4)},
		{"5 quadratics, 24-bit constants", qb8sQuadProduct(24, 5)},
		{"6 quadratics, 32-bit constants", qb8sQuadProduct(32, 6)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			splitFieldWorkBudget = 1 // any real work exhausts this
			sf, ok, err := BuildSplitFieldComplete(tc.f, "z", 4096)
			if err != nil {
				t.Fatalf("budget decline must not error: %v", err)
			}
			if ok || sf != nil {
				t.Fatalf("expected a typed ok=false decline under a spent budget, got ok=%v", ok)
			}
		})
	}
}

// TestSplitFieldWorkBudgetNeverChangesAnAnswer is the soundness half. A cost guard is only
// allowed to decide WHETHER an answer is produced, never WHICH one. Every field that builds under
// an ample budget must be identical — dimension, degrees and root set — to the one built with no
// budget at all.
func TestSplitFieldWorkBudgetNeverChangesAnAnswer(t *testing.T) {
	saved := splitFieldWorkBudget
	defer func() { splitFieldWorkBudget = saved }()

	inputs := map[string]*PolyOverField{
		"4 quadratics, 1-bit constants":  qb8sQuadProduct(1, 4),
		"4 quadratics, 16-bit constants": qb8sQuadProduct(16, 4),
		"5 quadratics, 1-bit constants":  qb8sQuadProduct(1, 5),
	}
	for name, f := range inputs {
		t.Run(name, func(t *testing.T) {
			splitFieldWorkBudget = 0 // unlimited
			want, wantOK, err := BuildSplitFieldComplete(f, "z", 4096)
			if err != nil {
				t.Fatalf("unbudgeted build: %v", err)
			}
			if !wantOK {
				t.Skip("input declines even unbudgeted; nothing to compare")
			}

			splitFieldWorkBudget = saved // the shipped budget
			got, gotOK, err := BuildSplitFieldComplete(f, "z", 4096)
			if err != nil {
				t.Fatalf("budgeted build: %v", err)
			}
			if !gotOK || got == nil {
				t.Fatalf("the shipped budget must not decline a field the corpus depends on")
			}
			if got.Dim != want.Dim {
				t.Fatalf("dimension changed under the budget: got %d, want %d", got.Dim, want.Dim)
			}
			if len(got.Roots) != len(want.Roots) {
				t.Fatalf("root count changed under the budget: got %d, want %d",
					len(got.Roots), len(want.Roots))
			}
			for i := range want.Degs {
				if got.Degs[i] != want.Degs[i] {
					t.Fatalf("tower degrees changed under the budget: got %v, want %v",
						got.Degs, want.Degs)
				}
			}
			// The roots themselves, as exact coordinate vectors.
			for i, r := range want.Roots {
				for j := range r {
					if got.Roots[i][j].Cmp(r[j]) != 0 {
						t.Fatalf("root %d changed under the budget", i)
					}
				}
			}
		})
	}
}

// TestSplitFieldWorkBudget_CorpusHeadroom is the calibration guard referenced by
// splitFieldWorkBudget's own comment: the shipped budget is set from measurement, and this pins
// the measurement so it cannot silently drift into the corpus.
//
// It fails in BOTH directions, which is the point. If a future change inflates the work a real
// splitting field needs, the headroom shrinks and this catches it before the budget starts
// declining fields the corpus depends on; if someone lowers the budget toward the observed spend,
// same. The fields below are the ones the corpus actually builds.
func TestSplitFieldWorkBudget_CorpusHeadroom(t *testing.T) {
	// The k6eu cross-generator field: the deepest tower the polynomial corpus builds through
	// the COMPLETE (shifted-norm) path.
	z := NewPolyOverFieldVar("z")
	quartic := z.Mul(z).Mul(z).Mul(z).
		Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-4, 27)), 2)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 8748))))
	corpus := map[string]*PolyOverField{
		"k6eu (z^4-4/27z^2-1/8748)(z^2-3)": quartic.Mul(
			z.Mul(z).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1))))),
		"(z^3-2)(z^2-3)":                 qb8sCubicTimes(2, 3),
		"(z^3-2)(z^2-3)(z^2-5)":          qb8sCubicTimes(2, 3, 5),
		"4 quadratics, 16-bit constants": qb8sQuadProduct(16, 4),
	}

	const wantHeadroom = 8 // the budget must stay at least this many times the observed spend
	worst := 0
	worstName := ""
	for name, f := range corpus {
		spent := qb8sSpendFor(t, f, 0)
		if spent > worst {
			worst, worstName = spent, name
		}
	}
	if worst == 0 {
		t.Fatal("precondition: at least one corpus field must reach the accounted path")
	}
	if splitFieldWorkBudget < worst*wantHeadroom {
		t.Fatalf("splitFieldWorkBudget = %d leaves only %.1fx headroom over the worst corpus "+
			"spend (%d bits, %s); want at least %dx. Either the budget is too low or something "+
			"has inflated the work a real splitting field needs.",
			splitFieldWorkBudget, float64(splitFieldWorkBudget)/float64(worst), worst, worstName, wantHeadroom)
	}
	t.Logf("worst corpus spend %d bits (%s); budget %d gives %.0fx headroom",
		worst, worstName, splitFieldWorkBudget, float64(splitFieldWorkBudget)/float64(worst))
}

// qb8sCubicTimes builds (z^3-c_0)(z^2-c_1)...(z^2-c_n).
func qb8sCubicTimes(cubic int64, quads ...int64) *PolyOverField {
	f := NewPolyOverFieldMonomial("z", NewRationalOne(), 3).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-cubic, 1))))
	for _, c := range quads {
		f = f.Mul(NewPolyOverFieldMonomial("z", NewRationalOne(), 2).
			Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-c, 1)))))
	}
	return f
}
