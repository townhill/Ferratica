package polynomial

import (
	"sort"
	"testing"
	"time"
)

// Regression tests for the norm-free binomial split in buildSplitFieldInto
// (splitBinomialByRootsOfUnity; Lang, Algebra, Ch.VI §6 Thm 6.2(ii), printed p.289).
//
// The 3x3 corpus residue polynomials R(z) = 343z^6 ± 49z^3 + 4 have the splitting field
// Q(β1, ω, β2) of dimension 36. The builder reaches it after three adjunctions and then had to
// refactor the last cubic z^3 − w2 over it: a norm of degree 3·36 = 108, past
// splitFieldNormDegreeBudget, so the whole field declined
// (docs/reviews/2026-10-19-isolated-orbit-relation-module.md, follow-up 1).

func mustSplitPoly(t *testing.T, s, v string) *PolyOverField {
	t.Helper()
	f, err := parseStandalonePoly(s, v)
	if err != nil {
		t.Fatalf("parse %q: %v", s, err)
	}
	return f
}

// assertCompleteSplitField checks the BuildSplitField contract exactly: the expected dimension, as
// many pairwise distinct roots as the degree, and every root a zero of f in the field.
func assertCompleteSplitField(t *testing.T, f *PolyOverField, sf *SplitField, wantDim int) {
	t.Helper()
	if sf.Dim != wantDim {
		t.Fatalf("field dimension %d (degrees %v), want %d", sf.Dim, sf.Degs, wantDim)
	}
	if len(sf.Roots) != f.Degree() {
		t.Fatalf("%d roots, want %d", len(sf.Roots), f.Degree())
	}
	seen := map[string]bool{}
	for i, r := range sf.Roots {
		key := coordKey(r)
		if seen[key] {
			t.Fatalf("root %d repeats an earlier root", i)
		}
		seen[key] = true
		v, ok := sf.EvalRationalPolyAtRoot(f, r)
		if !ok || !sf.IsZeroVec(v) {
			t.Fatalf("root %d is not a zero of f in the field", i)
		}
	}
}

// sortedRootKeys returns the roots as canonical coordinate strings, sorted, so two builds over the
// same tower can be compared as root SETS.
func sortedRootKeys(sf *SplitField) []string {
	keys := make([]string, len(sf.Roots))
	for i, r := range sf.Roots {
		keys[i] = coordKey(r)
	}
	sort.Strings(keys)
	return keys
}

func withNormDegreeBudget(t *testing.T, budget int) {
	t.Helper()
	saved := splitFieldNormDegreeBudget
	splitFieldNormDegreeBudget = budget
	t.Cleanup(func() { splitFieldNormDegreeBudget = saved })
}

// TestSplitFieldKummer_ThreeByThreeResidueFieldBuilds: both signs of the corpus residue polynomial
// now build their full splitting field, through the plain builder and the tower builder that
// BuildCommonResidueField tries first.
func TestSplitFieldKummer_ThreeByThreeResidueFieldBuilds(t *testing.T) {
	for _, s := range []string{"343*z^6+49*z^3+4", "343*z^6-49*z^3+4"} {
		t.Run(s, func(t *testing.T) {
			f := mustSplitPoly(t, s, "z")
			sf, ok, err := BuildSplitField(f, "z", 4096)
			if err != nil || !ok || sf == nil {
				t.Fatalf("BuildSplitField: ok=%v err=%v, want the dimension-36 field", ok, err)
			}
			assertCompleteSplitField(t, f, sf, 36)
			// The point of the test: refactoring the last cubic over this field is a norm the
			// budget refuses, so these roots cannot have come from the norm route.
			if 3*sf.Dim <= splitFieldNormDegreeBudget {
				t.Fatalf("precondition: norm degree %d must exceed the budget %d", 3*sf.Dim, splitFieldNormDegreeBudget)
			}

			tower, ok, err := BuildSplittingFieldViaTower(f, "z", 4096, time.Time{})
			if err != nil || !ok || tower == nil {
				t.Fatalf("BuildSplittingFieldViaTower: ok=%v err=%v", ok, err)
			}
			assertCompleteSplitField(t, f, tower, 36)
		})
	}
}

// TestSplitFieldKummer_AgreesWithTheNormRoute: where the norm route can finish, lower the budget so
// the binomial split has to stand in for it, and require the SAME tower and the SAME root set. Five
// quadratics with independent square classes give Q(√2, √3, √5, √7, √11) of dimension 32; the last
// one is refactored at dimension 32, a norm of degree 64, and μ_2 = {±1} is rational.
func TestSplitFieldKummer_AgreesWithTheNormRoute(t *testing.T) {
	f := mustSplitPoly(t, "(z^2-2)*(z^2-3)*(z^2-5)*(z^2-7)*(z^2-11)", "z")
	withNormDegreeBudget(t, 140)
	byNorm, ok, err := BuildSplitField(f, "z", 4096)
	if err != nil || !ok {
		t.Fatalf("norm route under budget 140: ok=%v err=%v", ok, err)
	}
	assertCompleteSplitField(t, f, byNorm, 32)

	splitFieldNormDegreeBudget = 60
	byKummer, ok, err := BuildSplitField(f, "z", 4096)
	if err != nil || !ok {
		t.Fatalf("binomial split under budget 60: ok=%v err=%v", ok, err)
	}
	assertCompleteSplitField(t, f, byKummer, 32)
	for i := range byNorm.Degs {
		if byNorm.Degs[i] != byKummer.Degs[i] {
			t.Fatalf("towers differ: %v vs %v", byNorm.Degs, byKummer.Degs)
		}
	}
	want, got := sortedRootKeys(byNorm), sortedRootKeys(byKummer)
	for i := range want {
		if want[i] != got[i] {
			t.Fatalf("the binomial split found a different root set than the norm route")
		}
	}
}

// TestSplitFieldKummer_BuildsTheTrueSplittingField: the general family, where no norm route
// finishes. Each expected dimension is the degree of the splitting field, by Kummer theory over the
// cyclotomic subfield (Lang VI §8 Thm 8.1):
//   - (z^4−2)(z^4−3): Q(2^{1/4}, i) has degree 8 and 3 is not a square in it (its quadratic
//     subfields are Q(i), Q(√2), Q(√−2)), so adjoining 3^{1/4} has degree 4: 32. The plain norm
//     route, given the budget, returns a ring of dimension 64 with degrees [4 2 4 2]: it adjoins a
//     root of z^2 + c^2, which already splits as ±i·c.
//   - (z^3−2)(z^3−3): ⟨2, 3⟩ has order 9 in Q(ω)*/Q(ω)*^3, so 2·9 = 18. The shifted route splits
//     z^3−3 at dimension 18, but its linear factors carry tower-valued leading coefficients that the
//     builder's root collection does not invert, so it declines; under budget 50 the binomial split
//     takes that step and returns monic factors.
func TestSplitFieldKummer_BuildsTheTrueSplittingField(t *testing.T) {
	t.Run("(z^4-2)(z^4-3)", func(t *testing.T) {
		f := mustSplitPoly(t, "(z^4-2)*(z^4-3)", "z")
		sf, ok, err := BuildSplitField(f, "z", 4096)
		if err != nil || !ok {
			t.Fatalf("ok=%v err=%v", ok, err)
		}
		assertCompleteSplitField(t, f, sf, 32)
	})
	t.Run("(z^3-2)(z^3-3)", func(t *testing.T) {
		withNormDegreeBudget(t, 50)
		f := mustSplitPoly(t, "(z^3-2)*(z^3-3)", "z")
		sf, ok, err := BuildSplitFieldComplete(f, "z", 4096)
		if err != nil || !ok {
			t.Fatalf("ok=%v err=%v", ok, err)
		}
		assertCompleteSplitField(t, f, sf, 18)
	})
}

// TestSplitFieldKummer_DeclinesOutsideItsHypotheses: the budget stays the hang guard for every
// factor the binomial split does not cover, and each hypothesis has its own decline.
func TestSplitFieldKummer_DeclinesOutsideItsHypotheses(t *testing.T) {
	cases := []struct {
		name   string
		f      string
		budget int
	}{
		// z^3 − z − 1 has Galois group S_3: after adjoining a root a, the remaining factor is the
		// quadratic z^2 + a·z + a^2 − 1, not a binomial. Refactoring it at dimension 6 is a norm of
		// degree 12.
		{"non-binomial factor past the budget", "z^3-z-1", 10},
		// z^3 − 2: after adjoining ∛2 the tower Q(∛2) is real and holds no primitive cube root of
		// unity, so the other two roots are not ∛2 times anything in it.
		{"binomial without mu_n in the tower", "z^3-2", 8},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			withNormDegreeBudget(t, tc.budget)
			sf, ok, err := BuildSplitField(mustSplitPoly(t, tc.f, "z"), "z", 4096)
			if err != nil {
				t.Fatalf("a budget decline must not error: %v", err)
			}
			if ok || sf != nil {
				t.Fatalf("expected the typed ok=false decline, got a field of dimension %d", sf.Dim)
			}
		})
	}
}

// TestSplitFieldKummer_RootsOfUnityNeedAFullGroup: nthRootsOfUnityFromRoots returns μ_n only when
// it generates all n of them.
func TestSplitFieldKummer_RootsOfUnityNeedAFullGroup(t *testing.T) {
	f := mustSplitPoly(t, "343*z^6+49*z^3+4", "z")
	sf, ok, err := BuildSplitField(f, "z", 4096)
	if err != nil || !ok {
		t.Fatalf("build: ok=%v err=%v", ok, err)
	}
	units, ok := nthRootsOfUnityFromRoots(sf, sf.Roots, 3)
	if !ok || len(units) != 3 {
		t.Fatalf("mu_3 from the roots of R: ok=%v n=%d, want the 3 cube roots of unity", ok, len(units))
	}
	for i, u := range units {
		cube, cok := towerPow(sf, u, 3)
		if !cok || coordKey(cube) != coordKey(sf.One()) {
			t.Fatalf("unit %d is not a cube root of unity", i)
		}
	}
	units6, ok := nthRootsOfUnityFromRoots(sf, sf.Roots, 6)
	if !ok || len(units6) != 6 {
		t.Fatalf("mu_6 = ±mu_3: ok=%v n=%d, want 6", ok, len(units6))
	}
	// The ratios of roots of R with equal ninth powers are cube roots of unity, so they generate
	// only μ_3: μ_9 must not be reported.
	if _, ok := nthRootsOfUnityFromRoots(sf, sf.Roots, 9); ok {
		t.Fatal("mu_9 reported although only mu_3 is generated")
	}
}

// TestRootsOfPolynomialInField_PrefixSubfield: on the dimension-36 field, a polynomial whose roots
// already lie in a small prefix subfield is split there. Over the whole tower each search was a
// forced-shift norm of degree 72 or 108 (65 s for u^3 − 1, which still missed ω).
func TestRootsOfPolynomialInField_PrefixSubfield(t *testing.T) {
	f := mustSplitPoly(t, "343*z^6+49*z^3+4", "z")
	sf, ok, err := BuildSplitField(f, "z", 4096)
	if err != nil || !ok {
		t.Fatalf("build: ok=%v err=%v", ok, err)
	}
	for _, tc := range []struct {
		p, v string
		n    int
	}{
		{"u^3-1", "u", 3},   // ω = b/a ∈ Q(a, b)
		{"x^2+x+2", "x", 2}, // √−7 ∈ Q(a): a^3 = (−7 ± 3√−7)/98
		{"w^2+7", "w", 2},
		{"2*x^2+2*x+4", "x", 2}, // non-monic: the same roots
	} {
		t.Run(tc.p, func(t *testing.T) {
			g := mustSplitPoly(t, tc.p, tc.v)
			roots, ok, err := sf.RootsOfPolynomialInField(g, tc.v)
			if err != nil || !ok || len(roots) != tc.n {
				t.Fatalf("ok=%v err=%v roots=%d, want %d", ok, err, len(roots), tc.n)
			}
			seen := map[string]bool{}
			for i, r := range roots {
				if len(r) != sf.Dim {
					t.Fatalf("root %d is not expressed in the full field's basis", i)
				}
				if seen[coordKey(r)] {
					t.Fatalf("root %d repeats", i)
				}
				seen[coordKey(r)] = true
				v, vok := sf.EvalRationalPolyAtRoot(g, r)
				if !vok || !sf.IsZeroVec(v) {
					t.Fatalf("root %d is not a zero in K", i)
				}
			}
		})
	}
}

// TestPseudoRemainderOverTower_HighDegreeDividend: prem(a, b) must succeed for every deg a. The
// loop guard used to compare the pass count with the CURRENT remainder degree, so it fired once
// deg a > 3·deg b + 4: a degree-12 norm factor against x^2+x+1 failed, and the shifted
// factorization of x^2+x+1 over Q(β1, ω) came back unsplit. For rational inputs with b monic,
// prem over the tower equals the remainder over Q.
func TestPseudoRemainderOverTower_HighDegreeDividend(t *testing.T) {
	f := mustSplitPoly(t, "343*z^6+49*z^3+4", "z")
	sf, ok, err := BuildSplitField(f, "z", 4096)
	if err != nil || !ok {
		t.Fatalf("build: ok=%v err=%v", ok, err)
	}
	ext := &NestedAlgebraicExtension{Levels: sf.ext.Levels[:2]}
	for _, tc := range []struct{ a, b string }{
		{"x^11+3*x+1", "x^2+x+1"},
		{"x^12-5", "x^2+x+1"},
		{"x^20+x^7-2", "x^2+x+1"},
		{"x^9+x^2+4", "x+7"},
		{"x^30-x", "x^3-2*x+5"},
	} {
		t.Run(tc.a+" mod "+tc.b, func(t *testing.T) {
			a, b := mustSplitPoly(t, tc.a, "x"), mustSplitPoly(t, tc.b, "x")
			got, err := pseudoRemainderOverTower(a, b, ext, "x")
			if err != nil {
				t.Fatalf("pseudoRemainderOverTower: %v", err)
			}
			_, want, derr := PolyDivide(a, b)
			if derr != nil {
				t.Fatalf("PolyDivide: %v", derr)
			}
			if !IsZeroOverTower(got.Sub(want), ext) {
				t.Fatalf("prem = %v, want the rational remainder %v", got, want)
			}
		})
	}

	g := mustSplitPoly(t, "x^2+x+1", "x")
	facs, err := factorOverNestedExtensionOpt(g, ext, "x", true)
	if err != nil || len(facs) != 2 || facs[0].Degree() != 1 || facs[1].Degree() != 1 {
		t.Fatalf("x^2+x+1 over Q(β1, ω): err=%v, %d factors; want two linear factors", err, len(facs))
	}
}

// TestSplitFieldKummer_RefusesANonFieldTower: the unshifted norm route can adjoin a second root of a
// factor that already has one in the tower, and the result is a ring with zero divisors, not a
// field. The binomial split must not complete such a tower. Built by hand: over
// Q(∛2, ω∛2, ∛3) adjoin d with d^3 = 3 beside c = ∛3. The same call on the genuine field (without
// d) splits z^3 − 3 as c·μ_3.
func TestSplitFieldKummer_RefusesANonFieldTower(t *testing.T) {
	f := mustSplitPoly(t, "(z^3-2)*(z^3-3)", "z")
	fa := mustSplitPoly(t, "z^3-3", "z")
	level := func(v, p string, deg int) *AlgebraicExtensionLevel {
		return &AlgebraicExtensionLevel{Var: v, MinPoly: mustSplitPoly(t, p, v), Degree: deg}
	}
	field := &NestedAlgebraicExtension{Levels: []*AlgebraicExtensionLevel{
		level("a", "a^3-2", 3),
		{Var: "b", MinPoly: RenameMainVarPolyOverField(mustSplitPoly(t, "z^2+a*z+a^2", "z"), "b"), Degree: 2},
		level("c", "c^3-3", 3),
	}}
	linear := []*PolyOverField{
		mustSplitPoly(t, "z-a", "z"),
		mustSplitPoly(t, "z-b", "z"),
		mustSplitPoly(t, "z+a+b", "z"),
	}
	lin, ok := splitBinomialByRootsOfUnity(fa, f, field, linear)
	if !ok || len(lin) != 3 {
		t.Fatalf("over the genuine field Q(∛2, ω, ∛3): ok=%v, %d factors; want z^3−3 split", ok, len(lin))
	}

	ring := &NestedAlgebraicExtension{Levels: append(append([]*AlgebraicExtensionLevel(nil), field.Levels...),
		level("d", "d^3-3", 3))}
	if _, ok := splitBinomialByRootsOfUnity(fa, f, ring, linear); ok {
		t.Fatal("split z^3−3 over a tower holding two independent cube roots of 3, which is not a field")
	}
}
