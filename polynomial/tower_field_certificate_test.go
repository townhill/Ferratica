package polynomial

import (
	"testing"
	"time"
)

// Regression tests for the tower field certificate (tower_field_certificate.go): a split field
// is returned with ok = true only when its tower is certified to be a FIELD.
//
// The review of PR #245 found that the norm-free binomial split accepted
// (z^2-2)(z^2-3)(z^2-5)(z^2-7)(z^2-210) as a "field" of dimension 32 (true degree 16): the
// unshifted factorization cannot see that √210 = √2·√3·√5·√7 is already in the tower, so
// z^2-210 was adjoined again, and the binomial split then completed the ring. The same defect
// predates that PR in every tower constructor, with products of three generators
// ((z^2-2)(z^2-3)(z^2-5)(z^2-30) built "dim 16", true degree 8) and with ω supplying √−3
// ((343z^6+49z^3+2)(z^2+3) built "dim 72" through BuildSplittingFieldViaTower, true degree 36).
//
// Mutation check (run by hand, not automated): with the certifiedField calls removed from the
// constructors, TestTowerFieldCertificate_ConstructorsRefuseProductsOfFields fails on every row.

func certLevel(t *testing.T, v, p string, deg int) *AlgebraicExtensionLevel {
	t.Helper()
	return &AlgebraicExtensionLevel{Var: v, MinPoly: mustSplitPoly(t, p, v), Degree: deg}
}

// TestTowerFieldCertificate_DecidesHandBuiltTowers: the certificate on towers built by hand,
// where the truth is known: three genuine fields and the ways a constructor produced a product
// of fields (a generator adjoined twice, a product of generators adjoined, a root of unity's
// radical adjoined beside it, a reducible single level).
func TestTowerFieldCertificate_DecidesHandBuiltTowers(t *testing.T) {
	omega := func(v, over string) *AlgebraicExtensionLevel {
		return &AlgebraicExtensionLevel{Var: v, MinPoly: RenameMainVarPolyOverField(mustSplitPoly(t, "z^2+"+over+"*z+"+over+"^2", "z"), v), Degree: 2}
	}
	cases := []struct {
		name   string
		levels []*AlgebraicExtensionLevel
		field  bool
	}{
		{"Q(√2, √3)", []*AlgebraicExtensionLevel{certLevel(t, "a", "a^2-2", 2), certLevel(t, "b", "b^2-3", 2)}, true},
		{"Q(∛2, ω, ∛3)", []*AlgebraicExtensionLevel{certLevel(t, "a", "a^3-2", 3), omega("b", "a"), certLevel(t, "c", "c^3-3", 3)}, true},
		{"Q(√2, √3, √5, √7, √11)", []*AlgebraicExtensionLevel{certLevel(t, "a", "a^2-2", 2), certLevel(t, "b", "b^2-3", 2),
			certLevel(t, "c", "c^2-5", 2), certLevel(t, "d", "d^2-7", 2), certLevel(t, "e", "e^2-11", 2)}, true},
		{"Q(√2, √3) with √6 adjoined again", []*AlgebraicExtensionLevel{certLevel(t, "a", "a^2-2", 2), certLevel(t, "b", "b^2-3", 2),
			certLevel(t, "c", "c^2-6", 2)}, false},
		{"Q(∛2, ω, ∛3) with a second ∛3", []*AlgebraicExtensionLevel{certLevel(t, "a", "a^3-2", 3), omega("b", "a"),
			certLevel(t, "c", "c^3-3", 3), certLevel(t, "d", "d^3-3", 3)}, false},
		{"Q(∛2, ω) with √−3 adjoined beside ω", []*AlgebraicExtensionLevel{certLevel(t, "a", "a^3-2", 3), omega("b", "a"),
			certLevel(t, "c", "c^2+3", 2)}, false},
		{"a reducible single level", []*AlgebraicExtensionLevel{
			{Var: "a", MinPoly: mustSplitPoly(t, "a^4-5*a^2+6", "a"), Degree: 4}}, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := &NestedAlgebraicExtension{Levels: tc.levels}
			if got := ext.certifiedField(); got != tc.field {
				t.Fatalf("certifiedField = %v, want %v", got, tc.field)
			}
			// The verdict is cached for the tower's shape.
			if got := ext.certifiedField(); got != tc.field {
				t.Fatalf("cached certifiedField = %v, want %v", got, tc.field)
			}
		})
	}
}

// TestTowerFieldCertificate_ConstructorsRefuseProductsOfFields: every constructor declines, or
// builds the TRUE splitting field, on the inputs that produced products of fields. A refuted
// unshifted tower is rebuilt with the shifted factorization, which finds some of these fields
// ((343z^6+49z^3+2)(z^2+3) at dimension 36) and declines on others (√30 = √2·√3·√5, which no
// shift exposes); the dimension of the true field is asserted on any ok = true.
func TestTowerFieldCertificate_ConstructorsRefuseProductsOfFields(t *testing.T) {
	cases := []struct {
		input   string
		trueDim int
	}{
		{"(z^2-2)*(z^2-3)*(z^2-5)*(z^2-7)*(z^2-210)", 16}, // the PR #245 review case
		{"(z^2-2)*(z^2-3)*(z^2-5)*(z^2-30)", 8},
		{"(z^2-2)*(z^2-6)*(z^2-10)*(z^2-3)", 8},
		{"(343*z^6+49*z^3+2)*(z^2+3)", 36},
		{"(z^3-2)*(z^3-3)*(z^3-6)", 18},
	}
	for _, tc := range cases {
		t.Run(tc.input, func(t *testing.T) {
			f := mustSplitPoly(t, tc.input, "z")
			check := func(name string, sf *SplitField, ok bool, err error) {
				t.Helper()
				if err != nil {
					t.Fatalf("%s: unexpected error %v", name, err)
				}
				if !ok {
					return // a typed decline is sound
				}
				if sf == nil || sf.Dim != tc.trueDim {
					t.Fatalf("%s returned ok with dimension %d (degrees %v); the true splitting field has dimension %d",
						name, sf.Dim, sf.Degs, tc.trueDim)
				}
				if !sf.Extension().certifiedField() {
					t.Fatalf("%s returned ok on a tower that is not certified a field", name)
				}
				assertCompleteSplitField(t, f, sf, tc.trueDim)
			}
			sf, ok, err := BuildSplitField(f, "z", 4096)
			check("BuildSplitField", sf, ok, err)
			sf, ok, err = BuildSplitFieldComplete(f, "z", 4096)
			check("BuildSplitFieldComplete", sf, ok, err)
			sf, ok, err = BuildSplittingFieldViaTower(f, "z", 4096, time.Time{})
			check("BuildSplittingFieldViaTower", sf, ok, err)
		})
	}
}

// TestTowerFieldCertificate_KeepsGenuineFields: the fields the constructors built before are
// still built, at their true dimension, including the 3x3 corpus fields that the binomial split
// completes and a dimension-72 two-orbit field.
func TestTowerFieldCertificate_KeepsGenuineFields(t *testing.T) {
	cases := []struct {
		input string
		dim   int
	}{
		{"(z^2-2)*(z^2-3)*(z^2-6)", 4},
		{"(z^4-2)*(z^4-3)", 32},
		{"(z^2-2)*(z^2-3)*(z^2-5)*(z^2-7)*(z^2-11)", 32},
		{"343*z^6+49*z^3+2", 36},
		{"343*z^6-49*z^3+2", 36},
		{"(343*z^6+49*z^3+2)*(z^2-5)", 72},
		// The mixed 2x3 corpus residue polynomial ("independent mixed 2x3 sum", models 42 and
		// 66): R(z) is a polynomial in z^3, so its sextic orbit's splitting field already holds ω
		// and the quadratic orbit's roots −ω/3, −ω²/3. The unshifted route built a tower of
		// dimension 288 (levels 6·2·2·3·2·2) that the certificate refutes at its first stage
		// (the sextic orbit's "dimension 24" is two fields of degree 12); the shifted rebuild
		// gives the true common residue field, of dimension 12.
		{"-20480864256*z^12 + 18324983808*z^9 + 563027968*z^6 - 4440064*z^3 + 32768", 12},
	}
	for _, tc := range cases {
		t.Run(tc.input, func(t *testing.T) {
			f := mustSplitPoly(t, tc.input, "z")
			sf, ok, err := BuildSplittingFieldViaTower(f, "z", 4096, time.Time{})
			if err != nil || !ok {
				t.Fatalf("BuildSplittingFieldViaTower: ok=%v err=%v", ok, err)
			}
			assertCompleteSplitField(t, f, sf, tc.dim)
			if !sf.Extension().certifiedField() {
				t.Fatal("the built field is not certified")
			}
		})
	}
}

// TestTowerFieldCertificate_AdjoinRootKeepsAField: AdjoinRootOfPolynomial over a field that
// already contains the root returns that root without a new level, and a genuinely new root
// gives a certified field of the right dimension.
func TestTowerFieldCertificate_AdjoinRootKeepsAField(t *testing.T) {
	f := mustSplitPoly(t, "(z^2-2)*(z^2-3)", "z")
	sf, ok, err := BuildSplitField(f, "z", 64)
	if err != nil || !ok {
		t.Fatalf("build Q(√2, √3): ok=%v err=%v", ok, err)
	}
	// √6 ∈ Q(√2, √3): a root is found, no level is added.
	p := mustSplitPoly(t, "w^2-6", "w")
	nsf, _, root, okA, aerr := AdjoinRootOfPolynomial(p, sf, nil, 64)
	if aerr != nil || !okA || root == nil {
		t.Fatalf("adjoin √6: ok=%v err=%v", okA, aerr)
	}
	if nsf.Dim != 4 {
		t.Fatalf("adjoining √6 to Q(√2, √3) gave dimension %d, want 4", nsf.Dim)
	}
	// A genuinely new root: Q(√2, √3, √5) is a certified field of dimension 8.
	p = mustSplitPoly(t, "w^2-5", "w")
	nsf, _, root, okA, aerr = AdjoinRootOfPolynomial(p, sf, nil, 64)
	if aerr != nil || !okA || root == nil || nsf.Dim != 8 {
		t.Fatalf("adjoin √5: ok=%v err=%v", okA, aerr)
	}
	if !nsf.Extension().certifiedField() {
		t.Fatal("Q(√2, √3, √5) is not certified")
	}
}
