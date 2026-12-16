package polynomial

import (
	"testing"
)

// Tests for Singer-Saunders-Caviness Proposition 5.3.
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_15.png (journal p. 980) for the statement
// and the worked minimal-rank checks, _Page_16.png (p. 981) for the tower surgery and the N^2
// termination bound.

func sscRepair(t *testing.T, src string) (*DifferentialField, *MinimalRankTower) {
	t.Helper()
	field := sscBuildField(t, src)
	mr, err := MakeMinimalRank(field)
	if err != nil {
		t.Fatalf("MakeMinimalRank(%q): %v", src, err)
	}
	return field, mr
}

// sscAssertRepairFaithful checks that the repaired field denotes the same functions: transporting
// an element and then differentiating must agree with differentiating and then transporting.
func sscAssertRepairFaithful(t *testing.T, field *DifferentialField, mr *MinimalRankTower) {
	t.Helper()
	var elems []*RationalFunc
	for _, ext := range field.Extensions {
		elems = append(elems, NewRationalFunc(NewPolyVar(ext.Var), polyOne).Simplify())
	}
	x := NewRationalFunc(NewPolyVar(field.BaseVar), polyOne).Simplify()
	elems = append(elems, x, NewRationalOne())
	if len(field.Extensions) >= 2 {
		a := NewRationalFunc(NewPolyVar(field.Extensions[0].Var), polyOne)
		b := NewRationalFunc(NewPolyVar(field.Extensions[1].Var), polyOne)
		elems = append(elems, a.Mul(b).Simplify(), a.Add(b).Simplify(), a.Div(b).Simplify())
	}

	for _, e := range elems {
		transported, err := mr.Transport(e)
		if err != nil {
			t.Fatalf("Transport(%s): %v", e.String(), err)
		}
		lhs := mr.Result.DerivOp.DerivRationalFunc(transported).Simplify()

		derivInSource := field.DerivOp.DerivRationalFunc(e).Simplify()
		rhs, err := mr.Transport(derivInSource)
		if err != nil {
			t.Fatalf("Transport(D(%s)): %v", e.String(), err)
		}
		if !lhs.Sub(rhs).Simplify().IsZero() {
			t.Fatalf("repair is not faithful on %s: D(transport) = %s but transport(D) = %s",
				e.String(), lhs.String(), rhs.String())
		}
	}
}

// Example 5.1's generating set, p. 978, is not of minimal rank (p. 980). Proposition 5.3 must
// repair it, and the repaired rank must be (1,2) -- which is exactly Example 5.2's rank for the
// SAME field. The paper's remark that "F is isomorphic to Fbar; only the generating sets are
// different" is what this test makes operational.
func TestMakeMinimalRankRepairsPaperExample51(t *testing.T) {
	field, mr := sscRepair(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)")

	if mr.Steps != 1 {
		t.Fatalf("expected a single repair step, got %d", mr.Steps)
	}
	sscAssertRank(t, mr.Tower, []int{1, 2}, "repaired Example 5.1")

	minimal, err := mr.Tower.IsMinimalRank()
	if err != nil {
		t.Fatalf("IsMinimalRank: %v", err)
	}
	if !minimal {
		v, _ := mr.Tower.CheckMinimalRank()
		t.Fatalf("repaired tower is still not of minimal rank: %s", v.String())
	}

	// The repaired rank must equal the rank of Example 5.2's generating set for the same field.
	ex52 := sscTower(t, "exp(x^2) + exp(x) + exp(exp(x^2))")
	if CompareRankTuples(mr.Tower.Rank(), ex52.Rank()) != 0 {
		t.Fatalf("repaired rank %v should equal Example 5.2's rank %v", mr.Tower.Rank(), ex52.Rank())
	}

	// Transcendence degree is preserved: a repair rewrites generators, it does not add or lose
	// independent ones.
	if got, want := mr.Tower.TranscendenceDegree(), len(field.Extensions); got != want {
		t.Fatalf("tr.deg after repair = %d, want %d", got, want)
	}

	sscAssertRepairFaithful(t, field, mr)
}

// A tower already of minimal rank must be returned untouched: zero steps, same field.
func TestMakeMinimalRankLeavesMinimalTowersAlone(t *testing.T) {
	for _, src := range []string{
		"exp(x^2) + exp(x) + exp(exp(x^2))",
		"exp(x) + exp(-exp(2*x)+x)",
		"exp(x) + exp(-exp(x)+x/2)",
		"exp(-x^2)",
		"x^2 + 1/x",
	} {
		t.Run(src, func(t *testing.T) {
			field, mr := sscRepair(t, src)
			if mr.Steps != 0 {
				t.Fatalf("expected 0 repair steps, got %d", mr.Steps)
			}
			if mr.Result != field {
				t.Fatal("an already-minimal field must be returned unchanged, not rebuilt")
			}
			sscAssertRepairFaithful(t, field, mr)
		})
	}
}

// Variations over the general family: the witness need not be (1,-1), the pivot coefficient may
// be any nonzero integer, and more than one repair may be required.
func TestMakeMinimalRankFamilyVariations(t *testing.T) {
	cases := []struct {
		name      string
		src       string
		wantRank  []int
		wantSteps int
	}{
		{"paper Example 5.1", "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)", []int{1, 2}, 1},
		{"non-unit pivot", "exp(x^2) + exp(exp(x^2)) + exp(2*exp(x^2)+x)", []int{1, 2}, 1},
		{"half-integer operand", "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)/2+x)", []int{1, 2}, 1},
		{"rank two lattice needs two repairs",
			"exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x) + exp(exp(x^2)+x^3)", []int{1, 3}, 2},
		{"violation at level three",
			"exp(x^2) + exp(exp(x^2)) + exp(exp(exp(x^2))) + exp(exp(exp(x^2))+x)", []int{1, 1, 2}, 1},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field, mr := sscRepair(t, tc.src)

			minimal, err := mr.Tower.IsMinimalRank()
			if err != nil {
				t.Fatalf("IsMinimalRank: %v", err)
			}
			if !minimal {
				v, _ := mr.Tower.CheckMinimalRank()
				t.Fatalf("still not minimal after %d steps: %s", mr.Steps, v.String())
			}
			sscAssertRank(t, mr.Tower, tc.wantRank, tc.name)
			if mr.Steps != tc.wantSteps {
				t.Fatalf("took %d repair steps, want %d", mr.Steps, tc.wantSteps)
			}
			if got, want := mr.Tower.TranscendenceDegree(), len(field.Extensions); got != want {
				t.Fatalf("tr.deg after repair = %d, want %d", got, want)
			}
			sscAssertRepairFaithful(t, field, mr)
		})
	}
}

// p. 981: "each time we repeat this process we decrease one of the integers in (m_r, ..., m_1)
// by one and increase its neighbor to the right by one". The rank must therefore strictly
// decrease at every step, which is also what bounds the loop.
func TestMakeMinimalRankStrictlyDecreasesRank(t *testing.T) {
	field := sscBuildField(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x) + exp(exp(x^2)+x^3)")
	before, err := AnalyzePurelyExponentialTower(field)
	if err != nil {
		t.Fatalf("AnalyzePurelyExponentialTower: %v", err)
	}
	mr, err := MakeMinimalRank(field)
	if err != nil {
		t.Fatalf("MakeMinimalRank: %v", err)
	}
	if mr.Steps == 0 {
		t.Fatal("this tower is not of minimal rank and must need at least one repair")
	}
	if CompareRankTuples(mr.Tower.Rank(), before.Rank()) >= 0 {
		t.Fatalf("rank did not decrease: %v -> %v", before.Rank(), mr.Tower.Rank())
	}
	// The paper's bound: at most N^2 steps with N = tr.deg.
	n := before.TranscendenceDegree()
	if mr.Steps > n*n {
		t.Fatalf("took %d steps, but Proposition 5.3 bounds the process by N^2 = %d", mr.Steps, n*n)
	}
}

// The repaired tower must be usable by the section 7 enumeration, which REQUIRES minimal rank.
// Before the repair that enumeration refuses; after it, it runs. This is the integration point
// between stages 3 and 7, and the reason stage 3 exists at all.
func TestMakeMinimalRankUnblocksCandidateEnumeration(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)")
	gamma := sscBuildOver(t, builder, "exp(exp(x^2)+x)")

	if _, err := EnumerateErfCandidates(tower, gamma); err == nil {
		t.Fatal("the enumeration must refuse a tower that is not of minimal rank")
	}

	mr, err := MakeMinimalRank(builder.Field)
	if err != nil {
		t.Fatalf("MakeMinimalRank: %v", err)
	}
	gammaRepaired, err := mr.Transport(gamma)
	if err != nil {
		t.Fatalf("Transport(gamma): %v", err)
	}
	set, err := EnumerateErfCandidates(mr.Tower, gammaRepaired)
	if err != nil {
		t.Fatalf("EnumerateErfCandidates after repair: %v", err)
	}
	// Every candidate it does produce must satisfy the defining identities.
	sscAssertCandidateIdentities(t, mr.Tower, set)
}

func TestMakeMinimalRankRejectsNonExponentialFields(t *testing.T) {
	for _, src := range []string{"log(x) + x", "tan(x)", "sqrt(x^2+1)"} {
		t.Run(src, func(t *testing.T) {
			if _, err := MakeMinimalRank(sscBuildField(t, src)); err == nil {
				t.Fatalf("expected rejection for %q", src)
			}
		})
	}
	if _, err := MakeMinimalRank(nil); err == nil {
		t.Fatal("expected an error for a nil field")
	}
}

func TestMinimalRankTowerTransportErrors(t *testing.T) {
	var mr *MinimalRankTower
	if _, err := mr.Transport(NewRationalOne()); err == nil {
		t.Fatal("expected an error for a nil tower")
	}
	_, real := sscRepair(t, "exp(-x^2)")
	if _, err := real.Transport(nil); err == nil {
		t.Fatal("expected an error for a nil element")
	}
}
