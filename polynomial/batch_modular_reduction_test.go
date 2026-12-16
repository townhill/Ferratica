package polynomial

import (
	"math/big"
	"testing"
)

func TestFastSimultaneousModularReduction_MatchesNaive(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	one := NewPolyOverFieldConst(rationalOne)

	moduli := []*PolyOverField{
		z.Sub(one),
		z.Add(one),
		z.Mul(z).Add(one),
		z.Mul(z).Add(z).Add(one),
	}

	f := z.Mul(z).Mul(z).Mul(z).Mul(z).
		Mul(NewPolyOverFieldConst(NewRationalConst(ratND(3, 1)))).
		Add(z.Mul(z).Mul(z).Mul(NewPolyOverFieldConst(NewRationalConst(ratND(-2, 1))))).
		Add(z.Mul(NewPolyOverFieldConst(NewRationalConst(ratND(5, 1))))).
		Add(NewPolyOverFieldConst(NewRationalConst(ratND(7, 1))))

	got, err := FastSimultaneousModularReduction(moduli, f)
	if err != nil {
		t.Fatalf("FastSimultaneousModularReduction failed: %v", err)
	}
	if len(got) != len(moduli) {
		t.Fatalf("remainder size mismatch: got %d want %d", len(got), len(moduli))
	}

	for i := range moduli {
		_, want, err := PolyDivide(f, moduli[i])
		if err != nil {
			t.Fatalf("PolyDivide failed at %d: %v", i, err)
		}
		if !got[i].Sub(want).IsZero() {
			t.Fatalf("remainder mismatch at %d: got=%s want=%s", i, got[i].String(), want.String())
		}
	}
}

func TestFastSimultaneousReductionWithPrecomputation_MatchesDirect(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	one := NewPolyOverFieldConst(rationalOne)

	moduli := []*PolyOverField{
		z.Sub(one),
		z.Add(one),
		z.Mul(z).Add(one),
		z.Mul(z).Add(z).Add(one),
	}
	f := z.Mul(z).Mul(z).Mul(NewPolyOverFieldConst(NewRationalConst(ratND(2, 1)))).
		Add(z.Mul(z).Mul(NewPolyOverFieldConst(NewRationalConst(ratND(11, 1))))).
		Add(NewPolyOverFieldConst(NewRationalConst(ratND(-4, 1))))

	tree, err := buildCRASubproductTree(moduli)
	if err != nil {
		t.Fatalf("buildCRASubproductTree failed: %v", err)
	}

	got, err := FastSimultaneousReductionWithPrecomputation(moduli, f, tree)
	if err != nil {
		t.Fatalf("FastSimultaneousReductionWithPrecomputation failed: %v", err)
	}
	want, err := FastSimultaneousModularReduction(moduli, f)
	if err != nil {
		t.Fatalf("FastSimultaneousModularReduction failed: %v", err)
	}
	if len(got) != len(want) {
		t.Fatalf("result size mismatch: got %d want %d", len(got), len(want))
	}
	for i := range got {
		if !got[i].Sub(want[i]).IsZero() {
			t.Fatalf("precomputed reduction mismatch at %d: got=%s want=%s", i, got[i].String(), want[i].String())
		}
	}
}

func TestSimultaneousInverseComputation_MatchesDefinition(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	one := NewPolyOverFieldConst(rationalOne)

	moduli := []*PolyOverField{
		z.Sub(one),
		z.Add(one),
		z.Mul(z).Add(one),
		z.Mul(z).Add(z).Add(one),
	}

	invSet, err := SimultaneousInverseComputation(moduli)
	if err != nil {
		t.Fatalf("SimultaneousInverseComputation failed: %v", err)
	}
	if len(invSet) != len(moduli) {
		t.Fatalf("inverse set size mismatch: got %d want %d", len(invSet), len(moduli))
	}

	m := NewPolyOverFieldConst(rationalOne)
	for _, mi := range moduli {
		m = m.Mul(mi)
	}

	for i := range moduli {
		cofactor, rem, err := PolyDivide(m, moduli[i])
		if err != nil {
			t.Fatalf("cofactor division failed at %d: %v", i, err)
		}
		if !rem.IsZero() {
			t.Fatalf("cofactor division not exact at %d", i)
		}

		lhs := invSet[i].Mul(cofactor)
		_, lhsRem, err := PolyDivide(lhs, moduli[i])
		if err != nil {
			t.Fatalf("verification divide failed at %d: %v", i, err)
		}
		if !lhsRem.Sub(one).IsZero() {
			t.Fatalf("inverse congruence failed at %d: got %s", i, lhsRem.String())
		}
	}
}

func ratND(n, d int64) *big.Rat {
	return new(big.Rat).SetFrac64(n, d)
}
