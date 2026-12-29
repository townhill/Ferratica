package polynomial

import (
	"testing"
)

// Ferratica-4zyj5: a list that split could still hold a reducible factor.
func TestFactorOverNumberFieldSplitsEveryFactor(t *testing.T) {
	c := func(n int) *RationalFunc { return NewRationalFuncFromInt(n) }
	binomial := func(v string, n, k int) *PolyOverField { // v^n - k
		return NewPolyOverFieldMonomial(v, c(1), n).Sub(NewPolyOverFieldConst(c(k)))
	}
	omega := NewPolyOverFieldMonomial("a", c(1), 2).Add(NewPolyOverFieldMonomial("a", c(1), 1)).Add(NewPolyOverFieldConst(c(1)))
	i := binomial("a", 2, -1)
	for _, tc := range []struct {
		name  string
		f, m  *PolyOverField
		count int
	}{
		{"z^3-1 over Q(omega)", binomial("z", 3, 1), omega, 3},
		{"z^3-8 over Q(omega)", binomial("z", 3, 8), omega, 3},
		{"z^3-27 over Q(omega)", binomial("z", 3, 27), omega, 3},
		{"z^3+125 over Q(omega)", binomial("z", 3, -125), omega, 3},
		{"z^3-2 over Q(omega)", binomial("z", 3, 2), omega, 1},
		{"z^4-16 over Q(i)", binomial("z", 4, 16), i, 4},
		{"z^4-81 over Q(i)", binomial("z", 4, 81), i, 4},
		{"z^4-4 over Q(i)", binomial("z", 4, 4), i, 2},
		{"z^4-9 over Q(sqrt 3)", binomial("z", 4, 9), binomial("a", 2, 3), 3},
	} {
		t.Run(tc.name, func(t *testing.T) {
			factors, err := FactorOverNumberField(tc.f, tc.m, "a", "z")
			if err != nil {
				t.Fatal(err)
			}
			product := NewPolyOverFieldConst(rationalOne)
			degrees := []int{}
			for _, g := range factors {
				degrees = append(degrees, g.Degree())
				product = product.Mul(g)
			}
			if len(factors) != tc.count {
				t.Errorf("degrees %v, want %d factors", degrees, tc.count)
			}
			k := &algebraicFieldArith{relations: []towerRelation{{"a", tc.m}}}
			got, err := k.monic(product)
			if err != nil {
				t.Fatal(err)
			}
			if d := normalizePolyOverFieldInput(got.Sub(tc.f)); !d.IsZero() {
				t.Errorf("product differs from f by %v", d)
			}
		})
	}
}
