package polynomial

import (
	"math/big"
	"os"
	"testing"
)

func pofInt(n int64) *PolyOverField {
	return NewPolyOverFieldConst(NewRationalFuncFromInt(int(n)))
}

func pofVarPow(v string, exp int) *PolyOverField {
	if exp == 0 {
		return pofInt(1)
	}
	out := NewPolyOverFieldVar(v)
	for i := 1; i < exp; i++ {
		out = out.Mul(NewPolyOverFieldVar(v))
	}
	return out
}

func TestAZComputeDenominatorMultiple_Example2216(t *testing.T) {
	// Keith Chapter 22, Example 22.16:
	// a = x^2 + 4x + 2, b = x^2 + x, result V = x^2(x+1).
	x := NewPolyOverFieldVar("x")
	a := x.Mul(x).Add(x.Mul(pofInt(4))).Add(pofInt(2))
	b := x.Mul(x).Add(x)

	got, err := azComputeDenominatorMultiple(a, b)
	if err != nil {
		t.Fatalf("azComputeDenominatorMultiple failed: %v", err)
	}

	want := x.Mul(x).Mul(x.Add(pofInt(1)))
	if !got.V.Sub(want).IsZero() {
		t.Fatalf("unexpected V\nwant: %s\ngot:  %s", want, got.V)
	}
}

func TestAZComputeDenominatorMultiple_Example2217Like(t *testing.T) {
	// Keith Chapter 22, Example 22.17 with n=4:
	// a = x + 4, b = x => V = x^4.
	x := NewPolyOverFieldVar("x")
	a := x.Add(pofInt(4))
	b := x

	got, err := azComputeDenominatorMultiple(a, b)
	if err != nil {
		t.Fatalf("azComputeDenominatorMultiple failed: %v", err)
	}

	want := pofVarPow("x", 4)
	if !got.V.Sub(want).IsZero() {
		t.Fatalf("unexpected V\nwant: %s\ngot:  %s", want, got.V)
	}
}

func TestAZComputeDenominatorMultiple_NoDenominatorFactor(t *testing.T) {
	// a=1,b=1 => d=0 => V=1.
	a := pofInt(1)
	b := pofInt(1)
	got, err := azComputeDenominatorMultiple(a, b)
	if err != nil {
		t.Fatalf("azComputeDenominatorMultiple failed: %v", err)
	}
	if !got.V.IsOne() {
		t.Fatalf("expected V=1, got %s", got.V)
	}
}

func TestAZPositiveIntegerRoots_FiltersNonPositiveAndNonInteger(t *testing.T) {
	// R(y) = (2y-1)(y-2) has roots {1/2,2}; keep only positive integers.
	y := NewPolyOverFieldVar("y")
	r := y.Mul(pofInt(2)).Sub(pofInt(1)).Mul(y.Sub(pofInt(2)))
	roots, err := azPositiveIntegerRoots(r)
	if err != nil {
		t.Fatalf("azPositiveIntegerRoots failed: %v", err)
	}
	if len(roots) != 1 || roots[0] != 2 {
		t.Fatalf("expected roots [2], got %v", roots)
	}
}

func TestAZPositiveIntegerRoots_DeduplicatesAndSorts(t *testing.T) {
	// R(y) = (y-5)(y-2) should report [2,5] in sorted order.
	y := NewPolyOverFieldVar("y")
	r := y.Sub(pofInt(5)).Mul(y.Sub(pofInt(2)))
	roots, err := azPositiveIntegerRoots(r)
	if err != nil {
		t.Fatalf("azPositiveIntegerRoots failed: %v", err)
	}
	if len(roots) != 2 || roots[0] != 2 || roots[1] != 5 {
		t.Fatalf("expected roots [2 5], got %v", roots)
	}
}

func TestAZPositiveIntegerRoots_RecoversRootFromUnsplitHigherDegreeFactor(t *testing.T) {
	// Regression for AZ denominator extraction:
	// Some high-degree inputs are not fully split into linear factors by
	// FactorUnivariateQ. R(y)=y^33-2^33 has positive integer root y=2 and this
	// root must still be discovered.
	y := NewPolyOverFieldVar("y")
	r := pofInt(1)
	for i := 0; i < 33; i++ {
		r = r.Mul(y)
	}
	c := new(big.Int).Exp(big.NewInt(2), big.NewInt(33), nil)
	r = r.Sub(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).SetInt(c))))

	roots, err := azPositiveIntegerRoots(r)
	if err != nil {
		t.Fatalf("azPositiveIntegerRoots failed: %v", err)
	}

	found := false
	for _, rt := range roots {
		if rt == 2 {
			found = true
			break
		}
	}
	if !found {
		t.Fatalf("expected root 2 to be detected in y^33-2^33, got %v", roots)
	}
}

func TestAZComputeDenominatorMultiple_Variant2222_ParityExamples(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	cases := []struct {
		name string
		a    *PolyOverField
		b    *PolyOverField
	}{
		{
			name: "Example2216",
			a:    x.Mul(x).Add(x.Mul(pofInt(4))).Add(pofInt(2)),
			b:    x.Mul(x).Add(x),
		},
		{
			name: "Example2217Like",
			a:    x.Add(pofInt(4)),
			b:    x,
		},
		{
			name: "DistinctIntegerRoots",
			// b=x(x-1), b'=2x-1, a=3x-1 => roots i={1,2}.
			a: x.Mul(pofInt(3)).Sub(pofInt(1)),
			b: x.Mul(x.Sub(pofInt(1))),
		},
		{
			name: "NoPositiveRoot",
			a:    pofInt(1),
			b:    x.Mul(x).Add(pofInt(1)),
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got22_14, err := azComputeDenominatorMultiple(tc.a, tc.b)
			if err != nil {
				t.Fatalf("22.14 failed: %v", err)
			}
			got22_22, err := azComputeDenominatorMultipleVariant2222(tc.a, tc.b)
			if err != nil {
				t.Fatalf("22.22 failed: %v", err)
			}
			if !got22_14.V.Sub(got22_22.V).IsZero() {
				t.Fatalf("22.14/22.22 mismatch:\n22.14=%s\n22.22=%s", got22_14.V, got22_22.V)
			}
		})
	}
}

func TestAZComputeDenominatorMultiple_DistinctIntegerRootsExpectedV(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	a := x.Mul(pofInt(3)).Sub(pofInt(1))
	b := x.Mul(x.Sub(pofInt(1)))

	got, err := azComputeDenominatorMultipleVariant2222(a, b)
	if err != nil {
		t.Fatalf("azComputeDenominatorMultipleVariant2222 failed: %v", err)
	}
	want := x.Mul(x.Sub(pofInt(1)).Mul(x.Sub(pofInt(1))))
	if !got.V.Sub(want).IsZero() {
		t.Fatalf("unexpected V for distinct roots family\nwant: %s\ngot:  %s", want, got.V)
	}
}

func TestAZComputeDenominatorMultipleWithMode_Parity(t *testing.T) {
	old := os.Getenv("BL_AZ_DENOMINATOR_MODE")
	t.Cleanup(func() {
		_ = os.Setenv("BL_AZ_DENOMINATOR_MODE", old)
	})
	if err := os.Setenv("BL_AZ_DENOMINATOR_MODE", "parity"); err != nil {
		t.Fatalf("setenv failed: %v", err)
	}

	x := NewPolyOverFieldVar("x")
	a := x.Mul(x).Add(x.Mul(pofInt(4))).Add(pofInt(2))
	b := x.Mul(x).Add(x)

	got, err := azComputeDenominatorMultipleWithMode(a, b)
	if err != nil {
		t.Fatalf("azComputeDenominatorMultipleWithMode(parity) failed: %v", err)
	}
	want := x.Mul(x).Mul(x.Add(pofInt(1)))
	if !got.V.Sub(want).IsZero() {
		t.Fatalf("unexpected V with parity mode\nwant: %s\ngot:  %s", want, got.V)
	}
}

func TestAZPositiveIntegerRootsByDivisorSearch_DeflatesZeroConstant(t *testing.T) {
	// p(y) = y*(y-3)*(y^2+1): zero constant plus one positive integer root at 3.
	y := NewPolyOverFieldVar("y")
	p := y.Mul(y.Sub(pofInt(3))).Mul(y.Mul(y).Add(pofInt(1)))

	roots := azPositiveIntegerRootsByDivisorSearch(p)
	found3 := false
	for _, r := range roots {
		if r == 3 {
			found3 = true
			break
		}
	}
	if !found3 {
		t.Fatalf("expected root 3 after zero-constant deflation, got %v", roots)
	}
}

func TestAZPositiveIntegerRootsByDivisorSearch_ProbeLargeConstant(t *testing.T) {
	// p(y)=y^70-2^70 has root y=2 but a constant term too large for int64 divisor enumeration.
	y := NewPolyOverFieldVar("y")
	p := pofInt(1)
	for i := 0; i < 70; i++ {
		p = p.Mul(y)
	}
	c := new(big.Int).Exp(big.NewInt(2), big.NewInt(70), nil)
	p = p.Sub(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).SetInt(c))))

	roots := azPositiveIntegerRootsByDivisorSearch(p)
	found2 := false
	for _, r := range roots {
		if r == 2 {
			found2 = true
			break
		}
	}
	if !found2 {
		t.Fatalf("expected root 2 from probe path, got %v", roots)
	}
}
