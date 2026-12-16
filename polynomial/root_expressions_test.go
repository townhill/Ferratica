package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestBuildExactRootExpressions_QuarticGeneric(t *testing.T) {
	// z^4 + 2 z^3 + 3 z^2 + 4 z + 5
	z := NewPolyOverFieldVar("z")
	z2 := z.Mul(z)
	z3 := z2.Mul(z)
	z4 := z3.Mul(z)
	p := z4.
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))).Mul(z3)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1))).Mul(z2)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))).Mul(NewPolyOverFieldVar("z"))).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1))))

	got := BuildExactRootExpressions(p)
	if !got.Supported {
		t.Fatalf("expected quartic support, got unsupported: %q", got.Reason)
	}
	if len(got.Roots) != 4 {
		t.Fatalf("expected 4 quartic roots, got %d", len(got.Roots))
	}
	for i, r := range got.Roots {
		wantBranch := "branch_" + big.NewInt(int64(i)).String()
		if r.Branch != wantBranch {
			t.Fatalf("root[%d] branch = %q, want %q", i, r.Branch, wantBranch)
		}
		if strings.TrimSpace(r.Expr) == "" {
			t.Fatalf("root[%d] expression is empty", i)
		}
	}
}

func TestBuildExactRootExpressions_BinomialFamily(t *testing.T) {
	// z^7 + 2
	z := NewPolyOverFieldVar("z")
	p := z
	for i := 0; i < 6; i++ {
		p = p.Mul(z)
	}
	p = p.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))
	got := BuildExactRootExpressions(p)
	if !got.Supported {
		t.Fatalf("expected binomial family support, got unsupported: %q", got.Reason)
	}
	if len(got.Roots) != 7 {
		t.Fatalf("expected 7 roots, got %d", len(got.Roots))
	}
	if !strings.Contains(got.Roots[0].Expr, "^(1/7)") {
		t.Fatalf("expected binomial root expression to contain ^(1/7), got %q", got.Roots[0].Expr)
	}
}

func TestBuildExactRootExpressions_UnsupportedNonConstantCoeff(t *testing.T) {
	// x*z + 1 (coefficient depends on x, not constant over the coefficient field)
	xCoeff := NewRationalFunc(NewPolyVar("x"), NewPolyConst(big.NewRat(1, 1)))
	p := &PolyOverField{
		Var:   "z",
		Const: NewRationalConst(big.NewRat(1, 1)),
		Head: &TermOverField{
			Coeff: xCoeff,
			Exp:   1,
		},
	}

	got := BuildExactRootExpressions(p)
	if got.Supported {
		t.Fatalf("expected unsupported for non-constant coefficient polynomial, got roots=%v", got.Roots)
	}
	if got.Reason == "" {
		t.Fatalf("expected unsupported reason to be populated")
	}
}

func TestIntegrateString_ExplicitCubicUsesExactRootExpansion(t *testing.T) {
	got, err := IntegrateStringWithDisplayMode("1/(x^3+x+2)", "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("explicit integration error: %v", err)
	}
	if strings.Contains(got, "Σ_{") {
		t.Fatalf("expected exact-root explicit output to avoid Σ-form, got %q", got)
	}
	if !strings.Contains(got, "log(") {
		t.Fatalf("expected explicit cubic expansion to contain logarithmic terms, got %q", got)
	}
}
