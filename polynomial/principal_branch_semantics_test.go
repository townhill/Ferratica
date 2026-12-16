package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

func TestFieldBuilder_PrincipalLogRejectsNegativeConstantSplit(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "log(-2*x)")
	if _, ok := rationalFuncAsSingleGeneratorVar(got); !ok {
		t.Fatalf("expected a dedicated log extension, got %s", got.String())
	}

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected exactly one log extension and no exp extension, got log=%d exp=%d", logCount, expCount)
	}

	for _, info := range builder.VarToExpr {
		if info.FuncName == "log" && strings.Contains(info.ArgStr, "-2") && strings.Contains(info.ArgStr, "x") {
			return
		}
	}
	t.Fatalf("expected the stored log argument to remain the unsplit product, got %+v", builder.VarToExpr)
}

func TestFieldBuilder_PrincipalLogStillSplitsPositiveConstantMultiple(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "log(x) + log(exp(1)*x)")
	want := buildInBuilder(t, builder, "2*log(x)")

	diff := got.Sub(want).Simplify()
	if !IsConstantInField(diff, builder.Field) {
		t.Fatalf("expected difference to be constant, got %s", diff.String())
	}
	dDiff := builder.Field.DerivOp.DerivRationalFunc(diff).Simplify()
	if !IsZeroInField(dDiff, builder.Field) {
		t.Fatalf("expected D(diff)=0, got %s", dDiff.String())
	}

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected 1 log and 0 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestRewriteExpLogCompositions_PrincipalStripGuard(t *testing.T) {
	realExpr := &ast.CallExpr{
		Callee: &ast.Symbol{Name: "log"},
		Args: []ast.Expr{
			&ast.CallExpr{Callee: &ast.Symbol{Name: "exp"}, Args: []ast.Expr{&ast.Symbol{Name: "x"}}},
		},
	}
	if got := rewriteExpLogCompositions(realExpr); !astFormatEquals(got, &ast.Symbol{Name: "x"}) {
		t.Fatalf("expected real log(exp(x)) rewrite, got %T", got)
	}

	complexExpr := &ast.CallExpr{
		Callee: &ast.Symbol{Name: "log"},
		Args: []ast.Expr{
			&ast.CallExpr{
				Callee: &ast.Symbol{Name: "exp"},
				Args: []ast.Expr{
					ast.NewComplex(big.NewFloat(0), big.NewFloat(4)),
				},
			},
		},
	}
	got := rewriteExpLogCompositions(complexExpr)
	call, ok := got.(*ast.CallExpr)
	if !ok || call.Callee == nil || strings.ToLower(call.Callee.Name) != "log" {
		t.Fatalf("expected complex log(exp(...)) outside strip to remain unreduced, got %#v", got)
	}
}

func TestFieldBuilder_AlgebraicSqrtRemainsSeparateFromPrincipalBranch(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "sqrt((x^2-1)^2)")
	if got.String() != "x^2 - 1" {
		t.Fatalf("expected algebraic sqrt collapse to remain active, got %q", got.String())
	}
}

func astFormatEquals(left, right ast.Expr) bool {
	return ast.FormatS(left) == ast.FormatS(right)
}
