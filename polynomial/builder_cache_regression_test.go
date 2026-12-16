package polynomial

import (
	"math/big"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func parseBuilderCacheExpr(t *testing.T, input string) ast.Expr {
	t.Helper()
	expr, errs := parser.Parse(input)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) failed: %v", input, errs[0])
	}
	return expr
}

func TestFieldBuilder_ExpIgnoresMalformedExprMapValue(t *testing.T) {
	builder := NewFieldBuilder("x")

	expExpr := parseBuilderCacheExpr(t, "exp(x^2)")
	exprKey := formatExprKey(expExpr)
	builder.ExprMap[exprKey] = "cexp1*t1" // malformed non-variable cache entry

	got, err := builder.Build(expExpr)
	if err != nil {
		t.Fatalf("build(exp(x^2)) failed: %v", err)
	}

	deriv := builder.Field.DerivOp.DerivRationalFunc(got).Simplify()
	ratio := deriv.Div(got).Simplify()
	expected := NewRationalConst(big.NewRat(2, 1)).Mul(NewRationalFunc(NewPolyVar("x"), polyOne)).Simplify()
	if !IsZeroInField(ratio.Sub(expected).Simplify(), builder.Field) {
		t.Fatalf("expected D(exp(x^2))/exp(x^2) = 2*x, got %s", ratio.String())
	}
}

func TestFieldBuilder_TanDependentSubstitutionCachesResult(t *testing.T) {
	builder := NewFieldBuilder("x")

	if _, err := builder.Build(parseBuilderCacheExpr(t, "tan(x)")); err != nil {
		t.Fatalf("build(tan(x)) failed: %v", err)
	}

	tan2xExpr := parseBuilderCacheExpr(t, "tan(2*x)")
	first, err := builder.Build(tan2xExpr)
	if err != nil {
		t.Fatalf("first build(tan(2*x)) failed: %v", err)
	}

	exprKey := formatExprKey(tan2xExpr)
	cached, ok := builder.getCachedExprResult(exprKey)
	if !ok {
		t.Fatalf("expected dependent tan substitution result to be cached for key %q", exprKey)
	}
	if !IsZeroInField(cached.Sub(first).Simplify(), builder.Field) {
		t.Fatalf("cached tan(2*x) result differs: cached=%s first=%s", cached.String(), first.String())
	}

	extCount := len(builder.Field.Extensions)
	second, err := builder.Build(tan2xExpr)
	if err != nil {
		t.Fatalf("second build(tan(2*x)) failed: %v", err)
	}
	if len(builder.Field.Extensions) != extCount {
		t.Fatalf("expected no new extension on cached tan substitution, got %d -> %d", extCount, len(builder.Field.Extensions))
	}
	if !IsZeroInField(first.Sub(second).Simplify(), builder.Field) {
		t.Fatalf("cached tan(2*x) mismatch: first=%s second=%s", first.String(), second.String())
	}
}

func TestFieldBuilder_TanDependencyDoesNotCollapseShiftedSinRatio(t *testing.T) {
	builder := NewFieldBuilder("x")
	expr := parseBuilderCacheExpr(t, "sin(129*x)/sin(129*x+3)")

	got, err := builder.Build(expr)
	if err != nil {
		t.Fatalf("build(sin(129*x)/sin(129*x+3)) failed: %v", err)
	}

	if IsZeroInField(got.Sub(rationalOne).Simplify(), builder.Field) {
		t.Fatalf("shifted sine ratio collapsed to 1: %s", got.String())
	}
}
